import CoreImage
import Foundation
import VideoToolbox

/// 小牛 NX 2025 款 5 寸 WiFi 仪表专属适配。
///
/// 仪表开热点，手机连接后作为 TCP 客户端连到 `192.168.1.1:11119`：
/// - 控制：`05 09` 握手、`05 07` 开始、`05 08` 结束（仪表回 `06 xx`）
/// - 视频：`5A A5` + u16BE 长度 + 15 字节头（`03 05` + u32BE 时间戳 + `4c` 
///   + u32BE 整帧长度 + u32BE 分片偏移量）+ H.264 Annex-B + `0x96`
/// - 每片数据 ≤ 4096 字节。
///
/// 编码要求：H.264 High、无 B 帧、无 AUD、IDR 约 1 秒并重复 SPS/PPS。
final class NiuOutput: @unchecked Sendable {
    /// 解码队列上限；超过后丢弃到下一个关键帧并重连解码器，保证不破坏参考链。
    static let maximumQueuedFrames = 10
    /// 静止画面最多重复发送的间隔（秒）。1 秒一个 IDR，避免长期只有 P 帧导致
    /// 仪表解码器参考漂移；比 5 秒更积极，代价是静态时约 20–40 KB/s。
    static let staticKeepAlive = 1.0

    private let queue = DispatchQueue(label: "CarWithin.niu", qos: .userInitiated)
    private var session: Session?

    deinit { stop() }

    func start(localAddress: String, targetAddress: String, onState: @escaping (String) -> Void,
               onLog: @escaping (String) -> Void, requestKeyframe: @escaping () -> Void) {
        stop()
        let next = Session(queue: queue, localAddress: localAddress, targetAddress: targetAddress,
                           settings: NiuVideoSettings.load(), onState: onState, onLog: onLog,
                           requestKeyframe: requestKeyframe)
        session = next
        next.start()
    }

    func append(_ data: Data, codec: VideoCodec, keyframe: Bool) {
        guard codec == .h264 else { return }
        session?.append(data, keyframe: keyframe)
    }

    /// 内部刷新：暂停发送一瞬间、请求 CarPlay 关键帧并重建编解码器，不重连 NIU TCP。
    func requestRefresh() {
        session?.requestSoftRefresh()
    }

    /// 深度刷新：额外重连 NIU TCP，让仪表解码器彻底复位。
    func requestDeepRefresh() {
        session?.requestDeepRefresh()
    }

    func stop() {
        guard let previous = session else { return }
        session = nil
        previous.cancel()
        queue.async { previous.close() }
    }

    private final class Session: @unchecked Sendable {
        let queue: DispatchQueue
        let localAddress: String
        let targetAddress: String
        let settings: NiuVideoSettings
        let onState: (String) -> Void
        let onLog: (String) -> Void
        let requestKeyframe: () -> Void

        private let lock = NSLock()
        private var cancelled = false
        private var acceptingFrames = true
        private var queued = 0
        /// 输入积压后暂停接收非关键帧，直到下一个 IDR。
        private var resyncPending = false
        private var lastKeyframeRequest = -Double.infinity
        private var keyframeRequests = 0
        private var refreshing = false
        private var pausedUntil = 0.0
        private var lastAutoRefresh = ProcessInfo.processInfo.systemUptime
        private var motionActive = false
        private var lastMotionAt = 0.0
        private var lastMotionRefreshAt = -Double.infinity
        private var previousSample: [UInt8]?

        private var socket: TailingSocket?
        private var socketGeneration = 0
        private var closedGeneration = -1

        private var decoder: TailingH264Decoder?
        private var encoder: H264Encoder?
        private var parameters = VideoParameterSets(codec: .h264)
        private var waitingForIDR = true
        private var latest: CVPixelBuffer?
        private var decoded: CVPixelBuffer?
        private var decodeError: Error?
        private var encoded: Result<H264EncodedFrame, Error>?

        private var lastKeyframe = -Double.infinity
        private var lastCodecFailure = -Double.infinity
        private var lastReport = -Double.infinity
        private var lastSentHash: UInt64?
        private var lastSentAt = -Double.infinity
        private var lastSentWasKeyframe = false
        private var maxFrameBytes = 0
        private var framesSent = 0
        private var skippedStatic = 0
        private var bytesSent = 0
        private var status = ""
        private lazy var compositor = CIContext(options: [.useSoftwareRenderer: true, .cacheIntermediates: false])

        init(queue: DispatchQueue, localAddress: String, targetAddress: String,
             settings: NiuVideoSettings, onState: @escaping (String) -> Void,
             onLog: @escaping (String) -> Void, requestKeyframe: @escaping () -> Void) {
            self.queue = queue
            self.localAddress = localAddress
            self.targetAddress = targetAddress
            self.settings = settings
            self.onState = onState
            self.onLog = onLog
            self.requestKeyframe = requestKeyframe
        }

        func start() {
            report("正在连接小牛仪表…")
            DispatchQueue.global(qos: .userInitiated).async { [self] in
                var lastProblem: String?
                while active {
                    // Wi-Fi 可能在启动过程中切换/重新拿地址，每次重试都取当前 en0 地址。
                    guard let local = currentLocalAddress() else {
                        let message = "请先加入仪表 Wi-Fi（未获得 IPv4 地址）"
                        report(message)
                        if lastProblem != message { onLog("小牛投屏：\(message)"); lastProblem = message }
                        if active { Thread.sleep(forTimeInterval: 1.5) }
                        continue
                    }
                    guard sameSubnet(local, targetAddress) else {
                        let message = "当前 Wi-Fi（\(local)）不是仪表热点，请连接 NIU Link+"
                        report(message)
                        if lastProblem != message { onLog("小牛投屏：\(message)；仪表 \(targetAddress):\(NiuProtocol.port)"); lastProblem = message }
                        if active { Thread.sleep(forTimeInterval: 2) }
                        continue
                    }
                    do {
                        let socket = try TailingSocket.create()
                        try socket.connect(localIP: local, remoteIP: targetAddress,
                                           port: NiuProtocol.port, timeout: 4)
                        try socket.write(NiuProtocol.handshake)
                        Thread.sleep(forTimeInterval: 0.35)
                        try socket.write(NiuProtocol.start)
                        let generation = install(socket)
                        guard active else {
                            discardSocket()
                            break
                        }
                        lastProblem = nil
                        lock.withLock { refreshing = false }
                        onLog("小牛投屏：已连接 \(local) → \(targetAddress):\(NiuProtocol.port)")
                        // 新连接的第一帧必须是 IDR，仪表才能独立开始解码。
                        queue.sync { [self] in
                            encoder?.invalidate()
                            encoder = nil
                            lastKeyframe = -.infinity
                            lastSentHash = nil
                            lastSentAt = -.infinity
                            lastSentWasKeyframe = false
                        }
                        startReader(socket, generation: generation)
                        report("仪表已连接，等待 CarPlay 画面…")
                        try pump(socket, generation: generation)
                        break
                    } catch {
                        let isRefreshing = lock.withLock { refreshing }
                        if active, !isRefreshing {
                            let message = error.localizedDescription
                            if lastProblem != message {
                                onLog("小牛投屏连接失败：\(message)")
                                lastProblem = message
                            }
                            report("小牛投屏连接失败：\(message)")
                        }
                    }
                    discardSocket()
                    if active { Thread.sleep(forTimeInterval: 1.5) }
                }
            }
        }

        private func currentLocalAddress() -> String? {
            if let live = ReceiverConfiguration.wifiIPv4Address(), ReceiverConfiguration.isBindable(live) {
                return live
            }
            return ReceiverConfiguration.isBindable(localAddress) ? localAddress : nil
        }

        private func sameSubnet(_ local: String, _ target: String) -> Bool {
            let localParts = local.split(separator: ".")
            let targetParts = target.split(separator: ".")
            guard local.hasPrefix("192.168."), target.hasPrefix("192.168."),
                  localParts.count == 4, targetParts.count == 4 else { return true }
            return localParts[0] == targetParts[0] && localParts[1] == targetParts[1] && localParts[2] == targetParts[2]
        }

        private var active: Bool { lock.withLock { !cancelled } }

        private func install(_ socket: TailingSocket) -> Int {
            lock.withLock {
                self.socket = socket
                socketGeneration &+= 1
                closedGeneration = -1
                return socketGeneration
            }
        }

        private func markClosed(_ generation: Int) {
            lock.withLock { if generation == socketGeneration { closedGeneration = generation } }
        }

        private func isClosed(_ generation: Int) -> Bool {
            lock.withLock { closedGeneration == generation }
        }

        private func discardSocket() {
            let current: TailingSocket? = lock.withLock {
                let value = socket
                socket = nil
                return value
            }
            current?.close()
        }

        private func takeSocket() -> TailingSocket? {
            lock.withLock {
                let value = socket
                socket = nil
                return value
            }
        }

        private func startReader(_ socket: TailingSocket, generation: Int) {
            DispatchQueue.global(qos: .utility).async { [self] in
                do {
                    while active {
                        let header = try socket.readExactly(4, timeout: nil, waitForFirstByte: true)
                        guard header[0] == 0x5A, header[1] == 0xA5 else {
                            throw TailingError.protocolFailure(CWL("小牛回包帧头错误"))
                        }
                        let length = Int(header[2]) << 8 | Int(header[3])
                        guard length <= 4096 else {
                            throw TailingError.protocolFailure(CWL("小牛回包长度异常"))
                        }
                        if length > 0 { _ = try socket.readExactly(length, timeout: 5) }
                    }
                } catch {
                    // 主动停止时 close 会唤醒读取，这里无需再报错。
                }
                markClosed(generation)
            }
        }

        private func pump(_ socket: TailingSocket, generation: Int) throws {
            var next = ProcessInfo.processInfo.systemUptime
            let interval = 1.0 / Double(settings.frameRate.rawValue)
            while active {
                if isClosed(generation) { throw TailingError.closed }
                let now = ProcessInfo.processInfo.systemUptime
                let pausedUntil = lock.withLock { self.pausedUntil }
                if now < pausedUntil {
                    Thread.sleep(forTimeInterval: min(pausedUntil - now, 0.02))
                    continue
                }
                if settings.autoRefresh != .off,
                   now - lastAutoRefresh >= Double(settings.autoRefresh.rawValue) {
                    lastAutoRefresh = now
                    requestSoftRefresh(pause: settings.autoRefresh.pause, resetSource: false, quiet: true)
                    continue
                }
                if settings.refreshAfterMotion {
                    let (active, lastAt) = lock.withLock { (motionActive, lastMotionAt) }
                    if active, now - lastAt >= 0.3, now - lastMotionRefreshAt >= 0.8 {
                        lock.withLock { motionActive = false }
                        lastMotionRefreshAt = now
                        requestSoftRefresh(pause: 0.15, resetSource: false, quiet: true)
                        continue
                    }
                }
                if now < next {
                    Thread.sleep(forTimeInterval: min(next - now, 0.02))
                    continue
                }
                next += interval
                if next < now { next = now }
                guard queue.sync(execute: { latest != nil }) else {
                    Thread.sleep(forTimeInterval: 0.02)
                    continue
                }
                let frame = queue.sync { () -> H264EncodedFrame? in
                    autoreleasepool { encode(at: now) }
                }
                if let frame {
                    let packets = NiuProtocol.packets(for: frame.data, level: spsLevel)
                    if !packets.isEmpty {
                        if settings.fragmentedWrite {
                            // 逐片 write 并留 1 ms：部分仪表固件对整帧大突发会丢尾部，
                            // 表现为彩色噪点/半帧花屏。
                            for packet in packets {
                                try socket.write(packet, timeout: 2)
                                bytesSent += packet.count
                                if settings.fragmentDelayMs > 0 {
                                    Thread.sleep(forTimeInterval: Double(settings.fragmentDelayMs) / 1000)
                                }
                            }
                        } else {
                            var buffer = Data()
                            for packet in packets { buffer.append(packet) }
                            try socket.write(buffer, timeout: 2)
                            bytesSent += buffer.count
                        }
                        framesSent += 1
                        maxFrameBytes = max(maxFrameBytes, frame.data.count)
                    }
                }
                if now - lastReport >= 5 {
                    lastReport = now
                    let resolution = settings.resolution
                    report("正在投屏 · \(resolution.title) · H.264 · \(settings.frameRate.rawValue) FPS")
                    let (skipped, requests) = lock.withLock { (skippedStatic, keyframeRequests) }
                    let kbps = framesSent > 0 ? (bytesSent * 8 / 1000) / max(1, Int(now - startTime)) : 0
                    onLog("小牛 H.264：已发送 \(framesSent) 帧、跳过 \(skipped) 张静止画面，平均 \(bytesSent / max(framesSent, 1)) 字节/帧，最大 \(maxFrameBytes / 1024) KB，约 \(kbps) kbps，关键帧请求 \(requests) 次")
                }
            }
        }

        private var startTime = ProcessInfo.processInfo.systemUptime

        private var spsLevel: UInt8 {
            let width = settings.resolution.width, height = settings.resolution.height
            let macroblocks = ((width + 15) / 16) * ((height + 15) / 16)
            let maxFPSForLevel22 = macroblocks > 0 ? 40_500 / macroblocks : 0
            return settings.frameRate.rawValue <= maxFPSForLevel22 ? 22 : 30
        }

        func append(_ data: Data, keyframe: Bool) {
            var resetDecoder = false
            var accepted = false
            lock.lock()
            if !cancelled, acceptingFrames {
                if resyncPending {
                    if keyframe {
                        resyncPending = false
                        resetDecoder = true
                        accepted = true
                    }
                } else if queued >= NiuOutput.maximumQueuedFrames {
                    resyncPending = true
                    if keyframe {
                        resyncPending = false
                        resetDecoder = true
                        accepted = true
                    }
                } else {
                    accepted = true
                }
                if accepted { queued += 1 }
            }
            lock.unlock()

            if accepted, resetDecoder {
                queue.async { [self] in
                    guard active else { return }
                    decoder?.invalidate()
                    decoder = nil
                    waitingForIDR = true
                    lock.withLock { decoded = nil; decodeError = nil }
                    requestKeyframeThrottled()
                }
            } else if !accepted, data.count > 0 {
                requestKeyframeThrottled()
            }
            guard accepted else { return }
            queue.async { [self] in
                defer { lock.withLock { queued -= 1 } }
                guard lock.withLock({ !cancelled && acceptingFrames }) else { return }
                autoreleasepool { decode(data, keyframe: keyframe) }
            }
        }

        private func decode(_ data: Data, keyframe: Bool) {
            do {
                var picture: [Data] = []
                for unit in try AnnexB.units(in: data) {
                    if VideoCodec.h264.parameterSet(unit) != nil {
                        if parameters.absorb(unit), !waitingForIDR { waitingForIDR = true }
                    } else {
                        picture.append(unit)
                    }
                }
                if waitingForIDR {
                    guard parameters.isComplete, keyframe, !picture.isEmpty else {
                        requestKeyframeThrottled()
                        return
                    }
                    guard ProcessInfo.processInfo.systemUptime - lastCodecFailure >= 0.5 else {
                        requestKeyframeThrottled()
                        return
                    }
                    decoder?.invalidate()
                    previousSample = nil
                    decoder = try TailingH264Decoder(configuration: parameters.decoderConfigurationRecord(),
                        output: { [weak self] image in
                            guard let self else { return }
                            self.lock.withLock { self.decoded = image }
                        }, failure: { [weak self] error in
                            guard let self else { return }
                            self.lock.withLock { self.decodeError = error }
                        })
                    waitingForIDR = false
                }
                guard let decoder, !picture.isEmpty else { return }
                lock.withLock { decoded = nil; decodeError = nil }
                try decoder.decode(AnnexB.lengthPrefixed(picture),
                    presentationTimeMicroseconds: Int64(ProcessInfo.processInfo.systemUptime * 1_000_000),
                    isKeyframe: keyframe)
                decoder.waitForFrames()
                let (image, error) = lock.withLock {
                    defer { decoded = nil; decodeError = nil }
                    return (decoded, decodeError)
                }
                if let error { throw error }
                if let image {
                    latest = image
                    if detectMotion(image) {
                        lock.withLock {
                            motionActive = true
                            lastMotionAt = ProcessInfo.processInfo.systemUptime
                        }
                    }
                }
            } catch {
                decoder?.invalidate()
                decoder = nil
                previousSample = nil
                lock.withLock { decoded = nil; decodeError = nil }
                waitingForIDR = true
                logCodecFailure("解码", error)
                requestKeyframeThrottled()
            }
        }

        private func encode(at now: Double) -> H264EncodedFrame? {
            guard let image = latest else { return nil }
            let hash = Self.fingerprint(image)
            // 同一张画面不重复编码/发送；但拖动结束刚静止时先补一个 IDR，
            // 尽快清掉上一帧残留的块效应/马赛克，之后每 5 秒保活一次。
            if hash == lastSentHash, now - lastSentAt < NiuOutput.staticKeepAlive {
                if now - lastSentAt < 0.6 || lastSentWasKeyframe {
                    lock.withLock { skippedStatic += 1 }
                    return nil
                }
            }
            do {
                if encoder == nil {
                    guard now - lastCodecFailure >= 0.5 else { return nil }
                    let resolution = settings.resolution
                    encoder = try H264Encoder(width: resolution.width, height: resolution.height,
                                              fps: settings.frameRate.rawValue, bitrate: settings.bitrate,
                                              profileLevel: kVTProfileLevel_H264_High_AutoLevel) { [weak self] result in
                        guard let self else { return }
                        self.lock.withLock { self.encoded = result }
                    }
                    lastKeyframe = -.infinity
                }
                guard let encoder else { return nil }
                lock.withLock { encoded = nil }
                try encoder.encode(try fittedImage(image),
                    presentationTime: CMTime(seconds: now, preferredTimescale: 1_000_000),
                    forceKeyframe: hash == lastSentHash || now - lastKeyframe >= 1)
                encoder.complete()
                let result = lock.withLock {
                    defer { encoded = nil }
                    return encoded
                }
                guard let frame = try result?.get() else { return nil }
                if frame.isKeyframe { lastKeyframe = now }
                lastSentHash = hash
                lastSentAt = now
                lastSentWasKeyframe = frame.isKeyframe
                return frame
            } catch H264EncoderError.frameDropped {
                lastKeyframe = -.infinity
                lastSentHash = nil
                lastSentWasKeyframe = false
                return nil
            } catch {
                encoder?.invalidate()
                encoder = nil
                lastKeyframe = -.infinity
                lastSentHash = nil
                lastSentWasKeyframe = false
                lock.withLock { encoded = nil }
                logCodecFailure("编码", error)
                return nil
            }
        }

        /// 采样亮度平面，统计相邻帧变化比例；拖动/大范围重绘会明显高于阈值。
        private func detectMotion(_ image: CVPixelBuffer) -> Bool {
            guard settings.refreshAfterMotion else {
                previousSample = nil
                return false
            }
            guard CVPixelBufferLockBaseAddress(image, .readOnly) == kCVReturnSuccess else { return false }
            defer { CVPixelBufferUnlockBaseAddress(image, .readOnly) }
            guard let base = CVPixelBufferGetBaseAddress(image) else { return false }
            let width = CVPixelBufferGetWidth(image)
            let height = CVPixelBufferGetHeight(image)
            let bytesPerRow = CVPixelBufferGetBytesPerRow(image)
            guard width > 0, height > 0, bytesPerRow > 0 else { return false }
            let bytesPerPixel = max(1, bytesPerRow / width)
            let columns = 40, rows = 30
            let columnStep = max(1, width / columns)
            let rowStep = max(1, height / rows)
            let pointer = base.assumingMemoryBound(to: UInt8.self)
            var sample: [UInt8] = []
            sample.reserveCapacity(columns * rows)
            for row in stride(from: 0, to: height, by: rowStep) {
                let line = pointer + row * bytesPerRow
                for column in stride(from: 0, to: width, by: columnStep) {
                    sample.append(line[column * bytesPerPixel])
                }
            }
            let previous = previousSample
            previousSample = sample
            guard let previous, previous.count == sample.count else { return false }
            var changed = 0
            for index in 0..<sample.count where abs(Int(sample[index]) - Int(previous[index])) > 12 {
                changed += 1
            }
            return Double(changed) / Double(sample.count) > 0.08
        }

        private func fittedImage(_ image: CVPixelBuffer) throws -> CVPixelBuffer {
            let width = settings.resolution.width, height = settings.resolution.height
            if CVPixelBufferGetWidth(image) == width, CVPixelBufferGetHeight(image) == height { return image }
            var buffer: CVPixelBuffer?
            let status = CVPixelBufferCreate(kCFAllocatorDefault, width, height, kCVPixelFormatType_32BGRA,
                                             [kCVPixelBufferIOSurfacePropertiesKey: [:]] as CFDictionary, &buffer)
            guard status == kCVReturnSuccess, let buffer else {
                throw ConfigurationError(CWL("无法分配小牛仪表缩放画面（{1}）", [String(describing: status)]))
            }
            let source = CIImage(cvPixelBuffer: image)
            let scale = min(CGFloat(width) / source.extent.width, CGFloat(height) / source.extent.height)
            let scaled = source.transformed(by: CGAffineTransform(scaleX: scale, y: scale))
            let positioned = scaled.transformed(by: CGAffineTransform(
                translationX: (CGFloat(width) - scaled.extent.width) / 2,
                y: (CGFloat(height) - scaled.extent.height) / 2))
            let bounds = CGRect(x: 0, y: 0, width: width, height: height)
            compositor.render(positioned.composited(over: CIImage(color: .black)).cropped(to: bounds),
                              to: buffer, bounds: bounds, colorSpace: CGColorSpaceCreateDeviceRGB())
            return buffer
        }

        /// 低成本的画面指纹：在亮度平面上等距采样。用于识别“CarPlay 没有更新画面”，
        /// 避免按固定帧率重复编码同一帧。
        private static func fingerprint(_ image: CVPixelBuffer) -> UInt64 {
            guard CVPixelBufferLockBaseAddress(image, .readOnly) == kCVReturnSuccess else { return 0 }
            defer { CVPixelBufferUnlockBaseAddress(image, .readOnly) }
            guard let base = CVPixelBufferGetBaseAddress(image) else { return 0 }
            let width = CVPixelBufferGetWidth(image)
            let height = CVPixelBufferGetHeight(image)
            let bytesPerRow = CVPixelBufferGetBytesPerRow(image)
            guard width > 0, height > 0, bytesPerRow > 0 else { return 0 }
            let bytesPerPixel = max(1, bytesPerRow / width)
            let pointer = base.assumingMemoryBound(to: UInt8.self)
            var hash: UInt64 = 0xcbf2_9ce4_8422_2325
            let rowStep = max(1, height / 60)
            let columnStep = max(1, width / 100)
            for row in stride(from: 0, to: height, by: rowStep) {
                let line = pointer + row * bytesPerRow
                for column in stride(from: 0, to: width, by: columnStep) {
                    hash = (hash ^ UInt64(line[column * bytesPerPixel])) &* 0x100_0000_01b3
                }
            }
            return hash
        }

        private func requestKeyframeThrottled(force: Bool = false) {
            let now = ProcessInfo.processInfo.systemUptime
            let allowed = lock.withLock { () -> Bool in
                guard force || now - lastKeyframeRequest >= 1 else { return false }
                lastKeyframeRequest = now
                keyframeRequests += 1
                return true
            }
            guard allowed else { return }
            requestKeyframe()
        }

        private func logCodecFailure(_ stage: String, _ error: Error) {
            let now = ProcessInfo.processInfo.systemUptime
            guard now - lastCodecFailure > 4 else { return }
            lastCodecFailure = now
            onLog("小牛\(stage)恢复：\(error.localizedDescription)")
        }

        private func report(_ message: String) {
            let shouldReport = lock.withLock { () -> Bool in
                guard !cancelled, message != status else { return false }
                status = message
                return true
            }
            guard shouldReport else { return }
            DispatchQueue.main.async { [weak self] in
                guard let self, self.active else { return }
                self.onState(message)
            }
        }

        /// 内部刷新：暂停发送 0.45 秒 + 重建源解码器/编码器 + 请求 CarPlay 关键帧。
        func requestSoftRefresh(pause: TimeInterval = 1.0, resetSource: Bool = true, quiet: Bool = false) {
            if !quiet { report("正在刷新画面…") }
            let now = ProcessInfo.processInfo.systemUptime
            lock.withLock { pausedUntil = max(pausedUntil, now + pause) }
            requestKeyframeThrottled(force: !quiet)
            queue.async { [self] in
                guard active else { return }
                encoder?.invalidate()
                encoder = nil
                if resetSource {
                    decoder?.invalidate()
                    decoder = nil
                    previousSample = nil
                    waitingForIDR = true
                    lock.withLock { decoded = nil; decodeError = nil }
                }
                lastKeyframe = -.infinity
                lastSentHash = nil
                lastSentWasKeyframe = false
            }
            if !quiet {
                onLog(pause > 0
                    ? "小牛投屏：内部刷新画面（暂停 \(String(format: "%.1f", pause)) 秒，不重连 TCP）"
                    : "小牛投屏：内部刷新画面（不暂停，仅重建编码器并强制新 IDR）")
            }
        }

        /// 深度刷新：内部刷新 + 重连 NIU TCP。
        func requestDeepRefresh() {
            report("正在重连仪表…")
            lock.withLock { refreshing = true }
            requestKeyframeThrottled(force: true)
            queue.async { [self] in
                guard active else { return }
                encoder?.invalidate()
                encoder = nil
                lastKeyframe = -.infinity
                lastSentHash = nil
                lastSentWasKeyframe = false
                decoder?.invalidate()
                decoder = nil
                waitingForIDR = true
                lock.withLock { decoded = nil; decodeError = nil }
            }
            if let current = takeSocket() { current.close() }
            onLog("小牛投屏：重连仪表（深度刷新）")
        }

        func cancel() {
            lock.withLock {
                cancelled = true
                acceptingFrames = false
            }
        }

        func close() {
            lock.withLock {
                cancelled = true
                acceptingFrames = false
            }
            if let current = takeSocket() {
                try? current.write(NiuProtocol.end, timeout: 0.5)
                current.close()
            }
            decoder?.invalidate()
            decoder = nil
            encoder?.invalidate()
            encoder = nil
            latest = nil
        }
    }
}

// MARK: - 可调发送参数

enum NiuFrameRate: Int, CaseIterable, Sendable {
    case fps10 = 10
    case fps13 = 13
    case fps15 = 15
    case fps20 = 20
    case fps30 = 30
    case fps40 = 40
    case fps50 = 50
    case fps60 = 60

    var title: String { self == .fps13 ? "13 FPS（官方）" : "\(rawValue) FPS" }
    var isExperimental: Bool { rawValue >= 30 }
}

enum NiuResolution: Int, CaseIterable, Sendable {
    case w800 = 800
    case w720 = 720
    case w640 = 640

    var width: Int { rawValue }
    var height: Int { rawValue * 3 / 5 }
    var title: String { "\(width)×\(height)" }
}

enum NiuQuality: Int, CaseIterable, Sendable {
    case saver = 0
    case standard = 1
    case sharp = 2
    case ultra = 3
    case extreme = 4

    var title: String {
        switch self {
        case .saver: CWL("省流")
        case .standard: CWL("标准")
        case .sharp: CWL("清晰")
        case .ultra: CWL("超清")
        case .extreme: CWL("极清")
        }
    }

    var bitsPerPixel: Double {
        switch self {
        case .saver: 0.10
        case .standard: 0.16
        case .sharp: 0.24
        case .ultra: 0.32
        case .extreme: 0.40
        }
    }
}

enum NiuSourceFrameRate: Int, CaseIterable, Sendable {
    case fps30 = 30
    case fps60 = 60

    var title: String { "\(rawValue) FPS" }
}

enum NiuBitrate: Int, CaseIterable, Sendable {
    case auto = 0
    case mbps2 = 2
    case mbps3 = 3
    case mbps4 = 4
    case mbps5 = 5
    case mbps6 = 6

    var title: String { self == .auto ? CWL("自动") : "\(rawValue) Mbps" }
    var bitsPerSecond: Int? { self == .auto ? nil : rawValue * 1_000_000 }
}

enum NiuAutoRefresh: Int, CaseIterable, Sendable {
    case off = 0
    case ms200 = 200
    case ms300 = 300
    case ms500 = 500
    case ms750 = 750
    case ms1000 = 1_000
    case ms1500 = 1_500
    case ms2000 = 2_000
    case ms3000 = 3_000
    case ms5000 = 5_000
    case ms8000 = 8_000
    case ms10000 = 10_000
    case ms15000 = 15_000
    case ms20000 = 20_000
    case ms30000 = 30_000
    case ms60000 = 60_000
    case ms120000 = 120_000
    case ms300000 = 300_000

    var title: String {
        guard self != .off else { return CWL("关闭") }
        return String(format: "%g 秒", Double(rawValue) / 1000)
    }

    var pause: TimeInterval {
        guard rawValue > 0 else { return 0 }
        let interval = Double(rawValue) / 1000
        if interval <= 1.0 { return 0 }
        return min(1.0, interval * 0.2)
    }
}

struct NiuVideoSettings: Equatable {
    var frameRate: NiuFrameRate = .fps60
    var resolution: NiuResolution = .w800
    var quality: NiuQuality = .extreme
    var bitrateLimit: NiuBitrate = .mbps6
    var sourceFrameRate: NiuSourceFrameRate = .fps60
    var fragmentedWrite = true
    var fragmentDelayMs = 1
    var autoRefresh: NiuAutoRefresh = .ms3000
    var refreshAfterMotion = true

    private static let frameRateKey = "niuVideo.frameRate"
    private static let resolutionKey = "niuVideo.width"
    private static let qualityKey = "niuVideo.quality"
    private static let bitrateKey = "niuVideo.bitrate"
    private static let sourceFrameRateKey = "niuVideo.sourceFrameRate"
    private static let fragmentedWriteKey = "niuVideo.fragmentedWrite"
    private static let fragmentDelayKey = "niuVideo.fragmentDelay"
    private static let autoRefreshMillisecondsKey = "niuVideo.autoRefreshMs"
    private static let legacyAutoRefreshKey = "niuVideo.autoRefresh"
    private static let refreshAfterMotionKey = "niuVideo.refreshAfterMotion"
    private static let recommendedDefaultsKey = "niuVideo.recommendedDefaults.1_5_31"

    static func load(defaults: UserDefaults = .standard) -> NiuVideoSettings {
        if !defaults.bool(forKey: recommendedDefaultsKey) {
            let settings = NiuVideoSettings()
            settings.save(defaults: defaults)
            defaults.set(true, forKey: recommendedDefaultsKey)
            return settings
        }
        var settings = NiuVideoSettings()
        if defaults.object(forKey: frameRateKey) != nil,
           let rate = NiuFrameRate(rawValue: defaults.integer(forKey: frameRateKey)) { settings.frameRate = rate }
        if defaults.object(forKey: resolutionKey) != nil,
           let resolution = NiuResolution(rawValue: defaults.integer(forKey: resolutionKey)) { settings.resolution = resolution }
        if defaults.object(forKey: qualityKey) != nil,
           let quality = NiuQuality(rawValue: defaults.integer(forKey: qualityKey)) { settings.quality = quality }
        if defaults.object(forKey: bitrateKey) != nil,
           let bitrate = NiuBitrate(rawValue: defaults.integer(forKey: bitrateKey)) { settings.bitrateLimit = bitrate }
        if defaults.object(forKey: sourceFrameRateKey) != nil,
           let source = NiuSourceFrameRate(rawValue: defaults.integer(forKey: sourceFrameRateKey)) { settings.sourceFrameRate = source }
        if defaults.object(forKey: fragmentedWriteKey) != nil {
            settings.fragmentedWrite = defaults.bool(forKey: fragmentedWriteKey)
        }
        if defaults.object(forKey: fragmentDelayKey) != nil {
            settings.fragmentDelayMs = max(0, defaults.integer(forKey: fragmentDelayKey))
        }
        if defaults.object(forKey: refreshAfterMotionKey) != nil {
            settings.refreshAfterMotion = defaults.bool(forKey: refreshAfterMotionKey)
        }
        if defaults.object(forKey: autoRefreshMillisecondsKey) != nil,
           let refresh = NiuAutoRefresh(rawValue: defaults.integer(forKey: autoRefreshMillisecondsKey)) {
            settings.autoRefresh = refresh
        } else if defaults.object(forKey: legacyAutoRefreshKey) != nil {
            let seconds = defaults.integer(forKey: legacyAutoRefreshKey)
            if seconds > 0, let refresh = NiuAutoRefresh(rawValue: seconds * 1000) { settings.autoRefresh = refresh }
        }
        return settings
    }

    func save(defaults: UserDefaults = .standard) {
        defaults.set(frameRate.rawValue, forKey: Self.frameRateKey)
        defaults.set(resolution.rawValue, forKey: Self.resolutionKey)
        defaults.set(quality.rawValue, forKey: Self.qualityKey)
        defaults.set(bitrateLimit.rawValue, forKey: Self.bitrateKey)
        defaults.set(sourceFrameRate.rawValue, forKey: Self.sourceFrameRateKey)
        defaults.set(fragmentedWrite, forKey: Self.fragmentedWriteKey)
        defaults.set(fragmentDelayMs, forKey: Self.fragmentDelayKey)
        defaults.set(autoRefresh.rawValue, forKey: Self.autoRefreshMillisecondsKey)
        defaults.set(refreshAfterMotion, forKey: Self.refreshAfterMotionKey)
        defaults.removeObject(forKey: Self.legacyAutoRefreshKey)
    }

    var bitrate: Int {
        if let explicit = bitrateLimit.bitsPerSecond { return explicit }
        let bits = Double(resolution.width * resolution.height * frameRate.rawValue) * quality.bitsPerPixel
        return max(400_000, min(6_000_000, Int(bits.rounded())))
    }
}

enum NiuProtocol {
    static let port: UInt16 = 11119
    static let maximumFragment = 4096

    /// 抓包原样控制帧
    static let handshake = Data([0x5a, 0xa5, 0x00, 0x0a, 0x05, 0x09, 0x00, 0x00, 0x00, 0x00, 0x01, 0x1c, 0xd3, 0x96])
    static let start = Data([0x5a, 0xa5, 0x00, 0x06, 0x05, 0x07, 0x00, 0x34, 0x68, 0x96])
    static let end = Data([0x5a, 0xa5, 0x00, 0x06, 0x05, 0x08, 0x00, 0x60, 0xb2, 0x96])

    /// 把一个访问单元切成 11119 分片；每片自带 15 字节头 (25款专属协议)。
    static func packets(for accessUnit: Data, level: UInt8) -> [Data] {
        let data = patchingLevel(accessUnit, level: level)
        guard !data.isEmpty else { return [] }
        let count = (data.count + maximumFragment - 1) / maximumFragment
        var result: [Data] = []
        result.reserveCapacity(count)
        
        // 使用当前时间的毫秒级时间戳
        let timestamp = UInt32(Date().timeIntervalSince1970 * 1000)
        
        for index in 0..<count {
            let start = index * maximumFragment
            let end = min(start + maximumFragment, data.count)
            
            // 15字节头部 + 视频数据 + 1字节尾部 (总计 payload.count)
            var payload = Data(capacity: 15 + (end - start) + 1)
            
            // 1. 协议标识 03 05
            payload.append(contentsOf: [0x03, 0x05])
            
            // 2. 时间戳 (4字节大端)
            payload.append(UInt8((timestamp >> 24) & 0xff))
            payload.append(UInt8((timestamp >> 16) & 0xff))
            payload.append(UInt8((timestamp >> 8) & 0xff))
            payload.append(UInt8(timestamp & 0xff))
            
            // 3. 固定标志位 4c
            payload.append(0x4c)
            
            // 4. 整帧总长度 (4字节大端)
            let frameSize = UInt32(data.count)
            payload.append(UInt8((frameSize >> 24) & 0xff))
            payload.append(UInt8((frameSize >> 16) & 0xff))
            payload.append(UInt8((frameSize >> 8) & 0xff))
            payload.append(UInt8(frameSize & 0xff))
            
            // 5. 当前分片偏移量 (4字节大端)
            let offset = UInt32(start)
            payload.append(UInt8((offset >> 24) & 0xff))
            payload.append(UInt8((offset >> 16) & 0xff))
            payload.append(UInt8((offset >> 8) & 0xff))
            payload.append(UInt8(offset & 0xff))
            
            // 6. 附加 H.264 数据
            payload.append(data[start..<end])
            
            // 7. 包尾 96 (25款没有 00 00)
            payload.append(0x96)
            
            // 包装外层 5A A5 和总长度
            var frame = Data(capacity: payload.count + 4)
            frame.append(contentsOf: [0x5a, 0xa5])
            frame.append(UInt8((payload.count >> 8) & 0xff))
            frame.append(UInt8(payload.count & 0xff))
            frame.append(payload)
            result.append(frame)
        }
        return result
    }

    private static func patchingLevel(_ accessUnit: Data, level: UInt8) -> Data {
        guard let units = try? AnnexB.units(in: accessUnit) else { return accessUnit }
        var changed = false
        var patched: [Data] = []
        patched.reserveCapacity(units.count)
        for unit in units {
            guard unit.count >= 4, unit[0] & 0x1f == 7, unit[3] != level else {
                patched.append(unit)
                continue
            }
            var copy = unit
            copy[3] = level
            patched.append(copy)
            changed = true
        }
        guard changed else { return accessUnit }
        var result = Data()
        for unit in patched {
            result.append(contentsOf: [0, 0, 0, 1])
            result.append(unit)
        }
        return result
    }
}