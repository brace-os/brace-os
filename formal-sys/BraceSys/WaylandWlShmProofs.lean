set_option autoImplicit false

namespace BraceSys

def wlMaxShmPools : Nat := 32
def wlMaxBuffers : Nat := 64
def wlMaxSurfaces : Nat := 32
def wlMaxObjects : Nat := 128

def wlShmFormatArgb8888 : BitVec 32 := BitVec.ofNat 32 0
def wlShmFormatXrgb8888 : BitVec 32 := BitVec.ofNat 32 1
def wlDrmFormatXrgb8888 : BitVec 32 := BitVec.ofNat 32 0x34325258
def wlDrmFormatArgb8888 : BitVec 32 := BitVec.ofNat 32 0x34325241

def wlMaxSurfaceDim : BitVec 32 := BitVec.ofNat 32 8192
def wlMaxStrideBytes : BitVec 32 := BitVec.ofNat 32 65536
def wlZSplitDivider : BitVec 32 := BitVec.ofNat 32 300
def wlZSystemHud : BitVec 32 := BitVec.ofNat 32 1000
def wlZHardwareOverlay : BitVec 32 := BitVec.ofNat 32 1100
def wlSubsurfaceZMax : BitVec 32 := BitVec.ofNat 32 299
def wlMinimalXkbKeymapLen : Nat := 168

def wlDefaultHudPillW : BitVec 32 := BitVec.ofNat 32 48
def wlDefaultHudPillH : BitVec 32 := BitVec.ofNat 32 16
def wlDefaultHudMargin : BitVec 32 := BitVec.ofNat 32 8

def wlU32Max64 : Nat := 0xFFFFFFFF
def wlU64Max : Nat := 0xFFFFFFFFFFFFFFFF

inductive WlShmError where
  | wireTruncated
  | wireBadSize
  | unknownObject
  | objectAlreadyExists
  | objectTableFull
  | missingScmRightsFd
  | memfdExpiredOrRevoked
  | memfdInvalid
  | crossDomainMemfdDenied
  | poolTableFull
  | poolNotFound
  | bufferTableFull
  | bufferNotFound
  | surfaceTableFull
  | surfaceNotFound
  | surfaceDomainMismatch
  | unauthorizedZLevel
  | unsupportedFormat
  | invalidGeometry
  | integerOverflow
  | sliceOutOfBounds
  | domainNotFound
  | backingObjectAliased
  deriving DecidableEq, Repr

inductive WlObjKind where
  | empty
  | display
  | registry
  | compositor
  | shm
  | xdgWmBase
  | seat
  | touch
  | keyboard
  | surface
  | xdgSurface
  | xdgToplevel
  | shmPool
  | buffer
  | callback
  | output
  | subcompositor
  | subsurface
  | dataDeviceManager
  | dataSource
  | dataOffer
  | dataDevice
  | pointer
  | region
  | xdgPositioner
  | textInputManagerV3
  | textInputV3
  deriving DecidableEq, Repr

structure MemfdBacking where
  valid : Bool
  revoked : Bool
  domainId : BitVec 32
  capId : BitVec 64
  backingObjId : BitVec 64
  poolPaddr : BitVec 64
  poolBytes : BitVec 64
  genEpoch : BitVec 64
  deriving DecidableEq, Repr

structure WlShmPool where
  active : Bool
  revoked : Bool
  destroyedByClient : Bool
  bufferRefcount : BitVec 32
  poolId : BitVec 32
  domainId : BitVec 32
  capId : BitVec 64
  backingObjId : BitVec 64
  poolPaddr : BitVec 64
  poolBytes : BitVec 64
  backingMaxBytes : BitVec 64
  genEpoch : BitVec 64
  deriving DecidableEq, Repr

structure WlShmBuffer where
  active : Bool
  bufferId : BitVec 32
  poolId : BitVec 32
  poolEpoch : BitVec 64
  domainId : BitVec 32
  offset : BitVec 32
  width : BitVec 32
  height : BitVec 32
  stride : BitVec 32
  format : BitVec 32
  isOpaque : Bool
  backingObjId : BitVec 64
  bufPaddr : BitVec 64
  bufBytes : BitVec 64
  deriving DecidableEq, Repr

structure WlSurfaceEntry where
  active : Bool
  wlSurfaceId : BitVec 32
  shellSurfaceId : BitVec 32
  domainId : BitVec 32
  attachedBufferId : BitVec 32
  committedBufferId : BitVec 32
  x : BitVec 32
  y : BitVec 32
  width : BitVec 32
  height : BitVec 32
  stride : BitVec 32
  zOrder : BitVec 32
  isOpaque : Bool
  dirty : Bool
  backingObjId : BitVec 64
  deriving DecidableEq, Repr

structure WlObjEntry where
  active : Bool
  objectId : BitVec 32
  domainId : BitVec 32
  kind : WlObjKind
  auxId : BitVec 32
  deriving DecidableEq, Repr

structure WlShmServerState where
  pools : List WlShmPool
  buffers : List WlShmBuffer
  surfaces : List WlSurfaceEntry
  objects : List WlObjEntry
  activeDomains : List (BitVec 32)
  nextShellSurfaceId : BitVec 32
  nextEpoch : BitVec 64
  deriving DecidableEq, Repr

def emptyWlServerState (activeDomains : List (BitVec 32)) : WlShmServerState :=
  { pools := []
    buffers := []
    surfaces := []
    objects := []
    activeDomains := activeDomains
    nextShellSurfaceId := BitVec.ofNat 32 1
    nextEpoch := BitVec.ofNat 64 1 }

def normalizeShmFormat (fmt : BitVec 32) : Option (BitVec 32) :=
  if fmt == wlShmFormatXrgb8888 || fmt == wlDrmFormatXrgb8888 then
    some wlDrmFormatXrgb8888
  else if fmt == wlShmFormatArgb8888 || fmt == wlDrmFormatArgb8888 then
    some wlDrmFormatArgb8888
  else
    none

def validateMemfdBacking (m : MemfdBacking) (callerDomain : BitVec 32) : Except WlShmError Unit :=
  if !m.valid || m.revoked then
    Except.error .memfdExpiredOrRevoked
  else if m.capId.toNat == 0 || m.poolPaddr.toNat == 0 || m.poolBytes.toNat == 0 ||
      m.genEpoch.toNat == 0 || m.backingObjId.toNat == 0 then
    Except.error .memfdInvalid
  else if m.poolPaddr.toNat > wlU64Max - m.poolBytes.toNat then
    Except.error .integerOverflow
  else if m.poolPaddr.toNat % 4 != 0 then
    Except.error .memfdInvalid
  else if m.domainId != callerDomain then
    Except.error .crossDomainMemfdDenied
  else
    Except.ok ()

def validateShmBufferChecked
    (pool : WlShmPool)
    (callerDomain : BitVec 32)
    (offset width height stride format : BitVec 32) : Except WlShmError (BitVec 64) :=
  if !pool.active || pool.revoked then
    Except.error .memfdExpiredOrRevoked
  else if pool.capId.toNat == 0 || pool.poolPaddr.toNat == 0 || pool.poolBytes.toNat == 0 ||
      pool.genEpoch.toNat == 0 then
    Except.error .memfdInvalid
  else if pool.domainId != callerDomain then
    Except.error .crossDomainMemfdDenied
  else if (normalizeShmFormat format).isNone then
    Except.error .unsupportedFormat
  else if width.toNat == 0 || height.toNat == 0 || stride.toNat == 0 then
    Except.error .invalidGeometry
  else
    let w64 := width.toNat
    let h64 := height.toNat
    let s64 := stride.toNat
    let off64 := offset.toNat
    if w64 > wlU32Max64 / 4 then
      Except.error .integerOverflow
    else
      let minStride64 := w64 * 4
      if h64 > wlU32Max64 / minStride64 then
        Except.error .integerOverflow
      else if h64 > wlU32Max64 / s64 then
        Except.error .integerOverflow
      else
        let sliceBytes := h64 * s64
        if off64 > wlU32Max64 - sliceBytes then
          Except.error .integerOverflow
        else if off64 > wlU64Max - sliceBytes then
          Except.error .integerOverflow
        else if offset.toNat % 4 != 0 then
          Except.error .invalidGeometry
        else if off64 + sliceBytes > pool.poolBytes.toNat then
          Except.error .sliceOutOfBounds
        else if width.toNat > wlMaxSurfaceDim.toNat || height.toNat > wlMaxSurfaceDim.toNat ||
            stride.toNat > wlMaxStrideBytes.toNat then
          Except.error .invalidGeometry
        else if s64 < minStride64 || stride.toNat % 4 != 0 then
          Except.error .invalidGeometry
        else
          Except.ok (BitVec.ofNat 64 sliceBytes)

def findPoolDomainScoped (srv : WlShmServerState) (domainId poolId : BitVec 32) : Option WlShmPool :=
  srv.pools.find? (fun p => p.active && !p.destroyedByClient && p.domainId == domainId && p.poolId == poolId)

def findBufferDomainScoped (srv : WlShmServerState) (domainId bufferId : BitVec 32) : Option WlShmBuffer :=
  srv.buffers.find? (fun b => b.active && b.domainId == domainId && b.bufferId == bufferId)

def findObjDomainScoped (srv : WlShmServerState) (domainId objId : BitVec 32) : Option WlObjEntry :=
  srv.objects.find? (fun o => o.active && o.domainId == domainId && o.objectId == objId)

def findSurfaceDomainScoped (srv : WlShmServerState) (domainId surfId : BitVec 32) : Option WlSurfaceEntry :=
  srv.surfaces.find? (fun s => s.active && s.domainId == domainId && s.wlSurfaceId == surfId)

def registerWlObj (srv : WlShmServerState) (domainId objId : BitVec 32) (kind : WlObjKind) (auxId : BitVec 32) :
    Except WlShmError WlShmServerState :=
  if objId.toNat == 0 || objId.toNat == 1 then
    Except.error .unknownObject
  else if (findObjDomainScoped srv domainId objId).isSome then
    Except.error .objectAlreadyExists
  else if srv.objects.length >= wlMaxObjects then
    Except.error .objectTableFull
  else
    let entry : WlObjEntry :=
      { active := true, objectId := objId, domainId := domainId, kind := kind, auxId := auxId }
    Except.ok { srv with objects := entry :: srv.objects }

def wlRegisterMemfdPoolBounded
    (srv : WlShmServerState)
    (domainId poolId : BitVec 32)
    (m : MemfdBacking)
    (declaredBytes : BitVec 64) : Except WlShmError WlShmServerState :=
  if poolId.toNat == 0 then
    Except.error .unknownObject
  else
    match validateMemfdBacking m domainId with
    | Except.error e => Except.error e
    | Except.ok () =>
      if declaredBytes.toNat == 0 then
        Except.error .invalidGeometry
      else if declaredBytes.toNat > m.poolBytes.toNat then
        Except.error .sliceOutOfBounds
      else if srv.pools.any (fun p => p.active && p.backingObjId == m.backingObjId && p.domainId != domainId) then
        Except.error .crossDomainMemfdDenied
      else if (findPoolDomainScoped srv domainId poolId).isSome then
        Except.error .objectAlreadyExists
      else if srv.pools.length >= wlMaxShmPools then
        Except.error .poolTableFull
      else
        let pool : WlShmPool :=
          { active := true
            revoked := false
            destroyedByClient := false
            bufferRefcount := BitVec.ofNat 32 0
            poolId := poolId
            domainId := domainId
            capId := m.capId
            backingObjId := m.backingObjId
            poolPaddr := m.poolPaddr
            poolBytes := declaredBytes
            backingMaxBytes := m.poolBytes
            genEpoch := m.genEpoch }
        Except.ok { srv with pools := pool :: srv.pools }

def wlCreateShmPoolAtomic
    (srv : WlShmServerState)
    (domainId newPoolId : BitVec 32)
    (m : MemfdBacking)
    (declaredBytes : BitVec 64) : Except WlShmError WlShmServerState :=
  if (findObjDomainScoped srv domainId newPoolId).isSome then
    Except.error .objectAlreadyExists
  else
    match wlRegisterMemfdPoolBounded srv domainId newPoolId m declaredBytes with
    | Except.error e => Except.error e
    | Except.ok srv1 =>
      match registerWlObj srv1 domainId newPoolId .shmPool newPoolId with
      | Except.error e => Except.error e
      | Except.ok srv2 => Except.ok srv2

def wlCreateShmBufferAtomic
    (srv : WlShmServerState)
    (domainId poolId newBufId : BitVec 32)
    (offset width height stride fmt : BitVec 32) : Except WlShmError WlShmServerState :=
  if newBufId.toNat == 0 then
    Except.error .unknownObject
  else if (findObjDomainScoped srv domainId newBufId).isSome then
    Except.error .objectAlreadyExists
  else
    match findPoolDomainScoped srv domainId poolId with
    | none =>
      if srv.pools.any (fun p => p.domainId == domainId && p.poolId == poolId && p.revoked) then
        Except.error .memfdExpiredOrRevoked
      else
        Except.error .poolNotFound
    | some pool =>
      match validateShmBufferChecked pool domainId offset width height stride fmt with
      | Except.error e => Except.error e
      | Except.ok sliceBytes =>
        match normalizeShmFormat fmt with
        | none => Except.error .unsupportedFormat
        | some normFmt =>
          if (findBufferDomainScoped srv domainId newBufId).isSome then
            Except.error .objectAlreadyExists
          else if srv.buffers.length >= wlMaxBuffers then
            Except.error .bufferTableFull
          else
            let buf : WlShmBuffer :=
              { active := true
                bufferId := newBufId
                poolId := poolId
                poolEpoch := pool.genEpoch
                domainId := domainId
                offset := offset
                width := width
                height := height
                stride := stride
                format := normFmt
                isOpaque := normFmt == wlDrmFormatXrgb8888
                backingObjId := pool.backingObjId
                bufPaddr := BitVec.ofNat 64 (pool.poolPaddr.toNat + offset.toNat)
                bufBytes := sliceBytes }
            let pools' := srv.pools.map (fun p =>
              if p.active && p.domainId == domainId && p.poolId == poolId then
                { p with bufferRefcount := BitVec.ofNat 32 (p.bufferRefcount.toNat + 1) }
              else p)
            let srv1 := { srv with pools := pools', buffers := buf :: srv.buffers }
            match registerWlObj srv1 domainId newBufId .buffer poolId with
            | Except.error e => Except.error e
            | Except.ok srv2 => Except.ok srv2

def wlCreateSurfaceAtomic
    (srv : WlShmServerState)
    (domainId newSurfId x y requestedZ : BitVec 32) : Except WlShmError WlShmServerState :=
  if newSurfId.toNat == 0 then
    Except.error .unknownObject
  else if !srv.activeDomains.contains domainId then
    Except.error .domainNotFound
  else if domainId.toNat != 0 &&
      (requestedZ.toNat >= wlZSystemHud.toNat || requestedZ.toNat >= wlZSplitDivider.toNat) then
    Except.error .unauthorizedZLevel
  else if domainId.toNat == 0 && requestedZ.toNat > wlZHardwareOverlay.toNat then
    Except.error .unauthorizedZLevel
  else if (findObjDomainScoped srv domainId newSurfId).isSome then
    Except.error .objectAlreadyExists
  else if (findSurfaceDomainScoped srv domainId newSurfId).isSome then
    Except.error .objectAlreadyExists
  else if srv.surfaces.length >= wlMaxSurfaces then
    Except.error .surfaceTableFull
  else
    let entry : WlSurfaceEntry :=
      { active := true
        wlSurfaceId := newSurfId
        shellSurfaceId := BitVec.ofNat 32 0
        domainId := domainId
        attachedBufferId := BitVec.ofNat 32 0
        committedBufferId := BitVec.ofNat 32 0
        x := x
        y := y
        width := BitVec.ofNat 32 0
        height := BitVec.ofNat 32 0
        stride := BitVec.ofNat 32 0
        zOrder := requestedZ
        isOpaque := false
        dirty := true
        backingObjId := BitVec.ofNat 64 0 }
    let srv1 := { srv with surfaces := entry :: srv.surfaces }
    match registerWlObj srv1 domainId newSurfId .surface newSurfId with
    | Except.error e => Except.error e
    | Except.ok srv2 => Except.ok srv2

structure BlitClipRect where
  copyW : BitVec 32
  copyH : BitVec 32
  deriving DecidableEq, Repr

def clipBlitToFramebuffer
    (surfX surfY surfW surfH bufW bufH fbW fbH : BitVec 32) : BlitClipRect :=
  if surfX.toNat >= fbW.toNat || surfY.toNat >= fbH.toNat then
    { copyW := BitVec.ofNat 32 0, copyH := BitVec.ofNat 32 0 }
  else
    let maxSurfW := Nat.min surfW.toNat bufW.toNat
    let maxSurfH := Nat.min surfH.toNat bufH.toNat
    let remFbW := fbW.toNat - surfX.toNat
    let remFbH := fbH.toNat - surfY.toNat
    { copyW := BitVec.ofNat 32 (Nat.min maxSurfW remFbW)
      copyH := BitVec.ofNat 32 (Nat.min maxSurfH remFbH) }

def rectsOverlapU32 (ax ay aw ah bx by_ bw bh : BitVec 32) : Bool :=
  if aw.toNat == 0 || ah.toNat == 0 || bw.toNat == 0 || bh.toNat == 0 then
    false
  else
    let ax0 := ax.toNat
    let ay0 := ay.toNat
    let ax1 := ax0 + aw.toNat
    let ay1 := ay0 + ah.toNat
    let bx0 := bx.toNat
    let by0 := by_.toNat
    let bx1 := bx0 + bw.toNat
    let by1 := by0 + bh.toNat
    ax0 < bx1 && bx0 < ax1 && ay0 < by1 && by0 < ay1

structure HudRect where
  x : BitVec 32
  y : BitVec 32
  w : BitVec 32
  h : BitVec 32
  deriving DecidableEq, Repr

def computePrivacyHudRect (screenW screenH : BitVec 32) : HudRect :=
  if screenW.toNat == 0 || screenH.toNat == 0 then
    { x := BitVec.ofNat 32 0, y := BitVec.ofNat 32 0, w := BitVec.ofNat 32 0, h := BitVec.ofNat 32 0 }
  else
    let hudW := Nat.min screenW.toNat wlDefaultHudPillW.toNat
    let hudH := Nat.min screenH.toNat wlDefaultHudPillH.toNat
    let marginX := if screenW.toNat >= hudW + wlDefaultHudMargin.toNat then wlDefaultHudMargin.toNat else 0
    let marginY := if screenH.toNat >= hudH + wlDefaultHudMargin.toNat then wlDefaultHudMargin.toNat else 0
    { x := BitVec.ofNat 32 (screenW.toNat - hudW - marginX)
      y := BitVec.ofNat 32 marginY
      w := BitVec.ofNat 32 hudW
      h := BitVec.ofNat 32 hudH }

def pointInPrivacyHud (screenW screenH px py : BitVec 32) : Bool :=
  let hr := computePrivacyHudRect screenW screenH
  if hr.w.toNat == 0 || hr.h.toNat == 0 then
    false
  else
    px.toNat >= hr.x.toNat && (px.toNat - hr.x.toNat) < hr.w.toNat &&
    py.toNat >= hr.y.toNat && (py.toNat - hr.y.toNat) < hr.h.toNat

def isSurfaceUnoccludedWithHud
    (target : WlSurfaceEntry)
    (others : List WlSurfaceEntry)
    (screenW screenH : BitVec 32)
    (hudPrivacyVisible : Bool) : Bool :=
  if !target.active || target.width.toNat == 0 || target.height.toNat == 0 then
    false
  else if target.x.toNat >= screenW.toNat || target.y.toNat >= screenH.toNat then
    false
  else if target.width.toNat > screenW.toNat - target.x.toNat ||
      target.height.toNat > screenH.toNat - target.y.toNat then
    false
  else
    let blockedByHigher := others.any (fun other =>
      other.active &&
      other.wlSurfaceId != target.wlSurfaceId &&
      other.width.toNat > 0 && other.height.toNat > 0 &&
      (other.zOrder.toNat > target.zOrder.toNat ||
        (other.zOrder == target.zOrder && other.wlSurfaceId.toNat > target.wlSurfaceId.toNat)) &&
      rectsOverlapU32 target.x target.y target.width target.height other.x other.y other.width other.height)
    if blockedByHigher then
      false
    else if !hudPrivacyVisible then
      true
    else if target.zOrder.toNat > wlZSystemHud.toNat then
      true
    else
      let hr := computePrivacyHudRect screenW screenH
      if hr.w.toNat > 0 && hr.h.toNat > 0 then
        !rectsOverlapU32 target.x target.y target.width target.height hr.x hr.y hr.w hr.h
      else
        true

def routeTouchWithHud
    (top : WlSurfaceEntry)
    (screenW screenH px py : BitVec 32)
    (hudPrivacyVisible prevPrivacy : Bool) : Except WlShmError (BitVec 32 × BitVec 32) :=
  let effHud := hudPrivacyVisible || prevPrivacy
  if effHud && top.zOrder.toNat <= wlZSystemHud.toNat && pointInPrivacyHud screenW screenH px py then
    Except.error .unauthorizedZLevel
  else if px.toNat < top.x.toNat || py.toNat < top.y.toNat then
    Except.error .invalidGeometry
  else
    Except.ok (BitVec.ofNat 32 (px.toNat - top.x.toNat), BitVec.ofNat 32 (py.toNat - top.y.toNat))

def allowDirectZeroCopyClient (surfaces : List WlSurfaceEntry) (hudVisible hwOverlay : Bool) : Bool :=
  let hasOverlayOrSystem := surfaces.any (fun s => s.active && s.zOrder.toNat >= wlZSplitDivider.toNat)
  !hasOverlayOrSystem && (!hudVisible || hwOverlay)

theorem validateMemfdBacking_no_overflow (m : MemfdBacking) (dom : BitVec 32)
    (h : validateMemfdBacking m dom = Except.ok ()) :
    m.valid = true ∧
    m.revoked = false ∧
    m.poolPaddr.toNat + m.poolBytes.toNat < 2 ^ 64 ∧
    m.poolPaddr.toNat % 4 = 0 ∧
    m.domainId = dom := by
  unfold validateMemfdBacking at h
  by_cases h1 : (!m.valid || m.revoked) = true
  · simp [h1] at h
  · by_cases h2 : (m.capId.toNat == 0 || m.poolPaddr.toNat == 0 || m.poolBytes.toNat == 0 ||
        m.genEpoch.toNat == 0 || m.backingObjId.toNat == 0) = true
    · simp [h1, h2] at h
    · by_cases h3 : m.poolPaddr.toNat > wlU64Max - m.poolBytes.toNat
      · simp [h1, h2, h3] at h
      · by_cases h4 : m.poolPaddr.toNat % 4 != 0
        · simp [h1, h2, h3, h4] at h
        · by_cases h5 : m.domainId != dom
          · simp [h1, h2, h3, h4, h5] at h
          · have hv : m.valid = true := by cases hmv : m.valid <;> simp_all
            have hr : m.revoked = false := by cases hmr : m.revoked <;> simp_all
            have hd : m.domainId = dom := by
              by_cases he : m.domainId = dom
              · exact he
              · simp [bne_iff_ne.mpr he] at h5
            have hmod : m.poolPaddr.toNat % 4 = 0 := by
              have : (m.poolPaddr.toNat % 4 != 0) = false := Bool.eq_false_iff.mpr h4
              simpa using this
            have hlt : m.poolPaddr.toNat + m.poolBytes.toNat < 2 ^ 64 := by
              unfold wlU64Max at h3
              omega
            exact ⟨hv, hr, hlt, hmod, hd⟩

theorem validateShmBufferChecked_sound
    (pool : WlShmPool) (dom : BitVec 32) (off w h s fmt : BitVec 32) (sz : BitVec 64)
    (hok : validateShmBufferChecked pool dom off w h s fmt = Except.ok sz) :
    pool.active = true ∧
    pool.revoked = false ∧
    pool.domainId = dom ∧
    w.toNat > 0 ∧ h.toNat > 0 ∧ s.toNat > 0 ∧
    w.toNat * 4 ≤ s.toNat ∧
    h.toNat * s.toNat ≤ wlU32Max64 ∧
    off.toNat + h.toNat * s.toNat ≤ wlU32Max64 ∧
    off.toNat + h.toNat * s.toNat ≤ pool.poolBytes.toNat ∧
    off.toNat % 4 = 0 ∧
    w.toNat ≤ wlMaxSurfaceDim.toNat ∧
    h.toNat ≤ wlMaxSurfaceDim.toNat ∧
    s.toNat ≤ wlMaxStrideBytes.toNat ∧
    sz.toNat = h.toNat * s.toNat := by
  unfold validateShmBufferChecked at hok
  by_cases h1 : (!pool.active || pool.revoked) = true
  · simp [h1] at hok
  · by_cases h2 : (pool.capId.toNat == 0 || pool.poolPaddr.toNat == 0 || pool.poolBytes.toNat == 0 ||
        pool.genEpoch.toNat == 0) = true
    · simp [h1, h2] at hok
    · by_cases h3 : (pool.domainId != dom) = true
      · simp [h1, h2, h3] at hok
      · by_cases h4 : (normalizeShmFormat fmt).isNone = true
        · simp [h1, h2, h3, h4] at hok
        · by_cases h5 : (w.toNat == 0 || h.toNat == 0 || s.toNat == 0) = true
          · simp [h1, h2, h3, h4, h5] at hok
          · simp only [h1, h2, h3, h4, h5, Bool.false_eq_true, ↓reduceIte] at hok
            by_cases h6 : w.toNat > wlU32Max64 / 4
            · simp [h6] at hok
            · simp only [h6, ↓reduceIte] at hok
              by_cases h7 : h.toNat > wlU32Max64 / (w.toNat * 4)
              · simp [h7] at hok
              · by_cases h8 : h.toNat > wlU32Max64 / s.toNat
                · simp [h7, h8] at hok
                · simp only [h7, h8, ↓reduceIte] at hok
                  by_cases h9 : off.toNat > wlU32Max64 - h.toNat * s.toNat
                  · simp [h9] at hok
                  · by_cases h10 : off.toNat > wlU64Max - h.toNat * s.toNat
                    · simp [h9, h10] at hok
                    · by_cases h11 : (off.toNat % 4 != 0) = true
                      · simp [h9, h10, h11] at hok
                      · by_cases h12 : off.toNat + h.toNat * s.toNat > pool.poolBytes.toNat
                        · simp [h9, h10, h11, h12] at hok
                        · by_cases h13 : (w.toNat > wlMaxSurfaceDim.toNat || h.toNat > wlMaxSurfaceDim.toNat ||
                                s.toNat > wlMaxStrideBytes.toNat) = true
                          · simp [h9, h10, h11, h12, h13] at hok
                          · by_cases h14 : (s.toNat < w.toNat * 4 || s.toNat % 4 != 0) = true
                            · simp [h9, h10, h11, h12, h13, h14] at hok
                            · simp only [h9, h10, h11, h12, h13, h14, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hok
                              simp only [Bool.or_eq_true, Bool.not_eq_true'] at h1
                              simp only [bne_iff_ne] at h3
                              simp only [Bool.or_eq_true, beq_iff_eq] at h5
                              simp only [bne_iff_ne] at h11
                              simp only [Bool.or_eq_true, decide_eq_true_eq] at h13
                              simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at h14
                              have hact : pool.active = true := by cases ha : pool.active <;> simp_all
                              have hrev : pool.revoked = false := by cases hr : pool.revoked <;> simp_all
                              have hdom : pool.domainId = dom := by
                                by_cases he : pool.domainId = dom
                                · exact he
                                · exact False.elim (h3 he)
                              have hw0 : w.toNat > 0 := by omega
                              have hh0 : h.toNat > 0 := by omega
                              have hs0 : s.toNat > 0 := by omega
                              have hsGe : w.toNat * 4 ≤ s.toNat := by
                                by_cases hlt : s.toNat < w.toNat * 4
                                · exact False.elim (h14 (Or.inl hlt))
                                · omega
                              have hsMax : h.toNat ≤ wlU32Max64 / s.toNat := by omega
                              have hMulLe : h.toNat * s.toNat ≤ wlU32Max64 :=
                                Nat.le_trans (Nat.mul_le_mul_right s.toNat hsMax) (Nat.div_mul_le_self wlU32Max64 s.toNat)
                              have hOffLe : off.toNat ≤ wlU32Max64 - h.toNat * s.toNat := by omega
                              have hPoolLe : off.toNat + h.toNat * s.toNat ≤ pool.poolBytes.toNat := by omega
                              have hMod : off.toNat % 4 = 0 := by omega
                              have hDim : w.toNat ≤ wlMaxSurfaceDim.toNat ∧ h.toNat ≤ wlMaxSurfaceDim.toNat ∧ s.toNat ≤ wlMaxStrideBytes.toNat := by
                                omega
                              have hSz : sz.toNat = h.toNat * s.toNat := by
                                rw [← hok, BitVec.toNat_ofNat]
                                have hlt64 : h.toNat * s.toNat < 2 ^ 64 := by
                                  have : wlU32Max64 < 2 ^ 64 := by decide
                                  omega
                                exact Nat.mod_eq_of_lt hlt64
                              exact ⟨hact, hrev, hdom, hw0, hh0, hs0, hsGe, hMulLe, by omega, hPoolLe, hMod, hDim.1, hDim.2.1, hDim.2.2, hSz⟩

theorem validateShmBufferChecked_rejects_u32_stride_mul_overflow
    (pool : WlShmPool) (dom off fmt : BitVec 32) :
    validateShmBufferChecked pool dom off (BitVec.ofNat 32 1024) (BitVec.ofNat 32 65536) (BitVec.ofNat 32 65536) fmt ≠
      Except.ok (BitVec.ofNat 64 (65536 * 65536)) := by
  intro hok
  have hs := validateShmBufferChecked_sound pool dom off _ _ _ fmt _ hok
  have hle := hs.2.2.2.2.2.2.2.1
  have : (BitVec.ofNat 32 65536).toNat = 65536 := by decide
  rw [this] at hle
  have : ¬ (65536 * 65536 ≤ wlU32Max64) := by decide
  exact this hle

theorem validateShmBufferChecked_rejects_unaligned_stride
    (pool : WlShmPool) (dom off w h s fmt : BitVec 32)
    (hunalign : s.toNat % 4 ≠ 0) :
    validateShmBufferChecked pool dom off w h s fmt ≠ Except.ok (BitVec.ofNat 64 (h.toNat * s.toNat)) := by
  unfold validateShmBufferChecked
  by_cases h1 : (!pool.active || pool.revoked) = true
  · simp [h1]
  · by_cases h2 : (pool.capId.toNat == 0 || pool.poolPaddr.toNat == 0 || pool.poolBytes.toNat == 0 ||
        pool.genEpoch.toNat == 0) = true
    · simp [h1, h2]
    · by_cases h3 : (pool.domainId != dom) = true
      · simp [h1, h2, h3]
      · by_cases h4 : (normalizeShmFormat fmt).isNone = true
        · simp [h1, h2, h3, h4]
        · by_cases h5 : (w.toNat == 0 || h.toNat == 0 || s.toNat == 0) = true
          · simp [h1, h2, h3, h4, h5]
          · simp only [h1, h2, h3, h4, h5, Bool.false_eq_true, ↓reduceIte]
            split
            · simp
            · split
              · simp
              · split
                · simp
                · split
                  · simp
                  · split
                    · simp
                    · split
                      · simp
                      · split
                        · simp
                        · split
                          · simp
                          · simp [hunalign]

theorem validateShmBufferChecked_rejects_cross_domain
    (pool : WlShmPool) (dom2 off w h s fmt : BitVec 32)
    (hne : pool.domainId ≠ dom2) :
    validateShmBufferChecked pool dom2 off w h s fmt ≠ Except.ok (BitVec.ofNat 64 (h.toNat * s.toNat)) := by
  intro hok
  have hs := validateShmBufferChecked_sound pool dom2 off w h s fmt _ hok
  exact hne hs.2.2.1

theorem wlCreateShmPoolAtomic_rolls_back_on_duplicate_object
    (srv : WlShmServerState) (dom poolId : BitVec 32) (m : MemfdBacking) (decl : BitVec 64)
    (hdup : (findObjDomainScoped srv dom poolId).isSome = true) :
    wlCreateShmPoolAtomic srv dom poolId m decl = Except.error .objectAlreadyExists := by
  unfold wlCreateShmPoolAtomic
  simp [hdup]

theorem wlCreateShmBufferAtomic_rolls_back_on_duplicate_object
    (srv : WlShmServerState) (dom poolId bufId off w h s fmt : BitVec 32)
    (hnonzero : bufId.toNat ≠ 0)
    (hdup : (findObjDomainScoped srv dom bufId).isSome = true) :
    wlCreateShmBufferAtomic srv dom poolId bufId off w h s fmt = Except.error .objectAlreadyExists := by
  unfold wlCreateShmBufferAtomic
  simp [hnonzero, hdup]

theorem wlCreateSurfaceAtomic_rolls_back_on_duplicate_object
    (srv : WlShmServerState) (dom surfId x y z : BitVec 32)
    (hnonzero : surfId.toNat ≠ 0)
    (hact : srv.activeDomains.contains dom = true)
    (hz : dom.toNat = 0 → z.toNat ≤ wlZHardwareOverlay.toNat)
    (hz2 : dom.toNat ≠ 0 → z.toNat < wlZSplitDivider.toNat)
    (hdup : (findObjDomainScoped srv dom surfId).isSome = true) :
    wlCreateSurfaceAtomic srv dom surfId x y z = Except.error .objectAlreadyExists := by
  unfold wlCreateSurfaceAtomic
  have hmem : dom ∈ srv.activeDomains := List.contains_iff_mem.mp hact
  by_cases hd0 : dom.toNat = 0
  · have hzl : ¬ (z.toNat > wlZHardwareOverlay.toNat) := Nat.not_lt_of_ge (hz hd0)
    simp [hnonzero, hmem, hd0, hzl, hdup]
  · have hzl1 : ¬ (z.toNat ≥ wlZSystemHud.toNat) := by
      have := hz2 hd0
      have : wlZSplitDivider.toNat ≤ wlZSystemHud.toNat := by decide
      omega
    have hzl2 : ¬ (z.toNat ≥ wlZSplitDivider.toNat) := Nat.not_le_of_gt (hz2 hd0)
    simp [hnonzero, hmem, hd0, hzl1, hzl2, hdup]

theorem wlCreateSurfaceAtomic_rejects_client_z_ge_split_divider
    (srv : WlShmServerState) (dom surfId x y z : BitVec 32)
    (hnonzero : surfId.toNat ≠ 0)
    (hact : srv.activeDomains.contains dom = true)
    (hclient : dom.toNat ≠ 0)
    (hz : z.toNat ≥ wlZSplitDivider.toNat) :
    wlCreateSurfaceAtomic srv dom surfId x y z = Except.error .unauthorizedZLevel := by
  unfold wlCreateSurfaceAtomic
  have hmem : dom ∈ srv.activeDomains := List.contains_iff_mem.mp hact
  simp [hnonzero, hmem, hclient, hz]

theorem clipBlitToFramebuffer_in_bounds
    (sx sy sw sh bw bh fw fh : BitVec 32) :
    let r := clipBlitToFramebuffer sx sy sw sh bw bh fw fh
    (r.copyW.toNat > 0 → sx.toNat + r.copyW.toNat ≤ fw.toNat) ∧
    (r.copyH.toNat > 0 → sy.toNat + r.copyH.toNat ≤ fh.toNat) := by
  unfold clipBlitToFramebuffer
  by_cases hoob : sx.toNat ≥ fw.toNat ∨ sy.toNat ≥ fh.toNat
  · rcases hoob with hx | hy
    · simp [hx]
    · simp [hy]
  · have hx : sx.toNat < fw.toNat := by omega
    have hy : sy.toNat < fh.toNat := by omega
    have hnx : ¬ (sx.toNat ≥ fw.toNat) := Nat.not_le_of_gt hx
    have hny : ¬ (sy.toNat ≥ fh.toNat) := Nat.not_le_of_gt hy
    simp only [hnx, hny, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    have hleW : Nat.min (Nat.min sw.toNat bw.toNat) (fw.toNat - sx.toNat) ≤ fw.toNat - sx.toNat :=
      Nat.min_le_right _ _
    have hleH : Nat.min (Nat.min sh.toNat bh.toNat) (fh.toNat - sy.toNat) ≤ fh.toNat - sy.toNat :=
      Nat.min_le_right _ _
    have hltW : Nat.min (Nat.min sw.toNat bw.toNat) (fw.toNat - sx.toNat) < 2 ^ 32 := by
      have := fw.isLt
      omega
    have hltH : Nat.min (Nat.min sh.toNat bh.toNat) (fh.toNat - sy.toNat) < 2 ^ 32 := by
      have := fh.isLt
      omega
    constructor
    · intro _
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hltW]
      omega
    · intro _
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hltH]
      omega

theorem hud_privacy_indicator_occludes_overlapping_client_surface
    (target : WlSurfaceEntry) (others : List WlSurfaceEntry) (sw sh : BitVec 32)
    (hclient : target.zOrder.toNat < wlZSplitDivider.toNat)
    (hHudNonEmpty : (computePrivacyHudRect sw sh).w.toNat > 0 ∧ (computePrivacyHudRect sw sh).h.toNat > 0)
    (hoverlap : rectsOverlapU32 target.x target.y target.width target.height
      (computePrivacyHudRect sw sh).x (computePrivacyHudRect sw sh).y
      (computePrivacyHudRect sw sh).w (computePrivacyHudRect sw sh).h = true) :
    isSurfaceUnoccludedWithHud target others sw sh true = false := by
  unfold isSurfaceUnoccludedWithHud
  have hlt : ¬ (target.zOrder.toNat > wlZSystemHud.toNat) := by
    have : wlZSplitDivider.toNat ≤ wlZSystemHud.toNat := by decide
    omega
  repeat (first | split | simp_all)

theorem routeTouchWithHud_blocks_touch_in_privacy_hud
    (top : WlSurfaceEntry) (sw sh px py : BitVec 32)
    (hudVis prevPriv : Bool)
    (hEff : hudVis = true ∨ prevPriv = true)
    (hLe : top.zOrder.toNat ≤ wlZSystemHud.toNat)
    (hIn : pointInPrivacyHud sw sh px py = true) :
    routeTouchWithHud top sw sh px py hudVis prevPriv = Except.error .unauthorizedZLevel := by
  unfold routeTouchWithHud
  have he : (hudVis || prevPriv) = true := by
    cases hEff with
    | inl h => simp [h]
    | inr h => simp [h]
  simp [he, hLe, hIn]

theorem allowDirectZeroCopyClient_blocks_system_overlay_z300
    (surfaces : List WlSurfaceEntry) (s : WlSurfaceEntry)
    (hmem : s ∈ surfaces) (hact : s.active = true) (hz : s.zOrder.toNat ≥ wlZSplitDivider.toNat)
    (hud hw : Bool) :
    allowDirectZeroCopyClient surfaces hud hw = false := by
  unfold allowDirectZeroCopyClient
  have hany : surfaces.any (fun x => x.active && decide (x.zOrder.toNat ≥ wlZSplitDivider.toNat)) = true :=
    List.any_eq_true.mpr ⟨s, hmem, by simp [hact, hz]⟩
  simp [hany]

theorem witness_wl_shm_negative_exploits_rejected :
    let srv0 := emptyWlServerState [BitVec.ofNat 32 1, BitVec.ofNat 32 2]
    let memfdDom1 : MemfdBacking :=
      { valid := true, revoked := false, domainId := BitVec.ofNat 32 1
        capId := BitVec.ofNat 64 10, backingObjId := BitVec.ofNat 64 100
        poolPaddr := BitVec.ofNat 64 0x10000, poolBytes := BitVec.ofNat 64 4096
        genEpoch := BitVec.ofNat 64 1 }
    let surfClient : WlSurfaceEntry :=
      { active := true, wlSurfaceId := BitVec.ofNat 32 5, shellSurfaceId := BitVec.ofNat 32 1
        domainId := BitVec.ofNat 32 1, attachedBufferId := BitVec.ofNat 32 0
        committedBufferId := BitVec.ofNat 32 0, x := BitVec.ofNat 32 1200, y := BitVec.ofNat 32 0
        width := BitVec.ofNat 32 80, height := BitVec.ofNat 32 40, stride := BitVec.ofNat 32 320
        zOrder := BitVec.ofNat 32 100, isOpaque := true, dirty := true, backingObjId := BitVec.ofNat 64 100 }
    wlRegisterMemfdPoolBounded srv0 (BitVec.ofNat 32 2) (BitVec.ofNat 32 10) memfdDom1 (BitVec.ofNat 64 4096) =
      Except.error .crossDomainMemfdDenied ∧
    wlCreateSurfaceAtomic srv0 (BitVec.ofNat 32 1) (BitVec.ofNat 32 9) (BitVec.ofNat 32 0) (BitVec.ofNat 32 0) (BitVec.ofNat 32 300) =
      Except.error .unauthorizedZLevel ∧
    routeTouchWithHud surfClient (BitVec.ofNat 32 1280) (BitVec.ofNat 32 720)
      (BitVec.ofNat 32 1230) (BitVec.ofNat 32 12) true false =
      Except.error .unauthorizedZLevel := by
  exact ⟨rfl, rfl, rfl⟩

structure WlOutputConfig where
  outputW : BitVec 32
  outputH : BitVec 32
  outputScale : Int
  refreshMhz : Int
  deriving DecidableEq, Repr

def normalizeWlOutputConfig (w h : BitVec 32) (scale refreshMhz : Int) : WlOutputConfig :=
  { outputW := if w.toNat == 0 then BitVec.ofNat 32 1 else w
    outputH := if h.toNat == 0 then BitVec.ofNat 32 1 else h
    outputScale := if scale ≤ 0 then 1 else scale
    refreshMhz := if refreshMhz ≤ 0 then 60000 else refreshMhz }

theorem normalizeWlOutputConfig_positive (w h : BitVec 32) (scale refreshMhz : Int) :
    let cfg := normalizeWlOutputConfig w h scale refreshMhz
    cfg.outputW.toNat ≥ 1 ∧
    cfg.outputH.toNat ≥ 1 ∧
    cfg.outputScale ≥ 1 ∧
    cfg.refreshMhz ≥ 1 := by
  unfold normalizeWlOutputConfig
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases hw : w.toNat = 0
    · simp [hw]
    · have hne : (w.toNat == 0) = false := beq_false_of_ne hw
      simp [hne]; omega
  · by_cases hh : h.toNat = 0
    · simp [hh]
    · have hne : (h.toNat == 0) = false := beq_false_of_ne hh
      simp [hne]; omega
  · by_cases hs : scale ≤ 0 <;> simp [hs] <;> omega
  · by_cases hr : refreshMhz ≤ 0 <;> simp [hr] <;> omega

def computeClampedSubsurfaceZ (domainId parentZ : BitVec 32) (subRel : Int) : BitVec 32 :=
  let raw : Int := (parentZ.toNat : Int) + subRel
  if domainId.toNat != 0 then
    if raw < 1 then BitVec.ofNat 32 1
    else if raw ≥ (wlZSplitDivider.toNat : Int) then wlSubsurfaceZMax
    else BitVec.ofNat 32 raw.toNat
  else
    if raw < 0 then BitVec.ofNat 32 0
    else if raw > (wlZHardwareOverlay.toNat : Int) then wlZHardwareOverlay
    else BitVec.ofNat 32 raw.toNat

theorem computeClampedSubsurfaceZ_client_lt_split_and_hud
    (domainId parentZ : BitVec 32) (subRel : Int)
    (hclient : domainId.toNat ≠ 0) :
    (computeClampedSubsurfaceZ domainId parentZ subRel).toNat < wlZSplitDivider.toNat ∧
    (computeClampedSubsurfaceZ domainId parentZ subRel).toNat < wlZSystemHud.toNat := by
  unfold computeClampedSubsurfaceZ
  have hne : (domainId.toNat != 0) = true := bne_iff_ne.mpr hclient
  simp only [hne, ↓reduceIte]
  have hdiv : wlZSplitDivider.toNat = 300 := rfl
  have hhud : wlZSystemHud.toNat = 1000 := rfl
  have hmax : wlSubsurfaceZMax.toNat = 299 := rfl
  by_cases h1 : (parentZ.toNat : Int) + subRel < 1
  · simp only [h1, ↓reduceIte]
    have h1n : (1#32 : BitVec 32).toNat = 1 := rfl
    omega
  · simp only [h1, ↓reduceIte]
    by_cases h2 : (parentZ.toNat : Int) + subRel ≥ (wlZSplitDivider.toNat : Int)
    · simp only [h2, ↓reduceIte]
      omega
    · simp only [h2, ↓reduceIte]
      have hrawLt : ((parentZ.toNat : Int) + subRel).toNat < 300 := by omega
      have hnatLt32 : ((parentZ.toNat : Int) + subRel).toNat < 2 ^ 32 := by omega
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnatLt32]
      omega

def checkSubsurfaceAcyclic (parents : Nat → Nat) (fuel childSurfId parentSurfId : Nat) : Bool :=
  if childSurfId == 0 || parentSurfId == 0 || childSurfId == parentSurfId then false
  else
    let rec go : Nat → Nat → Bool
      | 0, _ => false
      | steps + 1, cur =>
        if cur == 0 then true
        else if cur == childSurfId then false
        else go steps (parents cur)
    go fuel parentSurfId

theorem checkSubsurfaceAcyclic_rejects_self (parents : Nat → Nat) (fuel s : Nat) :
    checkSubsurfaceAcyclic parents fuel s s = false := by
  unfold checkSubsurfaceAcyclic
  simp

theorem checkSubsurfaceAcyclic_rejects_direct_cycle
    (parents : Nat → Nat) (fuel child parent : Nat)
    (hc0 : child ≠ 0) (hp0 : parent ≠ 0) (hne : child ≠ parent)
    (hcycle : parents parent = child) :
    checkSubsurfaceAcyclic parents (fuel + 2) child parent = false := by
  unfold checkSubsurfaceAcyclic
  have h1 : (child == 0) = false := beq_false_of_ne hc0
  have h2 : (parent == 0) = false := beq_false_of_ne hp0
  have h3 : (child == parent) = false := beq_false_of_ne hne
  have h4 : (parent == child) = false := beq_false_of_ne (fun h => hne h.symm)
  simp [h1, h2, h3, h4, hcycle, checkSubsurfaceAcyclic.go]

def wlDataDeviceSetSelectionAllowed
    (callerDomain focusedDomain privateLockedDomain : BitVec 32)
    (sourceOwner : Option (BitVec 32)) : Bool :=
  if callerDomain.toNat != 0 && callerDomain == privateLockedDomain then false
  else if focusedDomain.toNat == 0 || focusedDomain != callerDomain then false
  else
    match sourceOwner with
    | none => true
    | some owner => owner == callerDomain

theorem wlDataDevice_blocks_private_locked_domain
    (dom focused : BitVec 32) (srcOwner : Option (BitVec 32))
    (hnz : dom.toNat ≠ 0) :
    wlDataDeviceSetSelectionAllowed dom focused dom srcOwner = false := by
  unfold wlDataDeviceSetSelectionAllowed
  have h1 : (dom.toNat != 0) = true := bne_iff_ne.mpr hnz
  simp [h1]

theorem wlDataDevice_blocks_unfocused_domain
    (dom focused priv : BitVec 32) (srcOwner : Option (BitVec 32))
    (hbad : focused.toNat = 0 ∨ focused ≠ dom) :
    wlDataDeviceSetSelectionAllowed dom focused priv srcOwner = false := by
  unfold wlDataDeviceSetSelectionAllowed
  rcases hbad with hz | hne
  · split <;> simp [hz]
  · have h2 : (focused != dom) = true := bne_iff_ne.mpr hne
    split <;> simp [h2]

theorem wlDataDevice_blocks_cross_domain_source
    (dom focused priv owner : BitVec 32) (hne : owner ≠ dom) :
    wlDataDeviceSetSelectionAllowed dom focused priv (some owner) = false := by
  unfold wlDataDeviceSetSelectionAllowed
  have h1 : (owner == dom) = false := beq_false_of_ne hne
  split <;> simp [h1]

structure XdgToplevelState where
  configuredSerial : BitVec 32
  ackedSerial : BitVec 32
  winW : Int
  winH : Int
  minW : Nat
  minH : Nat
  maxW : Nat
  maxH : Nat
  closeRequested : Bool
  deriving DecidableEq, Repr

def validateXdgWindowGeometry (gw gh : Int) : Bool :=
  gw > 0 && gh > 0 &&
  gw ≤ (wlMaxSurfaceDim.toNat : Int) &&
  gh ≤ (wlMaxSurfaceDim.toNat : Int)

def validateXdgSizeBounds (minW minH maxW maxH : Nat) : Bool :=
  minW ≤ wlMaxSurfaceDim.toNat &&
  minH ≤ wlMaxSurfaceDim.toNat &&
  maxW ≤ wlMaxSurfaceDim.toNat &&
  maxH ≤ wlMaxSurfaceDim.toNat &&
  (maxW == 0 || minW ≤ maxW) &&
  (maxH == 0 || minH ≤ maxH)

def xdgAckConfigure (st : XdgToplevelState) (serial : BitVec 32) : XdgToplevelState :=
  { st with ackedSerial := serial }

theorem validateXdgWindowGeometry_bounds (gw gh : Int)
    (h : validateXdgWindowGeometry gw gh = true) :
    0 < gw ∧ 0 < gh ∧ gw ≤ 8192 ∧ gh ≤ 8192 := by
  unfold validateXdgWindowGeometry at h
  have hdim : (wlMaxSurfaceDim.toNat : Int) = 8192 := rfl
  simp only [Bool.and_eq_true, decide_eq_true_eq, hdim] at h
  omega

theorem validateXdgSizeBounds_rejects_inverted (minW minH maxW maxH : Nat)
    (hmax : maxW > 0) (hinv : minW > maxW) :
    validateXdgSizeBounds minW minH maxW maxH = false := by
  unfold validateXdgSizeBounds
  have h1 : (maxW == 0) = false := beq_false_of_ne (Nat.ne_of_gt hmax)
  have h2 : ¬ (minW ≤ maxW) := Nat.not_le_of_gt hinv
  simp [h1, h2]

theorem xdgAckConfigure_records_serial (st : XdgToplevelState) (serial : BitVec 32) :
    (xdgAckConfigure st serial).ackedSerial = serial := rfl

def routePointerOrKeyWithHud
    (top : WlSurfaceEntry)
    (focusedDomain privateLockedDomain : BitVec 32)
    (screenW screenH px py : BitVec 32)
    (hudPrivacyVisible prevPrivacy : Bool) : Except WlShmError (BitVec 32 × BitVec 32) :=
  let effHud := hudPrivacyVisible || prevPrivacy
  if effHud && top.zOrder.toNat ≤ wlZSystemHud.toNat && pointInPrivacyHud screenW screenH px py then
    Except.error .unauthorizedZLevel
  else if top.domainId == privateLockedDomain && privateLockedDomain.toNat != 0 then
    Except.error .surfaceDomainMismatch
  else if focusedDomain.toNat != 0 && focusedDomain != top.domainId then
    Except.error .surfaceDomainMismatch
  else if px.toNat < top.x.toNat || py.toNat < top.y.toNat then
    Except.error .invalidGeometry
  else
    Except.ok (BitVec.ofNat 32 (px.toNat - top.x.toNat), BitVec.ofNat 32 (py.toNat - top.y.toNat))

theorem routePointerOrKeyWithHud_blocks_hud_occlusion
    (top : WlSurfaceEntry) (foc priv sw sh px py : BitVec 32) (hudVis prevPriv : Bool)
    (hEff : hudVis = true ∨ prevPriv = true)
    (hLe : top.zOrder.toNat ≤ wlZSystemHud.toNat)
    (hIn : pointInPrivacyHud sw sh px py = true) :
    routePointerOrKeyWithHud top foc priv sw sh px py hudVis prevPriv = Except.error .unauthorizedZLevel := by
  unfold routePointerOrKeyWithHud
  have he : (hudVis || prevPriv) = true := by cases hEff <;> simp_all
  simp [he, hLe, hIn]

theorem routePointerOrKeyWithHud_blocks_private_locked
    (top : WlSurfaceEntry) (foc priv sw sh px py : BitVec 32) (hudVis prevPriv : Bool)
    (hpriv : priv.toNat ≠ 0) (hdom : top.domainId = priv)
    (hnoHud : ((hudVis || prevPriv) && decide (top.zOrder.toNat ≤ wlZSystemHud.toNat) && pointInPrivacyHud sw sh px py) = false) :
    routePointerOrKeyWithHud top foc priv sw sh px py hudVis prevPriv = Except.error .surfaceDomainMismatch := by
  unfold routePointerOrKeyWithHud
  dsimp only
  have hnz : (priv.toNat != 0) = true := bne_iff_ne.mpr hpriv
  simp only [hnoHud, Bool.false_eq_true, ↓reduceIte, hdom, beq_self_eq_true, hnz, Bool.and_self]

theorem routePointerOrKeyWithHud_blocks_unfocused
    (top : WlSurfaceEntry) (foc priv sw sh px py : BitVec 32) (hudVis prevPriv : Bool)
    (hfoc : foc.toNat ≠ 0) (hne : foc ≠ top.domainId)
    (hnoHud : ((hudVis || prevPriv) && decide (top.zOrder.toNat ≤ wlZSystemHud.toNat) && pointInPrivacyHud sw sh px py) = false) :
    routePointerOrKeyWithHud top foc priv sw sh px py hudVis prevPriv = Except.error .surfaceDomainMismatch := by
  unfold routePointerOrKeyWithHud
  dsimp only
  have hnz : (foc.toNat != 0) = true := bne_iff_ne.mpr hfoc
  have hneB : (foc != top.domainId) = true := bne_iff_ne.mpr hne
  simp only [hnoHud, Bool.false_eq_true, ↓reduceIte]
  split
  · rfl
  · simp [hnz, hneB]

structure XkbKeymapMemfd where
  valid : Bool
  execAllowed : Bool
  readonlySealed : Bool
  sizeBytes : Nat
  deriving DecidableEq, Repr

def validXkbKeymapMemfd (k : XkbKeymapMemfd) : Bool :=
  k.valid && !k.execAllowed && k.readonlySealed && k.sizeBytes == wlMinimalXkbKeymapLen

theorem witness_wayland_protocol_negative_exploits_rejected :
    (computeClampedSubsurfaceZ (BitVec.ofNat 32 1) (BitVec.ofNat 32 299) 50).toNat < wlZSplitDivider.toNat ∧
    wlDataDeviceSetSelectionAllowed (BitVec.ofNat 32 2) (BitVec.ofNat 32 1) (BitVec.ofNat 32 2) none = false ∧
    wlDataDeviceSetSelectionAllowed (BitVec.ofNat 32 1) (BitVec.ofNat 32 0) (BitVec.ofNat 32 2) none = false ∧
    wlDataDeviceSetSelectionAllowed (BitVec.ofNat 32 1) (BitVec.ofNat 32 1) (BitVec.ofNat 32 2) (some (BitVec.ofNat 32 2)) = false ∧
    validateXdgWindowGeometry 0 100 = false ∧
    validateXdgWindowGeometry 100 9000 = false ∧
    validXkbKeymapMemfd { valid := true, execAllowed := false, readonlySealed := true, sizeBytes := 168 } = true := by
  decide

def checkFocusedDomainForInput (domainLocked : Bool) (focusedDomain domainId : BitVec 32) : Bool :=
  !domainLocked && focusedDomain.toNat != 0 && focusedDomain == domainId

def wlSurfaceBelongsToDomain (surfaces : List WlSurfaceEntry) (domainId wlSurfaceId : BitVec 32) : Bool :=
  wlSurfaceId.toNat != 0 &&
  surfaces.any (fun s => s.active && s.domainId == domainId && s.wlSurfaceId == wlSurfaceId)

theorem checkFocusedDomainForInput_blocks_locked_or_zero_or_mismatch
    (locked : Bool) (focused domainId : BitVec 32)
    (hbad : locked = true ∨ focused.toNat = 0 ∨ focused ≠ domainId) :
    checkFocusedDomainForInput locked focused domainId = false := by
  unfold checkFocusedDomainForInput
  rcases hbad with rfl | hz | hne
  · rfl
  · simp [hz]
  · simp [beq_false_of_ne hne]

theorem wlSurfaceBelongsToDomain_rejects_cross_domain
    (surfaces : List WlSurfaceEntry) (dom surfId : BitVec 32)
    (hnone : ∀ s ∈ surfaces, s.active = true → s.wlSurfaceId = surfId → s.domainId ≠ dom) :
    wlSurfaceBelongsToDomain surfaces dom surfId = false := by
  unfold wlSurfaceBelongsToDomain
  by_cases hz : surfId.toNat = 0
  · simp [hz]
  · have hany : surfaces.any (fun s => s.active && s.domainId == dom && s.wlSurfaceId == surfId) = false := by
      rw [Bool.eq_false_iff]
      intro h
      rw [List.any_eq_true] at h
      rcases h with ⟨s, hmem, hs⟩
      simp only [Bool.and_eq_true, beq_iff_eq] at hs
      exact hnone s hmem hs.1.1 hs.2 hs.1.2
    simp [hany]

theorem routePointerOrKeyWithHud_blocks_live_hud_even_when_prev_false
    (top : WlSurfaceEntry) (foc priv sw sh px py : BitVec 32)
    (hLe : top.zOrder.toNat ≤ wlZSystemHud.toNat)
    (hIn : pointInPrivacyHud sw sh px py = true) :
    routePointerOrKeyWithHud top foc priv sw sh px py true false = Except.error .unauthorizedZLevel :=
  routePointerOrKeyWithHud_blocks_hud_occlusion top foc priv sw sh px py true false (Or.inl rfl) hLe hIn

def validateXdgAckConfigure (ser cfgSer prevAck : BitVec 32) : Bool :=
  ser.toNat != 0 && cfgSer.toNat != 0 && ser.toNat ≤ cfgSer.toNat && prevAck.toNat ≤ ser.toNat

def canCommitXdgSurface (hasXdg : Bool) (cfgSer ackedSer : BitVec 32) : Bool :=
  !hasXdg || (cfgSer.toNat != 0 && ackedSer.toNat != 0 && ackedSer.toNat ≥ cfgSer.toNat)

theorem validateXdgAckConfigure_rejects_zero_future_and_stale
    (ser cfgSer prevAck : BitVec 32)
    (hbad : ser.toNat = 0 ∨ cfgSer.toNat = 0 ∨ ser.toNat > cfgSer.toNat ∨ ser.toNat < prevAck.toNat) :
    validateXdgAckConfigure ser cfgSer prevAck = false := by
  unfold validateXdgAckConfigure
  rcases hbad with hs0 | hc0 | hfut | hst
  · simp [hs0]
  · simp [hc0]
  · have : ¬ (ser.toNat ≤ cfgSer.toNat) := Nat.not_le_of_gt hfut
    simp [this]
  · have : ¬ (prevAck.toNat ≤ ser.toNat) := Nat.not_le_of_gt hst
    simp [this]

theorem canCommitXdgSurface_requires_ack_before_commit
    (cfgSer ackedSer : BitVec 32)
    (hbad : cfgSer.toNat = 0 ∨ ackedSer.toNat = 0 ∨ ackedSer.toNat < cfgSer.toNat) :
    canCommitXdgSurface true cfgSer ackedSer = false := by
  unfold canCommitXdgSurface
  rcases hbad with hc0 | ha0 | hlt
  · simp [hc0]
  · simp [ha0]
  · have : ¬ (ackedSer.toNat ≥ cfgSer.toNat) := Nat.not_le_of_gt hlt
    simp [this]

structure SubsurfaceLink where
  active : Bool
  domainId : BitVec 32
  wlSurfaceId : BitVec 32
  parentWlSurfaceId : BitVec 32
  subsurfaceId : BitVec 32
  deriving DecidableEq, Repr

def destroyParentSurfaceDetachesChildren
    (domainId parentSurfId : BitVec 32) (surfs : List SubsurfaceLink) : List SubsurfaceLink :=
  surfs.filterMap (fun s =>
    if s.active && s.domainId == domainId && s.wlSurfaceId == parentSurfId then
      none
    else if s.active && s.domainId == domainId && s.parentWlSurfaceId == parentSurfId then
      some { s with parentWlSurfaceId := 0#32, subsurfaceId := 0#32 }
    else
      some s)

theorem destroyParentSurfaceDetachesChildren_no_dangling_parent
    (domainId parentSurfId : BitVec 32) (surfs : List SubsurfaceLink) (s : SubsurfaceLink)
    (hparentNz : parentSurfId ≠ 0#32)
    (hmem : s ∈ destroyParentSurfaceDetachesChildren domainId parentSurfId surfs)
    (hact : s.active = true) (hdom : s.domainId = domainId) :
    s.wlSurfaceId ≠ parentSurfId ∧ s.parentWlSurfaceId ≠ parentSurfId := by
  unfold destroyParentSurfaceDetachesChildren at hmem
  rw [List.mem_filterMap] at hmem
  rcases hmem with ⟨orig, _, horig⟩
  split at horig
  · cases horig
  · split at horig
    · rename_i h1 h2
      injection horig with hs
      subst hs
      simp only [Bool.and_eq_true, beq_iff_eq] at h1 h2
      exact ⟨fun heq => h1 ⟨⟨h2.1.1, h2.1.2⟩, heq⟩, hparentNz.symm⟩
    · rename_i h1 h2
      injection horig with hs
      subst hs
      simp only [Bool.and_eq_true, beq_iff_eq] at h1 h2
      exact ⟨fun heq => h1 ⟨⟨hact, hdom⟩, heq⟩, fun heq => h2 ⟨⟨hact, hdom⟩, heq⟩⟩

def verifyDomainObjKind (objs : List WlObjEntry) (domainId objId : BitVec 32) (expected : WlObjKind) : Bool :=
  objs.any (fun o => o.active && o.domainId == domainId && o.objectId == objId && o.kind == expected)

def verifyOptionalDomainRegion (objs : List WlObjEntry) (domainId regionId : BitVec 32) : Bool :=
  regionId == 0#32 || verifyDomainObjKind objs domainId regionId .region

def verifyDomainSeat (objs : List WlObjEntry) (domainId seatId : BitVec 32) : Bool :=
  verifyDomainObjKind objs domainId seatId .seat

def validateSurfaceBufferScale (scale : Int) : Bool :=
  1 ≤ scale && scale ≤ 8

def validateSurfaceBufferTransform (transform : Int) : Bool :=
  0 ≤ transform && transform ≤ 7

theorem verifyDomainObjKind_rejects_cross_domain
    (objs : List WlObjEntry) (dom objId : BitVec 32) (expected : WlObjKind)
    (hnone : ∀ o ∈ objs, o.active = true → o.objectId = objId → o.kind = expected → o.domainId ≠ dom) :
    verifyDomainObjKind objs dom objId expected = false := by
  unfold verifyDomainObjKind
  rw [Bool.eq_false_iff]
  intro h
  rw [List.any_eq_true] at h
  rcases h with ⟨o, hmem, ho⟩
  simp only [Bool.and_eq_true, beq_iff_eq] at ho
  exact hnone o hmem ho.1.1.1 ho.1.2 ho.2 ho.1.1.2

theorem verifyOptionalDomainRegion_rejects_cross_domain
    (objs : List WlObjEntry) (dom regionId : BitVec 32)
    (hnz : regionId ≠ 0#32)
    (hnone : ∀ o ∈ objs, o.active = true → o.objectId = regionId → o.kind = .region → o.domainId ≠ dom) :
    verifyOptionalDomainRegion objs dom regionId = false := by
  unfold verifyOptionalDomainRegion
  have h1 : (regionId == 0#32) = false := beq_false_of_ne hnz
  have h2 := verifyDomainObjKind_rejects_cross_domain objs dom regionId .region hnone
  simp [h1, h2]

theorem verifyOptionalDomainRegion_rejects_wrong_kind
    (objs : List WlObjEntry) (dom regionId : BitVec 32)
    (hnz : regionId ≠ 0#32)
    (hnone : ∀ o ∈ objs, o.active = true → o.domainId = dom → o.objectId = regionId → o.kind ≠ .region) :
    verifyOptionalDomainRegion objs dom regionId = false := by
  unfold verifyOptionalDomainRegion
  have h1 : (regionId == 0#32) = false := beq_false_of_ne hnz
  have h2 : verifyDomainObjKind objs dom regionId .region = false := by
    unfold verifyDomainObjKind
    rw [Bool.eq_false_iff]
    intro h
    rw [List.any_eq_true] at h
    rcases h with ⟨o, hmem, ho⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at ho
    exact hnone o hmem ho.1.1.1 ho.1.1.2 ho.1.2 ho.2
  simp [h1, h2]

theorem verifyDomainSeat_rejects_cross_domain
    (objs : List WlObjEntry) (dom seatId : BitVec 32)
    (hnone : ∀ o ∈ objs, o.active = true → o.objectId = seatId → o.kind = .seat → o.domainId ≠ dom) :
    verifyDomainSeat objs dom seatId = false :=
  verifyDomainObjKind_rejects_cross_domain objs dom seatId .seat hnone

theorem verifyDomainSeat_rejects_wrong_kind
    (objs : List WlObjEntry) (dom seatId : BitVec 32)
    (hnone : ∀ o ∈ objs, o.active = true → o.domainId = dom → o.objectId = seatId → o.kind ≠ .seat) :
    verifyDomainSeat objs dom seatId = false := by
  unfold verifyDomainSeat verifyDomainObjKind
  rw [Bool.eq_false_iff]
  intro h
  rw [List.any_eq_true] at h
  rcases h with ⟨o, hmem, ho⟩
  simp only [Bool.and_eq_true, beq_iff_eq] at ho
  exact hnone o hmem ho.1.1.1 ho.1.1.2 ho.1.2 ho.2

theorem validateSurfaceBufferScale_bounds (scale : Int)
    (h : validateSurfaceBufferScale scale = true) :
    1 ≤ scale ∧ scale ≤ 8 := by
  unfold validateSurfaceBufferScale at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

theorem validateSurfaceBufferTransform_bounds (transform : Int)
    (h : validateSurfaceBufferTransform transform = true) :
    0 ≤ transform ∧ transform ≤ 7 := by
  unfold validateSurfaceBufferTransform at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

theorem wlCreateSurfaceAtomic_client_z_lt_hud
    (srv srv' : WlShmServerState) (dom surfId x y z : BitVec 32)
    (hclient : dom.toNat ≠ 0)
    (hok : wlCreateSurfaceAtomic srv dom surfId x y z = Except.ok srv') :
    z.toNat < wlZSplitDivider.toNat ∧ z.toNat < wlZSystemHud.toNat := by
  unfold wlCreateSurfaceAtomic at hok
  have hdiv : wlZSplitDivider.toNat ≤ wlZSystemHud.toNat := by decide
  by_cases h1 : surfId.toNat = 0
  · simp [h1] at hok
  · by_cases h2 : srv.activeDomains.contains dom = false
    · have hnotmem : dom ∉ srv.activeDomains := by
        intro hm
        have hc : srv.activeDomains.contains dom = true := List.contains_iff_mem.mpr hm
        rw [hc] at h2
        cases h2
      simp [h1, hnotmem] at hok
    · have hact : srv.activeDomains.contains dom = true := by
        cases hc : srv.activeDomains.contains dom <;> simp_all
      by_cases hz : z.toNat ≥ wlZSplitDivider.toNat
      · have hrej := wlCreateSurfaceAtomic_rejects_client_z_ge_split_divider srv dom surfId x y z h1 hact hclient hz
        unfold wlCreateSurfaceAtomic at hrej
        rw [hrej] at hok
        cases hok
      · have hlt : z.toNat < wlZSplitDivider.toNat := Nat.lt_of_not_ge hz
        exact ⟨hlt, Nat.lt_of_lt_of_le hlt hdiv⟩

theorem toolkit_surface_z_never_occludes_system_hud
    (target : WlSurfaceEntry) (others : List WlSurfaceEntry) (sw sh : BitVec 32)
    (hclient : target.zOrder.toNat < wlZSplitDivider.toNat)
    (hHudNonEmpty : (computePrivacyHudRect sw sh).w.toNat > 0 ∧ (computePrivacyHudRect sw sh).h.toNat > 0)
    (hoverlap : rectsOverlapU32 target.x target.y target.width target.height
      (computePrivacyHudRect sw sh).x (computePrivacyHudRect sw sh).y
      (computePrivacyHudRect sw sh).w (computePrivacyHudRect sw sh).h = true) :
    target.zOrder.toNat < wlZSystemHud.toNat ∧
    isSurfaceUnoccludedWithHud target others sw sh true = false := by
  have hdiv : wlZSplitDivider.toNat ≤ wlZSystemHud.toNat := by decide
  exact ⟨Nat.lt_of_lt_of_le hclient hdiv,
    hud_privacy_indicator_occludes_overlapping_client_surface target others sw sh hclient hHudNonEmpty hoverlap⟩

structure FrameSerialState where
  nextSerial : Nat
  pendingFrameCbId : BitVec 32
  configuredSerial : Nat
  deriving DecidableEq, Repr

def commitFrameCallback (st : FrameSerialState) : FrameSerialState × Option (BitVec 32 × Nat) :=
  if st.pendingFrameCbId == 0#32 then
    (st, none)
  else
    ({ st with nextSerial := st.nextSerial + 1, pendingFrameCbId := 0#32 },
     some (st.pendingFrameCbId, st.nextSerial))

def emitConfigureSerial (st : FrameSerialState) : FrameSerialState × Nat :=
  ({ st with nextSerial := st.nextSerial + 1, configuredSerial := st.nextSerial },
   st.nextSerial)

theorem commitFrameCallback_clears_pending_and_advances_serial
    (st : FrameSerialState) (hnz : st.pendingFrameCbId ≠ 0#32) :
    let r := commitFrameCallback st
    r.1.pendingFrameCbId = 0#32 ∧
    r.1.nextSerial = st.nextSerial + 1 ∧
    r.1.nextSerial > st.nextSerial ∧
    r.2 = some (st.pendingFrameCbId, st.nextSerial) := by
  unfold commitFrameCallback
  have hf : (st.pendingFrameCbId == 0#32) = false := beq_false_of_ne hnz
  simp [hf]

theorem commitFrameCallback_noop_when_no_pending_cb
    (st : FrameSerialState) (hz : st.pendingFrameCbId = 0#32) :
    commitFrameCallback st = (st, none) := by
  unfold commitFrameCallback
  simp [hz]

theorem emitConfigureSerial_strictly_monotone (st : FrameSerialState) :
    let r1 := emitConfigureSerial st
    let r2 := emitConfigureSerial r1.1
    r1.2 = st.nextSerial ∧
    r2.2 = st.nextSerial + 1 ∧
    r2.2 > r1.2 ∧
    r2.1.configuredSerial > r1.1.configuredSerial := by
  unfold emitConfigureSerial
  dsimp only
  omega

theorem frame_and_configure_serials_strictly_increasing
    (st : FrameSerialState) (hnz : st.pendingFrameCbId ≠ 0#32) :
    let r1 := commitFrameCallback st
    let r2 := emitConfigureSerial r1.1
    r2.2 > st.nextSerial ∧ r2.1.nextSerial > r2.2 := by
  unfold commitFrameCallback emitConfigureSerial
  have hf : (st.pendingFrameCbId == 0#32) = false := beq_false_of_ne hnz
  simp only [hf, Bool.false_eq_true, ↓reduceIte]
  omega

theorem witness_toolkit_opcodes_negative_exploits_rejected :
    let objs : List WlObjEntry :=
      [ { active := true, objectId := 60#32, domainId := 1#32, kind := .region, auxId := 0#32 }
      , { active := true, objectId := 13#32, domainId := 1#32, kind := .seat, auxId := 4#32 } ]
    verifyOptionalDomainRegion objs 2#32 60#32 = false ∧
    verifyOptionalDomainRegion objs 1#32 13#32 = false ∧
    verifyOptionalDomainRegion objs 1#32 0#32 = true ∧
    verifyDomainSeat objs 2#32 13#32 = false ∧
    verifyDomainSeat objs 1#32 60#32 = false ∧
    validateSurfaceBufferScale 0 = false ∧
    validateSurfaceBufferScale 9 = false ∧
    validateSurfaceBufferTransform 8 = false := by
  decide

structure ScanoutFrameGate where
  bgRendered : Bool
  surfacesComposited : Bool
  oskConsidered : Bool
  hudZ1000Sealed : Bool
  pixelCount : Nat
  deriving DecidableEq, Repr

def presentAtomicBackbuffer
    (gate : ScanoutFrameGate)
    (backbuf : List (BitVec 32))
    (scanoutFb : List (BitVec 32)) : Except WlShmError (List (BitVec 32)) × List (BitVec 32) :=
  if !(gate.bgRendered && gate.surfacesComposited && gate.oskConsidered && gate.hudZ1000Sealed) then
    (Except.error .unauthorizedZLevel, scanoutFb)
  else if gate.pixelCount == 0 || backbuf.length < gate.pixelCount || scanoutFb.length < gate.pixelCount then
    (Except.error .invalidGeometry, scanoutFb)
  else
    let nextFb := (backbuf.take gate.pixelCount).map (fun px => px &&& BitVec.ofNat 32 0x00FFFFFF) ++ scanoutFb.drop gate.pixelCount
    (Except.ok nextFb, nextFb)

theorem presentAtomicBackbuffer_requires_hud_sealed
    (gate : ScanoutFrameGate) (backbuf scanoutFb : List (BitVec 32))
    (hunsealed : gate.hudZ1000Sealed = false) :
    (presentAtomicBackbuffer gate backbuf scanoutFb).1 = Except.error .unauthorizedZLevel := by
  unfold presentAtomicBackbuffer
  simp [hunsealed]

theorem presentAtomicBackbuffer_preserves_prior_scanout_on_err
    (gate : ScanoutFrameGate) (backbuf scanoutFb : List (BitVec 32)) (err : WlShmError)
    (herr : (presentAtomicBackbuffer gate backbuf scanoutFb).1 = Except.error err) :
    (presentAtomicBackbuffer gate backbuf scanoutFb).2 = scanoutFb := by
  unfold presentAtomicBackbuffer at herr ⊢
  by_cases hgate : (gate.bgRendered && gate.surfacesComposited && gate.oskConsidered && gate.hudZ1000Sealed) = false
  · simp [hgate]
  · have hokGate : (gate.bgRendered && gate.surfacesComposited && gate.oskConsidered && gate.hudZ1000Sealed) = true := by
      cases hb : (gate.bgRendered && gate.surfacesComposited && gate.oskConsidered && gate.hudZ1000Sealed) <;> simp_all
    simp only [hokGate, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at herr ⊢
    by_cases hgeom : (gate.pixelCount == 0 || decide (backbuf.length < gate.pixelCount) || decide (scanoutFb.length < gate.pixelCount)) = true
    · simp [hgeom]
    · have hgeomF : (gate.pixelCount == 0 || decide (backbuf.length < gate.pixelCount) || decide (scanoutFb.length < gate.pixelCount)) = false :=
        Bool.eq_false_iff.mpr hgeom
      simp only [hgeomF, Bool.false_eq_true, ↓reduceIte] at herr
      cases herr

def textInputGet (objs : List WlObjEntry) (domainId seatId : BitVec 32) : Except WlShmError Unit :=
  if verifyDomainSeat objs domainId seatId then
    Except.ok ()
  else
    Except.error .surfaceDomainMismatch

theorem textInputGet_rejects_cross_domain_seat
    (objs : List WlObjEntry) (dom seatId : BitVec 32)
    (hnone : ∀ o ∈ objs, o.active = true → o.objectId = seatId → o.kind = .seat → o.domainId ≠ dom) :
    textInputGet objs dom seatId = Except.error .surfaceDomainMismatch := by
  unfold textInputGet
  have hbad := verifyDomainSeat_rejects_cross_domain objs dom seatId hnone
  simp [hbad]

def textInputCommit
    (domainId focusedDomain privateLockedDomain : BitVec 32)
    (domainLocked : Bool)
    (hasPendingToggle pendingEnable : Bool)
    (imeRequested : Bool) : Except WlShmError Bool :=
  if domainId.toNat != 0 && (domainId == privateLockedDomain || domainLocked) then
    Except.error .surfaceDomainMismatch
  else if focusedDomain.toNat == 0 || focusedDomain != domainId then
    Except.error .surfaceDomainMismatch
  else if hasPendingToggle then
    Except.ok pendingEnable
  else
    Except.ok imeRequested

theorem textInputCommit_blocks_unfocused_and_locked
    (dom focused priv : BitVec 32) (domLocked hasPending pendEn imeReq : Bool)
    (hbad : (dom.toNat ≠ 0 ∧ (dom = priv ∨ domLocked = true)) ∨ focused.toNat = 0 ∨ focused ≠ dom) :
    textInputCommit dom focused priv domLocked hasPending pendEn imeReq = Except.error .surfaceDomainMismatch := by
  unfold textInputCommit
  rcases hbad with ⟨hdnz, hlock⟩ | hfzero | hfne
  · have hnzB : (dom.toNat != 0) = true := bne_iff_ne.mpr hdnz
    rcases hlock with rfl | hdl
    · simp [hnzB]
    · simp [hnzB, hdl]
  · split <;> simp [hfzero]
  · have hneB : (focused != dom) = true := bne_iff_ne.mpr hfne
    split <;> simp [hneB]

def wlImeOskEffectiveVisible
    (imeRequested : Bool)
    (activeDomain focusedDomain privateLockedDomain : BitVec 32)
    (domainLocked showPermissionSheet : Bool) : Bool :=
  if showPermissionSheet then false
  else if !imeRequested then false
  else if activeDomain.toNat == 0 then false
  else if activeDomain == privateLockedDomain || domainLocked then false
  else if focusedDomain.toNat == 0 || focusedDomain != activeDomain then false
  else true

theorem wlImeOskEffectiveVisible_suppressed_by_permission_lock_and_unfocus
    (imeReq : Bool) (actDom focDom privDom : BitVec 32) (domLocked showPerm : Bool)
    (hsup : showPerm = true ∨ actDom = privDom ∨ domLocked = true ∨ focDom.toNat = 0 ∨ focDom ≠ actDom) :
    wlImeOskEffectiveVisible imeReq actDom focDom privDom domLocked showPerm = false := by
  unfold wlImeOskEffectiveVisible
  rcases hsup with rfl | hpriv | hdl | hfzero | hfne
  · rfl
  · by_cases hp : showPerm = true
    · simp [hp]
    · cases imeReq <;> simp [hp, hpriv]
  · by_cases hp : showPerm = true
    · simp [hp]
    · cases imeReq <;> simp [hp, hdl]
  · by_cases hp : showPerm = true
    · simp [hp]
    · cases imeReq
      · simp [hp]
      · split <;> simp [hfzero]
  · have hneB : (focDom != actDom) = true := bne_iff_ne.mpr hfne
    by_cases hp : showPerm = true
    · simp [hp]
    · cases imeReq
      · simp [hp]
      · split <;> simp [hneB]

end BraceSys
