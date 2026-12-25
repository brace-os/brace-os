import BraceUiTest

set_option autoImplicit false

open BraceUiTest

private def checkItem (label : String) (ok : Bool) (acc : Nat × Nat × List String) :
    Nat × Nat × List String :=
  if ok then (acc.1 + 1, acc.2.1, acc.2.2)
  else (acc.1, acc.2.1 + 1, label :: acc.2.2)

private def checkAllDiv255 (hi : Nat) : Bool :=
  (List.range (hi + 1)).all (fun x => div255Fast x == x / 255)

private def checkBv32Samples : Bool :=
  let samples : List Nat := [0, 1, 127, 254, 255, 256, 510, 511, 1024, 32767, 32768, 65025, 65280, 65534]
  samples.all (fun x => (div255Bv32 (BitVec.ofNat 32 x)).toNat == x / 255)

private def checkBv16Samples : Bool :=
  let samples : List Nat := [0, 1, 127, 254, 255, 256, 510, 511, 1024, 32767, 32768, 65025]
  samples.all (fun x => (div255Bv16 (BitVec.ofNat 16 x)).toNat == x / 255)

private def checkSrcOverAlphaGrid : Bool :=
  let vals : List Nat := [0, 1, 17, 64, 127, 128, 191, 254, 255]
  vals.all (fun sa =>
    vals.all (fun da =>
      sa + div255Fast (da * (255 - sa)) == blendChannel alphaOpaque da sa))

private def checkMultiSpanSamples : Bool :=
  let src : Rgba := { r := 200, g := 100, b := 50, a := 255 }
  let dst : Rgba := { r := 40, g := 80, b := 120, a := 255 }
  let sp0 := List.replicate 16 (dst, alphaTransparent)
  let sp1 := List.replicate 16 (dst, alphaOpaque)
  let spMixed := sp0 ++ sp1 ++ [(dst, 128), (dst, 64), (dst, 0)]
  fastSkipMultiSpan src spMixed == blendSpan src spMixed

private def runSelfTests : Nat × Nat × List String :=
  let init : Nat × Nat × List String := (0, 0, [])
  let c := checkItem "div255_exact_0_to_65534" (checkAllDiv255 65534) init
  let c := checkItem "div255_0" (div255Fast 0 == 0) c
  let c := checkItem "div255_255" (div255Fast 255 == 1) c
  let c := checkItem "div255_510" (div255Fast 510 == 2) c
  let c := checkItem "div255_65025" (div255Fast 65025 == 255) c
  let c := checkItem "div255_65280" (div255Fast 65280 == 256) c
  let c := checkItem "div255_65534" (div255Fast 65534 == 256) c
  let c := checkItem "div255_65535_boundary" (div255Fast 65535 == 256 && 65535 / 255 == 257) c
  let c := checkItem "div255_naive_fails_65025" (65025 / 256 == 254 && 65025 / 256 != 255) c
  let c := checkItem "div255_bv32_samples" checkBv32Samples c
  let c := checkItem "div255_bv32_65535" ((div255Bv32 65535#32).toNat == 256) c
  let c := checkItem "div255_bv16_samples" checkBv16Samples c
  let c := checkItem "div255_bv16_overflow_65280" ((div255Bv16 65280#16).toNat == 0) c
  let c := checkItem "effective_alpha_zero_l" (effectiveAlpha 0 200 == 0) c
  let c := checkItem "effective_alpha_zero_r" (effectiveAlpha 200 0 == 0) c
  let c := checkItem "effective_alpha_opaque_l" (effectiveAlpha 255 173 == 173) c
  let c := checkItem "effective_alpha_opaque_r" (effectiveAlpha 173 255 == 173) c
  let c := checkItem "effective_alpha_comm" (effectiveAlpha 120 200 == effectiveAlpha 200 120) c
  let c := checkItem "effective_alpha_clipped" (effectiveAlphaClipped 200 128 255 == effectiveAlpha 200 128) c
  let c := checkItem "blend_channel_mid" (blendChannel 200 100 128 == 150) c
  let c := checkItem "blend_channel_zero" (blendChannel 200 100 0 == 100) c
  let c := checkItem "blend_channel_opaque" (blendChannel 200 100 255 == 200) c
  let c := checkItem "blend_channel_same" (blendChannel 77 77 123 == 77) c
  let c := checkItem "src_over_alpha_grid" checkSrcOverAlphaGrid c
  let srcP : Rgba := { r := 200, g := 100, b := 50, a := 128 }
  let dstO : Rgba := { r := 40, g := 80, b := 120, a := 255 }
  let dstT : Rgba := { r := 40, g := 80, b := 120, a := 128 }
  let c := checkItem "blend_straight_opaque_dst"
    (blendPixelSrcOverStraight srcP dstO == { r := 120, g := 90, b := 84, a := 255 }) c
  let c := checkItem "blend_straight_translucent_a"
    ((blendPixelSrcOverStraight srcP dstT).a == 191) c
  let c := checkItem "blend_no_alpha_squaring"
    ((blendPixel { r := 255, g := 0, b := 0, a := 128 } { r := 0, g := 0, b := 255, a := 0 } 128).a == 128) c
  let spanT := List.replicate simdFastSkipPixels (witnessDstColor, alphaTransparent)
  let spanO := List.replicate simdFastSkipPixels (witnessDstColor, alphaOpaque)
  let c := checkItem "simd16_skip_transparent"
    (fastSkipSpan witnessSrcColor spanT == List.replicate simdFastSkipPixels witnessDstColor) c
  let c := checkItem "simd16_skip_opaque"
    (fastSkipSpan witnessSrcColor spanO == List.replicate simdFastSkipPixels witnessSrcColor) c
  let c := checkItem "simd16_skip_eq_blend_transparent"
    (fastSkipSpan witnessSrcColor spanT == blendSpan witnessSrcColor spanT) c
  let c := checkItem "simd16_skip_eq_blend_opaque"
    (fastSkipSpan witnessSrcColor spanO == blendSpan witnessSrcColor spanO) c
  let c := checkItem "simd16_multispan_tail" checkMultiSpanSamples c
  let c := checkItem "blur_1d_impulse"
    (boxBlur3Pass 1 [0, 0, 255, 0, 0] == [37, 56, 65, 56, 37]) c
  let c := checkItem "blur_1d_energy_drift"
    ((boxBlur3Pass 1 [0, 0, 255, 0, 0]).sum == 251) c
  let c := checkItem "blur_1d_solid_42"
    (boxBlur3Pass 1 (List.replicate 8 42) == List.replicate 8 42) c
  let c := checkItem "blur_1d_solid_255"
    (boxBlur3Pass 2 (List.replicate 9 255) == List.replicate 9 255) c
  let c := checkItem "blur_1d_sliding_eq_direct"
    (boxBlurPass1DSliding 1 [0, 0, 255, 0, 0] == boxBlurPass1D 1 [0, 0, 255, 0, 0]) c
  let c := checkItem "blur_1d_sliding_eq_r2"
    (boxBlurPass1DSliding 2 [10, 200, 30, 240, 50, 100, 5] == boxBlurPass1D 2 [10, 200, 30, 240, 50, 100, 5]) c
  let g4 := List.replicate 4 (List.replicate 4 42)
  let c := checkItem "blur_2d_solid_42" (boxBlur3Pass2D 1 g4 == g4) c
  let gImp := [[0, 0, 0], [0, 255, 0], [0, 0, 0]]
  let c := checkItem "blur_2d_bounds_255"
    ((boxBlur3Pass2D 1 gImp).all (fun row => row.all (fun v => v ≤ 255))) c
  let fb0 : PixelFn := fun _ _ => { r := 10, g := 10, b := 10, a := 255 }
  let src0 : PixelFn := fun _ _ => { r := 250, g := 20, b := 30, a := 255 }
  let dirty : Rect := { x := 4, y := 4, w := 8, h := 8 }
  let c := checkItem "blit_inside" (blitClipped fb0 dirty src0 5 5 == src0 5 5) c
  let c := checkItem "blit_outside" (blitClipped fb0 dirty src0 1 1 == fb0 1 1) c
  let c := checkItem "blit_fb_clip_oob" (blitClippedFb fb0 { x := 0, y := 0, w := 200, h := 200 } src0 128 10 == fb0 128 10) c
  let d1 : Rect := { x := 0, y := 0, w := 4, h := 4 }
  let d2 : Rect := { x := 4, y := 0, w := 4, h := 4 }
  let c := checkItem "blit_disjoint_comm"
    (blitClipped (blitClipped fb0 d1 src0) d2 (fun _ _ => dstO) 4 1 ==
     blitClipped (blitClipped fb0 d2 (fun _ _ => dstO)) d1 src0 4 1) c
  let evilSurf : SurfaceLayout := { width := 4, height := 4, stride := 16, z := zHardwareOverlay, isOpaque := true, isTrustedSystem := false }
  let okSurf : SurfaceLayout := { width := 4, height := 4, stride := 32, z := 100, isOpaque := true, isTrustedSystem := false }
  let oobSurf : SurfaceLayout := { width := 129, height := 4, stride := 516, z := 100, isOpaque := true, isTrustedSystem := false }
  let c := checkItem "zerocopy_rejects_untrusted_z1100" (renderDirectZeroCopy fb0 src0 evilSurf 0 0 == fb0 0 0) c
  let c := checkItem "zerocopy_accepts_padded_stride" (canDirectZeroCopy okSurf == true) c
  let c := checkItem "composite_rejects_oob" (renderBlitComposite fb0 src0 oobSurf 0 0 == fb0 0 0) c
  let cap : Rect := { x := 48, y := 4, w := 32, h := 12 }
  let capCol : Rgba := { r := 0, g := 220, b := 90, a := 255 }
  let capBad : Rgba := { r := 0, g := 220, b := 90, a := 0 }
  let c := checkItem "privacy_capsule_active_no_bleed"
    (renderWithPrivacyCapsule src0 cap capCol true 60 8 == capCol) c
  let c := checkItem "privacy_capsule_outside_preserves"
    (renderWithPrivacyCapsule src0 cap capCol true 10 8 == src0 10 8) c
  let c := checkItem "privacy_capsule_z_rejects_elevated"
    ((renderWithPrivacyCapsuleZ src0 300 cap capCol true).isNone) c
  let c := checkItem "privacy_capsule_z_rejects_transparent"
    ((renderWithPrivacyCapsuleZ src0 100 cap capBad true).isNone) c
  let c := checkItem "layer_priority_strict"
    (layerPriority true zHardwareOverlay > layerPriority true zSystemHud &&
     layerPriority true zSystemHud > layerPriority true zSplitDivider &&
     layerPriority true zSplitDivider > layerPriority false 200) c
  let c := checkItem "png_magic_valid" (isValidPngMagic pngMagicHi pngMagicLo == true) c
  let c := checkItem "png_magic_reject_bad" (isValidPngMagic 0x89504E48 pngMagicLo == false) c
  let c := checkItem "png_header_valid" (isValidPngHeader pngMagicHi pngMagicLo 128 128 8 6 == true) c
  let c := checkItem "png_header_reject_oob" (isValidPngHeader pngMagicHi pngMagicLo 129 64 8 6 == false) c
  let c := checkItem "png_header_reject_depth" (isValidPngHeader pngMagicHi pngMagicLo 64 64 4 6 == false) c
  let sp1 := runSpringTrace springMaxSteps 0 0 oneQ16 false
  let sp2 := runSpringTrace springMaxSteps 0 0 (-oneQ16) false
  let spDz := runSpringTrace springMaxSteps 65534 0 65536 false
  let spDzN := runSpringTrace springMaxSteps (-65534) 0 (-65536) false
  let spInst := runSpringTrace 1 0 0 (maxPosQ16 + 1000) true
  let spRet := runMidFlightRetarget 6 springMaxSteps 0 0 oneQ16 0
  let spMax := runSpringTrace springMaxSteps maxPosQ16 maxVelQ16 (-maxPosQ16) false
  let spMin := runSpringTrace springMaxSteps (-maxPosQ16) (-maxVelQ16) maxPosQ16 false
  let c := checkItem "spring_0_to_oneQ16" (sp1.pos == oneQ16 && sp1.vel == 0 && sp1.settled && sp1.steps == 24) c
  let c := checkItem "spring_0_to_neg_oneQ16" (sp2.pos == -oneQ16 && sp2.vel == 0 && sp2.settled && sp2.steps == 24) c
  let c := checkItem "spring_deadzone_pos" (spDz.pos == 65536 && spDz.vel == 0 && spDz.settled && spDz.steps == 4) c
  let c := checkItem "spring_deadzone_neg" (spDzN.pos == -65536 && spDzN.vel == 0 && spDzN.settled && spDzN.steps == 4) c
  let c := checkItem "spring_deadzone_step" (stepSpringQ16 65535 0 65536 false == (65536, 1)) c
  let c := checkItem "spring_instant_clamp" (spInst.pos == maxPosQ16 && spInst.vel == 0 && spInst.settled) c
  let c := checkItem "spring_retarget_preserves_state" (spRet.2.1.pos == spRet.1.pos && spRet.2.1.vel == spRet.1.vel) c
  let c := checkItem "spring_retarget_settles" (spRet.2.2.pos == 0 && spRet.2.2.vel == 0 && spRet.2.2.settled && spRet.1.steps + spRet.2.2.steps == 31) c
  let c := checkItem "spring_retarget_checked_reject" ((runMidFlightRetargetChecked 10 5 0 0 oneQ16 0).isNone) c
  let c := checkItem "spring_extreme_pos_to_neg" (spMax.settled && spMax.pos == -maxPosQ16 && spMax.steps ≤ springMaxSteps) c
  let c := checkItem "spring_extreme_neg_to_pos" (spMin.settled && spMin.pos == maxPosQ16 && spMin.steps ≤ springMaxSteps) c
  let c := checkItem "spring_pot_upper_120" (springPotUpper 120 == 9) c
  let c := checkItem "back_commit_350" (decidePredictiveBack 350 0 3 == BackDecision.commit 2) c
  let c := checkItem "back_cancel_349" (decidePredictiveBack 349 0 3 == BackDecision.cancelOrRoot) c
  let c := checkItem "back_fling_600" (decidePredictiveBack 100 600 3 == BackDecision.commit 2) c
  let c := checkItem "back_veto_neg250" (decidePredictiveBack 900 (-250) 4 == BackDecision.cancel) c
  let c := checkItem "back_root_guard" (decidePredictiveBack 950 900 1 == BackDecision.cancelOrRoot) c
  let c := checkItem "back_strict_reject_0" ((decidePredictiveBackStrict 500 0 0).isNone) c
  let c := checkItem "back_strict_reject_1001" ((decidePredictiveBackStrict 1001 0 3).isNone) c
  let c := checkItem "back_strict_stay_root" (decidePredictiveBackStrict 950 900 1 == some BackDecisionStrict.stayRoot) c
  let c := checkItem "split_447_none" ((computeSplitPanes 447 220).isNone) c
  let c := checkItem "split_448_min" (computeSplitPanes 448 300 == some (220, 220)) c
  let c := checkItem "split_800_wanted" (computeSplitPanes 800 350 == some (350, 442)) c
  let c := checkItem "split_800_clamp_lo" (computeSplitPanes 800 50 == some (220, 572)) c
  let c := checkItem "split_800_clamp_hi" (computeSplitPanes 800 700 == some (572, 220)) c
  let ime1 := consumeImeInsetOnce 300 false
  let ime2 := consumeImeInsetOnce 300 ime1.2
  let ime3 := consumeImeInsetOnce 300 ime2.2
  let c := checkItem "ime_once_first" (ime1 == (300, true)) c
  let c := checkItem "ime_once_second" (ime2 == (0, true)) c
  let c := checkItem "ime_once_triple_sum" (ime1.1 + ime2.1 + ime3.1 == 300) c
  let c := checkItem "wcag_1791_white" (wcagPickBlackOrWhite 1791 == false) c
  let c := checkItem "wcag_1792_black" (wcagPickBlackOrWhite 1792 == true) c
  let c := checkItem "wcag_black_thresh_ok" (wcagContrastAaOk 0 1750 == true) c
  let c := checkItem "wcag_black_thresh_fail" (wcagContrastAaOk 0 1749 == false) c
  let c := checkItem "wcag_white_thresh_ok" (wcagContrastAaOk 10000 1833 == true) c
  let c := checkItem "wcag_white_thresh_fail" (wcagContrastAaOk 10000 1834 == false) c
  let c := checkItem "wcag_oob_reject" (wcagContrastAaOk 10001 0 == false) c
  let c := checkItem "tap_249_reject" (checkTapjackingDwell 249 false == false) c
  let c := checkItem "tap_250_accept" (checkTapjackingDwell 250 false == true) c
  let c := checkItem "tap_obscured_reject" (checkTapjackingDwell 500 true == false) c
  let c := checkItem "tap_strict_ok" (checkTapjackingStrict 250 0 false true == true) c
  let c := checkItem "tap_strict_synthetic_reject" (checkTapjackingStrict 500 0 true true == false) c
  let c := checkItem "ltpo_touch_120" (selectLtpoHz true true false true 0 == 120) c
  let c := checkItem "ltpo_unsettled_120" (selectLtpoHz false false false true 0 == 120) c
  let c := checkItem "ltpo_video_60" (selectLtpoHz false true true false 0 == 60) c
  let c := checkItem "ltpo_dirty_60" (selectLtpoHz false true false false 1 == 60) c
  let c := checkItem "ltpo_ambient_10" (selectLtpoHz false true false false 0 == 10) c
  let c := checkItem "ltpo_deep_idle_1" (selectLtpoHz false true false true 0 == 1) c
  let c := checkItem "ltpo_hyst_dwell_holds"
    ((ltpoStepHysteresis { currentHz := 120, dwellMs := 50 } false true false 1500 16).currentHz == 120) c
  let c := checkItem "ltpo_hyst_step_60"
    ((ltpoStepHysteresis { currentHz := 120, dwellMs := 100 } false true false 150 16).currentHz == 60) c
  let c := checkItem "ltpo_hyst_step_10"
    ((ltpoStepHysteresis { currentHz := 60, dwellMs := 100 } false true false 500 16).currentHz == 10) c
  let c := checkItem "ltpo_hyst_step_1"
    ((ltpoStepHysteresis { currentHz := 10, dwellMs := 100 } false true false 1500 16).currentHz == 1) c
  let c := checkItem "frame_budget_slice_eq" (canonical120HzSlice.totalUs == budget120HzUs) c
  let c := checkItem "widget_valid_tree" (auditWidgetTree [validWidgetA, validWidgetB] == true) c
  let c := checkItem "widget_reject_tiny" (auditWidgetNode { validWidgetA with wDp := 16 } == false) c
  let c := checkItem "widget_reject_contrast" (auditWidgetNode { validWidgetA with fgLum := 5000, bgLum := 5200 } == false) c
  let c := checkItem "widget_reject_z300" (auditWidgetNode { validWidgetA with zOrder := zSplitDivider } == false) c
  let c := checkItem "widget_reject_z1000" (auditWidgetNode { validWidgetA with zOrder := zSystemHud } == false) c
  let c := checkItem "widget_reject_depth17" (auditWidgetNode { validWidgetA with depth := 17 } == false) c
  let c := checkItem "widget_reject_node_ime2" (auditWidgetNode { validWidgetA with imeAppliedCount := 2 } == false) c
  let c := checkItem "widget_reject_tree_ime2"
    (auditWidgetTree [validWidgetA, { validWidgetB with imeAppliedCount := 1 }] == false) c
  let c := checkItem "widget_reject_dup_id"
    (auditWidgetTree [validWidgetA, { validWidgetB with id := 1 }] == false) c
  let c := checkItem "widget_reject_oob_lum" (auditWidgetNode { validWidgetA with fgLum := 10001 } == false) c
  let c := checkItem "fs1_cross_signer_no_clean_reject"
    ((installAppInStateA witnessState
      { appId := 101, signerHash := 0xCCCC, versionCode := 2, sigValid := true, isLocal := true, cleanData := false }).isNone) c
  let c := checkItem "fs1_cross_signer_clean_rotates"
    (match installAppInStateA witnessState
      { appId := 101, signerHash := 0xCCCC, versionCode := 2, sigValid := true, isLocal := true, cleanData := true } with
     | some s' =>
       s'.domainA.dataDirGen == 2 && s'.domainA.keySlotGen == 2 && s'.domainA.permEpoch == 2 &&
       s'.domainA.heapSlotEpoch == 11 && s'.domainA.heapMteTag == 6 && !s'.domainA.foreground &&
       s'.domainA.surfaceZ == 0 && s'.domainA.navDepth == 0 && s'.domainA.tcpRcvNxt == 0 &&
       !s'.hudPrivacyVisible && s'.domainB == witnessAppB
     | none => false) c
  let c := checkItem "fs1_same_signer_clean_wipes"
    (match installAppInStateA witnessState
      { appId := 101, signerHash := 0xAAAA, versionCode := 2, sigValid := true, isLocal := true, cleanData := true } with
     | some s' =>
       s'.domainA.heapSlotEpoch == 11 && s'.domainA.heapMteTag == 6 &&
       !s'.domainA.foreground && s'.domainA.surfaceZ == 0 && s'.domainA.tcpRcvNxt == 0
     | none => false) c
  let c := checkItem "fs1_same_signer_downgrade_reject"
    ((installAppInStateA witnessState
      { appId := 101, signerHash := 0xAAAA, versionCode := 0, sigValid := true, isLocal := true, cleanData := true }).isNone) c
  let c := checkItem "fs1_remote_install_reject"
    ((installAppInStateA witnessState
      { appId := 101, signerHash := 0xAAAA, versionCode := 2, sigValid := true, isLocal := false, cleanData := false }).isNone) c
  let c := checkItem "fs2_dex_div32_zero" (dexDivInt 42#32 0#32 == DivOutcome.throwExc excArithmetic) c
  let c := checkItem "fs2_dex_div32_intmin" (dexDivInt int32MinBits int32NegOneBits == DivOutcome.ok int32MinBits) c
  let c := checkItem "fs2_dex_rem32_intmin" (dexRemInt int32MinBits int32NegOneBits == DivOutcome.ok 0#32) c
  let c := checkItem "fs2_dex_div64_zero" (dexDivLong 42#64 0#64 == Div64Outcome.throwExc excArithmetic) c
  let c := checkItem "fs2_dex_div64_intmin" (dexDivLong int64MinBits int64NegOneBits == Div64Outcome.ok int64MinBits) c
  let c := checkItem "fs2_dex_rem64_intmin" (dexRemLong int64MinBits int64NegOneBits == Div64Outcome.ok 0#64) c
  let h0 : ObjHandle := { slot := 3, epoch := 10, mteTag := 5 }
  let liveGc : CardGcState := { young := { epoch := 10, mteTag := 5, occupied := true, marked := false, isOldGen := false }, oldCardDirty := true, oldRefActive := true }
  let staleGc : CardGcState := { young := { epoch := 10, mteTag := 5, occupied := true, marked := false, isOldGen := false }, oldCardDirty := false, oldRefActive := false }
  let c := checkItem "fs2_gc_live_survives_clears_dirty"
    (handleValid h0 (minorGcStep liveGc).young && !(minorGcStep liveGc).oldCardDirty) c
  let c := checkItem "fs2_gc_stale_reclaimed" (!handleValid h0 (minorGcStep staleGc).young) c
  let c := checkItem "fs2_reclaim_maxgen_reject"
    ((reclaimDomainSlot { witnessAppA with heapSlotEpoch := maxGen }).isNone) c
  let evilZState : FullStackState := { witnessState with domainA := { witnessAppA with surfaceZ := 1200, cameraLeaseActive := false } }
  let sIdle := leaveForegroundA witnessState
  let sFg : FullStackState := { sIdle with domainA := { sIdle.domainA with foreground := true } }
  let c := checkItem "fs3_cam_reject_elevated_z" ((grantCameraLeaseA evilZState).isNone) c
  let c := checkItem "fs3_cam_hud_lifecycle"
    (match grantCameraLeaseA sFg with
     | some sCam =>
       !sIdle.hudPrivacyVisible && sCam.hudPrivacyVisible && sCam.hudZ == zSystemHud &&
       (setHwOverlay sCam true).hudZ == zHardwareOverlay && !(leaveForegroundA sCam).hudPrivacyVisible
     | none => false) c
  let c := checkItem "fs3_domain_b_cam_preserves_a"
    (match grantCameraLeaseB { witnessState with domainB := { witnessAppB with foreground := true } } with
     | some sB => sB.domainA == witnessAppA && sB.hudPrivacyVisible
     | none => false) c
  let c := checkItem "fs4_torn_sb_b_recovers_and_heals"
    (match recoverFromCrash (simulateTornSuperblockB witnessState true) with
     | some sR =>
       sR.domainA.dataDirGen == 1 && sR.domainB.dataDirGen == 7 &&
       superblockValid sR.superblockA && superblockValid sR.superblockB
     | none => false) c
  let sbEqA : Superblock := { seq := 12, checksumValid := true, flushed := true, committedAppADataGen := 1, committedAppBDataGen := 7 }
  let sbEqB : Superblock := { seq := 12, checksumValid := true, flushed := true, committedAppADataGen := 2, committedAppBDataGen := 7 }
  let c := checkItem "fs4_conflicting_equal_seq_rejected"
    ((selectActiveSuperblock sbEqA sbEqB).isNone) c
  let oowRst : TcpSegment := { segSeq := 999, isRst := true }
  let inWinRst : TcpSegment := { segSeq := 1010, isRst := true }
  let exactRst : TcpSegment := { segSeq := 1000, isRst := true }
  let badFlags : TlsHandshakeFlags := { serverHelloDone := true, encryptedExtsDone := true, certValid := true, certVerifyValid := true, finishedValid := false }
  let okFlags : TlsHandshakeFlags := { serverHelloDone := true, encryptedExtsDone := true, certValid := true, certVerifyValid := true, finishedValid := true }
  let c := checkItem "fs5_rfc5961_oow_rst_drop" (processRstOnDomain witnessAppB oowRst == witnessAppB) c
  let c := checkItem "fs5_rfc5961_inwin_challenge_ack"
    ((processRstOnDomain witnessAppB inWinRst).challengeAckSent &&
     (processRstOnDomain witnessAppB inWinRst).tlsState == tlsStateConnected) c
  let c := checkItem "fs5_rfc5961_exact_rst_resets"
    ((processRstOnDomain witnessAppB exactRst).tlsState == 0) c
  let c := checkItem "fs5_tls_reject_incomplete_flags"
    ((advanceTlsToConnected { witnessAppB with tlsState := 0, tlsAuthOk := false } badFlags).isNone) c
  let c := checkItem "fs5_tls_reject_state_99"
    ((advanceTlsToConnected { witnessAppB with tlsState := 99, tlsAuthOk := false } okFlags).isNone) c
  let c := checkItem "fs5_tls_reject_disconnected_tcp"
    ((advanceTlsToConnected { witnessAppB with tlsState := 0, tlsAuthOk := false, tcpRcvNxt := 0 } okFlags).isNone) c
  let c := checkItem "fs5_tls_accept_valid_handshake"
    (match advanceTlsToConnected { witnessAppB with tlsState := 0, tlsAuthOk := false } okFlags with
     | some d' => d'.tlsState == tlsStateConnected && d'.tlsAuthOk
     | none => false) c
  let c := checkItem "fs5_tls_block_preauth_data"
    ((sendAppData { witnessAppB with tlsState := 5, tlsAuthOk := true } 64).isNone) c
  let sCrash := crashDomainA witnessState
  let sWipe := emergencyWipeDomainA witnessState
  let c := checkItem "fs6_crash_a_isolates_b_budget"
    (sCrash.domainA.surfaceZ == 0 && !sCrash.domainA.cameraLeaseActive &&
     sCrash.domainA.heapMteTag == 6 && !sCrash.hudPrivacyVisible &&
     sCrash.domainB == witnessAppB && sCrash.frameTimeUs ≤ budget120HzUs) c
  let c := checkItem "fs6_crash_b_isolates_a"
    ((crashDomainB witnessState).domainA == witnessAppA) c
  let c := checkItem "fs6_emergency_wipe_full"
    (sWipe.lockState == lockStateEmergencyWiped && sWipe.domainA.keyWordZeroed &&
     sWipe.domainA.surfaceZ == 0 && sWipe.domainA.navDepth == 0 &&
     sWipe.domainA.tcpRcvNxt == 0 && sWipe.domainB == witnessAppB) c
  let c := checkItem "cnsa2_scheme_accept" (isValidSchemeId cnsa2MlDsa87SchemeId == true) c
  let c := checkItem "cnsa2_reject_v2" (isValidSchemeId 0x7109871A#32 == false) c
  let c := checkItem "cnsa2_reject_v3" (isValidSchemeId 0xF05368C0#32 == false) c
  let c := checkItem "cnsa2_reject_ed25519" (isValidSchemeId 0x42524544#32 == false) c
  let unlHome : BraceUiTest.PhoneRuntimeController.RuntimeState :=
    { BraceUiTest.PhoneRuntimeController.initRuntimeState with
      lockState := .unlocked
      activeScreen := .homeLauncher }
  let subscreens : List BraceUiTest.PhoneRuntimeController.ActiveScreen :=
    [.systemSettings, .dialerEmergency, .cameraViewfinder, .clefPdfViewer, .localApkInstaller, .splitClefAndDialer]
  let allVis := subscreens.all (fun sc =>
    BraceUiTest.PhoneRuntimeController.bottomBackButtonVisible
      (BraceUiTest.PhoneRuntimeController.switchScreen unlHome sc))
  let allBack := subscreens.all (fun sc =>
    (BraceUiTest.PhoneRuntimeController.pressBottomNav
      (BraceUiTest.PhoneRuntimeController.switchScreen unlHome sc) .back .homeLauncher).activeScreen == .homeLauncher)
  let allHome := subscreens.all (fun sc =>
    (BraceUiTest.PhoneRuntimeController.pressBottomNav
      (BraceUiTest.PhoneRuntimeController.switchScreen unlHome sc) .home .systemSettings).activeScreen == .homeLauncher)
  let lockedNoNav :=
    BraceUiTest.PhoneRuntimeController.pressBottomNav BraceUiTest.PhoneRuntimeController.initRuntimeState .home .homeLauncher ==
      BraceUiTest.PhoneRuntimeController.initRuntimeState
  let ksSafe := BraceUiTest.PhoneRuntimeController.latchKillSwitch (BraceUiTest.PhoneRuntimeController.switchScreen unlHome .cameraViewfinder)
  let ksAfter := BraceUiTest.PhoneRuntimeController.pressBottomNav ksSafe .back .homeLauncher
  let c := checkItem "bnav_visible_all_6_subscreens" allVis c
  let c := checkItem "bnav_back_returns_home_all_6" allBack c
  let c := checkItem "bnav_home_returns_home_all_6" allHome c
  let c := checkItem "bnav_blocked_when_locked" lockedNoNav c
  let c := checkItem "bnav_preserves_kill_switch_and_clears_cam"
    (ksAfter.killSwitchLatched && !ksAfter.radioPowered && ksAfter.dmaDetached && !ksAfter.cameraActive && !ksAfter.hudVisible) c
  c

private def buildVectorsJson : String :=
  let srcP : Rgba := { r := 200, g := 100, b := 50, a := 128 }
  let dstO : Rgba := { r := 40, g := 80, b := 120, a := 255 }
  let dstT : Rgba := { r := 40, g := 80, b := 120, a := 128 }
  let bO := blendPixelSrcOverStraight srcP dstO
  let bT := blendPixelSrcOverStraight srcP dstT
  let imp := boxBlur3Pass 1 [0, 0, 255, 0, 0]
  let impStr := "[" ++ String.intercalate "," (imp.map toString) ++ "]"
  let sp1 := runSpringTrace springMaxSteps 0 0 oneQ16 false
  let spDz := runSpringTrace springMaxSteps 65534 0 65536 false
  let spRet := runMidFlightRetarget 6 springMaxSteps 0 0 oneQ16 0
  let sCrash := crashDomainA witnessState
  let sRec := recoverFromCrash (simulateTornSuperblockB witnessState true)
  let recB := match sRec with | some s => s.domainB.dataDirGen | none => 0
  let backStr := fun d =>
    match d with
    | BackDecision.cancel => "cancel"
    | BackDecision.commit n => s!"commit:{n}"
    | BackDecision.cancelOrRoot => "cancelOrRoot"
  let splitStr := fun o =>
    match o with
    | some (t, b) => s!"[{t},{b}]"
    | none => "null"
  let d255_65025 := div255Fast 65025
  let d255_65534 := div255Fast 65534
  let d255_65535 := div255Fast 65535
  let d255_naive := 65025 / 256
  let d255_bv16_65280 := (div255Bv16 65280#16).toNat
  let lbr := "{"
  let rbr := "}"
  let q := fun s => "\"" ++ s ++ "\""
  let kv := fun k v => q k ++ ":" ++ v
  let sp1Json := lbr ++ String.intercalate "," [kv "pos" (toString sp1.pos), kv "vel" (toString sp1.vel), kv "steps" (toString sp1.steps), kv "settled" (toString sp1.settled)] ++ rbr
  let spDzJson := lbr ++ String.intercalate "," [kv "pos" (toString spDz.pos), kv "vel" (toString spDz.vel), kv "steps" (toString spDz.steps), kv "settled" (toString spDz.settled)] ++ rbr
  let spRetJson := lbr ++ String.intercalate "," [kv "midPos" (toString spRet.1.pos), kv "midVel" (toString spRet.1.vel), kv "afterSteps" (toString spRet.2.2.steps), kv "settled" (toString spRet.2.2.settled)] ++ rbr
  let backJson := lbr ++ String.intercalate "," [kv "veto900" (q (backStr (decidePredictiveBack 900 (-250) 4))), kv "fling100" (q (backStr (decidePredictiveBack 100 600 3))), kv "root950" (q (backStr (decidePredictiveBack 950 900 1)))] ++ rbr
  let splitJson := lbr ++ String.intercalate "," [kv "h447" (splitStr (computeSplitPanes 447 220)), kv "h448" (splitStr (computeSplitPanes 448 300)), kv "h800_350" (splitStr (computeSplitPanes 800 350))] ++ rbr
  let wcagJson := lbr ++ String.intercalate "," [kv "bg1791_black" (toString (wcagPickBlackOrWhite 1791)), kv "bg1792_black" (toString (wcagPickBlackOrWhite 1792)), kv "black_1750" (toString (wcagContrastAaOk 0 1750)), kv "black_1749" (toString (wcagContrastAaOk 0 1749)), kv "white_1833" (toString (wcagContrastAaOk 10000 1833)), kv "white_1834" (toString (wcagContrastAaOk 10000 1834)), kv "oob_10001" (toString (wcagContrastAaOk 10001 0))] ++ rbr
  let tapJson := lbr ++ String.intercalate "," [kv "dwell249" (toString (checkTapjackingDwell 249 false)), kv "dwell250" (toString (checkTapjackingDwell 250 false)), kv "obscured500" (toString (checkTapjackingDwell 500 true))] ++ rbr
  let ltpoJson := lbr ++ String.intercalate "," [kv "touch" (toString (selectLtpoHz true true false true 0)), kv "video" (toString (selectLtpoHz false true true false 0)), kv "ambient" (toString (selectLtpoHz false true false false 0)), kv "deepIdle" (toString (selectLtpoHz false true false true 0))] ++ rbr
  let crossReject := (installAppInStateA witnessState { appId := 101, signerHash := 0xCCCC, versionCode := 2, sigValid := true, isLocal := true, cleanData := false }).isNone
  let fsJson := lbr ++ String.intercalate "," [kv "crashCostUs" (toString sCrash.frameTimeUs), kv "recoveredAppBGen" (toString recB), kv "crossSignerNoCleanRejected" (toString crossReject)] ++ rbr
  lbr ++ String.intercalate "," [
    kv "div255_65025" (toString d255_65025),
    kv "div255_65534" (toString d255_65534),
    kv "div255_65535" (toString d255_65535),
    kv "div255_naive_65025" (toString d255_naive),
    kv "div255_bv16_overflow_65280" (toString d255_bv16_65280),
    kv "blend_sample" (toString bO.r),
    kv "blend_channel_200_100_128" (toString (blendChannel 200 100 128)),
    kv "blend_opaque_dst" s!"[{bO.r},{bO.g},{bO.b},{bO.a}]",
    kv "blend_translucent_dst" s!"[{bT.r},{bT.g},{bT.b},{bT.a}]",
    kv "blur_solid" "42",
    kv "blur_impulse_r1" impStr,
    kv "blur_impulse_sum" (toString imp.sum),
    kv "spring_max_steps" (toString springMaxSteps),
    kv "spring_0_to_oneQ16" sp1Json,
    kv "spring_deadzone_pos" spDzJson,
    kv "spring_retarget" spRetJson,
    kv "back_commit" (toString backCommitProgress),
    kv "fling_vel" (toString flingVelThreshold),
    kv "cancel_vel" (toString backCancelVelThreshold),
    kv "predictive_back" backJson,
    kv "split_divider" (toString splitDividerDp),
    kv "split_min_pane" (toString splitMinPaneDp),
    kv "split_screen" splitJson,
    kv "min_touch_dp" (toString minTouchTargetDp),
    kv "min_dwell_ms" (toString minPromptDwellMs),
    kv "wcag_crossover" (toString wcagBwCrossover),
    kv "wcag" wcagJson,
    kv "tapjacking" tapJson,
    kv "ltpo" ltpoJson,
    kv "z_split_divider" (toString zSplitDivider),
    kv "z_system_hud" (toString zSystemHud),
    kv "z_hw_overlay" (toString zHardwareOverlay),
    kv "budget_120hz_us" (toString budget120HzUs),
    kv "exc_arithmetic" (toString excArithmetic),
    kv "tls_connected" (toString tlsStateConnected),
    kv "lock_emergency_wiped" (toString lockStateEmergencyWiped),
    kv "cnsa2_ml_dsa_87_scheme_id" (toString cnsa2MlDsa87SchemeId.toNat),
    kv "fullstack" fsJson
  ] ++ rbr

def main (args : List String) : IO UInt32 := do
  match args with
  | ["selftest"] =>
    let (passed, failed, errs) := runSelfTests
    IO.println s!"braceuioracle selftest: passed={passed} failed={failed}"
    for e in errs.reverse do
      IO.eprintln s!"FAIL: {e}"
    return if failed == 0 then 0 else 1
  | ["vectors"] =>
    IO.println buildVectorsJson
    return 0
  | _ =>
    IO.eprintln "usage: braceuioracle <selftest|vectors>"
    return 2
