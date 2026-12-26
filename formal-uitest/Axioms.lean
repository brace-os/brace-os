import Lean
import BraceUiTest

set_option autoImplicit false

open Lean Elab Command

run_elab do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Quot.sound, ``Classical.choice]
  let targetMods : List Name :=
    [`BraceUiTest.SimdPixelOracle, `BraceUiTest.UiTraceHarness, `BraceUiTest.FullStackIntegration, `BraceUiTest.PhoneRuntimeController]
  let minTheoremFloor : Nat := 624
  let mut theoremCount : Nat := 0
  let mut opaqueViolations : List Name := []
  let mut axiomViolations : List Name := []
  let mut disallowedAxioms : List (Name × Name) := []
  let modNames := env.header.moduleNames
  for (modName, modIdx) in modNames.toList.zipIdx do
    if targetMods.contains modName then
      let modData := env.header.moduleData[modIdx]!
      for cInfo in modData.constants do
        if !cInfo.name.isInternal then
          if cInfo.isUnsafe then
            opaqueViolations := cInfo.name :: opaqueViolations
          match cInfo with
          | ConstantInfo.opaqueInfo _ =>
            opaqueViolations := cInfo.name :: opaqueViolations
          | ConstantInfo.axiomInfo _ =>
            axiomViolations := cInfo.name :: axiomViolations
          | ConstantInfo.thmInfo _ =>
            if !isPrivateName cInfo.name then
              theoremCount := theoremCount + 1
            let axs ← collectAxioms cInfo.name
            for ax in axs do
              if !allowed.contains ax then
                disallowedAxioms := (cInfo.name, ax) :: disallowedAxioms
          | _ =>
            let axs ← collectAxioms cInfo.name
            for ax in axs do
              if !allowed.contains ax then
                disallowedAxioms := (cInfo.name, ax) :: disallowedAxioms
  if !opaqueViolations.isEmpty then
    throwError s!"opaque violations in BraceUiTest: {opaqueViolations}"
  if !axiomViolations.isEmpty then
    throwError s!"axiom violations in BraceUiTest: {axiomViolations}"
  if !disallowedAxioms.isEmpty then
    throwError s!"disallowed axioms in BraceUiTest: {disallowedAxioms}"
  if theoremCount < minTheoremFloor then
    throwError s!"theorem count {theoremCount} below floor {minTheoremFloor}"
  logInfo m!"Axioms OK: theorems={theoremCount} opaque=0 axiom=0 allowed=[propext, Quot.sound, Classical.choice]"
