import Arm64.Decode
import Arm64.Step
import Arm64.System
import BraceKernel.FramePtCap

set_option autoImplicit false

namespace BraceKernel

inductive BootRelocKind where
  | adrPrelPgHi21
  | addAbsLo12Nc
  | call26
  | abs64
  deriving DecidableEq, Repr

inductive BootSymbol where
  | textBoot
  | stackTop
  | ptPoolStart
  | ptPoolEnd
  | rxStart
  | rxEnd
  | roStart
  | roEnd
  | rwStart
  | rwEnd
  | stackGuard
  | secStackGuard1
  | el0CodeStart
  | kernelEntry
  | vectorsBase
  | percpu0Base
  | percpu0End
  | bssStart
  | bssEnd
  | el1TrapDispatch
  deriving DecidableEq, Repr

structure BootSymbolLayout where
  textBoot : BitVec 64
  stackTop : BitVec 64
  ptPoolStart : BitVec 64
  ptPoolEnd : BitVec 64
  rxStart : BitVec 64
  rxEnd : BitVec 64
  roStart : BitVec 64
  roEnd : BitVec 64
  rwStart : BitVec 64
  rwEnd : BitVec 64
  stackGuard : BitVec 64
  secStackGuard1 : BitVec 64
  el0CodeStart : BitVec 64
  kernelEntry : BitVec 64
  vectorsBase : BitVec 64
  percpu0Base : BitVec 64
  percpu0End : BitVec 64
  bssStart : BitVec 64
  bssEnd : BitVec 64
  el1TrapDispatch : BitVec 64
  deriving DecidableEq, Repr

def resolveBootSymbol (lay : BootSymbolLayout) : BootSymbol → BitVec 64
  | .textBoot => lay.textBoot
  | .stackTop => lay.stackTop
  | .ptPoolStart => lay.ptPoolStart
  | .ptPoolEnd => lay.ptPoolEnd
  | .rxStart => lay.rxStart
  | .rxEnd => lay.rxEnd
  | .roStart => lay.roStart
  | .roEnd => lay.roEnd
  | .rwStart => lay.rwStart
  | .rwEnd => lay.rwEnd
  | .stackGuard => lay.stackGuard
  | .secStackGuard1 => lay.secStackGuard1
  | .el0CodeStart => lay.el0CodeStart
  | .kernelEntry => lay.kernelEntry
  | .vectorsBase => lay.vectorsBase
  | .percpu0Base => lay.percpu0Base
  | .percpu0End => lay.percpu0End
  | .bssStart => lay.bssStart
  | .bssEnd => lay.bssEnd
  | .el1TrapDispatch => lay.el1TrapDispatch

structure BootRelocEntry where
  offset : Nat
  kind : BootRelocKind
  symbol : BootSymbol
  addend : Nat
  deriving DecidableEq, Repr

def applyAdrPrelPgHi21 (w : BitVec 32) (pc sym : BitVec 64) : BitVec 32 :=
  let pageDelta := (sym &&& ~~~0xfff#64) - (pc &&& ~~~0xfff#64)
  let imm21 := BitVec.extractLsb' 12 21 pageDelta
  let immlo := BitVec.zeroExtend 32 (BitVec.extractLsb' 0 2 imm21)
  let immhi := BitVec.zeroExtend 32 (BitVec.extractLsb' 2 19 imm21)
  (w &&& 0x9f00001f#32) ||| (immlo <<< 29) ||| (immhi <<< 5)

def applyAddAbsLo12Nc (w : BitVec 32) (sym : BitVec 64) : BitVec 32 :=
  let imm12 := BitVec.zeroExtend 32 (sym &&& 0xfff#64)
  (w &&& 0xffc003ff#32) ||| (imm12 <<< 10)

def applyCall26 (w : BitVec 32) (pc sym : BitVec 64) : BitVec 32 :=
  let imm26 := BitVec.zeroExtend 32 (BitVec.extractLsb' 2 26 (sym - pc))
  (w &&& 0xfc000000#32) ||| imm26

def applyAdr (rd : BitVec 5) (pc sym : BitVec 64) : BitVec 32 :=
  let imm21 := BitVec.extractLsb' 0 21 (sym - pc)
  let immlo := BitVec.zeroExtend 32 (BitVec.extractLsb' 0 2 imm21)
  let immhi := BitVec.zeroExtend 32 (BitVec.extractLsb' 2 19 imm21)
  0x10000000#32 ||| (immlo <<< 29) ||| (immhi <<< 5) ||| BitVec.zeroExtend 32 rd

def inAdrRange (pc sym : BitVec 64) : Bool :=
  let d := sym - pc
  if d.getLsbD 63 then
    d ≥ 0xfffffffffff00000#64
  else
    d < 0x0000000000100000#64

def applyRelocWord (lay : BootSymbolLayout) (baseVa : BitVec 64) (r : BootRelocEntry) (w : BitVec 32) : BitVec 32 :=
  let pc := baseVa + BitVec.ofNat 64 r.offset
  let sym := resolveBootSymbol lay r.symbol + BitVec.ofNat 64 r.addend
  match r.kind with
  | .adrPrelPgHi21 => applyAdrPrelPgHi21 w pc sym
  | .addAbsLo12Nc => applyAddAbsLo12Nc w sym
  | .call26 => applyCall26 w pc sym
  | .abs64 => w

def applyRelocsUnrelaxedAt (lay : BootSymbolLayout) (baseVa : BitVec 64) (startIdx : Nat) :
    List BootRelocEntry → List (BitVec 32) → List (BitVec 32)
  | [], words => words
  | r :: rs, words =>
    let wi := r.offset / 4
    let words' :=
      if startIdx ≤ wi ∧ wi < startIdx + words.length then
        let localIdx := wi - startIdx
        match words[localIdx]? with
        | some w => words.set localIdx (applyRelocWord lay baseVa r w)
        | none => words
      else words
    applyRelocsUnrelaxedAt lay baseVa startIdx rs words'

def applyRelocsRelaxedAt (lay : BootSymbolLayout) (baseVa : BitVec 64) (startIdx : Nat) :
    List BootRelocEntry → List (BitVec 32) → List (BitVec 32)
  | [], words => words
  | [r], words =>
    let wi := r.offset / 4
    if startIdx ≤ wi ∧ wi < startIdx + words.length then
      let localIdx := wi - startIdx
      match words[localIdx]? with
      | some w => words.set localIdx (applyRelocWord lay baseVa r w)
      | none => words
    else words
  | r1 :: r2 :: rs, words =>
    let sym1 := resolveBootSymbol lay r1.symbol + BitVec.ofNat 64 r1.addend
    let pc2 := baseVa + BitVec.ofNat 64 r2.offset
    if r1.kind == .adrPrelPgHi21 && r2.kind == .addAbsLo12Nc &&
        r2.offset == r1.offset + 4 && r1.symbol == r2.symbol &&
        r1.addend == r2.addend && inAdrRange pc2 sym1 then
      let wi := r1.offset / 4
      let words' :=
        if startIdx ≤ wi ∧ wi + 1 < startIdx + words.length then
          let localIdx := wi - startIdx
          match words[localIdx]?, words[localIdx + 1]? with
          | some w1, some w2 =>
            let isAdrp := (w1 &&& 0x9f000000#32) == 0x90000000#32
            let isAdd := (w2 &&& 0xff800000#32) == 0x91000000#32
            let rd1 := BitVec.extractLsb' 0 5 w1
            let rn2 := BitVec.extractLsb' 5 5 w2
            if isAdrp && isAdd && rd1 == rn2 then
              (words.set localIdx 0xd503201f#32).set (localIdx + 1) (applyAdr rd1 pc2 sym1)
            else
              (words.set localIdx (applyRelocWord lay baseVa r1 w1)).set (localIdx + 1) (applyRelocWord lay baseVa r2 w2)
          | _, _ => words
        else words
      applyRelocsRelaxedAt lay baseVa startIdx rs words'
    else
      let wi := r1.offset / 4
      let words' :=
        if startIdx ≤ wi ∧ wi < startIdx + words.length then
          let localIdx := wi - startIdx
          match words[localIdx]? with
          | some w => words.set localIdx (applyRelocWord lay baseVa r1 w)
          | none => words
        else words
      applyRelocsRelaxedAt lay baseVa startIdx (r2 :: rs) words'

def bootTmplChunk_0 : List (BitVec 32) := [
  0xaa0003f3#32, 0xd53800a2#32, 0xb2405fe3#32, 0xf2c01fe3#32, 0x8a030042#32, 0xb50022e2#32, 0xd5384254#32, 0xd342fe94#32,
  0xf1000e9f#32, 0x540000c0#32, 0xf1000a9f#32, 0x540003e0#32, 0xf100069f#32, 0x54000780#32, 0x1400010e#32, 0xd51e115f#32
]
def bootTmplChunk_1 : List (BitVec 32) := [
  0xd51e133f#32, 0xd5380402#32, 0xd3482c42#32, 0xb4000122#32, 0xd280a622#32, 0xd51e1102#32, 0x10000282#32, 0xd51e4022#32,
  0xd2807922#32, 0xd51e4002#32, 0xd5033fdf#32, 0xd69f03e0#32, 0xd2808622#32, 0xd51e1102#32, 0xd2810002#32, 0xf2a60a02#32
]
def bootTmplChunk_2 : List (BitVec 32) := [
  0xd5181002#32, 0x90000002#32, 0x91000042#32, 0xd51c4102#32, 0x100004a2#32, 0xd51e4022#32, 0xd28078a2#32, 0xd51e4002#32,
  0xd5033fdf#32, 0xd69f03e0#32, 0xd2b00002#32, 0xd51c1102#32, 0xd51c117f#32, 0xd51c113f#32, 0xd2800062#32, 0xd51ce102#32
]
def bootTmplChunk_3 : List (BitVec 32) := [
  0xd51ce07f#32, 0xd51c115f#32, 0xd53800a2#32, 0xd51c00a2#32, 0xd5380002#32, 0xd51c0002#32, 0xd5380402#32, 0xd3586c42#32,
  0xb40000a2#32, 0xd53cc9a2#32, 0xb2400042#32, 0xb27d0042#32, 0xd51cc9a2#32, 0xd2810002#32, 0xf2a60a02#32, 0xd5181002#32
]
def bootTmplChunk_4 : List (BitVec 32) := [
  0x90000002#32, 0x91000042#32, 0xd51c4102#32, 0x100000c2#32, 0xd51c4022#32, 0xd28078a2#32, 0xd51c4002#32, 0xd5033fdf#32,
  0xd69f03e0#32, 0xd5034fdf#32, 0xd5380702#32, 0xd35c7c43#32, 0xf100047f#32, 0x540019e8#32, 0xd5381042#32, 0xd2a06663#32
]
def bootTmplChunk_5 : List (BitVec 32) := [
  0x8a230042#32, 0xd5181042#32, 0xd5033fdf#32, 0x90000002#32, 0x91000042#32, 0x9100005f#32, 0x9000000a#32, 0x9100014a#32,
  0x9000000b#32, 0x9100016b#32, 0xeb0b015f#32, 0x54000062#32, 0xa8817d5f#32, 0x17fffffd#32, 0x9000000a#32, 0x9100014a#32
]
def bootTmplChunk_6 : List (BitVec 32) := [
  0x9140054b#32, 0x9140094c#32, 0x91400d4d#32, 0x9140114e#32, 0x9140154f#32, 0x91401950#32, 0xb2400562#32, 0xf9000142#32,
  0xb24005c2#32, 0xf9000162#32, 0xb24005e2#32, 0xf9000562#32, 0xb24005a2#32, 0xf9040182#32, 0xb24005c2#32, 0xf90001a2#32
]
def bootTmplChunk_7 : List (BitVec 32) := [
  0xb24005e2#32, 0xf90005a2#32, 0xb4000173#32, 0xd35efe62#32, 0xf100085f#32, 0x54000103#32, 0xf108005f#32, 0x540000c2#32,
  0xd3628443#32, 0xd280e024#32, 0xf2e00c04#32, 0xaa040063#32, 0xf82279a3#32, 0xd2a10003#32, 0xd2808124#32, 0xf2e00c04#32
]
def bootTmplChunk_8 : List (BitVec 32) := [
  0xd2800805#32, 0xaa040066#32, 0xf82579c6#32, 0x91480063#32, 0x910004a5#32, 0xf10200bf#32, 0x54ffff63#32, 0xb2400602#32,
  0xf90001e2#32, 0xd2a80403#32, 0xd280e024#32, 0xf2e00c04#32, 0xd2800025#32, 0xaa040066#32, 0xf82579e6#32, 0x91480063#32
]
def bootTmplChunk_9 : List (BitVec 32) := [
  0x910004a5#32, 0xf10800bf#32, 0x54ffff63#32, 0x90000015#32, 0x910002b5#32, 0x90000016#32, 0x910002d6#32, 0x90000017#32,
  0x910002f7#32, 0x90000018#32, 0x91000318#32, 0x90000019#32, 0x91000339#32, 0x9000001a#32, 0x9100035a#32
]
def bootTmplChunk_10 : List (BitVec 32) := [
  0x90000007#32, 0x910000e7#32, 0x90000008#32, 0x91000108#32, 0x90000009#32, 0x91000129#32, 0x90000011#32, 0x91000231#32,
  0x90000012#32, 0x91000252#32, 0xd280f07b#32, 0xf2e0081b#32, 0xd280f07c#32, 0xf2e00c1c#32, 0xd280e07d#32, 0xf2e00c1d#32,
  0xd355fea3#32
]
def bootTmplChunk_11 : List (BitVec 32) := [
  0xd36ba863#32, 0xd2800005#32, 0xd2800004#32, 0xeb15007f#32, 0x54000062#32, 0xaa1c03e4#32, 0x1400001f#32, 0xeb16007f#32,
  0x54000082#32, 0xeb12007f#32, 0x9a9b0384#32, 0x1400001a#32, 0xeb17007f#32, 0x54000303#32, 0xeb18007f#32, 0x54000062#32
]
def bootTmplChunk_12 : List (BitVec 32) := [
  0xaa1c03e4#32, 0x14000014#32, 0xeb19007f#32, 0x54000243#32, 0xeb1a007f#32, 0x54000202#32, 0xeb07007f#32, 0x540000a3#32,
  0xeb08007f#32, 0x54000062#32, 0xaa1c03e4#32, 0x1400000a#32, 0xeb09007f#32, 0x54000100#32, 0xcb110066#32, 0xb40000c6#32
]
def bootTmplChunk_13 : List (BitVec 32) := [
  0xf14014df#32, 0x54000080#32, 0xf14028df#32, 0x54000040#32, 0xaa1d03e4#32, 0xb4000084#32, 0xaa040066#32, 0xf8257a06#32,
  0x14000002#32, 0xf8257a1f#32, 0x91400463#32, 0x910004a5#32, 0xf10800bf#32, 0x54fffaa3#32, 0xd2889fe2#32, 0xd518a202#32
]
def bootTmplChunk_14 : List (BitVec 32) := [
  0xd5380702#32, 0x92400c42#32, 0xf100145f#32, 0x54000049#32, 0xd28000a2#32, 0xd286a203#32, 0xf2b6a203#32, 0xaa028063#32,
  0xd5182043#32, 0xd518200a#32, 0xd518202c#32, 0xd508751f#32, 0xd5033a9f#32, 0xd508831f#32, 0xd5033b9f#32, 0xd5033fdf#32
]
def bootTmplChunk_15 : List (BitVec 32) := [
  0xd2810002#32, 0xf2a60a02#32, 0xd5380723#32, 0xd3545c63#32, 0xb5000043#32, 0xb2690042#32, 0xd28203a3#32, 0xf2a00103#32,
  0xaa030042#32, 0xd5181002#32, 0xd5033fdf#32, 0x58000462#32, 0xd61f0040#32, 0xd5382042#32, 0xb2790042#32, 0xd5182042#32
]
def bootTmplChunk_16 : List (BitVec 32) := [
  0xd5033fdf#32, 0xd518201f#32, 0xd5033fdf#32, 0xd508831f#32, 0xd5033b9f#32, 0xd5033fdf#32, 0x58000342#32, 0xd518c002#32,
  0xd5033fdf#32, 0x58000322#32, 0x58000343#32, 0xeb03005f#32, 0x54000062#32, 0xa8817c5f#32, 0x17fffffd#32, 0x58000262#32
]
def bootTmplChunk_17 : List (BitVec 32) := [
  0xd518d082#32, 0x580002a2#32, 0x580002c3#32, 0xeb03005f#32, 0x54000062#32, 0xa8817c5f#32, 0x17fffffd#32, 0x58000262#32,
  0x9100005f#32, 0xaa1303e0#32, 0xaa1403e1#32, 0x94000000#32, 0xd503207f#32, 0x17ffffff#32
]

def bootLinkedChunk_0 : List (BitVec 32) := [
  0xaa0003f3#32, 0xd53800a2#32, 0xb2405fe3#32, 0xf2c01fe3#32, 0x8a030042#32, 0xb50022e2#32, 0xd5384254#32, 0xd342fe94#32,
  0xf1000e9f#32, 0x540000c0#32, 0xf1000a9f#32, 0x540003e0#32, 0xf100069f#32, 0x54000780#32, 0x1400010e#32, 0xd51e115f#32
]
def bootLinkedChunk_1 : List (BitVec 32) := [
  0xd51e133f#32, 0xd5380402#32, 0xd3482c42#32, 0xb4000122#32, 0xd280a622#32, 0xd51e1102#32, 0x10000282#32, 0xd51e4022#32,
  0xd2807922#32, 0xd51e4002#32, 0xd5033fdf#32, 0xd69f03e0#32, 0xd2808622#32, 0xd51e1102#32, 0xd2810002#32, 0xf2a60a02#32
]
def bootLinkedChunk_2 : List (BitVec 32) := [
  0xd5181002#32, 0xd503201f#32, 0x1013fbc2#32, 0xd51c4102#32, 0x100004a2#32, 0xd51e4022#32, 0xd28078a2#32, 0xd51e4002#32,
  0xd5033fdf#32, 0xd69f03e0#32, 0xd2b00002#32, 0xd51c1102#32, 0xd51c117f#32, 0xd51c113f#32, 0xd2800062#32, 0xd51ce102#32
]
def bootLinkedChunk_3 : List (BitVec 32) := [
  0xd51ce07f#32, 0xd51c115f#32, 0xd53800a2#32, 0xd51c00a2#32, 0xd5380002#32, 0xd51c0002#32, 0xd5380402#32, 0xd3586c42#32,
  0xb40000a2#32, 0xd53cc9a2#32, 0xb2400042#32, 0xb27d0042#32, 0xd51cc9a2#32, 0xd2810002#32, 0xf2a60a02#32, 0xd5181002#32
]
def bootLinkedChunk_4 : List (BitVec 32) := [
  0xd503201f#32, 0x1013f7e2#32, 0xd51c4102#32, 0x100000c2#32, 0xd51c4022#32, 0xd28078a2#32, 0xd51c4002#32, 0xd5033fdf#32,
  0xd69f03e0#32, 0xd5034fdf#32, 0xd5380702#32, 0xd35c7c43#32, 0xf100047f#32, 0x540019e8#32, 0xd5381042#32, 0xd2a06663#32
]
def bootLinkedChunk_5 : List (BitVec 32) := [
  0x8a230042#32, 0xd5181042#32, 0xd5033fdf#32, 0xd503201f#32, 0x1013f582#32, 0x9100005f#32, 0xd503201f#32, 0x1002f52a#32,
  0xd503201f#32, 0x100af4eb#32, 0xeb0b015f#32, 0x54000062#32, 0xa8817d5f#32, 0x17fffffd#32, 0xd503201f#32, 0x1002f42a#32
]
def bootLinkedChunk_6 : List (BitVec 32) := [
  0x9140054b#32, 0x9140094c#32, 0x91400d4d#32, 0x9140114e#32, 0x9140154f#32, 0x91401950#32, 0xb2400562#32, 0xf9000142#32,
  0xb24005c2#32, 0xf9000162#32, 0xb24005e2#32, 0xf9000562#32, 0xb24005a2#32, 0xf9040182#32, 0xb24005c2#32, 0xf90001a2#32
]
def bootLinkedChunk_7 : List (BitVec 32) := [
  0xb24005e2#32, 0xf90005a2#32, 0xb4000173#32, 0xd35efe62#32, 0xf100085f#32, 0x54000103#32, 0xf108005f#32, 0x540000c2#32,
  0xd3628443#32, 0xd280e024#32, 0xf2e00c04#32, 0xaa040063#32, 0xf82279a3#32, 0xd2a10003#32, 0xd2808124#32, 0xf2e00c04#32
]
def bootLinkedChunk_8 : List (BitVec 32) := [
  0xd2800805#32, 0xaa040066#32, 0xf82579c6#32, 0x91480063#32, 0x910004a5#32, 0xf10200bf#32, 0x54ffff63#32, 0xb2400602#32,
  0xf90001e2#32, 0xd2a80403#32, 0xd280e024#32, 0xf2e00c04#32, 0xd2800025#32, 0xaa040066#32, 0xf82579e6#32, 0x91480063#32
]
def bootLinkedChunk_9 : List (BitVec 32) := [
  0x910004a5#32, 0xf10800bf#32, 0x54ffff63#32, 0xd503201f#32, 0x10ffed95#32, 0xd503201f#32, 0x1001ed56#32, 0xd503201f#32,
  0x1001ed17#32, 0xd503201f#32, 0x10026cd8#32, 0xd503201f#32, 0x10026c99#32, 0xd503201f#32, 0x101f6c5a#32
]
def bootLinkedChunk_10 : List (BitVec 32) := [
  0xd503201f#32, 0x1002ec07#32, 0xd503201f#32, 0x100aebc8#32, 0xd503201f#32, 0x100b6b89#32, 0xd503201f#32, 0x1017eb51#32,
  0xd503201f#32, 0x1000eb12#32, 0xd280f07b#32, 0xf2e0081b#32, 0xd280f07c#32, 0xf2e00c1c#32, 0xd280e07d#32, 0xf2e00c1d#32,
  0xd355fea3#32
]
def bootLinkedChunk_11 : List (BitVec 32) := [
  0xd36ba863#32, 0xd2800005#32, 0xd2800004#32, 0xeb15007f#32, 0x54000062#32, 0xaa1c03e4#32, 0x1400001f#32, 0xeb16007f#32,
  0x54000082#32, 0xeb12007f#32, 0x9a9b0384#32, 0x1400001a#32, 0xeb17007f#32, 0x54000303#32, 0xeb18007f#32, 0x54000062#32
]
def bootLinkedChunk_12 : List (BitVec 32) := [
  0xaa1c03e4#32, 0x14000014#32, 0xeb19007f#32, 0x54000243#32, 0xeb1a007f#32, 0x54000202#32, 0xeb07007f#32, 0x540000a3#32,
  0xeb08007f#32, 0x54000062#32, 0xaa1c03e4#32, 0x1400000a#32, 0xeb09007f#32, 0x54000100#32, 0xcb110066#32, 0xb40000c6#32
]
def bootLinkedChunk_13 : List (BitVec 32) := [
  0xf14014df#32, 0x54000080#32, 0xf14028df#32, 0x54000040#32, 0xaa1d03e4#32, 0xb4000084#32, 0xaa040066#32, 0xf8257a06#32,
  0x14000002#32, 0xf8257a1f#32, 0x91400463#32, 0x910004a5#32, 0xf10800bf#32, 0x54fffaa3#32, 0xd2889fe2#32, 0xd518a202#32
]
def bootLinkedChunk_14 : List (BitVec 32) := [
  0xd5380702#32, 0x92400c42#32, 0xf100145f#32, 0x54000049#32, 0xd28000a2#32, 0xd286a203#32, 0xf2b6a203#32, 0xaa028063#32,
  0xd5182043#32, 0xd518200a#32, 0xd518202c#32, 0xd508751f#32, 0xd5033a9f#32, 0xd508831f#32, 0xd5033b9f#32, 0xd5033fdf#32
]
def bootLinkedChunk_15 : List (BitVec 32) := [
  0xd2810002#32, 0xf2a60a02#32, 0xd5380723#32, 0xd3545c63#32, 0xb5000043#32, 0xb2690042#32, 0xd28203a3#32, 0xf2a00103#32,
  0xaa030042#32, 0xd5181002#32, 0xd5033fdf#32, 0x58000462#32, 0xd61f0040#32, 0xd5382042#32, 0xb2790042#32, 0xd5182042#32
]
def bootLinkedChunk_16 : List (BitVec 32) := [
  0xd5033fdf#32, 0xd518201f#32, 0xd5033fdf#32, 0xd508831f#32, 0xd5033b9f#32, 0xd5033fdf#32, 0x58000342#32, 0xd518c002#32,
  0xd5033fdf#32, 0x58000322#32, 0x58000343#32, 0xeb03005f#32, 0x54000062#32, 0xa8817c5f#32, 0x17fffffd#32, 0x58000262#32
]
def bootLinkedChunk_17 : List (BitVec 32) := [
  0xd518d082#32, 0x580002a2#32, 0x580002c3#32, 0xeb03005f#32, 0x54000062#32, 0xa8817c5f#32, 0x17fffffd#32, 0x58000262#32,
  0x9100005f#32, 0xaa1303e0#32, 0xaa1403e1#32, 0x94000cf3#32, 0xd503207f#32, 0x17ffffff#32
]

def vecSlotTmpl_0 : List (BitVec 32) := [
  0xd104c3ff#32, 0xa90007e0#32, 0xd2800001#32, 0x140001fd#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32,
  0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32,
  0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32,
  0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32
]
def vecSlotTmpl_1 : List (BitVec 32) := [
  0xd104c3ff#32, 0xa90007e0#32, 0xd2800021#32, 0x140001dd#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32,
  0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32,
  0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32,
  0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32
]
def vecSlotTmpl_2 : List (BitVec 32) := [
  0xd104c3ff#32, 0xa90007e0#32, 0xd2800041#32, 0x140001bd#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32,
  0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32,
  0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32,
  0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32
]
def vecSlotTmpl_3 : List (BitVec 32) := [
  0xd104c3ff#32, 0xa90007e0#32, 0xd2800061#32, 0x1400019d#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32,
  0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32,
  0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32,
  0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32
]
def vecSlotTmpl_4 : List (BitVec 32) := [
  0xd104c3ff#32, 0xa90007e0#32, 0xd2800081#32, 0x1400017d#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32,
  0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32,
  0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32,
  0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32
]
def vecSlotTmpl_5 : List (BitVec 32) := [
  0xd104c3ff#32, 0xa90007e0#32, 0xd28000a1#32, 0x1400015d#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32,
  0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32,
  0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32,
  0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32
]
def vecSlotTmpl_6 : List (BitVec 32) := [
  0xd104c3ff#32, 0xa90007e0#32, 0xd28000c1#32, 0x1400013d#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32,
  0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32,
  0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32,
  0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32
]
def vecSlotTmpl_7 : List (BitVec 32) := [
  0xd104c3ff#32, 0xa90007e0#32, 0xd28000e1#32, 0x1400011d#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32,
  0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32,
  0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32,
  0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32
]
def vecSlotTmpl_8 : List (BitVec 32) := [
  0xd104c3ff#32, 0xa90007e0#32, 0xd2800101#32, 0x140000fd#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32,
  0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32,
  0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32,
  0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32
]
def vecSlotTmpl_9 : List (BitVec 32) := [
  0xd104c3ff#32, 0xa90007e0#32, 0xd2800121#32, 0x140000dd#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32,
  0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32,
  0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32,
  0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32
]
def vecSlotTmpl_10 : List (BitVec 32) := [
  0xd104c3ff#32, 0xa90007e0#32, 0xd2800141#32, 0x140000bd#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32,
  0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32,
  0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32,
  0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32
]
def vecSlotTmpl_11 : List (BitVec 32) := [
  0xd104c3ff#32, 0xa90007e0#32, 0xd2800161#32, 0x1400009d#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32,
  0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32,
  0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32,
  0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32
]
def vecSlotTmpl_12 : List (BitVec 32) := [
  0xd104c3ff#32, 0xa90007e0#32, 0xd2800181#32, 0x1400007d#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32,
  0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32,
  0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32,
  0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32
]
def vecSlotTmpl_13 : List (BitVec 32) := [
  0xd104c3ff#32, 0xa90007e0#32, 0xd28001a1#32, 0x1400005d#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32,
  0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32,
  0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32,
  0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32
]
def vecSlotTmpl_14 : List (BitVec 32) := [
  0xd104c3ff#32, 0xa90007e0#32, 0xd28001c1#32, 0x1400003d#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32,
  0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32,
  0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32,
  0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32
]
def vecSlotTmpl_15 : List (BitVec 32) := [
  0xd104c3ff#32, 0xa90007e0#32, 0xd28001e1#32, 0x1400001d#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32,
  0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32,
  0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32,
  0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32
]

def vecCommonTmpl_0 : List (BitVec 32) := [
  0xa9010fe2#32, 0xa90217e4#32, 0xa9031fe6#32, 0xa90427e8#32, 0xa9052fea#32, 0xa90637ec#32, 0xa9073fee#32, 0xa90847f0#32,
  0xa9094ff2#32, 0xa90a57f4#32, 0xa90b5ff6#32, 0xa90c67f8#32, 0xa90d6ffa#32, 0xa90e77fc#32, 0xd5384102#32, 0xa90f0bfe#32
]
def vecCommonTmpl_1 : List (BitVec 32) := [
  0xd5384022#32, 0xd5384003#32, 0xa9100fe2#32, 0xd5385202#32, 0xd5386003#32, 0xa9110fe2#32, 0xd53bd042#32, 0xa9127fe2#32,
  0x910003e0#32, 0x94000000#32, 0xf94093e2#32, 0xd51bd042#32, 0xa9500fe2#32, 0xd5184022#32, 0xd5184003#32, 0xa94f0bfe#32
]
def vecCommonTmpl_2 : List (BitVec 32) := [
  0xd5184102#32, 0xa94e77fc#32, 0xa94d6ffa#32, 0xa94c67f8#32, 0xa94b5ff6#32, 0xa94a57f4#32, 0xa9494ff2#32, 0xa94847f0#32,
  0xa9473fee#32, 0xa94637ec#32, 0xa9452fea#32, 0xa94427e8#32, 0xa9431fe6#32, 0xa94217e4#32, 0xa9410fe2#32, 0xa94007e0#32
]
def vecCommonTmpl_3 : List (BitVec 32) := [
  0x9104c3ff#32, 0xd69f03e0#32
]

def vecCommonLinked_0 : List (BitVec 32) := [
  0xa9010fe2#32, 0xa90217e4#32, 0xa9031fe6#32, 0xa90427e8#32, 0xa9052fea#32, 0xa90637ec#32, 0xa9073fee#32, 0xa90847f0#32,
  0xa9094ff2#32, 0xa90a57f4#32, 0xa90b5ff6#32, 0xa90c67f8#32, 0xa90d6ffa#32, 0xa90e77fc#32, 0xd5384102#32, 0xa90f0bfe#32
]
def vecCommonLinked_1 : List (BitVec 32) := [
  0xd5384022#32, 0xd5384003#32, 0xa9100fe2#32, 0xd5385202#32, 0xd5386003#32, 0xa9110fe2#32, 0xd53bd042#32, 0xa9127fe2#32,
  0x910003e0#32, 0x94000858#32, 0xf94093e2#32, 0xd51bd042#32, 0xa9500fe2#32, 0xd5184022#32, 0xd5184003#32, 0xa94f0bfe#32
]
def vecCommonLinked_2 : List (BitVec 32) := [
  0xd5184102#32, 0xa94e77fc#32, 0xa94d6ffa#32, 0xa94c67f8#32, 0xa94b5ff6#32, 0xa94a57f4#32, 0xa9494ff2#32, 0xa94847f0#32,
  0xa9473fee#32, 0xa94637ec#32, 0xa9452fea#32, 0xa94427e8#32, 0xa9431fe6#32, 0xa94217e4#32, 0xa9410fe2#32, 0xa94007e0#32
]
def vecCommonLinked_3 : List (BitVec 32) := [
  0x9104c3ff#32, 0xd69f03e0#32
]

def bootTemplateWords : List (BitVec 32) :=
  bootTmplChunk_0 ++ bootTmplChunk_1 ++ bootTmplChunk_2 ++ bootTmplChunk_3 ++ bootTmplChunk_4 ++ bootTmplChunk_5 ++ bootTmplChunk_6 ++ bootTmplChunk_7 ++ bootTmplChunk_8 ++ bootTmplChunk_9 ++ bootTmplChunk_10 ++ bootTmplChunk_11 ++ bootTmplChunk_12 ++ bootTmplChunk_13 ++ bootTmplChunk_14 ++ bootTmplChunk_15 ++ bootTmplChunk_16 ++ bootTmplChunk_17

def bootLinkedWords : List (BitVec 32) :=
  bootLinkedChunk_0 ++ bootLinkedChunk_1 ++ bootLinkedChunk_2 ++ bootLinkedChunk_3 ++ bootLinkedChunk_4 ++ bootLinkedChunk_5 ++ bootLinkedChunk_6 ++ bootLinkedChunk_7 ++ bootLinkedChunk_8 ++ bootLinkedChunk_9 ++ bootLinkedChunk_10 ++ bootLinkedChunk_11 ++ bootLinkedChunk_12 ++ bootLinkedChunk_13 ++ bootLinkedChunk_14 ++ bootLinkedChunk_15 ++ bootLinkedChunk_16 ++ bootLinkedChunk_17

def vectorTemplateWords : List (BitVec 32) :=
  vecSlotTmpl_0 ++ vecSlotTmpl_1 ++ vecSlotTmpl_2 ++ vecSlotTmpl_3 ++ vecSlotTmpl_4 ++ vecSlotTmpl_5 ++ vecSlotTmpl_6 ++ vecSlotTmpl_7 ++ vecSlotTmpl_8 ++ vecSlotTmpl_9 ++ vecSlotTmpl_10 ++ vecSlotTmpl_11 ++ vecSlotTmpl_12 ++ vecSlotTmpl_13 ++ vecSlotTmpl_14 ++ vecSlotTmpl_15 ++ vecCommonTmpl_0 ++ vecCommonTmpl_1 ++ vecCommonTmpl_2 ++ vecCommonTmpl_3

def vectorLinkedWords : List (BitVec 32) :=
  vecSlotTmpl_0 ++ vecSlotTmpl_1 ++ vecSlotTmpl_2 ++ vecSlotTmpl_3 ++ vecSlotTmpl_4 ++ vecSlotTmpl_5 ++ vecSlotTmpl_6 ++ vecSlotTmpl_7 ++ vecSlotTmpl_8 ++ vecSlotTmpl_9 ++ vecSlotTmpl_10 ++ vecSlotTmpl_11 ++ vecSlotTmpl_12 ++ vecSlotTmpl_13 ++ vecSlotTmpl_14 ++ vecSlotTmpl_15 ++ vecCommonLinked_0 ++ vecCommonLinked_1 ++ vecCommonLinked_2 ++ vecCommonLinked_3

def bootRelocs : List BootRelocEntry := [
  { offset := 0x084, kind := .adrPrelPgHi21, symbol := .stackTop, addend := 0x0 },
  { offset := 0x088, kind := .addAbsLo12Nc, symbol := .stackTop, addend := 0x0 },
  { offset := 0x100, kind := .adrPrelPgHi21, symbol := .stackTop, addend := 0x0 },
  { offset := 0x104, kind := .addAbsLo12Nc, symbol := .stackTop, addend := 0x0 },
  { offset := 0x14c, kind := .adrPrelPgHi21, symbol := .stackTop, addend := 0x0 },
  { offset := 0x150, kind := .addAbsLo12Nc, symbol := .stackTop, addend := 0x0 },
  { offset := 0x158, kind := .adrPrelPgHi21, symbol := .ptPoolStart, addend := 0x0 },
  { offset := 0x15c, kind := .addAbsLo12Nc, symbol := .ptPoolStart, addend := 0x0 },
  { offset := 0x160, kind := .adrPrelPgHi21, symbol := .ptPoolEnd, addend := 0x0 },
  { offset := 0x164, kind := .addAbsLo12Nc, symbol := .ptPoolEnd, addend := 0x0 },
  { offset := 0x178, kind := .adrPrelPgHi21, symbol := .ptPoolStart, addend := 0x0 },
  { offset := 0x17c, kind := .addAbsLo12Nc, symbol := .ptPoolStart, addend := 0x0 },
  { offset := 0x24c, kind := .adrPrelPgHi21, symbol := .rxStart, addend := 0x0 },
  { offset := 0x250, kind := .addAbsLo12Nc, symbol := .rxStart, addend := 0x0 },
  { offset := 0x254, kind := .adrPrelPgHi21, symbol := .rxEnd, addend := 0x0 },
  { offset := 0x258, kind := .addAbsLo12Nc, symbol := .rxEnd, addend := 0x0 },
  { offset := 0x25c, kind := .adrPrelPgHi21, symbol := .roStart, addend := 0x0 },
  { offset := 0x260, kind := .addAbsLo12Nc, symbol := .roStart, addend := 0x0 },
  { offset := 0x264, kind := .adrPrelPgHi21, symbol := .roEnd, addend := 0x0 },
  { offset := 0x268, kind := .addAbsLo12Nc, symbol := .roEnd, addend := 0x0 },
  { offset := 0x26c, kind := .adrPrelPgHi21, symbol := .rwStart, addend := 0x0 },
  { offset := 0x270, kind := .addAbsLo12Nc, symbol := .rwStart, addend := 0x0 },
  { offset := 0x274, kind := .adrPrelPgHi21, symbol := .rwEnd, addend := 0x0 },
  { offset := 0x278, kind := .addAbsLo12Nc, symbol := .rwEnd, addend := 0x0 },
  { offset := 0x27c, kind := .adrPrelPgHi21, symbol := .ptPoolStart, addend := 0x0 },
  { offset := 0x280, kind := .addAbsLo12Nc, symbol := .ptPoolStart, addend := 0x0 },
  { offset := 0x284, kind := .adrPrelPgHi21, symbol := .ptPoolEnd, addend := 0x0 },
  { offset := 0x288, kind := .addAbsLo12Nc, symbol := .ptPoolEnd, addend := 0x0 },
  { offset := 0x28c, kind := .adrPrelPgHi21, symbol := .stackGuard, addend := 0x0 },
  { offset := 0x290, kind := .addAbsLo12Nc, symbol := .stackGuard, addend := 0x0 },
  { offset := 0x294, kind := .adrPrelPgHi21, symbol := .secStackGuard1, addend := 0x0 },
  { offset := 0x298, kind := .addAbsLo12Nc, symbol := .secStackGuard1, addend := 0x0 },
  { offset := 0x29c, kind := .adrPrelPgHi21, symbol := .el0CodeStart, addend := 0x0 },
  { offset := 0x2a0, kind := .addAbsLo12Nc, symbol := .el0CodeStart, addend := 0x0 },
  { offset := 0x46c, kind := .call26, symbol := .kernelEntry, addend := 0x0 }
]

def bootLitPoolRelocs : List BootRelocEntry := [
  { offset := 0x478, kind := .abs64, symbol := .textBoot, addend := 0x3f4 },
  { offset := 0x480, kind := .abs64, symbol := .vectorsBase, addend := 0x0 },
  { offset := 0x488, kind := .abs64, symbol := .percpu0Base, addend := 0x0 },
  { offset := 0x490, kind := .abs64, symbol := .percpu0End, addend := 0x0 },
  { offset := 0x498, kind := .abs64, symbol := .bssStart, addend := 0x0 },
  { offset := 0x4a0, kind := .abs64, symbol := .bssEnd, addend := 0x0 },
  { offset := 0x4a8, kind := .abs64, symbol := .stackTop, addend := 0x0 }
]

def vectorRelocs : List BootRelocEntry := [
  { offset := 0x864, kind := .call26, symbol := .el1TrapDispatch, addend := 0x0 }
]

def selftestBootLayout : BootSymbolLayout := {
  textBoot := 0xffff800040080000#64
  stackTop := 0xffff8000400a8000#64
  ptPoolStart := 0xffff800040086000#64
  ptPoolEnd := 0xffff800040096000#64
  rxStart := 0xffff800040080000#64
  rxEnd := 0xffff800040084000#64
  roStart := 0xffff800040084000#64
  roEnd := 0xffff800040085000#64
  rwStart := 0xffff800040085000#64
  rwEnd := 0xffff8000400bf000#64
  stackGuard := 0xffff800040097000#64
  secStackGuard1 := 0xffff8000400b0000#64
  el0CodeStart := 0xffff800040082000#64
  kernelEntry := 0xffff800040083838#64
  vectorsBase := 0xffff800040080800#64
  percpu0Base := 0xffff800040096000#64
  percpu0End := 0xffff800040097000#64
  bssStart := 0xffff800040085010#64
  bssEnd := 0xffff800040085050#64
  el1TrapDispatch := 0xffff8000400831c4#64
}

def applyBootRelocs (lay : BootSymbolLayout) (words : List (BitVec 32)) : List (BitVec 32) :=
  applyRelocsRelaxedAt lay lay.textBoot 0 bootRelocs words

def applyBootRelocsUnrelaxed (lay : BootSymbolLayout) (words : List (BitVec 32)) : List (BitVec 32) :=
  applyRelocsUnrelaxedAt lay lay.textBoot 0 bootRelocs words

def applyVectorRelocs (lay : BootSymbolLayout) (words : List (BitVec 32)) : List (BitVec 32) :=
  applyRelocsUnrelaxedAt lay lay.vectorsBase 0 vectorRelocs words

def bootLiteralPool (lay : BootSymbolLayout) : List (BitVec 64) :=
  bootLitPoolRelocs.map (fun r => resolveBootSymbol lay r.symbol + BitVec.ofNat 64 r.addend)

def bootUnrelaxedWords : List (BitVec 32) :=
  applyBootRelocsUnrelaxed selftestBootLayout bootTemplateWords

def selftestBootLitPool : List (BitVec 64) :=
  bootLiteralPool selftestBootLayout

def wordRoundtrips (w : BitVec 32) : Bool :=
  match Arm64.decodeInst w with
  | some inst =>
    match Arm64.encodeInst inst with
    | some w' => w' == w
    | none => false
  | none => false

def wordNotSimdFp (w : BitVec 32) : Bool :=
  match Arm64.decodeInst w with
  | some (.simdFp _) => false
  | _ => true

def wordRoundtripsNoFp (w : BitVec 32) : Bool :=
  wordRoundtrips w && wordNotSimdFp w

private theorem fin16_cases {p : Fin 16 → Prop}
    (h0 : p ⟨0, by decide⟩) (h1 : p ⟨1, by decide⟩)
    (h2 : p ⟨2, by decide⟩) (h3 : p ⟨3, by decide⟩)
    (h4 : p ⟨4, by decide⟩) (h5 : p ⟨5, by decide⟩)
    (h6 : p ⟨6, by decide⟩) (h7 : p ⟨7, by decide⟩)
    (h8 : p ⟨8, by decide⟩) (h9 : p ⟨9, by decide⟩)
    (h10 : p ⟨10, by decide⟩) (h11 : p ⟨11, by decide⟩)
    (h12 : p ⟨12, by decide⟩) (h13 : p ⟨13, by decide⟩)
    (h14 : p ⟨14, by decide⟩) (h15 : p ⟨15, by decide⟩)
    (s : Fin 16) : p s := by
  have : s = ⟨0, by decide⟩ ∨ s = ⟨1, by decide⟩ ∨ s = ⟨2, by decide⟩ ∨ s = ⟨3, by decide⟩ ∨
         s = ⟨4, by decide⟩ ∨ s = ⟨5, by decide⟩ ∨ s = ⟨6, by decide⟩ ∨ s = ⟨7, by decide⟩ ∨
         s = ⟨8, by decide⟩ ∨ s = ⟨9, by decide⟩ ∨ s = ⟨10, by decide⟩ ∨ s = ⟨11, by decide⟩ ∨
         s = ⟨12, by decide⟩ ∨ s = ⟨13, by decide⟩ ∨ s = ⟨14, by decide⟩ ∨ s = ⟨15, by decide⟩ := by
    have hv := s.isLt
    rcases s with ⟨v, hlt⟩
    simp only [Fin.mk.injEq]
    omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                     rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · exact h15

private theorem fin19_cases {p : Fin 19 → Prop}
    (h0 : p ⟨0, by decide⟩) (h1 : p ⟨1, by decide⟩) (h2 : p ⟨2, by decide⟩)
    (h3 : p ⟨3, by decide⟩) (h4 : p ⟨4, by decide⟩) (h5 : p ⟨5, by decide⟩)
    (h6 : p ⟨6, by decide⟩) (h7 : p ⟨7, by decide⟩) (h8 : p ⟨8, by decide⟩)
    (h9 : p ⟨9, by decide⟩) (h10 : p ⟨10, by decide⟩) (h11 : p ⟨11, by decide⟩)
    (h12 : p ⟨12, by decide⟩) (h13 : p ⟨13, by decide⟩) (h14 : p ⟨14, by decide⟩)
    (h15 : p ⟨15, by decide⟩) (h16 : p ⟨16, by decide⟩) (h17 : p ⟨17, by decide⟩)
    (h18 : p ⟨18, by decide⟩) (s : Fin 19) : p s := by
  have : s = ⟨0, by decide⟩ ∨ s = ⟨1, by decide⟩ ∨ s = ⟨2, by decide⟩ ∨ s = ⟨3, by decide⟩ ∨
         s = ⟨4, by decide⟩ ∨ s = ⟨5, by decide⟩ ∨ s = ⟨6, by decide⟩ ∨ s = ⟨7, by decide⟩ ∨
         s = ⟨8, by decide⟩ ∨ s = ⟨9, by decide⟩ ∨ s = ⟨10, by decide⟩ ∨ s = ⟨11, by decide⟩ ∨
         s = ⟨12, by decide⟩ ∨ s = ⟨13, by decide⟩ ∨ s = ⟨14, by decide⟩ ∨ s = ⟨15, by decide⟩ ∨
         s = ⟨16, by decide⟩ ∨ s = ⟨17, by decide⟩ ∨ s = ⟨18, by decide⟩ := by
    rcases s with ⟨v, hlt⟩
    simp only [Fin.mk.injEq]
    omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                     rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · exact h15
  · exact h16
  · exact h17
  · exact h18

theorem applyRelocsUnrelaxedAt_length (lay : BootSymbolLayout) (baseVa : BitVec 64) (startIdx : Nat) :
    ∀ (relocs : List BootRelocEntry) (words : List (BitVec 32)),
      (applyRelocsUnrelaxedAt lay baseVa startIdx relocs words).length = words.length
  | [], _ => rfl
  | r :: rs, words => by
    simp only [applyRelocsUnrelaxedAt]
    rw [applyRelocsUnrelaxedAt_length]
    split
    · cases words[r.offset / 4 - startIdx]? with
      | none => rfl
      | some _ => simp
    · rfl

theorem applyRelocsRelaxedAt_length (lay : BootSymbolLayout) (baseVa : BitVec 64) (startIdx : Nat) :
    ∀ (relocs : List BootRelocEntry) (words : List (BitVec 32)),
      (applyRelocsRelaxedAt lay baseVa startIdx relocs words).length = words.length
  | [], _ => rfl
  | [r], words => by
    simp only [applyRelocsRelaxedAt]
    split
    · cases words[r.offset / 4 - startIdx]? with
      | none => rfl
      | some _ => simp
    · rfl
  | r1 :: r2 :: rs, words => by
    simp only [applyRelocsRelaxedAt]
    split
    · rw [applyRelocsRelaxedAt_length]
      split
      · cases words[r1.offset / 4 - startIdx]? with
        | none => rfl
        | some _ =>
          cases words[r1.offset / 4 - startIdx + 1]? with
          | none => rfl
          | some _ =>
            dsimp only
            split <;> simp
      · rfl
    · rw [applyRelocsRelaxedAt_length]
      split
      · cases words[r1.offset / 4 - startIdx]? with
        | none => rfl
        | some _ => simp
      · rfl

theorem applyBootRelocs_preserves_length (lay : BootSymbolLayout) (words : List (BitVec 32)) :
    (applyBootRelocs lay words).length = words.length :=
  applyRelocsRelaxedAt_length lay lay.textBoot 0 bootRelocs words

theorem applyVectorRelocs_preserves_length (lay : BootSymbolLayout) (words : List (BitVec 32)) :
    (applyVectorRelocs lay words).length = words.length :=
  applyRelocsUnrelaxedAt_length lay lay.vectorsBase 0 vectorRelocs words

private theorem set_append_left_aux {α : Type} :
    ∀ (xs ys : List α) (i : Nat) (v : α), i < xs.length →
      (xs ++ ys).set i v = xs.set i v ++ ys
  | [], _, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, _, 0, _, _ => rfl
  | x :: xs, ys, i + 1, v, h => by
    simp only [List.cons_append, List.set_cons_succ]
    congr 1
    exact set_append_left_aux xs ys i v (Nat.lt_of_succ_lt_succ h)

private theorem set_append_right_aux {α : Type} :
    ∀ (xs ys : List α) (i : Nat) (v : α), xs.length ≤ i →
      (xs ++ ys).set i v = xs ++ ys.set (i - xs.length) v
  | [], ys, i, v, _ => by simp
  | x :: xs, ys, 0, _, h => absurd h (by simp)
  | x :: xs, ys, i + 1, v, h => by
    simp only [List.cons_append, List.set_cons_succ, List.length_cons, Nat.succ_sub_succ]
    congr 1
    exact set_append_right_aux xs ys i v (Nat.le_of_succ_le_succ h)

private theorem applyRelocsUnrelaxedAt_append (lay : BootSymbolLayout) (baseVa : BitVec 64)
    (startIdx : Nat) :
    ∀ (relocs : List BootRelocEntry) (xs ys : List (BitVec 32)),
      applyRelocsUnrelaxedAt lay baseVa startIdx relocs (xs ++ ys) =
      applyRelocsUnrelaxedAt lay baseVa startIdx relocs xs ++
      applyRelocsUnrelaxedAt lay baseVa (startIdx + xs.length) relocs ys
  | [], xs, ys => rfl
  | r :: rs, xs, ys => by
    simp only [applyRelocsUnrelaxedAt, List.length_append]
    let wi := r.offset / 4
    by_cases hL : startIdx ≤ wi ∧ wi < startIdx + xs.length
    · have hAll : startIdx ≤ wi ∧ wi < startIdx + (xs.length + ys.length) := ⟨hL.1, by omega⟩
      have hNotR : ¬(startIdx + xs.length ≤ wi ∧ wi < startIdx + xs.length + ys.length) := by omega
      have hlt : wi - startIdx < xs.length := by omega
      change applyRelocsUnrelaxedAt lay baseVa startIdx rs (if startIdx ≤ wi ∧ wi < startIdx + (xs.length + ys.length) then _ else _) = _
      rw [ite_eq_left hAll, ite_eq_left hL, ite_eq_right hNotR, List.getElem?_append_left hlt]
      cases xs[wi - startIdx]? with
      | none => exact applyRelocsUnrelaxedAt_append lay baseVa startIdx rs xs ys
      | some w =>
        dsimp only
        rw [set_append_left_aux xs ys (wi - startIdx) _ hlt]
        have hlen : (xs.set (wi - startIdx) (applyRelocWord lay baseVa r w)).length = xs.length := by simp
        have hih := applyRelocsUnrelaxedAt_append lay baseVa startIdx rs (xs.set (wi - startIdx) (applyRelocWord lay baseVa r w)) ys
        rwa [hlen] at hih
    · by_cases hR : startIdx + xs.length ≤ wi ∧ wi < startIdx + xs.length + ys.length
      · have hAll : startIdx ≤ wi ∧ wi < startIdx + (xs.length + ys.length) := ⟨by omega, by omega⟩
        have hge : xs.length ≤ wi - startIdx := by omega
        have hsub : wi - startIdx - xs.length = wi - (startIdx + xs.length) := by omega
        change applyRelocsUnrelaxedAt lay baseVa startIdx rs (if startIdx ≤ wi ∧ wi < startIdx + (xs.length + ys.length) then _ else _) = _
        rw [ite_eq_left hAll, ite_eq_right hL, ite_eq_left hR, List.getElem?_append_right hge, hsub]
        cases ys[wi - (startIdx + xs.length)]? with
        | none => exact applyRelocsUnrelaxedAt_append lay baseVa startIdx rs xs ys
        | some w =>
          dsimp only
          rw [set_append_right_aux xs ys (wi - startIdx) _ hge, hsub]
          exact applyRelocsUnrelaxedAt_append lay baseVa startIdx rs xs _
      · have hNotAll : ¬(startIdx ≤ wi ∧ wi < startIdx + (xs.length + ys.length)) := by omega
        change applyRelocsUnrelaxedAt lay baseVa startIdx rs (if startIdx ≤ wi ∧ wi < startIdx + (xs.length + ys.length) then _ else _) = _
        rw [ite_eq_right hNotAll, ite_eq_right hL, ite_eq_right hR]
        exact applyRelocsUnrelaxedAt_append lay baseVa startIdx rs xs ys

private theorem applyRelocsRelaxedAt_append (lay : BootSymbolLayout) (baseVa : BitVec 64)
    (startIdx : Nat) :
    ∀ (relocs : List BootRelocEntry) (xs ys : List (BitVec 32)),
      (∀ r1 r2, r1 ∈ relocs → r2 ∈ relocs → r1.kind = .adrPrelPgHi21 → r2.kind = .addAbsLo12Nc →
        r1.offset + 4 = r2.offset → r1.offset / 4 + 1 ≠ startIdx + xs.length) →
      applyRelocsRelaxedAt lay baseVa startIdx relocs (xs ++ ys) =
      applyRelocsRelaxedAt lay baseVa startIdx relocs xs ++
      applyRelocsRelaxedAt lay baseVa (startIdx + xs.length) relocs ys
  | [], xs, ys, _ => rfl
  | [r], xs, ys, _ => by
    simp only [applyRelocsRelaxedAt, List.length_append]
    let wi := r.offset / 4
    by_cases hL : startIdx ≤ wi ∧ wi < startIdx + xs.length
    · have hAll : startIdx ≤ wi ∧ wi < startIdx + (xs.length + ys.length) := ⟨hL.1, by omega⟩
      have hNotR : ¬(startIdx + xs.length ≤ wi ∧ wi < startIdx + xs.length + ys.length) := by omega
      have hlt : wi - startIdx < xs.length := by omega
      change (if startIdx ≤ wi ∧ wi < startIdx + (xs.length + ys.length) then _ else _) = _
      rw [ite_eq_left hAll, ite_eq_left hL, ite_eq_right hNotR, List.getElem?_append_left hlt]
      cases xs[wi - startIdx]? with
      | none => rfl
      | some w => dsimp only; exact set_append_left_aux xs ys (wi - startIdx) _ hlt
    · by_cases hR : startIdx + xs.length ≤ wi ∧ wi < startIdx + xs.length + ys.length
      · have hAll : startIdx ≤ wi ∧ wi < startIdx + (xs.length + ys.length) := ⟨by omega, by omega⟩
        have hge : xs.length ≤ wi - startIdx := by omega
        have hsub : wi - startIdx - xs.length = wi - (startIdx + xs.length) := by omega
        change (if startIdx ≤ wi ∧ wi < startIdx + (xs.length + ys.length) then _ else _) = _
        rw [ite_eq_left hAll, ite_eq_right hL, ite_eq_left hR, List.getElem?_append_right hge, hsub]
        cases ys[wi - (startIdx + xs.length)]? with
        | none => rfl
        | some w => dsimp only; rw [set_append_right_aux xs ys (wi - startIdx) _ hge, hsub]
      · have hNotAll : ¬(startIdx ≤ wi ∧ wi < startIdx + (xs.length + ys.length)) := by omega
        change (if startIdx ≤ wi ∧ wi < startIdx + (xs.length + ys.length) then _ else _) = _
        rw [ite_eq_right hNotAll, ite_eq_right hL, ite_eq_right hR]
  | r1 :: r2 :: rs, xs, ys, hnobound => by
    simp only [applyRelocsRelaxedAt, List.length_append]
    have hnb_tail : ∀ a b, a ∈ rs → b ∈ rs → a.kind = .adrPrelPgHi21 → b.kind = .addAbsLo12Nc →
        a.offset + 4 = b.offset → a.offset / 4 + 1 ≠ startIdx + xs.length :=
      fun a b ha hb hk1 hk2 h => hnobound a b (by simp [ha]) (by simp [hb]) hk1 hk2 h
    have hnb_cons : ∀ a b, a ∈ r2 :: rs → b ∈ r2 :: rs → a.kind = .adrPrelPgHi21 → b.kind = .addAbsLo12Nc →
        a.offset + 4 = b.offset → a.offset / 4 + 1 ≠ startIdx + xs.length :=
      fun a b ha hb hk1 hk2 h => hnobound a b (by simp [ha]) (by simp [hb]) hk1 hk2 h
    by_cases hpair :
        (r1.kind == .adrPrelPgHi21 && r2.kind == .addAbsLo12Nc &&
          r2.offset == r1.offset + 4 && r1.symbol == r2.symbol &&
          r1.addend == r2.addend &&
          inAdrRange (baseVa + BitVec.ofNat 64 r2.offset)
            (resolveBootSymbol lay r1.symbol + BitVec.ofNat 64 r1.addend)) = true
    · simp only [hpair, ite_true]
      have hp' := hpair
      simp only [Bool.and_eq_true, beq_iff_eq] at hp'
      have hk1 : r1.kind = .adrPrelPgHi21 := hp'.1.1.1.1.1
      have hk2 : r2.kind = .addAbsLo12Nc := hp'.1.1.1.1.2
      have hpair_eq : r1.offset + 4 = r2.offset := hp'.1.1.1.2.symm
      have hne_bnd : r1.offset / 4 + 1 ≠ startIdx + xs.length :=
        hnobound r1 r2 (by simp) (by simp) hk1 hk2 hpair_eq
      let wi := r1.offset / 4
      by_cases hL : startIdx ≤ wi ∧ wi + 1 < startIdx + xs.length
      · have hAll : startIdx ≤ wi ∧ wi + 1 < startIdx + (xs.length + ys.length) := ⟨hL.1, by omega⟩
        have hNotR : ¬(startIdx + xs.length ≤ wi ∧ wi + 1 < startIdx + xs.length + ys.length) := by omega
        have hlt0 : wi - startIdx < xs.length := by omega
        have hlt1 : wi - startIdx + 1 < xs.length := by omega
        rw [ite_eq_left hAll, ite_eq_left hL, ite_eq_right hNotR,
            List.getElem?_append_left hlt0, List.getElem?_append_left hlt1]
        cases xs[wi - startIdx]? with
        | none => exact applyRelocsRelaxedAt_append lay baseVa startIdx rs xs ys hnb_tail
        | some w1 =>
          cases xs[wi - startIdx + 1]? with
          | none => exact applyRelocsRelaxedAt_append lay baseVa startIdx rs xs ys hnb_tail
          | some w2 =>
            dsimp only
            split
            · rw [set_append_left_aux xs ys (wi - startIdx) _ hlt0]
              have hlen1 : (xs.set (wi - startIdx) 0xd503201f#32).length = xs.length := by simp
              rw [set_append_left_aux _ ys (wi - startIdx + 1) _ (by rw [hlen1]; exact hlt1)]
              have hlen2 : ((xs.set (wi - startIdx) 0xd503201f#32).set (wi - startIdx + 1) (applyAdr (BitVec.extractLsb' 0 5 w1) (baseVa + BitVec.ofNat 64 r2.offset) (resolveBootSymbol lay r1.symbol + BitVec.ofNat 64 r1.addend))).length = xs.length := by simp
              have hih := applyRelocsRelaxedAt_append lay baseVa startIdx rs
                ((xs.set (wi - startIdx) 0xd503201f#32).set (wi - startIdx + 1) (applyAdr (BitVec.extractLsb' 0 5 w1) (baseVa + BitVec.ofNat 64 r2.offset) (resolveBootSymbol lay r1.symbol + BitVec.ofNat 64 r1.addend)))
                ys (by rw [hlen2]; exact hnb_tail)
              rwa [hlen2] at hih
            · rw [set_append_left_aux xs ys (wi - startIdx) _ hlt0]
              have hlen1 : (xs.set (wi - startIdx) (applyRelocWord lay baseVa r1 w1)).length = xs.length := by simp
              rw [set_append_left_aux _ ys (wi - startIdx + 1) _ (by rw [hlen1]; exact hlt1)]
              have hlen2 : ((xs.set (wi - startIdx) (applyRelocWord lay baseVa r1 w1)).set (wi - startIdx + 1) (applyRelocWord lay baseVa r2 w2)).length = xs.length := by simp
              have hih := applyRelocsRelaxedAt_append lay baseVa startIdx rs
                ((xs.set (wi - startIdx) (applyRelocWord lay baseVa r1 w1)).set (wi - startIdx + 1) (applyRelocWord lay baseVa r2 w2))
                ys (by rw [hlen2]; exact hnb_tail)
              rwa [hlen2] at hih
      · by_cases hR : startIdx + xs.length ≤ wi ∧ wi + 1 < startIdx + xs.length + ys.length
        · have hAll : startIdx ≤ wi ∧ wi + 1 < startIdx + (xs.length + ys.length) := ⟨by omega, by omega⟩
          have hge : xs.length ≤ wi - startIdx := by omega
          have hsub : wi - startIdx - xs.length = wi - (startIdx + xs.length) := by omega
          have hsub1 : wi - startIdx + 1 - xs.length = wi - (startIdx + xs.length) + 1 := by omega
          rw [ite_eq_left hAll, ite_eq_right hL, ite_eq_left hR,
              List.getElem?_append_right hge, List.getElem?_append_right (by omega), hsub, hsub1]
          cases ys[wi - (startIdx + xs.length)]? with
          | none => exact applyRelocsRelaxedAt_append lay baseVa startIdx rs xs ys hnb_tail
          | some w1 =>
            cases ys[wi - (startIdx + xs.length) + 1]? with
            | none => exact applyRelocsRelaxedAt_append lay baseVa startIdx rs xs ys hnb_tail
            | some w2 =>
              dsimp only
              split
              · rw [set_append_right_aux xs ys (wi - startIdx) _ hge, hsub]
                rw [set_append_right_aux xs _ (wi - startIdx + 1) _ (by omega), hsub1]
                exact applyRelocsRelaxedAt_append lay baseVa startIdx rs xs _ hnb_tail
              · rw [set_append_right_aux xs ys (wi - startIdx) _ hge, hsub]
                rw [set_append_right_aux xs _ (wi - startIdx + 1) _ (by omega), hsub1]
                exact applyRelocsRelaxedAt_append lay baseVa startIdx rs xs _ hnb_tail
        · have hNotAll : ¬(startIdx ≤ wi ∧ wi + 1 < startIdx + (xs.length + ys.length)) := by omega
          rw [ite_eq_right hNotAll, ite_eq_right hL, ite_eq_right hR]
          exact applyRelocsRelaxedAt_append lay baseVa startIdx rs xs ys hnb_tail
    · simp only [hpair, Bool.false_eq_true, ite_false]
      let wi := r1.offset / 4
      by_cases hL : startIdx ≤ wi ∧ wi < startIdx + xs.length
      · have hAll : startIdx ≤ wi ∧ wi < startIdx + (xs.length + ys.length) := ⟨hL.1, by omega⟩
        have hNotR : ¬(startIdx + xs.length ≤ wi ∧ wi < startIdx + xs.length + ys.length) := by omega
        have hlt : wi - startIdx < xs.length := by omega
        rw [ite_eq_left hAll, ite_eq_left hL, ite_eq_right hNotR, List.getElem?_append_left hlt]
        cases xs[wi - startIdx]? with
        | none => exact applyRelocsRelaxedAt_append lay baseVa startIdx (r2 :: rs) xs ys hnb_cons
        | some w =>
          dsimp only
          rw [set_append_left_aux xs ys (wi - startIdx) _ hlt]
          have hlen : (xs.set (wi - startIdx) (applyRelocWord lay baseVa r1 w)).length = xs.length := by simp
          have hih := applyRelocsRelaxedAt_append lay baseVa startIdx (r2 :: rs)
            (xs.set (wi - startIdx) (applyRelocWord lay baseVa r1 w)) ys (by rw [hlen]; exact hnb_cons)
          rwa [hlen] at hih
      · by_cases hR : startIdx + xs.length ≤ wi ∧ wi < startIdx + xs.length + ys.length
        · have hAll : startIdx ≤ wi ∧ wi < startIdx + (xs.length + ys.length) := ⟨by omega, by omega⟩
          have hge : xs.length ≤ wi - startIdx := by omega
          have hsub : wi - startIdx - xs.length = wi - (startIdx + xs.length) := by omega
          rw [ite_eq_left hAll, ite_eq_right hL, ite_eq_left hR, List.getElem?_append_right hge, hsub]
          cases ys[wi - (startIdx + xs.length)]? with
          | none => exact applyRelocsRelaxedAt_append lay baseVa startIdx (r2 :: rs) xs ys hnb_cons
          | some w =>
            dsimp only
            rw [set_append_right_aux xs ys (wi - startIdx) _ hge, hsub]
            exact applyRelocsRelaxedAt_append lay baseVa startIdx (r2 :: rs) xs _ hnb_cons
        · have hNotAll : ¬(startIdx ≤ wi ∧ wi < startIdx + (xs.length + ys.length)) := by omega
          rw [ite_eq_right hNotAll, ite_eq_right hL, ite_eq_right hR]
          exact applyRelocsRelaxedAt_append lay baseVa startIdx (r2 :: rs) xs ys hnb_cons

def bootChunkBoundaries : List Nat :=
  [16, 32, 48, 64, 80, 96, 112, 128, 144, 159, 176, 192, 208, 224, 240, 256, 272]

private theorem boot_no_pair_crosses_bnd (b : Nat) (hb : b ∈ bootChunkBoundaries) :
    ∀ r1 r2, r1 ∈ bootRelocs → r2 ∈ bootRelocs → r1.kind = .adrPrelPgHi21 → r2.kind = .addAbsLo12Nc →
      r1.offset + 4 = r2.offset → r1.offset / 4 + 1 ≠ b := by
  intro r1 r2 h1 _ hk1 _ _ heq
  have hc : bootRelocs.all (fun r => r.kind != .adrPrelPgHi21 || !(bootChunkBoundaries.contains (r.offset / 4 + 1))) = true := by decide
  have h1' := List.all_eq_true.mp hc r1 h1
  rw [hk1, heq] at h1'
  simp only [bne_self_eq_false, Bool.false_or, Bool.not_eq_true'] at h1'
  have hmem : bootChunkBoundaries.contains b = true := by simpa using hb
  rw [hmem] at h1'
  contradiction

theorem bootLinkedChunk_0_eq_reloc :
    applyRelocsRelaxedAt selftestBootLayout selftestBootLayout.textBoot 0 bootRelocs bootTmplChunk_0 = bootLinkedChunk_0 := by decide
theorem bootLinkedChunk_1_eq_reloc :
    applyRelocsRelaxedAt selftestBootLayout selftestBootLayout.textBoot 16 bootRelocs bootTmplChunk_1 = bootLinkedChunk_1 := by decide
theorem bootLinkedChunk_2_eq_reloc :
    applyRelocsRelaxedAt selftestBootLayout selftestBootLayout.textBoot 32 bootRelocs bootTmplChunk_2 = bootLinkedChunk_2 := by decide
theorem bootLinkedChunk_3_eq_reloc :
    applyRelocsRelaxedAt selftestBootLayout selftestBootLayout.textBoot 48 bootRelocs bootTmplChunk_3 = bootLinkedChunk_3 := by decide
theorem bootLinkedChunk_4_eq_reloc :
    applyRelocsRelaxedAt selftestBootLayout selftestBootLayout.textBoot 64 bootRelocs bootTmplChunk_4 = bootLinkedChunk_4 := by decide
theorem bootLinkedChunk_5_eq_reloc :
    applyRelocsRelaxedAt selftestBootLayout selftestBootLayout.textBoot 80 bootRelocs bootTmplChunk_5 = bootLinkedChunk_5 := by decide
theorem bootLinkedChunk_6_eq_reloc :
    applyRelocsRelaxedAt selftestBootLayout selftestBootLayout.textBoot 96 bootRelocs bootTmplChunk_6 = bootLinkedChunk_6 := by decide
theorem bootLinkedChunk_7_eq_reloc :
    applyRelocsRelaxedAt selftestBootLayout selftestBootLayout.textBoot 112 bootRelocs bootTmplChunk_7 = bootLinkedChunk_7 := by decide
theorem bootLinkedChunk_8_eq_reloc :
    applyRelocsRelaxedAt selftestBootLayout selftestBootLayout.textBoot 128 bootRelocs bootTmplChunk_8 = bootLinkedChunk_8 := by decide
theorem bootLinkedChunk_9_eq_reloc :
    applyRelocsRelaxedAt selftestBootLayout selftestBootLayout.textBoot 144 bootRelocs bootTmplChunk_9 = bootLinkedChunk_9 := by decide
theorem bootLinkedChunk_10_eq_reloc :
    applyRelocsRelaxedAt selftestBootLayout selftestBootLayout.textBoot 159 bootRelocs bootTmplChunk_10 = bootLinkedChunk_10 := by decide
theorem bootLinkedChunk_11_eq_reloc :
    applyRelocsRelaxedAt selftestBootLayout selftestBootLayout.textBoot 176 bootRelocs bootTmplChunk_11 = bootLinkedChunk_11 := by decide
theorem bootLinkedChunk_12_eq_reloc :
    applyRelocsRelaxedAt selftestBootLayout selftestBootLayout.textBoot 192 bootRelocs bootTmplChunk_12 = bootLinkedChunk_12 := by decide
theorem bootLinkedChunk_13_eq_reloc :
    applyRelocsRelaxedAt selftestBootLayout selftestBootLayout.textBoot 208 bootRelocs bootTmplChunk_13 = bootLinkedChunk_13 := by decide
theorem bootLinkedChunk_14_eq_reloc :
    applyRelocsRelaxedAt selftestBootLayout selftestBootLayout.textBoot 224 bootRelocs bootTmplChunk_14 = bootLinkedChunk_14 := by decide
theorem bootLinkedChunk_15_eq_reloc :
    applyRelocsRelaxedAt selftestBootLayout selftestBootLayout.textBoot 240 bootRelocs bootTmplChunk_15 = bootLinkedChunk_15 := by decide
theorem bootLinkedChunk_16_eq_reloc :
    applyRelocsRelaxedAt selftestBootLayout selftestBootLayout.textBoot 256 bootRelocs bootTmplChunk_16 = bootLinkedChunk_16 := by decide
theorem bootLinkedChunk_17_eq_reloc :
    applyRelocsRelaxedAt selftestBootLayout selftestBootLayout.textBoot 272 bootRelocs bootTmplChunk_17 = bootLinkedChunk_17 := by decide
theorem vecSlotTmpl_0_unchanged_by_reloc :
    applyRelocsUnrelaxedAt selftestBootLayout selftestBootLayout.vectorsBase 0 vectorRelocs vecSlotTmpl_0 = vecSlotTmpl_0 := by decide
theorem vecSlotTmpl_1_unchanged_by_reloc :
    applyRelocsUnrelaxedAt selftestBootLayout selftestBootLayout.vectorsBase 32 vectorRelocs vecSlotTmpl_1 = vecSlotTmpl_1 := by decide
theorem vecSlotTmpl_2_unchanged_by_reloc :
    applyRelocsUnrelaxedAt selftestBootLayout selftestBootLayout.vectorsBase 64 vectorRelocs vecSlotTmpl_2 = vecSlotTmpl_2 := by decide
theorem vecSlotTmpl_3_unchanged_by_reloc :
    applyRelocsUnrelaxedAt selftestBootLayout selftestBootLayout.vectorsBase 96 vectorRelocs vecSlotTmpl_3 = vecSlotTmpl_3 := by decide
theorem vecSlotTmpl_4_unchanged_by_reloc :
    applyRelocsUnrelaxedAt selftestBootLayout selftestBootLayout.vectorsBase 128 vectorRelocs vecSlotTmpl_4 = vecSlotTmpl_4 := by decide
theorem vecSlotTmpl_5_unchanged_by_reloc :
    applyRelocsUnrelaxedAt selftestBootLayout selftestBootLayout.vectorsBase 160 vectorRelocs vecSlotTmpl_5 = vecSlotTmpl_5 := by decide
theorem vecSlotTmpl_6_unchanged_by_reloc :
    applyRelocsUnrelaxedAt selftestBootLayout selftestBootLayout.vectorsBase 192 vectorRelocs vecSlotTmpl_6 = vecSlotTmpl_6 := by decide
theorem vecSlotTmpl_7_unchanged_by_reloc :
    applyRelocsUnrelaxedAt selftestBootLayout selftestBootLayout.vectorsBase 224 vectorRelocs vecSlotTmpl_7 = vecSlotTmpl_7 := by decide
theorem vecSlotTmpl_8_unchanged_by_reloc :
    applyRelocsUnrelaxedAt selftestBootLayout selftestBootLayout.vectorsBase 256 vectorRelocs vecSlotTmpl_8 = vecSlotTmpl_8 := by decide
theorem vecSlotTmpl_9_unchanged_by_reloc :
    applyRelocsUnrelaxedAt selftestBootLayout selftestBootLayout.vectorsBase 288 vectorRelocs vecSlotTmpl_9 = vecSlotTmpl_9 := by decide
theorem vecSlotTmpl_10_unchanged_by_reloc :
    applyRelocsUnrelaxedAt selftestBootLayout selftestBootLayout.vectorsBase 320 vectorRelocs vecSlotTmpl_10 = vecSlotTmpl_10 := by decide
theorem vecSlotTmpl_11_unchanged_by_reloc :
    applyRelocsUnrelaxedAt selftestBootLayout selftestBootLayout.vectorsBase 352 vectorRelocs vecSlotTmpl_11 = vecSlotTmpl_11 := by decide
theorem vecSlotTmpl_12_unchanged_by_reloc :
    applyRelocsUnrelaxedAt selftestBootLayout selftestBootLayout.vectorsBase 384 vectorRelocs vecSlotTmpl_12 = vecSlotTmpl_12 := by decide
theorem vecSlotTmpl_13_unchanged_by_reloc :
    applyRelocsUnrelaxedAt selftestBootLayout selftestBootLayout.vectorsBase 416 vectorRelocs vecSlotTmpl_13 = vecSlotTmpl_13 := by decide
theorem vecSlotTmpl_14_unchanged_by_reloc :
    applyRelocsUnrelaxedAt selftestBootLayout selftestBootLayout.vectorsBase 448 vectorRelocs vecSlotTmpl_14 = vecSlotTmpl_14 := by decide
theorem vecSlotTmpl_15_unchanged_by_reloc :
    applyRelocsUnrelaxedAt selftestBootLayout selftestBootLayout.vectorsBase 480 vectorRelocs vecSlotTmpl_15 = vecSlotTmpl_15 := by decide
theorem vecCommonLinked_0_eq_reloc :
    applyRelocsUnrelaxedAt selftestBootLayout selftestBootLayout.vectorsBase 512 vectorRelocs vecCommonTmpl_0 = vecCommonLinked_0 := by decide
theorem vecCommonLinked_1_eq_reloc :
    applyRelocsUnrelaxedAt selftestBootLayout selftestBootLayout.vectorsBase 528 vectorRelocs vecCommonTmpl_1 = vecCommonLinked_1 := by decide
theorem vecCommonLinked_2_eq_reloc :
    applyRelocsUnrelaxedAt selftestBootLayout selftestBootLayout.vectorsBase 544 vectorRelocs vecCommonTmpl_2 = vecCommonLinked_2 := by decide
theorem vecCommonLinked_3_eq_reloc :
    applyRelocsUnrelaxedAt selftestBootLayout selftestBootLayout.vectorsBase 560 vectorRelocs vecCommonTmpl_3 = vecCommonLinked_3 := by decide

theorem applyBootRelocs_selftest_eq :
    applyBootRelocs selftestBootLayout bootTemplateWords = bootLinkedWords := by
  unfold applyBootRelocs bootTemplateWords bootLinkedWords
  simp only [List.append_assoc]
  have hs : ∀ (idx : Nat) (xs ys : List (BitVec 32)),
      (idx + xs.length) ∈ bootChunkBoundaries →
      applyRelocsRelaxedAt selftestBootLayout selftestBootLayout.textBoot idx bootRelocs (xs ++ ys) =
      applyRelocsRelaxedAt selftestBootLayout selftestBootLayout.textBoot idx bootRelocs xs ++
      applyRelocsRelaxedAt selftestBootLayout selftestBootLayout.textBoot (idx + xs.length) bootRelocs ys :=
    fun idx xs ys hb => applyRelocsRelaxedAt_append selftestBootLayout selftestBootLayout.textBoot idx bootRelocs xs ys
      (boot_no_pair_crosses_bnd (idx + xs.length) hb)
  rw [hs 0 bootTmplChunk_0 _ (by decide), bootLinkedChunk_0_eq_reloc]
  rw [show 0 + bootTmplChunk_0.length = 16 from rfl]
  rw [hs 16 bootTmplChunk_1 _ (by decide), bootLinkedChunk_1_eq_reloc]
  rw [show 16 + bootTmplChunk_1.length = 32 from rfl]
  rw [hs 32 bootTmplChunk_2 _ (by decide), bootLinkedChunk_2_eq_reloc]
  rw [show 32 + bootTmplChunk_2.length = 48 from rfl]
  rw [hs 48 bootTmplChunk_3 _ (by decide), bootLinkedChunk_3_eq_reloc]
  rw [show 48 + bootTmplChunk_3.length = 64 from rfl]
  rw [hs 64 bootTmplChunk_4 _ (by decide), bootLinkedChunk_4_eq_reloc]
  rw [show 64 + bootTmplChunk_4.length = 80 from rfl]
  rw [hs 80 bootTmplChunk_5 _ (by decide), bootLinkedChunk_5_eq_reloc]
  rw [show 80 + bootTmplChunk_5.length = 96 from rfl]
  rw [hs 96 bootTmplChunk_6 _ (by decide), bootLinkedChunk_6_eq_reloc]
  rw [show 96 + bootTmplChunk_6.length = 112 from rfl]
  rw [hs 112 bootTmplChunk_7 _ (by decide), bootLinkedChunk_7_eq_reloc]
  rw [show 112 + bootTmplChunk_7.length = 128 from rfl]
  rw [hs 128 bootTmplChunk_8 _ (by decide), bootLinkedChunk_8_eq_reloc]
  rw [show 128 + bootTmplChunk_8.length = 144 from rfl]
  rw [hs 144 bootTmplChunk_9 _ (by decide), bootLinkedChunk_9_eq_reloc]
  rw [show 144 + bootTmplChunk_9.length = 159 from rfl]
  rw [hs 159 bootTmplChunk_10 _ (by decide), bootLinkedChunk_10_eq_reloc]
  rw [show 159 + bootTmplChunk_10.length = 176 from rfl]
  rw [hs 176 bootTmplChunk_11 _ (by decide), bootLinkedChunk_11_eq_reloc]
  rw [show 176 + bootTmplChunk_11.length = 192 from rfl]
  rw [hs 192 bootTmplChunk_12 _ (by decide), bootLinkedChunk_12_eq_reloc]
  rw [show 192 + bootTmplChunk_12.length = 208 from rfl]
  rw [hs 208 bootTmplChunk_13 _ (by decide), bootLinkedChunk_13_eq_reloc]
  rw [show 208 + bootTmplChunk_13.length = 224 from rfl]
  rw [hs 224 bootTmplChunk_14 _ (by decide), bootLinkedChunk_14_eq_reloc]
  rw [show 224 + bootTmplChunk_14.length = 240 from rfl]
  rw [hs 240 bootTmplChunk_15 _ (by decide), bootLinkedChunk_15_eq_reloc]
  rw [show 240 + bootTmplChunk_15.length = 256 from rfl]
  rw [hs 256 bootTmplChunk_16 _ (by decide), bootLinkedChunk_16_eq_reloc]
  rw [show 256 + bootTmplChunk_16.length = 272 from rfl]
  rw [bootLinkedChunk_17_eq_reloc]

theorem applyVectorRelocs_selftest_eq :
    applyVectorRelocs selftestBootLayout vectorTemplateWords = vectorLinkedWords := by
  unfold applyVectorRelocs vectorTemplateWords vectorLinkedWords
  simp only [List.append_assoc]
  have hs : ∀ (idx : Nat) (xs ys : List (BitVec 32)),
      applyRelocsUnrelaxedAt selftestBootLayout selftestBootLayout.vectorsBase idx vectorRelocs (xs ++ ys) =
      applyRelocsUnrelaxedAt selftestBootLayout selftestBootLayout.vectorsBase idx vectorRelocs xs ++
      applyRelocsUnrelaxedAt selftestBootLayout selftestBootLayout.vectorsBase (idx + xs.length) vectorRelocs ys :=
    fun idx xs ys => applyRelocsUnrelaxedAt_append selftestBootLayout selftestBootLayout.vectorsBase idx vectorRelocs xs ys
  rw [hs 0 vecSlotTmpl_0 _, vecSlotTmpl_0_unchanged_by_reloc]
  rw [show 0 + vecSlotTmpl_0.length = 32 from rfl]
  rw [hs 32 vecSlotTmpl_1 _, vecSlotTmpl_1_unchanged_by_reloc]
  rw [show 32 + vecSlotTmpl_1.length = 64 from rfl]
  rw [hs 64 vecSlotTmpl_2 _, vecSlotTmpl_2_unchanged_by_reloc]
  rw [show 64 + vecSlotTmpl_2.length = 96 from rfl]
  rw [hs 96 vecSlotTmpl_3 _, vecSlotTmpl_3_unchanged_by_reloc]
  rw [show 96 + vecSlotTmpl_3.length = 128 from rfl]
  rw [hs 128 vecSlotTmpl_4 _, vecSlotTmpl_4_unchanged_by_reloc]
  rw [show 128 + vecSlotTmpl_4.length = 160 from rfl]
  rw [hs 160 vecSlotTmpl_5 _, vecSlotTmpl_5_unchanged_by_reloc]
  rw [show 160 + vecSlotTmpl_5.length = 192 from rfl]
  rw [hs 192 vecSlotTmpl_6 _, vecSlotTmpl_6_unchanged_by_reloc]
  rw [show 192 + vecSlotTmpl_6.length = 224 from rfl]
  rw [hs 224 vecSlotTmpl_7 _, vecSlotTmpl_7_unchanged_by_reloc]
  rw [show 224 + vecSlotTmpl_7.length = 256 from rfl]
  rw [hs 256 vecSlotTmpl_8 _, vecSlotTmpl_8_unchanged_by_reloc]
  rw [show 256 + vecSlotTmpl_8.length = 288 from rfl]
  rw [hs 288 vecSlotTmpl_9 _, vecSlotTmpl_9_unchanged_by_reloc]
  rw [show 288 + vecSlotTmpl_9.length = 320 from rfl]
  rw [hs 320 vecSlotTmpl_10 _, vecSlotTmpl_10_unchanged_by_reloc]
  rw [show 320 + vecSlotTmpl_10.length = 352 from rfl]
  rw [hs 352 vecSlotTmpl_11 _, vecSlotTmpl_11_unchanged_by_reloc]
  rw [show 352 + vecSlotTmpl_11.length = 384 from rfl]
  rw [hs 384 vecSlotTmpl_12 _, vecSlotTmpl_12_unchanged_by_reloc]
  rw [show 384 + vecSlotTmpl_12.length = 416 from rfl]
  rw [hs 416 vecSlotTmpl_13 _, vecSlotTmpl_13_unchanged_by_reloc]
  rw [show 416 + vecSlotTmpl_13.length = 448 from rfl]
  rw [hs 448 vecSlotTmpl_14 _, vecSlotTmpl_14_unchanged_by_reloc]
  rw [show 448 + vecSlotTmpl_14.length = 480 from rfl]
  rw [hs 480 vecSlotTmpl_15 _, vecSlotTmpl_15_unchanged_by_reloc]
  rw [show 480 + vecSlotTmpl_15.length = 512 from rfl]
  rw [hs 512 vecCommonTmpl_0 _, vecCommonLinked_0_eq_reloc]
  rw [show 512 + vecCommonTmpl_0.length = 528 from rfl]
  rw [hs 528 vecCommonTmpl_1 _, vecCommonLinked_1_eq_reloc]
  rw [show 528 + vecCommonTmpl_1.length = 544 from rfl]
  rw [hs 544 vecCommonTmpl_2 _, vecCommonLinked_2_eq_reloc]
  rw [show 544 + vecCommonTmpl_2.length = 560 from rfl]
  rw [vecCommonLinked_3_eq_reloc]

theorem bootTemplateWords_length : bootTemplateWords.length = 286 := by
  simp only [bootTemplateWords, List.length_append]
  rfl

theorem bootLinkedWords_length : bootLinkedWords.length = 286 := by
  rw [← applyBootRelocs_selftest_eq, applyBootRelocs_preserves_length, bootTemplateWords_length]

theorem bootUnrelaxedWords_length : bootUnrelaxedWords.length = 286 := by
  rw [bootUnrelaxedWords, applyBootRelocsUnrelaxed, applyRelocsUnrelaxedAt_length, bootTemplateWords_length]

theorem vectorTemplateWords_length : vectorTemplateWords.length = 562 := by
  simp only [vectorTemplateWords, List.length_append]
  rfl

theorem vectorLinkedWords_length : vectorLinkedWords.length = 562 := by
  rw [← applyVectorRelocs_selftest_eq, applyVectorRelocs_preserves_length, vectorTemplateWords_length]

theorem bootRelocs_length : bootRelocs.length = 35 := by decide
theorem bootLitPoolRelocs_length : bootLitPoolRelocs.length = 7 := by decide
theorem vectorRelocs_length : vectorRelocs.length = 1 := by decide
theorem selftestBootLitPool_length : selftestBootLitPool.length = 7 := by decide

theorem bootLitPoolRelocs_offsets_exact :
    bootLitPoolRelocs.map (·.offset) = [0x478, 0x480, 0x488, 0x490, 0x498, 0x4a0, 0x4a8] := by decide

theorem bootRelocs_all_in_bounds :
    bootRelocs.all (fun r => (r.offset % 4 == 0) && (r.offset / 4 < 286)) = true := by decide

theorem vectorRelocs_all_in_bounds :
    vectorRelocs.all (fun r => (r.offset % 4 == 0) && (r.offset / 4 < 562)) = true := by decide

theorem bootLinked_roundtrip_no_fp_chunk_0 :
    bootLinkedChunk_0.all wordRoundtripsNoFp = true := by decide
theorem bootLinked_roundtrip_no_fp_chunk_1 :
    bootLinkedChunk_1.all wordRoundtripsNoFp = true := by decide
theorem bootLinked_roundtrip_no_fp_chunk_2 :
    bootLinkedChunk_2.all wordRoundtripsNoFp = true := by decide
theorem bootLinked_roundtrip_no_fp_chunk_3 :
    bootLinkedChunk_3.all wordRoundtripsNoFp = true := by decide
theorem bootLinked_roundtrip_no_fp_chunk_4 :
    bootLinkedChunk_4.all wordRoundtripsNoFp = true := by decide
theorem bootLinked_roundtrip_no_fp_chunk_5 :
    bootLinkedChunk_5.all wordRoundtripsNoFp = true := by decide
theorem bootLinked_roundtrip_no_fp_chunk_6 :
    bootLinkedChunk_6.all wordRoundtripsNoFp = true := by decide
theorem bootLinked_roundtrip_no_fp_chunk_7 :
    bootLinkedChunk_7.all wordRoundtripsNoFp = true := by decide
theorem bootLinked_roundtrip_no_fp_chunk_8 :
    bootLinkedChunk_8.all wordRoundtripsNoFp = true := by decide
theorem bootLinked_roundtrip_no_fp_chunk_9 :
    bootLinkedChunk_9.all wordRoundtripsNoFp = true := by decide
theorem bootLinked_roundtrip_no_fp_chunk_10 :
    bootLinkedChunk_10.all wordRoundtripsNoFp = true := by decide
theorem bootLinked_roundtrip_no_fp_chunk_11 :
    bootLinkedChunk_11.all wordRoundtripsNoFp = true := by decide
theorem bootLinked_roundtrip_no_fp_chunk_12 :
    bootLinkedChunk_12.all wordRoundtripsNoFp = true := by decide
theorem bootLinked_roundtrip_no_fp_chunk_13 :
    bootLinkedChunk_13.all wordRoundtripsNoFp = true := by decide
theorem bootLinked_roundtrip_no_fp_chunk_14 :
    bootLinkedChunk_14.all wordRoundtripsNoFp = true := by decide
theorem bootLinked_roundtrip_no_fp_chunk_15 :
    bootLinkedChunk_15.all wordRoundtripsNoFp = true := by decide
theorem bootLinked_roundtrip_no_fp_chunk_16 :
    bootLinkedChunk_16.all wordRoundtripsNoFp = true := by decide
theorem bootLinked_roundtrip_no_fp_chunk_17 :
    bootLinkedChunk_17.all wordRoundtripsNoFp = true := by decide

theorem vectorLinked_roundtrip_no_fp_slot_0 :
    vecSlotTmpl_0.all wordRoundtripsNoFp = true := by decide
theorem vectorLinked_roundtrip_no_fp_slot_1 :
    vecSlotTmpl_1.all wordRoundtripsNoFp = true := by decide
theorem vectorLinked_roundtrip_no_fp_slot_2 :
    vecSlotTmpl_2.all wordRoundtripsNoFp = true := by decide
theorem vectorLinked_roundtrip_no_fp_slot_3 :
    vecSlotTmpl_3.all wordRoundtripsNoFp = true := by decide
theorem vectorLinked_roundtrip_no_fp_slot_4 :
    vecSlotTmpl_4.all wordRoundtripsNoFp = true := by decide
theorem vectorLinked_roundtrip_no_fp_slot_5 :
    vecSlotTmpl_5.all wordRoundtripsNoFp = true := by decide
theorem vectorLinked_roundtrip_no_fp_slot_6 :
    vecSlotTmpl_6.all wordRoundtripsNoFp = true := by decide
theorem vectorLinked_roundtrip_no_fp_slot_7 :
    vecSlotTmpl_7.all wordRoundtripsNoFp = true := by decide
theorem vectorLinked_roundtrip_no_fp_slot_8 :
    vecSlotTmpl_8.all wordRoundtripsNoFp = true := by decide
theorem vectorLinked_roundtrip_no_fp_slot_9 :
    vecSlotTmpl_9.all wordRoundtripsNoFp = true := by decide
theorem vectorLinked_roundtrip_no_fp_slot_10 :
    vecSlotTmpl_10.all wordRoundtripsNoFp = true := by decide
theorem vectorLinked_roundtrip_no_fp_slot_11 :
    vecSlotTmpl_11.all wordRoundtripsNoFp = true := by decide
theorem vectorLinked_roundtrip_no_fp_slot_12 :
    vecSlotTmpl_12.all wordRoundtripsNoFp = true := by decide
theorem vectorLinked_roundtrip_no_fp_slot_13 :
    vecSlotTmpl_13.all wordRoundtripsNoFp = true := by decide
theorem vectorLinked_roundtrip_no_fp_slot_14 :
    vecSlotTmpl_14.all wordRoundtripsNoFp = true := by decide
theorem vectorLinked_roundtrip_no_fp_slot_15 :
    vecSlotTmpl_15.all wordRoundtripsNoFp = true := by decide

theorem vectorLinked_roundtrip_no_fp_common_0 :
    vecCommonLinked_0.all wordRoundtripsNoFp = true := by decide
theorem vectorLinked_roundtrip_no_fp_common_1 :
    vecCommonLinked_1.all wordRoundtripsNoFp = true := by decide
theorem vectorLinked_roundtrip_no_fp_common_2 :
    vecCommonLinked_2.all wordRoundtripsNoFp = true := by decide
theorem vectorLinked_roundtrip_no_fp_common_3 :
    vecCommonLinked_3.all wordRoundtripsNoFp = true := by decide

theorem bootLinkedWords_all_roundtrip_no_fp :
    bootLinkedWords.all wordRoundtripsNoFp = true := by
  unfold bootLinkedWords
  simp only [List.all_append,
    bootLinked_roundtrip_no_fp_chunk_0, bootLinked_roundtrip_no_fp_chunk_1,
    bootLinked_roundtrip_no_fp_chunk_2, bootLinked_roundtrip_no_fp_chunk_3,
    bootLinked_roundtrip_no_fp_chunk_4, bootLinked_roundtrip_no_fp_chunk_5,
    bootLinked_roundtrip_no_fp_chunk_6, bootLinked_roundtrip_no_fp_chunk_7,
    bootLinked_roundtrip_no_fp_chunk_8, bootLinked_roundtrip_no_fp_chunk_9,
    bootLinked_roundtrip_no_fp_chunk_10, bootLinked_roundtrip_no_fp_chunk_11,
    bootLinked_roundtrip_no_fp_chunk_12, bootLinked_roundtrip_no_fp_chunk_13,
    bootLinked_roundtrip_no_fp_chunk_14, bootLinked_roundtrip_no_fp_chunk_15,
    bootLinked_roundtrip_no_fp_chunk_16, bootLinked_roundtrip_no_fp_chunk_17,
    Bool.and_self]

theorem vectorLinkedWords_all_roundtrip_no_fp :
    vectorLinkedWords.all wordRoundtripsNoFp = true := by
  unfold vectorLinkedWords
  simp only [List.all_append,
    vectorLinked_roundtrip_no_fp_slot_0, vectorLinked_roundtrip_no_fp_slot_1,
    vectorLinked_roundtrip_no_fp_slot_2, vectorLinked_roundtrip_no_fp_slot_3,
    vectorLinked_roundtrip_no_fp_slot_4, vectorLinked_roundtrip_no_fp_slot_5,
    vectorLinked_roundtrip_no_fp_slot_6, vectorLinked_roundtrip_no_fp_slot_7,
    vectorLinked_roundtrip_no_fp_slot_8, vectorLinked_roundtrip_no_fp_slot_9,
    vectorLinked_roundtrip_no_fp_slot_10, vectorLinked_roundtrip_no_fp_slot_11,
    vectorLinked_roundtrip_no_fp_slot_12, vectorLinked_roundtrip_no_fp_slot_13,
    vectorLinked_roundtrip_no_fp_slot_14, vectorLinked_roundtrip_no_fp_slot_15,
    vectorLinked_roundtrip_no_fp_common_0, vectorLinked_roundtrip_no_fp_common_1,
    vectorLinked_roundtrip_no_fp_common_2, vectorLinked_roundtrip_no_fp_common_3,
    Bool.and_self]

private theorem roundtrip_of_no_fp (w : BitVec 32) (h : wordRoundtripsNoFp w = true) :
    ∃ inst : Arm64.Inst, Arm64.decodeInst w = some inst ∧ Arm64.encodeInst inst = some w := by
  unfold wordRoundtripsNoFp wordRoundtrips at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨hr, _⟩
  cases hd : Arm64.decodeInst w with
  | none => simp [hd] at hr
  | some inst =>
    simp [hd] at hr
    cases he : Arm64.encodeInst inst with
    | none => simp [he] at hr
    | some w' =>
      simp [he, beq_iff_eq] at hr
      exact ⟨inst, rfl, by rw [← hr]; exact he⟩

private theorem no_fp_of_no_fp (w : BitVec 32) (h : wordRoundtripsNoFp w = true) :
    ∀ inst : Arm64.Inst, Arm64.decodeInst w = some inst →
      match inst with
      | .simdFp _ => False
      | _ => True := by
  intro inst hd
  unfold wordRoundtripsNoFp wordNotSimdFp at h
  simp only [Bool.and_eq_true, hd] at h
  cases inst <;> simp_all

theorem bootLinkedWords_all_roundtrip :
    ∀ w ∈ bootLinkedWords,
      ∃ inst : Arm64.Inst, Arm64.decodeInst w = some inst ∧ Arm64.encodeInst inst = some w := by
  intro w hw
  exact roundtrip_of_no_fp w (List.all_eq_true.mp bootLinkedWords_all_roundtrip_no_fp w hw)

theorem vectorLinkedWords_all_roundtrip :
    ∀ w ∈ vectorLinkedWords,
      ∃ inst : Arm64.Inst, Arm64.decodeInst w = some inst ∧ Arm64.encodeInst inst = some w := by
  intro w hw
  exact roundtrip_of_no_fp w (List.all_eq_true.mp vectorLinkedWords_all_roundtrip_no_fp w hw)

theorem bootLinkedWords_zero_fp :
    ∀ w ∈ bootLinkedWords, ∀ inst : Arm64.Inst, Arm64.decodeInst w = some inst →
      match inst with
      | .simdFp _ => False
      | _ => True := by
  intro w hw
  exact no_fp_of_no_fp w (List.all_eq_true.mp bootLinkedWords_all_roundtrip_no_fp w hw)

theorem vectorLinkedWords_zero_fp :
    ∀ w ∈ vectorLinkedWords, ∀ inst : Arm64.Inst, Arm64.decodeInst w = some inst →
      match inst with
      | .simdFp _ => False
      | _ => True := by
  intro w hw
  exact no_fp_of_no_fp w (List.all_eq_true.mp vectorLinkedWords_all_roundtrip_no_fp w hw)

theorem allBootAndVectorWords_roundtrip :
    ∀ w ∈ bootLinkedWords ++ vectorLinkedWords,
      ∃ inst : Arm64.Inst, Arm64.decodeInst w = some inst ∧ Arm64.encodeInst inst = some w := by
  intro w hw
  rcases List.mem_append.mp hw with h | h
  · exact bootLinkedWords_all_roundtrip w h
  · exact vectorLinkedWords_all_roundtrip w h

theorem allBootAndVectorWords_zero_fp :
    ∀ w ∈ bootLinkedWords ++ vectorLinkedWords, ∀ inst : Arm64.Inst, Arm64.decodeInst w = some inst →
      match inst with
      | .simdFp _ => False
      | _ => True := by
  intro w hw
  rcases List.mem_append.mp hw with h | h
  · exact bootLinkedWords_zero_fp w h
  · exact vectorLinkedWords_zero_fp w h

def vectorSlotBranchWord (slot : Fin 16) : BitVec 32 :=
  0x14000000#32 ||| BitVec.ofNat 32 (512 - (slot.val * 32 + 3))

def vectorSlotMovzWord (slot : Fin 16) : BitVec 32 :=
  0xd2800001#32 ||| (BitVec.ofNat 32 slot.val <<< 5)

def vectorSlotChunk : Fin 16 → List (BitVec 32)
  | ⟨0, _⟩ => vecSlotTmpl_0 | ⟨1, _⟩ => vecSlotTmpl_1
  | ⟨2, _⟩ => vecSlotTmpl_2 | ⟨3, _⟩ => vecSlotTmpl_3
  | ⟨4, _⟩ => vecSlotTmpl_4 | ⟨5, _⟩ => vecSlotTmpl_5
  | ⟨6, _⟩ => vecSlotTmpl_6 | ⟨7, _⟩ => vecSlotTmpl_7
  | ⟨8, _⟩ => vecSlotTmpl_8 | ⟨9, _⟩ => vecSlotTmpl_9
  | ⟨10, _⟩ => vecSlotTmpl_10 | ⟨11, _⟩ => vecSlotTmpl_11
  | ⟨12, _⟩ => vecSlotTmpl_12 | ⟨13, _⟩ => vecSlotTmpl_13
  | ⟨14, _⟩ => vecSlotTmpl_14 | ⟨15, _⟩ => vecSlotTmpl_15
  | ⟨_ + 16, h⟩ => absurd h (by omega)

private theorem drop_take_head {α : Type} (xs ys : List α) (h : xs.length = 32) :
    ((xs ++ ys).drop 0).take 32 = xs := by
  rw [List.drop_zero, List.take_append, h, show 32 - 32 = 0 from Nat.sub_self 32,
      List.take_zero, List.append_nil, List.take_of_length_le (by omega)]

private theorem drop_take_step' {α : Type} (xs ys : List α) (k k' : Nat)
    (h1 : xs.length = 32) (h2 : k = k' + 32) :
    ((xs ++ ys).drop k).take 32 = (ys.drop k').take 32 := by
  rw [List.drop_append, h1, h2, show k' + 32 - 32 = k' by omega,
      List.drop_eq_nil_of_le (by omega), List.nil_append]

theorem vector_slot_slice_eq (slot : Fin 16) :
    (vectorLinkedWords.drop (slot.val * 32)).take 32 = vectorSlotChunk slot := by
  unfold vectorLinkedWords
  simp only [List.append_assoc]
  revert slot
  apply fin16_cases
  · exact drop_take_head vecSlotTmpl_0 _ rfl
  · change ((vecSlotTmpl_0 ++ _).drop 32).take 32 = vecSlotTmpl_1
    rw [drop_take_step' vecSlotTmpl_0 _ 32 0 rfl rfl]
    exact drop_take_head vecSlotTmpl_1 _ rfl
  · change ((vecSlotTmpl_0 ++ _).drop 64).take 32 = vecSlotTmpl_2
    rw [drop_take_step' vecSlotTmpl_0 _ 64 32 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_1 _ 32 0 rfl rfl]
    exact drop_take_head vecSlotTmpl_2 _ rfl
  · change ((vecSlotTmpl_0 ++ _).drop 96).take 32 = vecSlotTmpl_3
    rw [drop_take_step' vecSlotTmpl_0 _ 96 64 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_1 _ 64 32 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_2 _ 32 0 rfl rfl]
    exact drop_take_head vecSlotTmpl_3 _ rfl
  · change ((vecSlotTmpl_0 ++ _).drop 128).take 32 = vecSlotTmpl_4
    rw [drop_take_step' vecSlotTmpl_0 _ 128 96 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_1 _ 96 64 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_2 _ 64 32 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_3 _ 32 0 rfl rfl]
    exact drop_take_head vecSlotTmpl_4 _ rfl
  · change ((vecSlotTmpl_0 ++ _).drop 160).take 32 = vecSlotTmpl_5
    rw [drop_take_step' vecSlotTmpl_0 _ 160 128 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_1 _ 128 96 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_2 _ 96 64 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_3 _ 64 32 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_4 _ 32 0 rfl rfl]
    exact drop_take_head vecSlotTmpl_5 _ rfl
  · change ((vecSlotTmpl_0 ++ _).drop 192).take 32 = vecSlotTmpl_6
    rw [drop_take_step' vecSlotTmpl_0 _ 192 160 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_1 _ 160 128 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_2 _ 128 96 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_3 _ 96 64 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_4 _ 64 32 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_5 _ 32 0 rfl rfl]
    exact drop_take_head vecSlotTmpl_6 _ rfl
  · change ((vecSlotTmpl_0 ++ _).drop 224).take 32 = vecSlotTmpl_7
    rw [drop_take_step' vecSlotTmpl_0 _ 224 192 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_1 _ 192 160 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_2 _ 160 128 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_3 _ 128 96 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_4 _ 96 64 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_5 _ 64 32 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_6 _ 32 0 rfl rfl]
    exact drop_take_head vecSlotTmpl_7 _ rfl
  · change ((vecSlotTmpl_0 ++ _).drop 256).take 32 = vecSlotTmpl_8
    rw [drop_take_step' vecSlotTmpl_0 _ 256 224 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_1 _ 224 192 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_2 _ 192 160 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_3 _ 160 128 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_4 _ 128 96 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_5 _ 96 64 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_6 _ 64 32 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_7 _ 32 0 rfl rfl]
    exact drop_take_head vecSlotTmpl_8 _ rfl
  · change ((vecSlotTmpl_0 ++ _).drop 288).take 32 = vecSlotTmpl_9
    rw [drop_take_step' vecSlotTmpl_0 _ 288 256 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_1 _ 256 224 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_2 _ 224 192 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_3 _ 192 160 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_4 _ 160 128 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_5 _ 128 96 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_6 _ 96 64 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_7 _ 64 32 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_8 _ 32 0 rfl rfl]
    exact drop_take_head vecSlotTmpl_9 _ rfl
  · change ((vecSlotTmpl_0 ++ _).drop 320).take 32 = vecSlotTmpl_10
    rw [drop_take_step' vecSlotTmpl_0 _ 320 288 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_1 _ 288 256 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_2 _ 256 224 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_3 _ 224 192 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_4 _ 192 160 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_5 _ 160 128 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_6 _ 128 96 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_7 _ 96 64 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_8 _ 64 32 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_9 _ 32 0 rfl rfl]
    exact drop_take_head vecSlotTmpl_10 _ rfl
  · change ((vecSlotTmpl_0 ++ _).drop 352).take 32 = vecSlotTmpl_11
    rw [drop_take_step' vecSlotTmpl_0 _ 352 320 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_1 _ 320 288 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_2 _ 288 256 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_3 _ 256 224 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_4 _ 224 192 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_5 _ 192 160 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_6 _ 160 128 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_7 _ 128 96 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_8 _ 96 64 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_9 _ 64 32 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_10 _ 32 0 rfl rfl]
    exact drop_take_head vecSlotTmpl_11 _ rfl
  · change ((vecSlotTmpl_0 ++ _).drop 384).take 32 = vecSlotTmpl_12
    rw [drop_take_step' vecSlotTmpl_0 _ 384 352 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_1 _ 352 320 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_2 _ 320 288 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_3 _ 288 256 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_4 _ 256 224 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_5 _ 224 192 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_6 _ 192 160 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_7 _ 160 128 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_8 _ 128 96 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_9 _ 96 64 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_10 _ 64 32 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_11 _ 32 0 rfl rfl]
    exact drop_take_head vecSlotTmpl_12 _ rfl
  · change ((vecSlotTmpl_0 ++ _).drop 416).take 32 = vecSlotTmpl_13
    rw [drop_take_step' vecSlotTmpl_0 _ 416 384 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_1 _ 384 352 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_2 _ 352 320 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_3 _ 320 288 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_4 _ 288 256 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_5 _ 256 224 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_6 _ 224 192 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_7 _ 192 160 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_8 _ 160 128 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_9 _ 128 96 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_10 _ 96 64 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_11 _ 64 32 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_12 _ 32 0 rfl rfl]
    exact drop_take_head vecSlotTmpl_13 _ rfl
  · change ((vecSlotTmpl_0 ++ _).drop 448).take 32 = vecSlotTmpl_14
    rw [drop_take_step' vecSlotTmpl_0 _ 448 416 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_1 _ 416 384 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_2 _ 384 352 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_3 _ 352 320 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_4 _ 320 288 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_5 _ 288 256 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_6 _ 256 224 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_7 _ 224 192 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_8 _ 192 160 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_9 _ 160 128 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_10 _ 128 96 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_11 _ 96 64 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_12 _ 64 32 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_13 _ 32 0 rfl rfl]
    exact drop_take_head vecSlotTmpl_14 _ rfl
  · change ((vecSlotTmpl_0 ++ _).drop 480).take 32 = vecSlotTmpl_15
    rw [drop_take_step' vecSlotTmpl_0 _ 480 448 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_1 _ 448 416 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_2 _ 416 384 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_3 _ 384 352 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_4 _ 352 320 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_5 _ 320 288 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_6 _ 288 256 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_7 _ 256 224 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_8 _ 224 192 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_9 _ 192 160 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_10 _ 160 128 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_11 _ 128 96 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_12 _ 96 64 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_13 _ 64 32 rfl rfl]
    rw [drop_take_step' vecSlotTmpl_14 _ 32 0 rfl rfl]
    exact drop_take_head vecSlotTmpl_15 _ rfl

theorem vector_slot_prologue_exact (slot : Fin 16) :
    (vectorSlotChunk slot)[0]? = some 0xd104c3ff#32 ∧
    (vectorSlotChunk slot)[1]? = some 0xa90007e0#32 ∧
    (vectorSlotChunk slot)[2]? = some (vectorSlotMovzWord slot) ∧
    (vectorSlotChunk slot)[3]? = some (vectorSlotBranchWord slot) := by
  revert slot; apply fin16_cases <;> decide

theorem vector_slot_prologue_decodes (slot : Fin 16) :
    Arm64.decodeInst 0xd104c3ff#32 =
      some (.dataProcImm (.subImm true false 0x130#12 31#5 31#5)) ∧
    Arm64.decodeInst 0xa90007e0#32 =
      some (.loadStore (.stp .x64 0#5 1#5 31#5 (.signedOffset 0#7))) ∧
    Arm64.decodeInst (vectorSlotMovzWord slot) =
      some (.dataProcImm (.movz true 0#2 (BitVec.ofNat 16 slot.val) 1#5)) ∧
    Arm64.decodeInst (vectorSlotBranchWord slot) =
      some (.branchSys (.b (BitVec.ofNat 26 (512 - (slot.val * 32 + 3))))) := by
  revert slot; apply fin16_cases <;> decide

theorem vector_slot_nops_exact (slot : Fin 16) :
    ((vectorSlotChunk slot).drop 4).all (· == 0xd503201f#32) = true := by
  revert slot; apply fin16_cases <;> decide

private theorem writeByte_read_ne (m : Arm64.MemMap) (a b : BitVec 64) (v : BitVec 8)
    (h : a ≠ b) : (m.writeByte a v).readByte b = m.readByte b := by
  simp [Arm64.MemMap.writeByte, Ne.symm h]

private theorem bv64_add_sub_cancel_left (a b : BitVec 64) : (a + b) - a = b := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_add]
  omega

private theorem add_ofNat_ne (a : BitVec 64) (i j : Nat) (hi : i < 16) (hj : j < 16) (hij : i ≠ j) :
    a + BitVec.ofNat 64 i ≠ a + BitVec.ofNat 64 j := by
  intro heq
  have hsub := congrArg (fun x => (x - a).toNat) heq
  have hl : (a + BitVec.ofNat 64 i - a).toNat = i := by
    rw [bv64_add_sub_cancel_left, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have hr : (a + BitVec.ofNat 64 j - a).toNat = j := by
    rw [bv64_add_sub_cancel_left, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  rw [hl, hr] at hsub
  exact hij hsub

private theorem writeLe64_read_self (m : Arm64.MemMap) (a v : BitVec 64) :
    (m.writeLe64 a v).readLe64 a = v := by
  have hne0 : ∀ d : Nat, 1 ≤ d → d < 8 → a + BitVec.ofNat 64 d ≠ a := by
    intro d h1 h2
    have := add_ofNat_ne a d 0 (by omega) (by omega) (by omega)
    have hz : a + BitVec.ofNat 64 0 = a := BitVec.add_zero a
    rwa [hz] at this
  have hb0 : (m.writeLe64 a v).readByte a = BitVec.extractLsb' 0 8 v := by
    unfold Arm64.MemMap.writeLe64
    rw [writeByte_read_ne _ _ _ _ (hne0 7 (by omega) (by omega))]
    rw [writeByte_read_ne _ _ _ _ (hne0 6 (by omega) (by omega))]
    rw [writeByte_read_ne _ _ _ _ (hne0 5 (by omega) (by omega))]
    rw [writeByte_read_ne _ _ _ _ (hne0 4 (by omega) (by omega))]
    rw [writeByte_read_ne _ _ _ _ (hne0 3 (by omega) (by omega))]
    rw [writeByte_read_ne _ _ _ _ (hne0 2 (by omega) (by omega))]
    rw [writeByte_read_ne _ _ _ _ (hne0 1 (by omega) (by omega))]
    simp [Arm64.MemMap.writeByte]
  have hb1 : (m.writeLe64 a v).readByte (a + 1#64) = BitVec.extractLsb' 8 8 v := by
    unfold Arm64.MemMap.writeLe64
    simp [Arm64.MemMap.writeByte,
      add_ofNat_ne a 1 7 (by omega) (by omega) (by omega),
      add_ofNat_ne a 1 6 (by omega) (by omega) (by omega),
      add_ofNat_ne a 1 5 (by omega) (by omega) (by omega),
      add_ofNat_ne a 1 4 (by omega) (by omega) (by omega),
      add_ofNat_ne a 1 3 (by omega) (by omega) (by omega),
      add_ofNat_ne a 1 2 (by omega) (by omega) (by omega)]
  have hb2 : (m.writeLe64 a v).readByte (a + 2#64) = BitVec.extractLsb' 16 8 v := by
    unfold Arm64.MemMap.writeLe64
    simp [Arm64.MemMap.writeByte,
      add_ofNat_ne a 2 7 (by omega) (by omega) (by omega),
      add_ofNat_ne a 2 6 (by omega) (by omega) (by omega),
      add_ofNat_ne a 2 5 (by omega) (by omega) (by omega),
      add_ofNat_ne a 2 4 (by omega) (by omega) (by omega),
      add_ofNat_ne a 2 3 (by omega) (by omega) (by omega)]
  have hb3 : (m.writeLe64 a v).readByte (a + 3#64) = BitVec.extractLsb' 24 8 v := by
    unfold Arm64.MemMap.writeLe64
    simp [Arm64.MemMap.writeByte,
      add_ofNat_ne a 3 7 (by omega) (by omega) (by omega),
      add_ofNat_ne a 3 6 (by omega) (by omega) (by omega),
      add_ofNat_ne a 3 5 (by omega) (by omega) (by omega),
      add_ofNat_ne a 3 4 (by omega) (by omega) (by omega)]
  have hb4 : (m.writeLe64 a v).readByte (a + 4#64) = BitVec.extractLsb' 32 8 v := by
    unfold Arm64.MemMap.writeLe64
    simp [Arm64.MemMap.writeByte,
      add_ofNat_ne a 4 7 (by omega) (by omega) (by omega),
      add_ofNat_ne a 4 6 (by omega) (by omega) (by omega),
      add_ofNat_ne a 4 5 (by omega) (by omega) (by omega)]
  have hb5 : (m.writeLe64 a v).readByte (a + 5#64) = BitVec.extractLsb' 40 8 v := by
    unfold Arm64.MemMap.writeLe64
    simp [Arm64.MemMap.writeByte,
      add_ofNat_ne a 5 7 (by omega) (by omega) (by omega),
      add_ofNat_ne a 5 6 (by omega) (by omega) (by omega)]
  have hb6 : (m.writeLe64 a v).readByte (a + 6#64) = BitVec.extractLsb' 48 8 v := by
    unfold Arm64.MemMap.writeLe64
    simp [Arm64.MemMap.writeByte,
      add_ofNat_ne a 6 7 (by omega) (by omega) (by omega)]
  have hb7 : (m.writeLe64 a v).readByte (a + 7#64) = BitVec.extractLsb' 56 8 v := by
    unfold Arm64.MemMap.writeLe64
    simp [Arm64.MemMap.writeByte]
  unfold Arm64.MemMap.readLe64
  rw [hb7, hb6, hb5, hb4, hb3, hb2, hb1, hb0]
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [BitVec.getLsbD_append]
  have hbytebit : ∀ (j : Nat) (b : Nat), b < 8 →
      (BitVec.extractLsb' (j * 8) 8 v).getLsbD b = v.getLsbD (j * 8 + b) := by
    intro j b hb
    simp [hb]
  by_cases c0 : k < 8
  · rw [ite_eq_left c0]; simpa using hbytebit 0 k c0
  · rw [ite_eq_right c0]
    by_cases c1 : k < 16
    · rw [ite_eq_left (by omega : k - 8 < 8)]
      have := hbytebit 1 (k - 8) (by omega)
      simpa [show 8 + (k - 8) = k by omega] using this
    · rw [ite_eq_right (by omega : ¬(k - 8 < 8))]
      by_cases c2 : k < 24
      · rw [ite_eq_left (by omega : k - 8 - 8 < 8)]
        have := hbytebit 2 (k - 8 - 8) (by omega)
        simpa [show 16 + (k - 8 - 8) = k by omega] using this
      · rw [ite_eq_right (by omega : ¬(k - 8 - 8 < 8))]
        by_cases c3 : k < 32
        · rw [ite_eq_left (by omega : k - 8 - 8 - 8 < 8)]
          have := hbytebit 3 (k - 8 - 8 - 8) (by omega)
          simpa [show 24 + (k - 8 - 8 - 8) = k by omega] using this
        · rw [ite_eq_right (by omega : ¬(k - 8 - 8 - 8 < 8))]
          by_cases c4 : k < 40
          · rw [ite_eq_left (by omega : k - 8 - 8 - 8 - 8 < 8)]
            have := hbytebit 4 (k - 8 - 8 - 8 - 8) (by omega)
            simpa [show 32 + (k - 8 - 8 - 8 - 8) = k by omega] using this
          · rw [ite_eq_right (by omega : ¬(k - 8 - 8 - 8 - 8 < 8))]
            by_cases c5 : k < 48
            · rw [ite_eq_left (by omega : k - 8 - 8 - 8 - 8 - 8 < 8)]
              have := hbytebit 5 (k - 8 - 8 - 8 - 8 - 8) (by omega)
              simpa [show 40 + (k - 8 - 8 - 8 - 8 - 8) = k by omega] using this
            · rw [ite_eq_right (by omega : ¬(k - 8 - 8 - 8 - 8 - 8 < 8))]
              by_cases c6 : k < 56
              · rw [ite_eq_left (by omega : k - 8 - 8 - 8 - 8 - 8 - 8 < 8)]
                have := hbytebit 6 (k - 8 - 8 - 8 - 8 - 8 - 8) (by omega)
                simpa [show 48 + (k - 8 - 8 - 8 - 8 - 8 - 8) = k by omega] using this
              · rw [ite_eq_right (by omega : ¬(k - 8 - 8 - 8 - 8 - 8 - 8 < 8))]
                have := hbytebit 7 (k - 8 - 8 - 8 - 8 - 8 - 8 - 8) (by omega)
                simpa [show 56 + (k - 8 - 8 - 8 - 8 - 8 - 8 - 8) = k by omega] using this

private theorem writeLe64_read_pair_lo (m : Arm64.MemMap) (a v0 v1 : BitVec 64) :
    ((m.writeLe64 a v0).writeLe64 (a + 8#64) v1).readLe64 a = v0 := by
  have hne : ∀ i j : Nat, i < 8 → j < 8 → (a + 8#64) + BitVec.ofNat 64 i ≠ a + BitVec.ofNat 64 j := by
    intro i j hi hj
    rw [BitVec.add_assoc]
    have h8 : (8#64 : BitVec 64) + BitVec.ofNat 64 i = BitVec.ofNat 64 (8 + i) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add]
      have h8n : (8#64 : BitVec 64).toNat = 8 := rfl
      rw [h8n, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      simp only [Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 8 + i < 2 ^ 64)]
    rw [h8]
    exact add_ofNat_ne a (8 + i) j (by omega) (by omega) (by omega)
  have hrb : ∀ j : Nat, j < 8 →
      ((m.writeLe64 a v0).writeLe64 (a + 8#64) v1).readByte (a + BitVec.ofNat 64 j) =
      (m.writeLe64 a v0).readByte (a + BitVec.ofNat 64 j) := by
    intro j hj
    unfold Arm64.MemMap.writeLe64
    rw [writeByte_read_ne _ _ _ _ (hne 7 j (by omega) hj)]
    rw [writeByte_read_ne _ _ _ _ (hne 6 j (by omega) hj)]
    rw [writeByte_read_ne _ _ _ _ (hne 5 j (by omega) hj)]
    rw [writeByte_read_ne _ _ _ _ (hne 4 j (by omega) hj)]
    rw [writeByte_read_ne _ _ _ _ (hne 3 j (by omega) hj)]
    rw [writeByte_read_ne _ _ _ _ (hne 2 j (by omega) hj)]
    rw [writeByte_read_ne _ _ _ _ (hne 1 j (by omega) hj)]
    have h0 := hne 0 j (by omega) hj
    have h0' : (a + 8#64) ≠ a + BitVec.ofNat 64 j := by
      have : (a + 8#64) + BitVec.ofNat 64 0 = a + 8#64 := BitVec.add_zero _
      rwa [this] at h0
    rw [writeByte_read_ne _ _ _ _ h0']
  unfold Arm64.MemMap.readLe64
  have h0 : ((m.writeLe64 a v0).writeLe64 (a + 8#64) v1).readByte a = (m.writeLe64 a v0).readByte a := by
    simpa using hrb 0 (by omega)
  rw [hrb 7 (by omega), hrb 6 (by omega), hrb 5 (by omega), hrb 4 (by omega),
      hrb 3 (by omega), hrb 2 (by omega), hrb 1 (by omega), h0]
  exact writeLe64_read_self m a v0

private theorem isAligned_4_add (base : BitVec 64) (off : Nat)
    (hbase : base.toNat % 4 = 0) (hoff : off % 4 = 0) :
    Arm64.isAligned (base + BitVec.ofNat 64 off) 4 = true := by
  unfold Arm64.isAligned
  simp only [show ¬(4 ≤ 1) by omega, ite_false, beq_iff_eq]
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem isAligned_4_add4 (pc : BitVec 64) (h : Arm64.isAligned pc 4 = true) :
    Arm64.isAligned (pc + 4#64) 4 = true := by
  unfold Arm64.isAligned at h ⊢
  simp only [show ¬(4 ≤ 1) by omega, ite_false, beq_iff_eq] at h ⊢
  rw [BitVec.toNat_add]
  have h4 : (4#64 : BitVec 64).toNat = 4 := rfl
  rw [h4]; omega

private theorem clear_btype_il_id (pe : Arm64.ArchState)
    (hil : pe.pstate.il = false) (hb : pe.pstate.btype = 0#2) :
    { pe with pstate := { pe.pstate with il := false, btype := 0#2 } } = pe := by
  cases pe with | mk gprs sp0 sp1 sp2 sp3 pc ps vr zr vl pr ffr fpcr fpsr sr excl mem hlt wt =>
    cases ps with | mk n z c v el sp d a i f pan uao dit tco ssbs il ss bt =>
      have hil' : il = false := hil
      have hbt' : bt = 0#2 := hb
      subst hil'; subst hbt'
      rfl

private theorem stepPe_dataProcImm (st : Arm64.SystemState) (i : Arm64.DataProcImmInst)
    (w : BitVec 32)
    (hirq : Arm64.pendingIrqFiring st = none)
    (hil : st.pe.pstate.il = false)
    (halign : Arm64.isAligned st.pe.pc 4 = true)
    (hno_mmu : st.vmsaCfg.mmuEnabled = false)
    (hbtype : st.pe.pstate.btype = 0#2)
    (hfetch : Arm64.fetchWord32 st.caches st.vmsaCfg.coreId st.pe.pc = w)
    (hdec : Arm64.decodeInst w = some (.dataProcImm i))
    (pe' : Arm64.ArchState)
    (hexec : Arm64.execDataProcImm i st.pe = Except.ok pe') :
    Arm64.stepPe st = { st with pe := pe' } := by
  have hcl := clear_btype_il_id st.pe hil hbtype
  simp [Arm64.stepPe, hirq, hil, halign, Arm64.translateVa, hno_mmu, hfetch, hdec, hbtype]
  have hx : Arm64.execDataProcImm i
      { st.pe with pstate := { st.pe.pstate with il := false, btype := 0#2 } } = Except.ok pe' := by
    rwa [hcl]
  rw [show Arm64.execDataProcImm i _ = Except.ok pe' from hx]

private theorem clearExclOnStore_pstate (s : Arm64.ArchState) (a : BitVec 64) (sz : Nat) :
    (Arm64.clearExclOnStore s a sz).pstate = s.pstate := by
  unfold Arm64.clearExclOnStore; split <;> rfl

private theorem clearExclOnStore_pc (s : Arm64.ArchState) (a : BitVec 64) (sz : Nat) :
    (Arm64.clearExclOnStore s a sz).pc = s.pc := by
  unfold Arm64.clearExclOnStore; split <;> rfl

private theorem clearExclOnStore_mem (s : Arm64.ArchState) (a : BitVec 64) (sz : Nat) :
    (Arm64.clearExclOnStore s a sz).mem = s.mem := by
  unfold Arm64.clearExclOnStore; split <;> rfl

private theorem clearExclOnStore_gprs (s : Arm64.ArchState) (a : BitVec 64) (sz : Nat) :
    (Arm64.clearExclOnStore s a sz).gprs = s.gprs := by
  unfold Arm64.clearExclOnStore; split <;> rfl

private theorem clearExclOnStore_readSp (s : Arm64.ArchState) (a : BitVec 64) (sz : Nat) :
    Arm64.readSp (Arm64.clearExclOnStore s a sz) = Arm64.readSp s := by
  unfold Arm64.clearExclOnStore; split <;> rfl

private theorem stepPe_loadStore (st : Arm64.SystemState) (i : Arm64.LoadStoreInst)
    (w : BitVec 32)
    (hirq : Arm64.pendingIrqFiring st = none)
    (hil : st.pe.pstate.il = false)
    (halign : Arm64.isAligned st.pe.pc 4 = true)
    (hno_mmu : st.vmsaCfg.mmuEnabled = false)
    (hbtype : st.pe.pstate.btype = 0#2)
    (hfetch : Arm64.fetchWord32 st.caches st.vmsaCfg.coreId st.pe.pc = w)
    (hdec : Arm64.decodeInst w = some (.loadStore i))
    (pe' : Arm64.ArchState)
    (hexec : Arm64.execLoadStore (Arm64.systemMemBus st) i st.pe = Except.ok pe') :
    Arm64.stepPe st =
      { st with
        pe := { pe' with pc := pe'.pc + 4#64 }
        caches := Arm64.syncStoreToCaches st st.pe pe' i } := by
  have hcl := clear_btype_il_id st.pe hil hbtype
  simp [Arm64.stepPe, hirq, hil, halign, Arm64.translateVa, hno_mmu, hfetch, hdec, hbtype]
  have hx : Arm64.execLoadStore (Arm64.systemMemBus st) i
      { st.pe with pstate := { st.pe.pstate with il := false, btype := 0#2 } } = Except.ok pe' := by
    rwa [hcl]
  rw [show Arm64.execLoadStore (Arm64.systemMemBus st) i _ = Except.ok pe' from hx]
  simp only [hcl]

private theorem stepPe_branchSys_none (st : Arm64.SystemState) (i : Arm64.BranchSysInst)
    (w : BitVec 32)
    (hirq : Arm64.pendingIrqFiring st = none)
    (hil : st.pe.pstate.il = false)
    (halign : Arm64.isAligned st.pe.pc 4 = true)
    (hno_mmu : st.vmsaCfg.mmuEnabled = false)
    (hbtype : st.pe.pstate.btype = 0#2)
    (hfetch : Arm64.fetchWord32 st.caches st.vmsaCfg.coreId st.pe.pc = w)
    (hdec : Arm64.decodeInst w = some (.branchSys i))
    (pe' : Arm64.ArchState)
    (hexec : Arm64.execBranchSys i st.pe = Except.ok (pe', none)) :
    Arm64.stepPe st = { st with pe := pe' } := by
  have hcl := clear_btype_il_id st.pe hil hbtype
  simp [Arm64.stepPe, hirq, hil, halign, Arm64.translateVa, hno_mmu, hfetch, hdec, hbtype]
  have hx : Arm64.execBranchSys i
      { st.pe with pstate := { st.pe.pstate with il := false, btype := 0#2 } } = Except.ok (pe', none) := by
    rwa [hcl]
  rw [show Arm64.execBranchSys i _ = Except.ok (pe', none) from hx]

private theorem stepPe_branchSys_isb (st : Arm64.SystemState)
    (w : BitVec 32)
    (hirq : Arm64.pendingIrqFiring st = none)
    (hil : st.pe.pstate.il = false)
    (halign : Arm64.isAligned st.pe.pc 4 = true)
    (hno_mmu : st.vmsaCfg.mmuEnabled = false)
    (hbtype : st.pe.pstate.btype = 0#2)
    (hfetch : Arm64.fetchWord32 st.caches st.vmsaCfg.coreId st.pe.pc = w)
    (hdec : Arm64.decodeInst w = some (.branchSys .isb)) :
    Arm64.stepPe st = { st with pe := { st.pe with pc := st.pe.pc + 4#64 } } := by
  have hcl := clear_btype_il_id st.pe hil hbtype
  have hx : Arm64.execBranchSys .isb st.pe =
      Except.ok ({ st.pe with pc := st.pe.pc + 4#64 }, some .instSyncBarrier) := by
    simp [Arm64.execBranchSys, Arm64.checkIllegalState, hil]
  simp [Arm64.stepPe, hirq, hil, halign, Arm64.translateVa, hno_mmu, hfetch, hdec, hbtype]
  have hx' : Arm64.execBranchSys .isb
      { st.pe with pstate := { st.pe.pstate with il := false, btype := 0#2 } } =
      Except.ok ({ st.pe with pc := st.pe.pc + 4#64 }, some .instSyncBarrier) := by
    rwa [hcl]
  rw [show Arm64.execBranchSys .isb _ = Except.ok ({ st.pe with pc := st.pe.pc + 4#64 }, some .instSyncBarrier) from hx']
  rfl

private theorem writeGpr64_readSp (s : Arm64.ArchState) (r : BitVec 5) (v : BitVec 64) :
    Arm64.readSp (Arm64.writeGpr64 s r v) = Arm64.readSp s := by
  unfold Arm64.readSp Arm64.writeGpr64
  split <;> rfl

private theorem writeGpr64_mem (s : Arm64.ArchState) (r : BitVec 5) (v : BitVec 64) :
    (Arm64.writeGpr64 s r v).mem = s.mem := by
  unfold Arm64.writeGpr64
  split <;> rfl

private theorem writeGpr64_pstate (s : Arm64.ArchState) (r : BitVec 5) (v : BitVec 64) :
    (Arm64.writeGpr64 s r v).pstate = s.pstate := by
  unfold Arm64.writeGpr64
  split <;> rfl

private theorem writeGpr64_pc (s : Arm64.ArchState) (r : BitVec 5) (v : BitVec 64) :
    (Arm64.writeGpr64 s r v).pc = s.pc := by
  unfold Arm64.writeGpr64
  split <;> rfl

private theorem writeGpr64_read_ne (s : Arm64.ArchState) (r1 r2 : BitVec 5) (v : BitVec 64)
    (hne : r1 ≠ r2) :
    Arm64.readGpr64 (Arm64.writeGpr64 s r1 v) r2 = Arm64.readGpr64 s r2 := by
  unfold Arm64.readGpr64 Arm64.writeGpr64
  by_cases h1 : r1.toNat < 31
  · by_cases h2 : r2.toNat < 31
    · have hfne : (⟨r2.toNat, h2⟩ : Fin 31) ≠ ⟨r1.toNat, h1⟩ := by
        intro heq
        apply hne
        apply BitVec.eq_of_toNat_eq
        exact (congrArg Fin.val heq).symm
      simp [h1, h2, hfne]
    · simp [h2]
  · simp [h1]

private theorem writeGpr64_read_self (s : Arm64.ArchState) (r : BitVec 5) (v : BitVec 64)
    (hr : r.toNat < 31) :
    Arm64.readGpr64 (Arm64.writeGpr64 s r v) r = v := by
  simp [Arm64.readGpr64, Arm64.writeGpr64, hr]

private theorem writeSp_pstate (s : Arm64.ArchState) (v : BitVec 64) :
    (Arm64.writeSp s v).pstate = s.pstate := by
  unfold Arm64.writeSp
  cases s.pstate.spSel <;> cases s.pstate.el <;> rfl

private theorem writeSp_pc (s : Arm64.ArchState) (v : BitVec 64) :
    (Arm64.writeSp s v).pc = s.pc := by
  unfold Arm64.writeSp
  cases s.pstate.spSel <;> cases s.pstate.el <;> rfl

private theorem writeSp_mem (s : Arm64.ArchState) (v : BitVec 64) :
    (Arm64.writeSp s v).mem = s.mem := by
  unfold Arm64.writeSp
  cases s.pstate.spSel <;> cases s.pstate.el <;> rfl

private theorem writeSp_gprs (s : Arm64.ArchState) (v : BitVec 64) :
    (Arm64.writeSp s v).gprs = s.gprs := by
  unfold Arm64.writeSp
  cases s.pstate.spSel <;> cases s.pstate.el <;> rfl

private theorem readSp_writeSp (s : Arm64.ArchState) (v : BitVec 64) :
    Arm64.readSp (Arm64.writeSp s v) = v := by
  unfold Arm64.readSp Arm64.writeSp
  cases hs : s.pstate.spSel <;> cases he : s.pstate.el <;> simp [hs, he]

private theorem pendingIrqFiring_of_pstate_eq (st1 st2 : Arm64.SystemState)
    (hp : st1.pe.pstate = st2.pe.pstate)
    (hg : st1.gic = st2.gic)
    (hi : st1.pendingIrq = st2.pendingIrq)
    (hf : st1.pendingFiq = st2.pendingFiq) :
    Arm64.pendingIrqFiring st1 = Arm64.pendingIrqFiring st2 := by
  unfold Arm64.pendingIrqFiring
  rw [hp, hg, hi, hf]

private theorem fetchWord32_syncStore_stp_eq (st : Arm64.SystemState) (pe1 pe2 : Arm64.ArchState)
    (rt rt2 rn : Arm64.GprIdx) (imm7 : BitVec 7) (a : BitVec 64) :
    Arm64.fetchWord32 (Arm64.syncStoreToCaches st pe1 pe2 (.stp .x64 rt rt2 rn (.signedOffset imm7))) st.vmsaCfg.coreId a =
    Arm64.fetchWord32 st.caches st.vmsaCfg.coreId a := by
  have hcpuWrite : ∀ (c : Arm64.LineState) (core : Nat) (pa : BitVec 64) (b : BitVec 8) (x : BitVec 64),
      Arm64.cpuFetchIcache (Arm64.cpuWrite c core pa b) core x = Arm64.cpuFetchIcache c core x := by
    intros; simp [Arm64.cpuFetchIcache, Arm64.cpuWrite]
  have hstlr : ∀ (c : Arm64.LineState) (core : Nat) (pa : BitVec 64) (b : BitVec 8) (x : BitVec 64),
      Arm64.cpuFetchIcache (Arm64.stlrByte c core pa b) core x = Arm64.cpuFetchIcache c core x := by
    intros; rfl
  have hwb : ∀ (n : Nat) (c : Arm64.LineState) (core : Nat) (m : Arm64.MemMap) (pa : BitVec 64) (rel : Bool) (x : BitVec 64),
      Arm64.cpuFetchIcache (Arm64.writeBytesToCache c core m pa rel n) core x = Arm64.cpuFetchIcache c core x := by
    intro n; induction n with
    | zero => intros; rfl
    | succ k ih =>
      intro c core m pa rel x; simp only [Arm64.writeBytesToCache]; rw [ih]
      cases rel
      · exact hcpuWrite _ _ _ _ _
      · exact hstlr _ _ _ _ _
  have hwbVa : ∀ (n : Nat) (c : Arm64.LineState) (va : BitVec 64) (unpriv rel : Bool) (x : BitVec 64),
      Arm64.cpuFetchIcache (Arm64.writeBytesToCacheByVa st pe1 pe2 c va unpriv rel n) st.vmsaCfg.coreId x =
      Arm64.cpuFetchIcache c st.vmsaCfg.coreId x := by
    intro n; induction n with
    | zero => intros; rfl
    | succ k ih =>
      intro c va unpriv rel x; simp only [Arm64.writeBytesToCacheByVa]; rw [ih]
      cases Arm64.translateVa st pe1 (va + BitVec.ofNat 64 k) .write unpriv with
      | error _ => rfl
      | ok _ =>
        cases rel
        · exact hcpuWrite _ _ _ _ _
        · exact hstlr _ _ _ _ _
  have hrec : ∀ (c : Arm64.LineState) (va : BitVec 64) (sz : Nat) (unpriv rel : Bool) (x : BitVec 64),
      Arm64.cpuFetchIcache (
        if sz == 0 then c
        else if (va.toNat / 4096) == ((va + BitVec.ofNat 64 (sz - 1)).toNat / 4096) then
          match Arm64.translateVa st pe1 va .write unpriv with
          | Except.ok tr => Arm64.writeBytesToCache c st.vmsaCfg.coreId pe2.mem tr.pa rel sz
          | Except.error _ => c
        else Arm64.writeBytesToCacheByVa st pe1 pe2 c va unpriv rel sz) st.vmsaCfg.coreId x =
      Arm64.cpuFetchIcache c st.vmsaCfg.coreId x := by
    intro c va sz unpriv rel x
    split
    · rfl
    · split
      · cases Arm64.translateVa st pe1 va .write unpriv with
        | error _ => rfl
        | ok tr => exact hwb sz c st.vmsaCfg.coreId pe2.mem tr.pa rel x
      · exact hwbVa sz c va unpriv rel x
  have hstep : ∀ (x : BitVec 64),
      Arm64.cpuFetchIcache (Arm64.syncStoreToCaches st pe1 pe2 (.stp .x64 rt rt2 rn (.signedOffset imm7))) st.vmsaCfg.coreId x =
      Arm64.cpuFetchIcache st.caches st.vmsaCfg.coreId x := by
    intro x
    unfold Arm64.syncStoreToCaches
    dsimp only
    exact (hrec _ _ _ _ _ x).trans (hrec _ _ _ _ _ x)
  unfold Arm64.fetchWord32
  rw [hstep, hstep, hstep, hstep]

private theorem bitvec64_sub_304_eq (sp0 : BitVec 64) :
    (Arm64.addWithCarry64 sp0 (~~~(0x130#64 : BitVec 64)) true).1 = sp0 - 304#64 := by
  unfold Arm64.addWithCarry64
  apply BitVec.eq_of_toNat_eq
  simp only [ite_true, BitVec.toNat_ofNat, BitVec.toNat_not, BitVec.toNat_sub]
  change (sp0.toNat + (2 ^ 64 - 1 - 304) + 1) % 2 ^ 64 = (2 ^ 64 - 304 + sp0.toNat) % 2 ^ 64
  congr 1; omega

private theorem bitvec64_sub_296_eq (sp0 : BitVec 64) :
    sp0 - 296#64 = (sp0 - 304#64) + 8#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_sub]
  have h304 : (304#64 : BitVec 64).toNat = 304 := rfl
  have h296 : (296#64 : BitVec 64).toNat = 296 := rfl
  have h8 : (8#64 : BitVec 64).toNat = 8 := rfl
  rw [h304, h296, h8]; omega

theorem vector_slot_prologue_stepPe (slot : Fin 16) (st : Arm64.SystemState) (base : BitVec 64)
    (hirq : Arm64.pendingIrqFiring st = none)
    (hil : st.pe.pstate.il = false)
    (hbtype : st.pe.pstate.btype = 0#2)
    (hno_mmu : st.vmsaCfg.mmuEnabled = false)
    (hno_pan : st.vmsaCfg.checkPan = false)
    (hnot_dev : st.vmsaCfg.isDevice (Arm64.readSp st.pe - 304#64) = false ∧ st.vmsaCfg.isDevice (Arm64.readSp st.pe - 296#64) = false)
    (hbase : base.toNat % 4 = 0)
    (hpc : st.pe.pc = base + BitVec.ofNat 64 (slot.val * 128))
    (hfetch0 : Arm64.fetchWord32 st.caches st.vmsaCfg.coreId st.pe.pc = 0xd104c3ff#32)
    (hfetch1 : Arm64.fetchWord32 st.caches st.vmsaCfg.coreId (st.pe.pc + 4#64) = 0xa90007e0#32)
    (hfetch2 : Arm64.fetchWord32 st.caches st.vmsaCfg.coreId (st.pe.pc + 8#64) = vectorSlotMovzWord slot)
    (hfetch3 : Arm64.fetchWord32 st.caches st.vmsaCfg.coreId (st.pe.pc + 12#64) = vectorSlotBranchWord slot) :
    let st' := Arm64.runSteps 4 st
    let sp0 := Arm64.readSp st.pe
    Arm64.readSp st'.pe = sp0 - 304#64 ∧
    st'.pe.mem.readLe64 (sp0 - 304#64) = Arm64.readGpr64 st.pe 0#5 ∧
    st'.pe.mem.readLe64 (sp0 - 296#64) = Arm64.readGpr64 st.pe 1#5 ∧
    Arm64.readGpr64 st'.pe 1#5 = BitVec.ofNat 64 slot.val ∧
    (∀ r : BitVec 5, 2 ≤ r.toNat → r.toNat ≤ 30 → Arm64.readGpr64 st'.pe r = Arm64.readGpr64 st.pe r) ∧
    st'.pe.pc = base + 0x800#64 := by
  dsimp only
  obtain ⟨hd0, hd1, hd2, hd3⟩ := vector_slot_prologue_decodes slot
  let sp0 := Arm64.readSp st.pe
  let sp1 := sp0 - 304#64
  have h296 : sp0 - 296#64 = sp1 + 8#64 := bitvec64_sub_296_eq sp0
  have ha0 : Arm64.isAligned st.pe.pc 4 = true := by
    rw [hpc]; exact isAligned_4_add base (slot.val * 128) hbase (by omega)
  have ha1 : Arm64.isAligned (st.pe.pc + 4#64) 4 = true := isAligned_4_add4 st.pe.pc ha0
  have ha2 : Arm64.isAligned (st.pe.pc + 8#64) 4 = true := by
    have : st.pe.pc + 8#64 = (st.pe.pc + 4#64) + 4#64 := by rw [BitVec.add_assoc]; rfl
    rw [this]; exact isAligned_4_add4 _ ha1
  have ha3 : Arm64.isAligned (st.pe.pc + 12#64) 4 = true := by
    have : st.pe.pc + 12#64 = (st.pe.pc + 8#64) + 4#64 := by rw [BitVec.add_assoc]; rfl
    rw [this]; exact isAligned_4_add4 _ ha2
  let pe1 : Arm64.ArchState := Arm64.advancePc (Arm64.writeSp st.pe sp1)
  have hs0 : Arm64.stepPe st = { st with pe := pe1 } := by
    refine stepPe_dataProcImm st (.subImm true false 0x130#12 31#5 31#5) 0xd104c3ff#32
      hirq hil ha0 hno_mmu hbtype hfetch0 hd0 pe1 ?_
    unfold Arm64.execDataProcImm Arm64.addSubImm64
    have hsp : Arm64.readGprOrSp64 st.pe 31#5 = sp0 := rfl
    have hsub := bitvec64_sub_304_eq sp0
    have h12 : BitVec.zeroExtend 64 (0x130#12 : BitVec 12) = 0x130#64 := rfl
    simp only [ite_true, Bool.false_eq_true, ite_false, h12, hsp, hsub]
    rfl
  let st1 : Arm64.SystemState := { st with pe := pe1 }
  have hp1 : pe1.pstate = st.pe.pstate := by
    change (Arm64.writeSp st.pe sp1).pstate = st.pe.pstate
    exact writeSp_pstate st.pe sp1
  have hirq1 : Arm64.pendingIrqFiring st1 = none := by
    rw [pendingIrqFiring_of_pstate_eq st1 st hp1 rfl rfl rfl]; exact hirq
  have hpc1 : pe1.pc = st.pe.pc + 4#64 := by
    change (Arm64.writeSp st.pe sp1).pc + 4#64 = st.pe.pc + 4#64
    rw [writeSp_pc]
  have hsp1 : Arm64.readSp pe1 = sp1 := by
    change Arm64.readSp (Arm64.writeSp st.pe sp1) = sp1
    exact readSp_writeSp st.pe sp1
  have hmem1 : pe1.mem = st.pe.mem := by
    change (Arm64.writeSp st.pe sp1).mem = st.pe.mem
    exact writeSp_mem st.pe sp1
  let x0 := Arm64.readGpr64 st.pe 0#5
  let x1 := Arm64.readGpr64 st.pe 1#5
  let m1 := (st.pe.mem.writeLe64 sp1 x0).writeLe64 (sp1 + 8#64) x1
  have hr0_1 : Arm64.readGpr64 pe1 0#5 = x0 := by
    change Arm64.readGpr64 (Arm64.writeSp st.pe sp1) 0#5 = x0
    unfold Arm64.readGpr64; rw [writeSp_gprs]; rfl
  have hr1_1 : Arm64.readGpr64 pe1 1#5 = x1 := by
    change Arm64.readGpr64 (Arm64.writeSp st.pe sp1) 1#5 = x1
    unfold Arm64.readGpr64; rw [writeSp_gprs]; rfl
  let pe2Pre : Arm64.ArchState := Arm64.clearExclOnStore { pe1 with mem := m1 } sp1 16
  have hls : Arm64.execLoadStore (Arm64.systemMemBus st1) (.stp .x64 0#5 1#5 31#5 (.signedOffset 0#7)) pe1 =
      Except.ok pe2Pre := by
    have htr0 : Arm64.translateVa st1 pe1 sp1 .write false =
        Except.ok { pa := sp1, attr := .normalWB, ap := 0b01#2, uxn := false, pxn := false, ng := false, level := 3, pageSize := 4096 } := by
      simp [Arm64.translateVa, show st1.vmsaCfg.mmuEnabled = false from hno_mmu,
            show st1.vmsaCfg.isDevice sp1 = false from hnot_dev.1]
    have htr1 : Arm64.translateVa st1 { pe1 with mem := st.pe.mem.writeLe64 sp1 x0 } (sp1 + 8#64) .write false =
        Except.ok { pa := sp1 + 8#64, attr := .normalWB, ap := 0b01#2, uxn := false, pxn := false, ng := false, level := 3, pageSize := 4096 } := by
      have hd1' : st1.vmsaCfg.isDevice (sp1 + 8#64) = false := by rw [← h296]; exact hnot_dev.2
      simp [Arm64.translateVa, show st1.vmsaCfg.mmuEnabled = false from hno_mmu, hd1']
    have hx0 : BitVec.extractLsb' 0 64 (BitVec.zeroExtend 128 x0) = x0 := by
      apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [hk]
    have hx1 : BitVec.extractLsb' 0 64 (BitVec.zeroExtend 128 x1) = x1 := by
      apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [hk]
    have hlo : (Arm64.systemMemBus st1).write pe1 sp1 8 (BitVec.zeroExtend 128 x0) false false =
        Except.ok { pe1 with mem := st.pe.mem.writeLe64 sp1 x0 } := by
      simp [Arm64.systemMemBus, show st1.vmsaCfg.mmuEnabled = false from hno_mmu,
            show st1.vmsaCfg.checkPan = false from hno_pan, htr0, Arm64.isDeviceAttr,
            Arm64.writeMemLe, hmem1, hx0]
    have hhi : (Arm64.systemMemBus st1).write { pe1 with mem := st.pe.mem.writeLe64 sp1 x0 }
        (sp1 + 8#64) 8 (BitVec.zeroExtend 128 x1) false false =
        Except.ok { pe1 with mem := m1 } := by
      simp [Arm64.systemMemBus, show st1.vmsaCfg.mmuEnabled = false from hno_mmu,
            show st1.vmsaCfg.checkPan = false from hno_pan, htr1, Arm64.isDeviceAttr,
            Arm64.writeMemLe, m1, hx1]
    have haddr : (Arm64.calcPairAddr pe1 31#5 Arm64.PairWidth.x64.scale (.signedOffset 0#7)) = (sp1, none) := by
      unfold Arm64.calcPairAddr
      simp only [Arm64.readGprOrSp64, show ¬((31#5 : BitVec 5).toNat < 31) by decide, dite_false,
        hsp1, Arm64.PairWidth.scale, show BitVec.signExtend 64 (0#7 : BitVec 7) <<< 3 = 0#64 from rfl, BitVec.add_zero]
    unfold Arm64.execLoadStore
    dsimp only
    rw [haddr]
    simp only [Arm64.PairWidth.elemBytes, hr0_1, hr1_1,
      show Arm64.maskToWidth 64 x0 = x0 from rfl, show Arm64.maskToWidth 64 x1 = x1 from rfl]
    change (match (Arm64.systemMemBus st1).write pe1 sp1 8 (BitVec.zeroExtend 128 x0) false false with
      | Except.error f => Except.error f
      | Except.ok s1 =>
        match (Arm64.systemMemBus st1).write s1 (sp1 + 8#64) 8 (BitVec.zeroExtend 128 x1) false false with
        | Except.error f => Except.error f
        | Except.ok s2 => Except.ok (Arm64.applyWriteback (Arm64.clearExclOnStore s2 sp1 16) 31#5 none)) =
      Except.ok pe2Pre
    rw [hlo]; dsimp only; rw [hhi]; rfl
  let pe2 : Arm64.ArchState := { pe2Pre with pc := pe2Pre.pc + 4#64 }
  let c2 := Arm64.syncStoreToCaches st1 pe1 pe2Pre (.stp .x64 0#5 1#5 31#5 (.signedOffset 0#7))
  let st2 : Arm64.SystemState := { st1 with pe := pe2, caches := c2 }
  have hs1 : Arm64.stepPe st1 = st2 :=
    stepPe_loadStore st1 (.stp .x64 0#5 1#5 31#5 (.signedOffset 0#7)) 0xa90007e0#32
      hirq1 (by rw [hp1]; exact hil) (by rw [hpc1]; exact ha1) hno_mmu
      (by rw [hp1]; exact hbtype) (by rw [hpc1]; exact hfetch1) hd1 pe2Pre hls
  have hp2 : pe2.pstate = st.pe.pstate := by
    change (Arm64.clearExclOnStore { pe1 with mem := m1 } sp1 16).pstate = st.pe.pstate
    rw [clearExclOnStore_pstate]; exact hp1
  have hirq2 : Arm64.pendingIrqFiring st2 = none := by
    rw [pendingIrqFiring_of_pstate_eq st2 st hp2 rfl rfl rfl]; exact hirq
  have hpc2 : pe2.pc = st.pe.pc + 8#64 := by
    change (Arm64.clearExclOnStore { pe1 with mem := m1 } sp1 16).pc + 4#64 = st.pe.pc + 8#64
    rw [clearExclOnStore_pc]
    change pe1.pc + 4#64 = st.pe.pc + 8#64
    rw [hpc1, BitVec.add_assoc]; rfl
  have hsp2 : Arm64.readSp pe2 = sp1 := by
    change Arm64.readSp (Arm64.clearExclOnStore { pe1 with mem := m1 } sp1 16) = sp1
    rw [clearExclOnStore_readSp]
    exact hsp1
  have hmem2 : pe2.mem = m1 := by
    change (Arm64.clearExclOnStore { pe1 with mem := m1 } sp1 16).mem = m1
    exact clearExclOnStore_mem _ _ _
  have hgprs2 : pe2.gprs = st.pe.gprs := by
    change (Arm64.clearExclOnStore { pe1 with mem := m1 } sp1 16).gprs = st.pe.gprs
    rw [clearExclOnStore_gprs]
    change (Arm64.writeSp st.pe sp1).gprs = st.pe.gprs
    exact writeSp_gprs st.pe sp1
  have hfetch2' : Arm64.fetchWord32 st2.caches st2.vmsaCfg.coreId st2.pe.pc = vectorSlotMovzWord slot := by
    change Arm64.fetchWord32 c2 st1.vmsaCfg.coreId pe2.pc = vectorSlotMovzWord slot
    rw [fetchWord32_syncStore_stp_eq, hpc2]; exact hfetch2
  let pe3 : Arm64.ArchState := Arm64.advancePc (Arm64.writeGpr64 pe2 1#5 (BitVec.ofNat 64 slot.val))
  let st3 : Arm64.SystemState := { st2 with pe := pe3 }
  have hs2 : Arm64.stepPe st2 = st3 := by
    refine stepPe_dataProcImm st2 (.movz true 0#2 (BitVec.ofNat 16 slot.val) 1#5) (vectorSlotMovzWord slot)
      hirq2 (by rw [hp2]; exact hil) (by rw [hpc2]; exact ha2) hno_mmu
      (by rw [hp2]; exact hbtype) hfetch2' hd2 pe3 ?_
    have himm : BitVec.zeroExtend 64 (BitVec.ofNat 16 slot.val) <<< ((0#2 : BitVec 2).toNat * 16) =
        BitVec.ofNat 64 slot.val := by
      apply BitVec.eq_of_toNat_eq
      have hslt : slot.val < 16 := slot.isLt
      have hv16 : (BitVec.ofNat 16 slot.val).toNat = slot.val := Nat.mod_eq_of_lt (by omega)
      have hv64 : (BitVec.ofNat 64 slot.val).toNat = slot.val := Nat.mod_eq_of_lt (by omega)
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, hv16, hv64,
        show (0#2 : BitVec 2).toNat * 16 = 0 from rfl, Nat.shiftLeft_zero]
      have h64 : slot.val < 2 ^ 64 := by omega
      simp [Nat.mod_eq_of_lt h64]
    unfold Arm64.execDataProcImm
    dsimp only
    rw [show Arm64.validMoveWideHw true 0#2 = true from rfl]
    simp only [Bool.not_true, Bool.false_eq_true, ite_false, ite_true, himm]
    rfl
  have hp3 : pe3.pstate = st.pe.pstate := by
    change (Arm64.writeGpr64 pe2 1#5 (BitVec.ofNat 64 slot.val)).pstate = st.pe.pstate
    rw [writeGpr64_pstate, hp2]
  have hirq3 : Arm64.pendingIrqFiring st3 = none := by
    rw [pendingIrqFiring_of_pstate_eq st3 st hp3 rfl rfl rfl]; exact hirq
  have hpc3 : pe3.pc = st.pe.pc + 12#64 := by
    change (Arm64.writeGpr64 pe2 1#5 (BitVec.ofNat 64 slot.val)).pc + 4#64 = st.pe.pc + 12#64
    rw [writeGpr64_pc, hpc2, BitVec.add_assoc]; rfl
  have hfetch3' : Arm64.fetchWord32 st3.caches st3.vmsaCfg.coreId st3.pe.pc = vectorSlotBranchWord slot := by
    change Arm64.fetchWord32 c2 st1.vmsaCfg.coreId pe3.pc = vectorSlotBranchWord slot
    rw [fetchWord32_syncStore_stp_eq, hpc3]; exact hfetch3
  let pe4 : Arm64.ArchState := { pe3 with pc := base + 0x800#64 }
  let st4 : Arm64.SystemState := { st3 with pe := pe4 }
  have hs3 : Arm64.stepPe st3 = st4 := by
    refine stepPe_branchSys_none st3 (.b (BitVec.ofNat 26 (512 - (slot.val * 32 + 3)))) (vectorSlotBranchWord slot)
      hirq3 (by rw [hp3]; exact hil) (by rw [hpc3]; exact ha3) hno_mmu
      (by rw [hp3]; exact hbtype) hfetch3' hd3 pe4 ?_
    have hchk : Arm64.checkIllegalState pe3 = Except.ok () := by
      simp [Arm64.checkIllegalState, hp3, hil]
    have htarget : pe3.pc + (BitVec.signExtend 64 (BitVec.ofNat 26 (512 - (slot.val * 32 + 3))) <<< 2) =
        base + 0x800#64 := by
      rw [hpc3, hpc, BitVec.add_assoc, BitVec.add_assoc]
      have hrel : ∀ (k : Fin 16), BitVec.ofNat 64 (k.val * 128) + (12#64 + (BitVec.signExtend 64 (BitVec.ofNat 26 (512 - (k.val * 32 + 3))) <<< 2)) = 0x800#64 := by
        apply fin16_cases <;> decide
      exact congrArg (base + ·) (hrel slot)
    unfold Arm64.execBranchSys
    rw [hchk]; dsimp only; rw [htarget]
  have hpe4_sp : Arm64.readSp pe4 = sp1 := by
    have hwith : ∀ (s : Arm64.ArchState) (p : BitVec 64), Arm64.readSp { s with pc := p } = Arm64.readSp s := fun _ _ => rfl
    have hadv : ∀ (s : Arm64.ArchState), Arm64.readSp (Arm64.advancePc s) = Arm64.readSp s := fun _ => rfl
    exact ((hwith pe3 _).trans (hadv _)).trans ((writeGpr64_readSp pe2 1#5 _).trans hsp2)
  have hpe4_mem : pe4.mem = m1 := by
    have hwith : ∀ (s : Arm64.ArchState) (p : BitVec 64), ({ s with pc := p }).mem = s.mem := fun _ _ => rfl
    have hadv : ∀ (s : Arm64.ArchState), (Arm64.advancePc s).mem = s.mem := fun _ => rfl
    exact ((hwith pe3 _).trans (hadv _)).trans ((writeGpr64_mem pe2 1#5 _).trans hmem2)
  have hpe4_gprs : pe4.gprs = pe3.gprs := rfl
  have hpe3_gprs : pe3.gprs = (Arm64.writeGpr64 pe2 1#5 (BitVec.ofNat 64 slot.val)).gprs := rfl
  have hpe4_pc : pe4.pc = base + 0x800#64 := rfl
  have hst4 : Arm64.runSteps 4 st = st4 := by
    rw [Arm64.runSteps_succ, hs0, Arm64.runSteps_succ, hs1, Arm64.runSteps_succ, hs2,
        Arm64.runSteps_succ, hs3, Arm64.runSteps_zero]
  rw [hst4]
  refine ⟨hpe4_sp, ?_, ?_, ?_, ?_, hpe4_pc⟩
  · change pe4.mem.readLe64 sp1 = x0
    rw [hpe4_mem]
    exact writeLe64_read_pair_lo st.pe.mem sp1 x0 x1
  · change pe4.mem.readLe64 (sp0 - 296#64) = x1
    rw [hpe4_mem, h296]
    exact writeLe64_read_self _ (sp1 + 8#64) x1
  · change Arm64.readGpr64 pe4 1#5 = BitVec.ofNat 64 slot.val
    unfold Arm64.readGpr64
    rw [hpe4_gprs, hpe3_gprs]
    exact writeGpr64_read_self pe2 1#5 _ (by decide)
  · intro r hr2 hr30
    have hne : (1#5 : BitVec 5) ≠ r := by
      intro heq; have := congrArg BitVec.toNat heq; change 1 = r.toNat at this; omega
    have hlt : r.toNat < 31 := by omega
    have hne' : (Arm64.writeGpr64 pe2 1#5 (BitVec.ofNat 64 slot.val)).gprs ⟨r.toNat, hlt⟩ =
        pe2.gprs ⟨r.toNat, hlt⟩ := by
      have h := writeGpr64_read_ne pe2 1#5 r (BitVec.ofNat 64 slot.val) hne
      unfold Arm64.readGpr64 at h
      simp only [hlt] at h
      exact h
    change Arm64.readGpr64 pe4 r = Arm64.readGpr64 st.pe r
    unfold Arm64.readGpr64
    rw [hpe4_gprs, hpe3_gprs]
    simp only [hlt, hne', hgprs2]

def trapFrameOffsets : List Nat :=
  [0, 16, 32, 48, 64, 80, 96, 112, 128, 144, 160, 176, 192, 208, 224, 240, 256, 272, 288]

def stpSpOffset (w : BitVec 32) : Option Nat :=
  match Arm64.decodeInst w with
  | some (.loadStore (.stp .x64 _ _ 31#5 (.signedOffset imm7))) =>
    some (imm7.toNat * 8)
  | _ => none

def trapSaveWords : List (BitVec 32) :=
  (vecSlotTmpl_0.getD 1 0#32) ::
  ((vecCommonLinked_0 ++ vecCommonLinked_1).take 24).filter (fun w => (stpSpOffset w).isSome)

theorem trap_common_stp_offsets_match :
    trapSaveWords.filterMap stpSpOffset = trapFrameOffsets := by decide

theorem trap_common_stp_partition_304 :
    trapFrameOffsets.length = 19 ∧
    (∀ i : Fin 19, trapFrameOffsets[i.val]? = some (i.val * 16)) ∧
    19 * 16 = 304 := by
  refine ⟨by decide, fun i => by
    revert i; apply fin19_cases <;> decide,
    by decide⟩

theorem trap_common_saves_sysregs_exact :
    Arm64.decodeInst (vecCommonLinked_0.getD 14 0#32) =
      some (.branchSys (.mrs 2#5 Arm64.SysRegId.SP_EL0)) ∧
    Arm64.decodeInst (vecCommonLinked_1.getD 0 0#32) =
      some (.branchSys (.mrs 2#5 Arm64.SysRegId.ELR_EL1)) ∧
    Arm64.decodeInst (vecCommonLinked_1.getD 1 0#32) =
      some (.branchSys (.mrs 3#5 Arm64.SysRegId.SPSR_EL1)) ∧
    Arm64.decodeInst (vecCommonLinked_1.getD 3 0#32) =
      some (.branchSys (.mrs 2#5 Arm64.SysRegId.ESR_EL1)) ∧
    Arm64.decodeInst (vecCommonLinked_1.getD 4 0#32) =
      some (.branchSys (.mrs 3#5 Arm64.SysRegId.FAR_EL1)) ∧
    Arm64.decodeInst (vecCommonLinked_1.getD 6 0#32) =
      some (.branchSys (.mrs 2#5 Arm64.SysRegId.TPIDR_EL0)) := by
  decide

def isMsrTpidrEl1 (w : BitVec 32) : Bool :=
  match Arm64.decodeInst w with
  | some (.branchSys (.msrReg sr _)) => sr == Arm64.SysRegId.TPIDR_EL1
  | _ => false

theorem vectors_never_writes_tpidr_el1 :
    ∀ w ∈ vectorLinkedWords, isMsrTpidrEl1 w = false := by
  have hall : vectorLinkedWords.all (fun w => !isMsrTpidrEl1 w) = true := by
    unfold vectorLinkedWords
    have hs : ∀ s : Fin 16, (vectorSlotChunk s).all (fun w => !isMsrTpidrEl1 w) = true :=
      by apply fin16_cases <;> decide
    have hc0 : vecCommonLinked_0.all (fun w => !isMsrTpidrEl1 w) = true := by decide
    have hc1 : vecCommonLinked_1.all (fun w => !isMsrTpidrEl1 w) = true := by decide
    have hc2 : vecCommonLinked_2.all (fun w => !isMsrTpidrEl1 w) = true := by decide
    have hc3 : vecCommonLinked_3.all (fun w => !isMsrTpidrEl1 w) = true := by decide
    simp only [List.all_append,
      show vecSlotTmpl_0.all (fun w => !isMsrTpidrEl1 w) = true from hs ⟨0, by decide⟩,
      show vecSlotTmpl_1.all (fun w => !isMsrTpidrEl1 w) = true from hs ⟨1, by decide⟩,
      show vecSlotTmpl_2.all (fun w => !isMsrTpidrEl1 w) = true from hs ⟨2, by decide⟩,
      show vecSlotTmpl_3.all (fun w => !isMsrTpidrEl1 w) = true from hs ⟨3, by decide⟩,
      show vecSlotTmpl_4.all (fun w => !isMsrTpidrEl1 w) = true from hs ⟨4, by decide⟩,
      show vecSlotTmpl_5.all (fun w => !isMsrTpidrEl1 w) = true from hs ⟨5, by decide⟩,
      show vecSlotTmpl_6.all (fun w => !isMsrTpidrEl1 w) = true from hs ⟨6, by decide⟩,
      show vecSlotTmpl_7.all (fun w => !isMsrTpidrEl1 w) = true from hs ⟨7, by decide⟩,
      show vecSlotTmpl_8.all (fun w => !isMsrTpidrEl1 w) = true from hs ⟨8, by decide⟩,
      show vecSlotTmpl_9.all (fun w => !isMsrTpidrEl1 w) = true from hs ⟨9, by decide⟩,
      show vecSlotTmpl_10.all (fun w => !isMsrTpidrEl1 w) = true from hs ⟨10, by decide⟩,
      show vecSlotTmpl_11.all (fun w => !isMsrTpidrEl1 w) = true from hs ⟨11, by decide⟩,
      show vecSlotTmpl_12.all (fun w => !isMsrTpidrEl1 w) = true from hs ⟨12, by decide⟩,
      show vecSlotTmpl_13.all (fun w => !isMsrTpidrEl1 w) = true from hs ⟨13, by decide⟩,
      show vecSlotTmpl_14.all (fun w => !isMsrTpidrEl1 w) = true from hs ⟨14, by decide⟩,
      show vecSlotTmpl_15.all (fun w => !isMsrTpidrEl1 w) = true from hs ⟨15, by decide⟩,
      hc0, hc1, hc2, hc3, Bool.and_self]
  intro w hw
  have := List.all_eq_true.mp hall w hw
  simpa using this

theorem trap_common_dispatch_call_exact :
    Arm64.decodeInst (vecCommonLinked_1.getD 8 0#32) =
      some (.dataProcImm (.addImm true false 0#12 31#5 0#5)) ∧
    vecCommonLinked_1.getD 9 0#32 =
      applyCall26 0x94000000#32 (selftestBootLayout.vectorsBase + 0x864#64) selftestBootLayout.el1TrapDispatch := by
  decide

theorem trap_common_dispatch_stepPe (st : Arm64.SystemState)
    (hirq : Arm64.pendingIrqFiring st = none)
    (hil : st.pe.pstate.il = false)
    (hbtype : st.pe.pstate.btype = 0#2)
    (hno_mmu : st.vmsaCfg.mmuEnabled = false)
    (hpc : st.pe.pc = selftestBootLayout.vectorsBase + 0x860#64)
    (hfetch0 : Arm64.fetchWord32 st.caches st.vmsaCfg.coreId st.pe.pc = vecCommonLinked_1.getD 8 0#32)
    (hfetch1 : Arm64.fetchWord32 st.caches st.vmsaCfg.coreId (st.pe.pc + 4#64) = vecCommonLinked_1.getD 9 0#32) :
    let st' := Arm64.runSteps 2 st
    Arm64.readGpr64 st'.pe 0#5 = Arm64.readSp st.pe ∧
    Arm64.readGpr64 st'.pe 30#5 = selftestBootLayout.vectorsBase + 0x868#64 ∧
    st'.pe.pc = selftestBootLayout.el1TrapDispatch := by
  dsimp only
  have hdec0 : Arm64.decodeInst (vecCommonLinked_1.getD 8 0#32) =
      some (.dataProcImm (.addImm true false 0#12 31#5 0#5)) := by decide
  have ha0 : Arm64.isAligned st.pe.pc 4 = true := by rw [hpc]; decide
  have ha1 : Arm64.isAligned (st.pe.pc + 4#64) 4 = true := isAligned_4_add4 st.pe.pc ha0
  let pe1 := Arm64.advancePc (Arm64.writeGprOrSp64 st.pe 0#5 (Arm64.readSp st.pe))
  have hs0 : Arm64.stepPe st = { st with pe := pe1 } := by
    refine stepPe_dataProcImm st _ _ hirq hil ha0 hno_mmu hbtype hfetch0 hdec0 pe1 ?_
    simp [Arm64.execDataProcImm, Arm64.addSubImm64, Arm64.addWithCarry64,
          Arm64.readGprOrSp64, Arm64.readSp, pe1]
  have hp1_eq : pe1.pstate = st.pe.pstate := by
    cases hps : st.pe.pstate; simp_all [pe1, Arm64.advancePc, Arm64.writeGprOrSp64]
  have hirq1 : Arm64.pendingIrqFiring { st with pe := pe1 } = none := by
    rw [pendingIrqFiring_of_pstate_eq { st with pe := pe1 } st hp1_eq rfl rfl rfl]; exact hirq
  have hpc1 : pe1.pc = st.pe.pc + 4#64 := rfl
  have hdec1 : Arm64.decodeInst (vecCommonLinked_1.getD 9 0#32) =
      some (.branchSys (.bl 0x0000858#26)) := by decide
  let pe2 : Arm64.ArchState := { Arm64.writeGpr64 pe1 30#5 (pe1.pc + 4#64) with pc := selftestBootLayout.el1TrapDispatch }
  have hs1 : Arm64.stepPe { st with pe := pe1 } = { st with pe := pe2 } := by
    refine stepPe_branchSys_none { st with pe := pe1 } _ _ hirq1
      (by rw [hp1_eq]; exact hil) (by rw [hpc1]; exact ha1) hno_mmu
      (by rw [hp1_eq]; exact hbtype) (by rw [hpc1]; exact hfetch1) hdec1 pe2 ?_
    have hchk : Arm64.checkIllegalState pe1 = Except.ok () := by
      simp [Arm64.checkIllegalState, hp1_eq, hil]
    have htarget : pe1.pc + (BitVec.signExtend 64 (0x0000858#26 : BitVec 26) <<< 2) =
        selftestBootLayout.el1TrapDispatch := by
      rw [hpc1, hpc]; decide
    unfold Arm64.execBranchSys
    rw [hchk]
    dsimp only
    rw [htarget]
  rw [Arm64.runSteps_succ, hs0, Arm64.runSteps_succ, hs1, Arm64.runSteps_zero]
  refine ⟨?_, ?_, rfl⟩
  · change Arm64.readGpr64 (Arm64.writeGpr64 pe1 30#5 (pe1.pc + 4#64)) 0#5 = Arm64.readSp st.pe
    rw [writeGpr64_read_ne pe1 30#5 0#5 _ (by decide)]
    change Arm64.readGpr64 (Arm64.writeGprOrSp64 st.pe 0#5 (Arm64.readSp st.pe)) 0#5 = Arm64.readSp st.pe
    simp [Arm64.readGpr64, Arm64.writeGprOrSp64]
  · change Arm64.readGpr64 (Arm64.writeGpr64 pe1 30#5 (pe1.pc + 4#64)) 30#5 =
      selftestBootLayout.vectorsBase + 0x868#64
    rw [writeGpr64_read_self pe1 30#5 _ (by decide), hpc1, hpc]
    decide

def stpSpRegOffset (w : BitVec 32) : Option (Nat × Nat × Nat) :=
  match Arm64.decodeInst w with
  | some (.loadStore (.stp .x64 rt rt2 31#5 (.signedOffset imm7))) =>
    some (imm7.toNat * 8, rt.toNat, rt2.toNat)
  | _ => none

def expectedTrapSaveSpec : List (Nat × Nat × Nat) :=
  [ (0, 0, 1), (16, 2, 3), (32, 4, 5), (48, 6, 7), (64, 8, 9),
    (80, 10, 11), (96, 12, 13), (112, 14, 15), (128, 16, 17), (144, 18, 19),
    (160, 20, 21), (176, 22, 23), (192, 24, 25), (208, 26, 27), (224, 28, 29),
    (240, 30, 2), (256, 2, 3), (272, 2, 3), (288, 2, 31) ]

theorem trap_common_stp_regs_and_offsets_match :
    trapSaveWords.filterMap stpSpRegOffset = expectedTrapSaveSpec := by decide

theorem trap_common_restores_all_in_reverse :
    Arm64.decodeInst (vecCommonLinked_1.getD 10 0#32) =
      some (.loadStore (.ldstReg true false false .x64 2#5 31#5 (.uimm 0x024#12))) ∧
    Arm64.decodeInst (vecCommonLinked_1.getD 11 0#32) =
      some (.branchSys (.msrReg Arm64.SysRegId.TPIDR_EL0 2#5)) ∧
    Arm64.decodeInst (vecCommonLinked_1.getD 12 0#32) =
      some (.loadStore (.ldp .x64 2#5 3#5 31#5 (.signedOffset 0x20#7))) ∧
    Arm64.decodeInst (vecCommonLinked_1.getD 13 0#32) =
      some (.branchSys (.msrReg Arm64.SysRegId.ELR_EL1 2#5)) ∧
    Arm64.decodeInst (vecCommonLinked_1.getD 14 0#32) =
      some (.branchSys (.msrReg Arm64.SysRegId.SPSR_EL1 3#5)) ∧
    Arm64.decodeInst (vecCommonLinked_1.getD 15 0#32) =
      some (.loadStore (.ldp .x64 30#5 2#5 31#5 (.signedOffset 0x1e#7))) ∧
    Arm64.decodeInst (vecCommonLinked_2.getD 0 0#32) =
      some (.branchSys (.msrReg Arm64.SysRegId.SP_EL0 2#5)) ∧
    (vecCommonLinked_2.drop 1).map (fun w =>
      match Arm64.decodeInst w with
      | some (.loadStore (.ldp .x64 rt rt2 31#5 (.signedOffset imm7))) =>
        (imm7.toNat * 8, rt.toNat, rt2.toNat)
      | _ => (999, 99, 99)) =
      [ (224, 28, 29), (208, 26, 27), (192, 24, 25), (176, 22, 23), (160, 20, 21),
        (144, 18, 19), (128, 16, 17), (112, 14, 15), (96, 12, 13), (80, 10, 11),
        (64, 8, 9), (48, 6, 7), (32, 4, 5), (16, 2, 3), (0, 0, 1) ] := by
  decide

theorem trap_common_epilogue_add_eret :
    vecCommonLinked_3.getD 0 0#32 = 0x9104c3ff#32 ∧
    vecCommonLinked_3.getD 1 0#32 = 0xd69f03e0#32 ∧
    Arm64.decodeInst 0x9104c3ff#32 =
      some (.dataProcImm (.addImm true false 0x130#12 31#5 31#5)) ∧
    Arm64.decodeInst 0xd69f03e0#32 = some (.branchSys .eret) := by
  decide

theorem trap_common_epilogue_stepPe_add_sp (st : Arm64.SystemState)
    (hirq : Arm64.pendingIrqFiring st = none)
    (hil : st.pe.pstate.il = false)
    (hbtype : st.pe.pstate.btype = 0#2)
    (hno_mmu : st.vmsaCfg.mmuEnabled = false)
    (hpc : st.pe.pc = selftestBootLayout.vectorsBase + 0x8c0#64)
    (hfetch : Arm64.fetchWord32 st.caches st.vmsaCfg.coreId st.pe.pc = 0x9104c3ff#32) :
    Arm64.readSp (Arm64.stepPe st).pe = Arm64.readSp st.pe + 304#64 ∧
    (Arm64.stepPe st).pe.pc = selftestBootLayout.vectorsBase + 0x8c4#64 := by
  have hdec : Arm64.decodeInst 0x9104c3ff#32 =
      some (.dataProcImm (.addImm true false 0x130#12 31#5 31#5)) := by decide
  have ha : Arm64.isAligned st.pe.pc 4 = true := by rw [hpc]; decide
  let pe0 : Arm64.ArchState := st.pe
  let pe1 := Arm64.advancePc (Arm64.writeSp pe0 (Arm64.readSp st.pe + 304#64))
  have hs : Arm64.stepPe st = { st with pe := pe1 } := by
    refine stepPe_dataProcImm st _ 0x9104c3ff#32 hirq hil ha hno_mmu hbtype hfetch hdec pe1 ?_
    have hadd : (Arm64.addWithCarry64 (Arm64.readSp st.pe) 0x130#64 false).1 = Arm64.readSp st.pe + 304#64 := by
      unfold Arm64.addWithCarry64; apply BitVec.eq_of_toNat_eq
      simp only [Bool.false_eq_true, ite_false, BitVec.toNat_ofNat, BitVec.toNat_add, Nat.add_zero]
    simp only [Arm64.execDataProcImm, Arm64.addSubImm64, Bool.false_eq_true, ite_false,
      Arm64.readGprOrSp64, show ¬((31#5 : BitVec 5).toNat < 31) by decide,
      dite_false, Arm64.writeGprOrSp64]
    have hadd' : (Arm64.addWithCarry64 (Arm64.readSp st.pe) (BitVec.zeroExtend 64 (0x130#12 : BitVec 12)) false).1 = Arm64.readSp st.pe + 304#64 := hadd
    change Except.ok (Arm64.advancePc (Arm64.writeSp pe0 (Arm64.addWithCarry64 (Arm64.readSp st.pe) (BitVec.zeroExtend 64 (0x130#12 : BitVec 12)) false).1)) = Except.ok pe1
    rw [hadd']
  rw [hs]
  constructor
  · change Arm64.readSp (Arm64.writeSp pe0 (Arm64.readSp st.pe + 304#64)) = Arm64.readSp st.pe + 304#64
    exact readSp_writeSp pe0 _
  · change pe1.pc = selftestBootLayout.vectorsBase + 0x8c4#64
    change (Arm64.writeSp pe0 (Arm64.readSp st.pe + 304#64)).pc + 4#64 = selftestBootLayout.vectorsBase + 0x8c4#64
    rw [writeSp_pc]; change st.pe.pc + 4#64 = _; rw [hpc]; decide

def pteRxVal : BitVec 64 := 0x0040_0000_0000_0783#64
def pteRoVal : BitVec 64 := 0x0060_0000_0000_0783#64
def pteRwVal : BitVec 64 := 0x0060_0000_0000_0703#64
def pteMmioVal : BitVec 64 := 0x0060_0000_0000_0409#64
def pteRamBlkVal : BitVec 64 := 0x0060_0000_0000_0701#64
def mairEl1Val : BitVec 64 := 0x44FF#64
def scrEl3El2Val : BitVec 64 := 0x531#64
def scrEl3El1Val : BitVec 64 := 0x431#64
def hcrEl2Val : BitVec 64 := 0x80000000#64
def spsrEl2Val : BitVec 64 := 0x3c9#64
def spsrEl1Val : BitVec 64 := 0x3c5#64
def sctlrEl1InitVal : BitVec 64 := 0x30500800#64

private theorem stepPe_movz_movk64 (st : Arm64.SystemState) (rd : BitVec 5)
    (hw0 hw1 : BitVec 2) (imm0 imm1 : BitVec 16) (w0 w1 : BitVec 32)
    (hirq : Arm64.pendingIrqFiring st = none)
    (hil : st.pe.pstate.il = false)
    (halign : Arm64.isAligned st.pe.pc 4 = true)
    (hno_mmu : st.vmsaCfg.mmuEnabled = false)
    (hbtype : st.pe.pstate.btype = 0#2)
    (hrd : rd.toNat < 31)
    (hfetch0 : Arm64.fetchWord32 st.caches st.vmsaCfg.coreId st.pe.pc = w0)
    (hfetch1 : Arm64.fetchWord32 st.caches st.vmsaCfg.coreId (st.pe.pc + 4#64) = w1)
    (hdec0 : Arm64.decodeInst w0 = some (.dataProcImm (.movz true hw0 imm0 rd)))
    (hdec1 : Arm64.decodeInst w1 = some (.dataProcImm (.movk true hw1 imm1 rd))) :
    let v0 : BitVec 64 := BitVec.zeroExtend 64 imm0 <<< (hw0.toNat * 16)
    let pos1 := hw1.toNat * 16
    let v1 : BitVec 64 := (v0 &&& ~~~(0xffff#64 <<< pos1)) ||| (BitVec.zeroExtend 64 imm1 <<< pos1)
    Arm64.readGpr64 (Arm64.runSteps 2 st).pe rd = v1 ∧
    (Arm64.runSteps 2 st).pe.pc = st.pe.pc + 8#64 := by
  dsimp only
  let pe0 : Arm64.ArchState := st.pe
  have hp0 : pe0.pstate = st.pe.pstate := rfl
  let v0 : BitVec 64 := BitVec.zeroExtend 64 imm0 <<< (hw0.toNat * 16)
  let pe1 := Arm64.advancePc (Arm64.writeGpr64 pe0 rd v0)
  have hs0 : Arm64.stepPe st = { st with pe := pe1 } := by
    refine stepPe_dataProcImm st _ w0 hirq hil halign hno_mmu hbtype hfetch0 hdec0 pe1 ?_
    simp [Arm64.execDataProcImm, Arm64.validMoveWideHw, pe0, pe1, v0]
  have hp1 : pe1.pstate = st.pe.pstate := by
    change (Arm64.writeGpr64 pe0 rd v0).pstate = st.pe.pstate
    rw [writeGpr64_pstate, hp0]
  have hpc1 : pe1.pc = st.pe.pc + 4#64 := by
    change (Arm64.writeGpr64 pe0 rd v0).pc + 4#64 = st.pe.pc + 4#64
    rw [writeGpr64_pc]
  have hirq1 : Arm64.pendingIrqFiring { st with pe := pe1 } = none := by
    rw [pendingIrqFiring_of_pstate_eq { st with pe := pe1 } st hp1 rfl rfl rfl]; exact hirq
  let pos1 := hw1.toNat * 16
  let v1 : BitVec 64 := (v0 &&& ~~~(0xffff#64 <<< pos1)) ||| (BitVec.zeroExtend 64 imm1 <<< pos1)
  let pe2 := Arm64.advancePc (Arm64.writeGpr64 pe1 rd v1)
  have hs1 : Arm64.stepPe { st with pe := pe1 } = { st with pe := pe2 } := by
    refine stepPe_dataProcImm { st with pe := pe1 } _ w1 hirq1
      (by rw [hp1]; exact hil) (by rw [hpc1]; exact isAligned_4_add4 st.pe.pc halign)
      hno_mmu (by rw [hp1]; exact hbtype) (by rw [hpc1]; exact hfetch1) hdec1 pe2 ?_
    have hr : Arm64.readGpr64 pe1 rd = v0 := by
      change Arm64.readGpr64 (Arm64.writeGpr64 pe0 rd v0) rd = v0
      exact writeGpr64_read_self pe0 rd v0 hrd
    simp [Arm64.execDataProcImm, Arm64.validMoveWideHw, pe2, v1, pos1, hr]
  rw [Arm64.runSteps_succ, hs0, Arm64.runSteps_succ, hs1, Arm64.runSteps_zero]
  constructor
  · change Arm64.readGpr64 (Arm64.writeGpr64 pe1 rd v1) rd = v1
    exact writeGpr64_read_self pe1 rd v1 hrd
  · change (Arm64.writeGpr64 pe1 rd v1).pc + 4#64 = st.pe.pc + 8#64
    rw [writeGpr64_pc, hpc1, BitVec.add_assoc]; rfl

private theorem writeSysRegArch_eq_writeSysReg (sr : Arm64.SysRegId)
    (h1 : Arm64.isReadOnlySysReg sr = false)
    (h2 : (sr == Arm64.SysRegId.DAIF) = false)
    (h3 : (sr == Arm64.SysRegId.NZCV) = false)
    (h4 : (sr == Arm64.SysRegId.SPSel) = false)
    (h5 : (sr == Arm64.SysRegId.PAN) = false)
    (h6 : (sr == Arm64.SysRegId.UAO) = false)
    (h7 : (sr == Arm64.SysRegId.DIT) = false)
    (h8 : (sr == Arm64.SysRegId.TCO) = false)
    (h9 : (sr == Arm64.SysRegId.SSBS) = false)
    (h10 : (sr == Arm64.SysRegId.SP_EL0) = false)
    (h11 : (sr == Arm64.SysRegId.SP_EL1) = false)
    (h12 : (sr == Arm64.spEl2Id) = false)
    (h13 : (sr == Arm64.SysRegId.FPCR) = false)
    (h14 : (sr == Arm64.SysRegId.FPSR) = false) :
    ∀ s v, Arm64.writeSysRegArch s sr v = Arm64.writeSysReg s sr v := by
  intro s v
  simp [Arm64.writeSysRegArch, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]

private theorem readSysRegArch_eq_readSysReg (sr : Arm64.SysRegId)
    (h1 : (sr == Arm64.SysRegId.CurrentEL) = false)
    (h2 : (sr == Arm64.SysRegId.DAIF) = false)
    (h3 : (sr == Arm64.SysRegId.NZCV) = false)
    (h4 : (sr == Arm64.SysRegId.SPSel) = false)
    (h5 : (sr == Arm64.SysRegId.PAN) = false)
    (h6 : (sr == Arm64.SysRegId.UAO) = false)
    (h7 : (sr == Arm64.SysRegId.DIT) = false)
    (h8 : (sr == Arm64.SysRegId.TCO) = false)
    (h9 : (sr == Arm64.SysRegId.SSBS) = false)
    (h10 : (sr == Arm64.SysRegId.SP_EL0) = false)
    (h11 : (sr == Arm64.SysRegId.SP_EL1) = false)
    (h12 : (sr == Arm64.spEl2Id) = false)
    (h13 : (sr == Arm64.SysRegId.FPCR) = false)
    (h14 : (sr == Arm64.SysRegId.FPSR) = false) :
    ∀ s, Arm64.readSysRegArch s sr = Arm64.readSysReg s sr := by
  intro s
  simp [Arm64.readSysRegArch, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]

private theorem stepPe_movz_msr_gprs (sr : Arm64.SysRegId)
    (hw : ∀ s v, Arm64.writeSysRegArch s sr v = Arm64.writeSysReg s sr v) :
    ∀ s v, Arm64.readSysReg (Arm64.writeSysRegArch s sr v) sr = v ∧
           (Arm64.writeSysRegArch s sr v).gprs = s.gprs := by
  intro s v
  rw [hw]
  refine ⟨?_, rfl⟩
  unfold Arm64.readSysReg Arm64.writeSysReg
  simp

private theorem stepPe_movz_msr (st : Arm64.SystemState) (rd : BitVec 5)
    (hw : BitVec 2) (imm : BitVec 16) (sr : Arm64.SysRegId) (w0 w1 : BitVec 32)
    (hirq : Arm64.pendingIrqFiring st = none)
    (hil : st.pe.pstate.il = false)
    (halign : Arm64.isAligned st.pe.pc 4 = true)
    (hno_mmu : st.vmsaCfg.mmuEnabled = false)
    (hbtype : st.pe.pstate.btype = 0#2)
    (hrd : rd.toNat < 31)
    (hel : sr.minEL.toNat ≤ st.pe.pstate.el.toNat)
    (hro : Arm64.isReadOnlySysReg sr = false)
    (hplain : ∀ s v, Arm64.readSysReg (Arm64.writeSysRegArch s sr v) sr = v ∧
                     (Arm64.writeSysRegArch s sr v).gprs = s.gprs)
    (hfetch0 : Arm64.fetchWord32 st.caches st.vmsaCfg.coreId st.pe.pc = w0)
    (hfetch1 : Arm64.fetchWord32 st.caches st.vmsaCfg.coreId (st.pe.pc + 4#64) = w1)
    (hdec0 : Arm64.decodeInst w0 = some (.dataProcImm (.movz true hw imm rd)))
    (hdec1 : Arm64.decodeInst w1 = some (.branchSys (.msrReg sr rd))) :
    let v : BitVec 64 := BitVec.zeroExtend 64 imm <<< (hw.toNat * 16)
    Arm64.readSysReg (Arm64.runSteps 2 st).pe sr = v ∧
    Arm64.readGpr64 (Arm64.runSteps 2 st).pe rd = v := by
  dsimp only
  let pe0 : Arm64.ArchState := st.pe
  have hp0 : pe0.pstate = st.pe.pstate := rfl
  let v : BitVec 64 := BitVec.zeroExtend 64 imm <<< (hw.toNat * 16)
  let pe1 := Arm64.advancePc (Arm64.writeGpr64 pe0 rd v)
  have hs0 : Arm64.stepPe st = { st with pe := pe1 } := by
    refine stepPe_dataProcImm st _ w0 hirq hil halign hno_mmu hbtype hfetch0 hdec0 pe1 ?_
    simp [Arm64.execDataProcImm, Arm64.validMoveWideHw, pe0, pe1, v]
  have hp1 : pe1.pstate = st.pe.pstate := by
    change (Arm64.writeGpr64 pe0 rd v).pstate = st.pe.pstate
    rw [writeGpr64_pstate, hp0]
  have hpc1 : pe1.pc = st.pe.pc + 4#64 := by
    change (Arm64.writeGpr64 pe0 rd v).pc + 4#64 = st.pe.pc + 4#64
    rw [writeGpr64_pc]
  have hirq1 : Arm64.pendingIrqFiring { st with pe := pe1 } = none := by
    rw [pendingIrqFiring_of_pstate_eq { st with pe := pe1 } st hp1 rfl rfl rfl]; exact hirq
  let pe2 : Arm64.ArchState := { Arm64.writeSysRegArch pe1 sr v with pc := pe1.pc + 4#64 }
  have hs1 : Arm64.stepPe { st with pe := pe1 } = { st with pe := pe2 } := by
    refine stepPe_branchSys_none { st with pe := pe1 } _ w1 hirq1
      (by rw [hp1]; exact hil) (by rw [hpc1]; exact isAligned_4_add4 st.pe.pc halign)
      hno_mmu (by rw [hp1]; exact hbtype) (by rw [hpc1]; exact hfetch1) hdec1 pe2 ?_
    have hchk : Arm64.checkIllegalState pe1 = Except.ok () := by
      simp [Arm64.checkIllegalState, hp1, hil]
    have hge : decide (pe1.pstate.el.toNat ≥ sr.minEL.toNat) = true := by
      rw [hp1]; exact decide_eq_true hel
    have hr : Arm64.readGpr64 pe1 rd = v := by
      change Arm64.readGpr64 (Arm64.writeGpr64 pe0 rd v) rd = v
      exact writeGpr64_read_self pe0 rd v hrd
    unfold Arm64.execBranchSys
    rw [hchk]
    dsimp only
    simp only [hge, hro, Bool.not_false, Bool.and_self, ite_true, hr]
    rfl
  rw [Arm64.runSteps_succ, hs0, Arm64.runSteps_succ, hs1, Arm64.runSteps_zero]
  constructor
  · exact (hplain pe1 v).1
  · change Arm64.readGpr64 { Arm64.writeSysRegArch pe1 sr v with pc := pe1.pc + 4#64 } rd = v
    unfold Arm64.readGpr64
    dsimp only
    rw [(hplain pe1 v).2]
    exact writeGpr64_read_self pe0 rd v hrd

theorem boot_pte_rx_stepPe (st : Arm64.SystemState)
    (hirq : Arm64.pendingIrqFiring st = none) (hil : st.pe.pstate.il = false)
    (halign : Arm64.isAligned st.pe.pc 4 = true) (hno_mmu : st.vmsaCfg.mmuEnabled = false)
    (hbtype : st.pe.pstate.btype = 0#2)
    (h0 : Arm64.fetchWord32 st.caches st.vmsaCfg.coreId st.pe.pc = bootLinkedChunk_10.getD 10 0#32)
    (h1 : Arm64.fetchWord32 st.caches st.vmsaCfg.coreId (st.pe.pc + 4#64) = bootLinkedChunk_10.getD 11 0#32) :
    Arm64.readGpr64 (Arm64.runSteps 2 st).pe 27#5 = pteRxVal := by
  have h := stepPe_movz_movk64 st 27#5 0#2 3#2 0x0783#16 0x0040#16 _ _
    hirq hil halign hno_mmu hbtype (by decide) h0 h1 (by decide) (by decide)
  simpa [pteRxVal] using h.1

theorem boot_pte_ro_stepPe (st : Arm64.SystemState)
    (hirq : Arm64.pendingIrqFiring st = none) (hil : st.pe.pstate.il = false)
    (halign : Arm64.isAligned st.pe.pc 4 = true) (hno_mmu : st.vmsaCfg.mmuEnabled = false)
    (hbtype : st.pe.pstate.btype = 0#2)
    (h0 : Arm64.fetchWord32 st.caches st.vmsaCfg.coreId st.pe.pc = bootLinkedChunk_10.getD 12 0#32)
    (h1 : Arm64.fetchWord32 st.caches st.vmsaCfg.coreId (st.pe.pc + 4#64) = bootLinkedChunk_10.getD 13 0#32) :
    Arm64.readGpr64 (Arm64.runSteps 2 st).pe 28#5 = pteRoVal := by
  have h := stepPe_movz_movk64 st 28#5 0#2 3#2 0x0783#16 0x0060#16 _ _
    hirq hil halign hno_mmu hbtype (by decide) h0 h1 (by decide) (by decide)
  simpa [pteRoVal] using h.1

theorem boot_pte_rw_stepPe (st : Arm64.SystemState)
    (hirq : Arm64.pendingIrqFiring st = none) (hil : st.pe.pstate.il = false)
    (halign : Arm64.isAligned st.pe.pc 4 = true) (hno_mmu : st.vmsaCfg.mmuEnabled = false)
    (hbtype : st.pe.pstate.btype = 0#2)
    (h0 : Arm64.fetchWord32 st.caches st.vmsaCfg.coreId st.pe.pc = bootLinkedChunk_10.getD 14 0#32)
    (h1 : Arm64.fetchWord32 st.caches st.vmsaCfg.coreId (st.pe.pc + 4#64) = bootLinkedChunk_10.getD 15 0#32) :
    Arm64.readGpr64 (Arm64.runSteps 2 st).pe 29#5 = pteRwVal := by
  have h := stepPe_movz_movk64 st 29#5 0#2 3#2 0x0703#16 0x0060#16 _ _
    hirq hil halign hno_mmu hbtype (by decide) h0 h1 (by decide) (by decide)
  simpa [pteRwVal] using h.1

theorem boot_pte_mmio_stepPe (st : Arm64.SystemState)
    (hirq : Arm64.pendingIrqFiring st = none) (hil : st.pe.pstate.il = false)
    (halign : Arm64.isAligned st.pe.pc 4 = true) (hno_mmu : st.vmsaCfg.mmuEnabled = false)
    (hbtype : st.pe.pstate.btype = 0#2)
    (h0 : Arm64.fetchWord32 st.caches st.vmsaCfg.coreId st.pe.pc = bootLinkedChunk_7.getD 14 0#32)
    (h1 : Arm64.fetchWord32 st.caches st.vmsaCfg.coreId (st.pe.pc + 4#64) = bootLinkedChunk_7.getD 15 0#32) :
    Arm64.readGpr64 (Arm64.runSteps 2 st).pe 4#5 = pteMmioVal := by
  have h := stepPe_movz_movk64 st 4#5 0#2 3#2 0x0409#16 0x0060#16 _ _
    hirq hil halign hno_mmu hbtype (by decide) h0 h1 (by decide) (by decide)
  simpa [pteMmioVal] using h.1

theorem boot_pte_ram_blk_stepPe (st : Arm64.SystemState)
    (hirq : Arm64.pendingIrqFiring st = none) (hil : st.pe.pstate.il = false)
    (halign : Arm64.isAligned st.pe.pc 4 = true) (hno_mmu : st.vmsaCfg.mmuEnabled = false)
    (hbtype : st.pe.pstate.btype = 0#2)
    (h0 : Arm64.fetchWord32 st.caches st.vmsaCfg.coreId st.pe.pc = bootLinkedChunk_8.getD 10 0#32)
    (h1 : Arm64.fetchWord32 st.caches st.vmsaCfg.coreId (st.pe.pc + 4#64) = bootLinkedChunk_8.getD 11 0#32) :
    Arm64.readGpr64 (Arm64.runSteps 2 st).pe 4#5 = pteRamBlkVal := by
  have h := stepPe_movz_movk64 st 4#5 0#2 3#2 0x0701#16 0x0060#16 _ _
    hirq hil halign hno_mmu hbtype (by decide) h0 h1 (by decide) (by decide)
  simpa [pteRamBlkVal] using h.1

theorem boot_sctlr_el1_init_stepPe (st : Arm64.SystemState)
    (hirq : Arm64.pendingIrqFiring st = none) (hil : st.pe.pstate.il = false)
    (halign : Arm64.isAligned st.pe.pc 4 = true) (hno_mmu : st.vmsaCfg.mmuEnabled = false)
    (hbtype : st.pe.pstate.btype = 0#2)
    (h0 : Arm64.fetchWord32 st.caches st.vmsaCfg.coreId st.pe.pc = bootLinkedChunk_1.getD 14 0#32)
    (h1 : Arm64.fetchWord32 st.caches st.vmsaCfg.coreId (st.pe.pc + 4#64) = bootLinkedChunk_1.getD 15 0#32) :
    Arm64.readGpr64 (Arm64.runSteps 2 st).pe 2#5 = sctlrEl1InitVal := by
  have h := stepPe_movz_movk64 st 2#5 0#2 1#2 0x0800#16 0x3050#16 _ _
    hirq hil halign hno_mmu hbtype (by decide) h0 h1 (by decide) (by decide)
  simpa [sctlrEl1InitVal] using h.1

theorem boot_mair_el1_stepPe (st : Arm64.SystemState)
    (hirq : Arm64.pendingIrqFiring st = none) (hil : st.pe.pstate.il = false)
    (halign : Arm64.isAligned st.pe.pc 4 = true) (hno_mmu : st.vmsaCfg.mmuEnabled = false)
    (hbtype : st.pe.pstate.btype = 0#2) (hel : 1 ≤ st.pe.pstate.el.toNat)
    (h0 : Arm64.fetchWord32 st.caches st.vmsaCfg.coreId st.pe.pc = bootLinkedChunk_13.getD 14 0#32)
    (h1 : Arm64.fetchWord32 st.caches st.vmsaCfg.coreId (st.pe.pc + 4#64) = bootLinkedChunk_13.getD 15 0#32) :
    Arm64.readSysReg (Arm64.runSteps 2 st).pe Arm64.SysRegId.MAIR_EL1 = mairEl1Val := by
  have h := stepPe_movz_msr st 2#5 0#2 0x44FF#16 Arm64.SysRegId.MAIR_EL1 _ _
    hirq hil halign hno_mmu hbtype (by decide) (by simpa [Arm64.SysRegId.minEL, Arm64.SysRegId.MAIR_EL1, Arm64.SysRegId.ofNats, Arm64.ExceptionLevel.toNat] using hel) (by decide) (stepPe_movz_msr_gprs _ (writeSysRegArch_eq_writeSysReg _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))) h0 h1 (by decide) (by decide)
  simpa [mairEl1Val] using h.1

theorem boot_scr_el3_el2_stepPe (st : Arm64.SystemState)
    (hirq : Arm64.pendingIrqFiring st = none) (hil : st.pe.pstate.il = false)
    (halign : Arm64.isAligned st.pe.pc 4 = true) (hno_mmu : st.vmsaCfg.mmuEnabled = false)
    (hbtype : st.pe.pstate.btype = 0#2) (hel : st.pe.pstate.el = .el3)
    (h0 : Arm64.fetchWord32 st.caches st.vmsaCfg.coreId st.pe.pc = bootLinkedChunk_1.getD 4 0#32)
    (h1 : Arm64.fetchWord32 st.caches st.vmsaCfg.coreId (st.pe.pc + 4#64) = bootLinkedChunk_1.getD 5 0#32) :
    Arm64.readSysReg (Arm64.runSteps 2 st).pe Arm64.SysRegId.SCR_EL3 = scrEl3El2Val := by
  have h := stepPe_movz_msr st 2#5 0#2 0x531#16 Arm64.SysRegId.SCR_EL3 _ _
    hirq hil halign hno_mmu hbtype (by decide) (by simp [hel, Arm64.SysRegId.minEL, Arm64.SysRegId.SCR_EL3, Arm64.SysRegId.ofNats, Arm64.ExceptionLevel.toNat]) (by decide) (stepPe_movz_msr_gprs _ (writeSysRegArch_eq_writeSysReg _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))) h0 h1 (by decide) (by decide)
  simpa [scrEl3El2Val] using h.1

theorem boot_scr_el3_el1_stepPe (st : Arm64.SystemState)
    (hirq : Arm64.pendingIrqFiring st = none) (hil : st.pe.pstate.il = false)
    (halign : Arm64.isAligned st.pe.pc 4 = true) (hno_mmu : st.vmsaCfg.mmuEnabled = false)
    (hbtype : st.pe.pstate.btype = 0#2) (hel : st.pe.pstate.el = .el3)
    (h0 : Arm64.fetchWord32 st.caches st.vmsaCfg.coreId st.pe.pc = bootLinkedChunk_1.getD 12 0#32)
    (h1 : Arm64.fetchWord32 st.caches st.vmsaCfg.coreId (st.pe.pc + 4#64) = bootLinkedChunk_1.getD 13 0#32) :
    Arm64.readSysReg (Arm64.runSteps 2 st).pe Arm64.SysRegId.SCR_EL3 = scrEl3El1Val := by
  have h := stepPe_movz_msr st 2#5 0#2 0x431#16 Arm64.SysRegId.SCR_EL3 _ _
    hirq hil halign hno_mmu hbtype (by decide) (by simp [hel, Arm64.SysRegId.minEL, Arm64.SysRegId.SCR_EL3, Arm64.SysRegId.ofNats, Arm64.ExceptionLevel.toNat]) (by decide) (stepPe_movz_msr_gprs _ (writeSysRegArch_eq_writeSysReg _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))) h0 h1 (by decide) (by decide)
  simpa [scrEl3El1Val] using h.1

theorem boot_hcr_el2_stepPe (st : Arm64.SystemState)
    (hirq : Arm64.pendingIrqFiring st = none) (hil : st.pe.pstate.il = false)
    (halign : Arm64.isAligned st.pe.pc 4 = true) (hno_mmu : st.vmsaCfg.mmuEnabled = false)
    (hbtype : st.pe.pstate.btype = 0#2) (hel : 2 ≤ st.pe.pstate.el.toNat)
    (h0 : Arm64.fetchWord32 st.caches st.vmsaCfg.coreId st.pe.pc = bootLinkedChunk_2.getD 10 0#32)
    (h1 : Arm64.fetchWord32 st.caches st.vmsaCfg.coreId (st.pe.pc + 4#64) = bootLinkedChunk_2.getD 11 0#32) :
    Arm64.readSysReg (Arm64.runSteps 2 st).pe Arm64.SysRegId.HCR_EL2 = hcrEl2Val := by
  have h := stepPe_movz_msr st 2#5 1#2 0x8000#16 Arm64.SysRegId.HCR_EL2 _ _
    hirq hil halign hno_mmu hbtype (by decide) (by simpa [Arm64.SysRegId.minEL, Arm64.SysRegId.HCR_EL2, Arm64.SysRegId.ofNats, Arm64.ExceptionLevel.toNat] using hel) (by decide) (stepPe_movz_msr_gprs _ (writeSysRegArch_eq_writeSysReg _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))) h0 h1 (by decide) (by decide)
  simpa [hcrEl2Val] using h.1

theorem boot_spsr_el2_stepPe (st : Arm64.SystemState)
    (hirq : Arm64.pendingIrqFiring st = none) (hil : st.pe.pstate.il = false)
    (halign : Arm64.isAligned st.pe.pc 4 = true) (hno_mmu : st.vmsaCfg.mmuEnabled = false)
    (hbtype : st.pe.pstate.btype = 0#2) (hel : st.pe.pstate.el = .el3)
    (h0 : Arm64.fetchWord32 st.caches st.vmsaCfg.coreId st.pe.pc = bootLinkedChunk_1.getD 8 0#32)
    (h1 : Arm64.fetchWord32 st.caches st.vmsaCfg.coreId (st.pe.pc + 4#64) = bootLinkedChunk_1.getD 9 0#32) :
    Arm64.readSysReg (Arm64.runSteps 2 st).pe Arm64.SysRegId.SPSR_EL3 = spsrEl2Val := by
  have h := stepPe_movz_msr st 2#5 0#2 0x3c9#16 Arm64.SysRegId.SPSR_EL3 _ _
    hirq hil halign hno_mmu hbtype (by decide) (by simp [hel, Arm64.SysRegId.minEL, Arm64.SysRegId.SPSR_EL3, Arm64.SysRegId.ofNats, Arm64.ExceptionLevel.toNat]) (by decide) (stepPe_movz_msr_gprs _ (writeSysRegArch_eq_writeSysReg _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))) h0 h1 (by decide) (by decide)
  simpa [spsrEl2Val] using h.1

theorem boot_spsr_el1_from_el3_stepPe (st : Arm64.SystemState)
    (hirq : Arm64.pendingIrqFiring st = none) (hil : st.pe.pstate.il = false)
    (halign : Arm64.isAligned st.pe.pc 4 = true) (hno_mmu : st.vmsaCfg.mmuEnabled = false)
    (hbtype : st.pe.pstate.btype = 0#2) (hel : st.pe.pstate.el = .el3)
    (h0 : Arm64.fetchWord32 st.caches st.vmsaCfg.coreId st.pe.pc = bootLinkedChunk_2.getD 6 0#32)
    (h1 : Arm64.fetchWord32 st.caches st.vmsaCfg.coreId (st.pe.pc + 4#64) = bootLinkedChunk_2.getD 7 0#32) :
    Arm64.readSysReg (Arm64.runSteps 2 st).pe Arm64.SysRegId.SPSR_EL3 = spsrEl1Val := by
  have h := stepPe_movz_msr st 2#5 0#2 0x3c5#16 Arm64.SysRegId.SPSR_EL3 _ _
    hirq hil halign hno_mmu hbtype (by decide) (by simp [hel, Arm64.SysRegId.minEL, Arm64.SysRegId.SPSR_EL3, Arm64.SysRegId.ofNats, Arm64.ExceptionLevel.toNat]) (by decide) (stepPe_movz_msr_gprs _ (writeSysRegArch_eq_writeSysReg _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))) h0 h1 (by decide) (by decide)
  simpa [spsrEl1Val] using h.1

theorem boot_spsr_el1_from_el2_stepPe (st : Arm64.SystemState)
    (hirq : Arm64.pendingIrqFiring st = none) (hil : st.pe.pstate.il = false)
    (halign : Arm64.isAligned st.pe.pc 4 = true) (hno_mmu : st.vmsaCfg.mmuEnabled = false)
    (hbtype : st.pe.pstate.btype = 0#2) (hel : 2 ≤ st.pe.pstate.el.toNat)
    (h0 : Arm64.fetchWord32 st.caches st.vmsaCfg.coreId st.pe.pc = bootLinkedChunk_4.getD 5 0#32)
    (h1 : Arm64.fetchWord32 st.caches st.vmsaCfg.coreId (st.pe.pc + 4#64) = bootLinkedChunk_4.getD 6 0#32) :
    Arm64.readSysReg (Arm64.runSteps 2 st).pe Arm64.SysRegId.SPSR_EL2 = spsrEl1Val := by
  have h := stepPe_movz_msr st 2#5 0#2 0x3c5#16 Arm64.SysRegId.SPSR_EL2 _ _
    hirq hil halign hno_mmu hbtype (by decide) (by simpa [Arm64.SysRegId.minEL, Arm64.SysRegId.SPSR_EL2, Arm64.SysRegId.ofNats, Arm64.ExceptionLevel.toNat] using hel) (by decide) (stepPe_movz_msr_gprs _ (writeSysRegArch_eq_writeSysReg _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))) h0 h1 (by decide) (by decide)
  simpa [spsrEl1Val] using h.1

def pteToPerms (desc : BitVec 64) : PtePerms :=
  let a := Arm64.decodeBlockPageAttrs desc
  { read := true
    write := !a.ap.getLsbD 1
    execEl0 := !a.uxn
    execEl1 := !a.pxn
    userAccessible := a.ap.getLsbD 0 }

def pteValidWxAfUxn (desc : BitVec 64) : Bool :=
  let a := Arm64.decodeBlockPageAttrs desc
  desc.getLsbD 0 && a.af && a.uxn && wxnOk (pteToPerms desc)

theorem boot_mair_el1_decodes_attrs :
    Arm64.lookupMairAttr mairEl1Val 0#3 = .normalWB ∧
    Arm64.lookupMairAttr mairEl1Val 1#3 = .normalNC ∧
    Arm64.lookupMairAttr mairEl1Val 2#3 = .deviceNGnRnE := by
  decide

theorem boot_all_pte_templates_wx_af_uxn :
    pteValidWxAfUxn pteRxVal = true ∧
    pteValidWxAfUxn pteRoVal = true ∧
    pteValidWxAfUxn pteRwVal = true ∧
    pteValidWxAfUxn pteMmioVal = true ∧
    pteValidWxAfUxn pteRamBlkVal = true := by
  decide

theorem boot_pte_rx_permits_el1_exec_denies_write :
    permitAccess true true (pteToPerms pteRxVal) .el1Exec = true ∧
    permitAccess true true (pteToPerms pteRxVal) .el1Write = false ∧
    permitAccess true true (pteToPerms pteRxVal) .el0Exec = false := by
  decide

theorem boot_pte_ro_denies_write_and_exec :
    permitAccess true true (pteToPerms pteRoVal) .el1Read = true ∧
    permitAccess true true (pteToPerms pteRoVal) .el1Write = false ∧
    permitAccess true true (pteToPerms pteRoVal) .el1Exec = false ∧
    permitAccess true true (pteToPerms pteRoVal) .el0Exec = false := by
  decide

theorem boot_pte_rw_permits_el1_rw_denies_exec :
    permitAccess true true (pteToPerms pteRwVal) .el1Read = true ∧
    permitAccess true true (pteToPerms pteRwVal) .el1Write = true ∧
    permitAccess true true (pteToPerms pteRwVal) .el1Exec = false ∧
    permitAccess true true (pteToPerms pteRwVal) .el0Exec = false := by
  decide

theorem boot_pte_mmio_denies_exec :
    permitAccess true true (pteToPerms pteMmioVal) .el1Write = true ∧
    permitAccess true true (pteToPerms pteMmioVal) .el1Exec = false ∧
    permitAccess true true (pteToPerms pteMmioVal) .el0Exec = false ∧
    Arm64.lookupMairAttr mairEl1Val (Arm64.decodeBlockPageAttrs pteMmioVal).attrIndx = .deviceNGnRnE := by
  decide

theorem boot_pte_ram_blk_denies_exec :
    permitAccess true true (pteToPerms pteRamBlkVal) .el1Write = true ∧
    permitAccess true true (pteToPerms pteRamBlkVal) .el1Exec = false ∧
    permitAccess true true (pteToPerms pteRamBlkVal) .el0Exec = false ∧
    Arm64.lookupMairAttr mairEl1Val (Arm64.decodeBlockPageAttrs pteRamBlkVal).attrIndx = .normalWB := by
  decide

def classifyL3Page (lay : BootSymbolLayout) (va : BitVec 64) : BitVec 64 :=
  if va < lay.rxStart then
    pteRoVal
  else if va < lay.rxEnd then
    if va == lay.el0CodeStart then pteRoVal else pteRxVal
  else if va < lay.roStart then
    0#64
  else if va < lay.roEnd then
    pteRoVal
  else if va < lay.rwStart || va ≥ lay.rwEnd then
    0#64
  else if lay.ptPoolStart ≤ va && va < lay.ptPoolEnd then
    pteRoVal
  else if va == lay.stackGuard then
    0#64
  else
    let off := va - lay.secStackGuard1
    if off == 0#64 || off == 0x5000#64 || off == 0xa000#64 then
      0#64
    else
      pteRwVal

def l3Descriptor (lay : BootSymbolLayout) (pa va : BitVec 64) : BitVec 64 :=
  let attr := classifyL3Page lay va
  if attr == 0#64 then 0#64 else (pa &&& 0x0000fffffffff000#64) ||| attr

theorem l3Descriptor_preserves_attr_upper_bits (lay : BootSymbolLayout) (pa va : BitVec 64)
    (hmap : classifyL3Page lay va ≠ 0#64) :
    ((l3Descriptor lay pa va) &&& 0xffff000000000fff#64) =
      ((classifyL3Page lay va) &&& 0xffff000000000fff#64) := by
  unfold l3Descriptor
  have hf : (classifyL3Page lay va == 0#64) = false := beq_eq_false_iff_ne.mpr hmap
  simp only [hf, Bool.false_eq_true, ↓reduceIte]
  rw [BitVec.and_or_distrib_right, BitVec.and_assoc]
  have hz : (0x0000fffffffff000#64 &&& 0xffff000000000fff#64) = 0#64 := by decide
  rw [hz, BitVec.and_zero, BitVec.zero_or]

theorem boot_sctlr_el1_final_mask_exact :
    let baseVal : BitVec 64 := 0x30500800#64
    let enBits : BitVec 64 := 0x0008101d#64
    let finalPan : BitVec 64 := baseVal ||| enBits
    finalPan = 0x3058181d#64 ∧
    finalPan.getLsbD 0 = true ∧
    finalPan.getLsbD 2 = true ∧
    finalPan.getLsbD 3 = true ∧
    finalPan.getLsbD 4 = true ∧
    finalPan.getLsbD 12 = true ∧
    finalPan.getLsbD 19 = true ∧
    finalPan.getLsbD 23 = false ∧
    Arm64.decodeInst (bootLinkedChunk_15.getD 6 0#32) =
      some (.dataProcImm (.movz true 0#2 0x101d#16 3#5)) ∧
    Arm64.decodeInst (bootLinkedChunk_15.getD 7 0#32) =
      some (.dataProcImm (.movk true 1#2 0x0008#16 3#5)) ∧
    Arm64.decodeInst (bootLinkedChunk_15.getD 9 0#32) =
      some (.branchSys (.msrReg Arm64.SysRegId.SCTLR_EL1 2#5)) := by
  decide

theorem boot_cpacr_el1_clears_zen_fpen_smen_mask :
    let mask : BitVec 64 := 0x03330000#64
    mask.getLsbD 16 = true ∧ mask.getLsbD 17 = true ∧
    mask.getLsbD 20 = true ∧ mask.getLsbD 21 = true ∧
    mask.getLsbD 24 = true ∧ mask.getLsbD 25 = true ∧
    (∀ cpacr : BitVec 64,
      ((cpacr &&& ~~~mask).getLsbD 16 = false) ∧
      ((cpacr &&& ~~~mask).getLsbD 17 = false) ∧
      ((cpacr &&& ~~~mask).getLsbD 20 = false) ∧
      ((cpacr &&& ~~~mask).getLsbD 21 = false) ∧
      ((cpacr &&& ~~~mask).getLsbD 24 = false) ∧
      ((cpacr &&& ~~~mask).getLsbD 25 = false)) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro cpacr
  simp

theorem boot_vbar_and_tpidr_litpool_loads_exact :
    bootLinkedChunk_16.getD 6 0#32 = 0x58000342#32 ∧
    bootLinkedChunk_16.getD 7 0#32 = 0xd518c002#32 ∧
    bootLinkedChunk_16.getD 15 0#32 = 0x58000262#32 ∧
    bootLinkedChunk_17.getD 0 0#32 = 0xd518d082#32 ∧
    (0x418#64 + (BitVec.signExtend 64 (0x0001a#19 : BitVec 19) <<< 2)) = 0x480#64 ∧
    (0x43c#64 + (BitVec.signExtend 64 (0x00013#19 : BitVec 19) <<< 2)) = 0x488#64 := by
  decide

theorem classifyL3Page_stack_guard_unmapped (lay : BootSymbolLayout)
    (hrx_ord : lay.rxStart ≤ lay.rxEnd) (hro_ord : lay.roStart ≤ lay.roEnd)
    (h1 : lay.rxEnd ≤ lay.stackGuard)
    (h2 : lay.roEnd ≤ lay.stackGuard)
    (h3 : lay.rwStart ≤ lay.stackGuard)
    (h4 : lay.stackGuard < lay.rwEnd)
    (h5 : lay.stackGuard < lay.ptPoolStart ∨ lay.ptPoolEnd ≤ lay.stackGuard) :
    classifyL3Page lay lay.stackGuard = 0#64 := by
  unfold classifyL3Page
  have hn1 : ¬(lay.stackGuard < lay.rxStart) := by
    intro h; exact absurd (Nat.lt_of_lt_of_le h hrx_ord) (Nat.not_lt_of_ge h1)
  have hn2 : ¬(lay.stackGuard < lay.rxEnd) := Nat.not_lt_of_ge h1
  have hn3 : ¬(lay.stackGuard < lay.roStart) := by
    intro h; exact absurd (Nat.lt_of_lt_of_le h hro_ord) (Nat.not_lt_of_ge h2)
  have hn4 : ¬(lay.stackGuard < lay.roEnd) := Nat.not_lt_of_ge h2
  have hn5 : ¬(lay.stackGuard < lay.rwStart) := Nat.not_lt_of_ge h3
  have hn6 : ¬(lay.stackGuard ≥ lay.rwEnd) := by
    intro h; exact absurd h4 (Nat.not_lt_of_ge h)
  have hnp : ¬(lay.ptPoolStart ≤ lay.stackGuard ∧ lay.stackGuard < lay.ptPoolEnd) := by
    rcases h5 with h | h
    · intro ⟨ha, _⟩; exact absurd ha (Nat.not_le_of_gt h)
    · intro ⟨_, hb⟩; exact absurd hb (Nat.not_lt_of_ge h)
  simp [hn1, hn2, hn3, hn4, hn5, hn6, hnp]

theorem classifyL3Page_sec_stack_guard_unmapped (lay : BootSymbolLayout) (va : BitVec 64)
    (hrx_ord : lay.rxStart ≤ lay.rxEnd) (hro_ord : lay.roStart ≤ lay.roEnd)
    (h1 : lay.rxEnd ≤ va) (h2 : lay.roEnd ≤ va)
    (h3 : lay.rwStart ≤ va) (h4 : va < lay.rwEnd)
    (h5 : va < lay.ptPoolStart ∨ lay.ptPoolEnd ≤ va)
    (hoff : va - lay.secStackGuard1 = 0#64 ∨ va - lay.secStackGuard1 = 0x5000#64 ∨ va - lay.secStackGuard1 = 0xa000#64) :
    classifyL3Page lay va = 0#64 := by
  unfold classifyL3Page
  have hn1 : ¬(va < lay.rxStart) := by
    intro h; exact absurd (Nat.lt_of_lt_of_le h hrx_ord) (Nat.not_lt_of_ge h1)
  have hn2 : ¬(va < lay.rxEnd) := Nat.not_lt_of_ge h1
  have hn3 : ¬(va < lay.roStart) := by
    intro h; exact absurd (Nat.lt_of_lt_of_le h hro_ord) (Nat.not_lt_of_ge h2)
  have hn4 : ¬(va < lay.roEnd) := Nat.not_lt_of_ge h2
  have hn5 : ¬(va < lay.rwStart) := Nat.not_lt_of_ge h3
  have hn6 : ¬(va ≥ lay.rwEnd) := by
    intro h; exact absurd h4 (Nat.not_lt_of_ge h)
  have hnp : ¬(lay.ptPoolStart ≤ va ∧ va < lay.ptPoolEnd) := by
    rcases h5 with h | h
    · intro ⟨ha, _⟩; exact absurd ha (Nat.not_le_of_gt h)
    · intro ⟨_, hb⟩; exact absurd hb (Nat.not_lt_of_ge h)
  have hor : (va - lay.secStackGuard1 == 0#64 || va - lay.secStackGuard1 == 0x5000#64 || va - lay.secStackGuard1 == 0xa000#64) = true := by
    rcases hoff with h | h | h <;> simp [h]
  simp [hn1, hn2, hn3, hn4, hn5, hn6, hnp, hor]

theorem classifyL3Page_el0_code_ro_pxn_uxn (lay : BootSymbolLayout)
    (hlo : lay.rxStart ≤ lay.el0CodeStart)
    (hhi : lay.el0CodeStart < lay.rxEnd) :
    classifyL3Page lay lay.el0CodeStart = pteRoVal := by
  unfold classifyL3Page
  have hn1 : ¬(lay.el0CodeStart < lay.rxStart) := Nat.not_lt_of_ge hlo
  simp [hn1, hhi]

theorem classifyL3Page_pt_pool_ro_pxn_uxn (lay : BootSymbolLayout) (va : BitVec 64)
    (hrx : lay.rxEnd ≤ va) (hro : lay.roEnd ≤ va)
    (hrw1 : lay.rwStart ≤ va) (hrw2 : va < lay.rwEnd)
    (hpt1 : lay.ptPoolStart ≤ va) (hpt2 : va < lay.ptPoolEnd)
    (hrx_ord : lay.rxStart ≤ lay.rxEnd) (hro_ord : lay.roStart ≤ lay.roEnd) :
    classifyL3Page lay va = pteRoVal := by
  unfold classifyL3Page
  have hn1 : ¬(va < lay.rxStart) := by
    intro h; exact absurd (Nat.lt_of_lt_of_le h hrx_ord) (Nat.not_lt_of_ge hrx)
  have hn2 : ¬(va < lay.rxEnd) := Nat.not_lt_of_ge hrx
  have hn3 : ¬(va < lay.roStart) := by
    intro h; exact absurd (Nat.lt_of_lt_of_le h hro_ord) (Nat.not_lt_of_ge hro)
  have hn4 : ¬(va < lay.roEnd) := Nat.not_lt_of_ge hro
  have hn5 : ¬(va < lay.rwStart) := Nat.not_lt_of_ge hrw1
  have hn6 : ¬(va ≥ lay.rwEnd) := by
    intro h; exact absurd hrw2 (Nat.not_lt_of_ge h)
  simp [hn1, hn2, hn3, hn4, hn5, hn6, hpt1, hpt2]

theorem classifyL3Page_all_wx_af_uxn (lay : BootSymbolLayout) (va : BitVec 64) :
    classifyL3Page lay va = 0#64 ∨ pteValidWxAfUxn (classifyL3Page lay va) = true := by
  obtain ⟨hrx, hro, hrw, _, _⟩ := boot_all_pte_templates_wx_af_uxn
  unfold classifyL3Page
  repeat (first | exact Or.inl rfl | exact Or.inr hrx | exact Or.inr hro | exact Or.inr hrw | split | dsimp only)

theorem selftest_guards_all_unmapped :
    classifyL3Page selftestBootLayout selftestBootLayout.stackGuard = 0#64 ∧
    classifyL3Page selftestBootLayout selftestBootLayout.secStackGuard1 = 0#64 ∧
    classifyL3Page selftestBootLayout (selftestBootLayout.secStackGuard1 + 0x5000#64) = 0#64 ∧
    classifyL3Page selftestBootLayout (selftestBootLayout.secStackGuard1 + 0xa000#64) = 0#64 := by
  decide

theorem selftest_el0_code_ro_pxn_in_ttbr1 :
    classifyL3Page selftestBootLayout selftestBootLayout.el0CodeStart = pteRoVal ∧
    permitAccess true true (pteToPerms (classifyL3Page selftestBootLayout selftestBootLayout.el0CodeStart)) .el1Exec = false ∧
    permitAccess true true (pteToPerms (classifyL3Page selftestBootLayout selftestBootLayout.el0CodeStart)) .el1Write = false := by
  decide

theorem selftest_pt_pool_all_ro_pxn_uxn :
    ∀ i : Fin 16,
      classifyL3Page selftestBootLayout (selftestBootLayout.ptPoolStart + BitVec.ofNat 64 (i.val * 0x1000)) = pteRoVal := by
  apply fin16_cases <;> decide

theorem selftest_l3_all_512_pages_wx_safe :
    ∀ i : Fin 512,
      let va := 0xffff800040000000#64 + BitVec.ofNat 64 (i.val * 0x1000)
      let attr := classifyL3Page selftestBootLayout va
      attr = 0#64 ∨ pteValidWxAfUxn attr = true := by
  intro i
  exact classifyL3Page_all_wx_af_uxn selftestBootLayout _

theorem boot_pre_mmu_barrier_sequence_exact :
    Arm64.decodeInst (bootLinkedChunk_14.getD 11 0#32) =
      some (.branchSys (.sys (.ic 0#3 5#4 0#3 31#5))) ∧
    Arm64.decodeInst (bootLinkedChunk_14.getD 12 0#32) =
      some (.branchSys (.dsb .ish .st)) ∧
    Arm64.decodeInst (bootLinkedChunk_14.getD 13 0#32) =
      some (.branchSys (.sys (.tlbi 0#3 3#4 0#3 31#5))) ∧
    Arm64.decodeInst (bootLinkedChunk_14.getD 14 0#32) =
      some (.branchSys (.dsb .ish .full)) ∧
    Arm64.decodeInst (bootLinkedChunk_14.getD 15 0#32) =
      some (.branchSys .isb) ∧
    Arm64.decodeInst (bootLinkedChunk_15.getD 9 0#32) =
      some (.branchSys (.msrReg Arm64.SysRegId.SCTLR_EL1 2#5)) ∧
    Arm64.decodeInst (bootLinkedChunk_15.getD 10 0#32) =
      some (.branchSys .isb) := by
  decide

theorem boot_ttbr0_teardown_sequence_exact :
    Arm64.decodeInst (bootLinkedChunk_15.getD 13 0#32) =
      some (.branchSys (.mrs 2#5 Arm64.SysRegId.TCR_EL1)) ∧
    Arm64.decodeInst (bootLinkedChunk_15.getD 14 0#32) =
      some (.dataProcImm (.orrImm true 1#1 0x39#6 0x00#6 2#5 2#5)) ∧
    Arm64.decodeInst (bootLinkedChunk_15.getD 15 0#32) =
      some (.branchSys (.msrReg Arm64.SysRegId.TCR_EL1 2#5)) ∧
    Arm64.decodeInst (bootLinkedChunk_16.getD 0 0#32) =
      some (.branchSys .isb) ∧
    Arm64.decodeInst (bootLinkedChunk_16.getD 1 0#32) =
      some (.branchSys (.msrReg Arm64.SysRegId.TTBR0_EL1 31#5)) ∧
    Arm64.decodeInst (bootLinkedChunk_16.getD 2 0#32) =
      some (.branchSys .isb) ∧
    Arm64.decodeInst (bootLinkedChunk_16.getD 3 0#32) =
      some (.branchSys (.sys (.tlbi 0#3 3#4 0#3 31#5))) ∧
    Arm64.decodeInst (bootLinkedChunk_16.getD 4 0#32) =
      some (.branchSys (.dsb .ish .full)) ∧
    Arm64.decodeInst (bootLinkedChunk_16.getD 5 0#32) =
      some (.branchSys .isb) := by
  decide

theorem boot_ttbr0_teardown_stepPe_epd0_zero (st : Arm64.SystemState)
    (hirq : Arm64.pendingIrqFiring st = none)
    (hil : st.pe.pstate.il = false)
    (hbtype : st.pe.pstate.btype = 0#2)
    (hno_mmu : st.vmsaCfg.mmuEnabled = false)
    (hel : 1 ≤ st.pe.pstate.el.toNat)
    (halign : Arm64.isAligned st.pe.pc 4 = true)
    (hf0 : Arm64.fetchWord32 st.caches st.vmsaCfg.coreId st.pe.pc = bootLinkedChunk_15.getD 13 0#32)
    (hf1 : Arm64.fetchWord32 st.caches st.vmsaCfg.coreId (st.pe.pc + 4#64) = bootLinkedChunk_15.getD 14 0#32)
    (hf2 : Arm64.fetchWord32 st.caches st.vmsaCfg.coreId (st.pe.pc + 8#64) = bootLinkedChunk_15.getD 15 0#32)
    (hf3 : Arm64.fetchWord32 st.caches st.vmsaCfg.coreId (st.pe.pc + 12#64) = bootLinkedChunk_16.getD 0 0#32)
    (hf4 : Arm64.fetchWord32 st.caches st.vmsaCfg.coreId (st.pe.pc + 16#64) = bootLinkedChunk_16.getD 1 0#32) :
    let st' := Arm64.runSteps 5 st
    (Arm64.readSysReg st'.pe Arm64.SysRegId.TCR_EL1).getLsbD 7 = true ∧
    Arm64.readSysReg st'.pe Arm64.SysRegId.TTBR0_EL1 = 0#64 := by
  dsimp only
  let tcr0 := Arm64.readSysReg st.pe Arm64.SysRegId.TCR_EL1
  let tcr1 := tcr0 ||| 0x80#64
  let pe0 : Arm64.ArchState := st.pe
  have hp0 : pe0.pstate = st.pe.pstate := rfl
  let pe1 : Arm64.ArchState := { Arm64.writeGpr64 pe0 2#5 tcr0 with pc := pe0.pc + 4#64 }
  have hs0 : Arm64.stepPe st = { st with pe := pe1 } := by
    refine stepPe_branchSys_none st (.mrs 2#5 Arm64.SysRegId.TCR_EL1) (bootLinkedChunk_15.getD 13 0#32) hirq hil halign hno_mmu hbtype hf0 (by decide) pe1 ?_
    have hchk : Arm64.checkIllegalState pe0 = Except.ok () := by simp [Arm64.checkIllegalState, hp0, hil]
    have hge : pe0.pstate.el.toNat ≥ Arm64.SysRegId.TCR_EL1.minEL.toNat := hel
    have hrd : Arm64.readSysRegArch pe0 Arm64.SysRegId.TCR_EL1 = tcr0 :=
      readSysRegArch_eq_readSysReg Arm64.SysRegId.TCR_EL1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) pe0
    unfold Arm64.execBranchSys
    rw [hchk]
    dsimp only
    rw [ite_eq_left hge, hrd]
  have hp1 : pe1.pstate = st.pe.pstate := by
    change (Arm64.writeGpr64 pe0 2#5 tcr0).pstate = st.pe.pstate
    rw [writeGpr64_pstate, hp0]
  have hpc1 : pe1.pc = st.pe.pc + 4#64 := by
    change (Arm64.writeGpr64 pe0 2#5 tcr0).pc + 4#64 = st.pe.pc + 4#64
    rw [writeGpr64_pc]
  have ha1 : Arm64.isAligned (st.pe.pc + 4#64) 4 = true := isAligned_4_add4 _ halign
  let pe2 : Arm64.ArchState := Arm64.advancePc (Arm64.writeGpr64 pe1 2#5 tcr1)
  have hs1 : Arm64.stepPe { st with pe := pe1 } = { st with pe := pe2 } := by
    refine stepPe_dataProcImm { st with pe := pe1 } (.orrImm true 1#1 0x39#6 0x00#6 2#5 2#5) (bootLinkedChunk_15.getD 14 0#32)
      (by rw [pendingIrqFiring_of_pstate_eq { st with pe := pe1 } st hp1 rfl rfl rfl]; exact hirq)
      (by rw [hp1]; exact hil) (by rw [hpc1]; exact ha1) hno_mmu
      (by rw [hp1]; exact hbtype) (by rw [hpc1]; exact hf1) (by decide) pe2 ?_
    have hmask : Arm64.decodeBitMasks 64 1#1 0x00#6 0x39#6 true = some (0x80#64, 0xff#64) := by decide
    have hr2 : Arm64.readGpr64 pe1 2#5 = tcr0 := by
      change Arm64.readGpr64 (Arm64.writeGpr64 pe0 2#5 tcr0) 2#5 = tcr0
      exact writeGpr64_read_self pe0 2#5 tcr0 (by decide)
    simp [Arm64.execDataProcImm, Arm64.execLogicalImm, hmask, hr2, pe2, tcr1,
      Arm64.writeGprOrSp64, Arm64.writeGpr64]
  have hp2 : pe2.pstate = st.pe.pstate := by
    change (Arm64.writeGpr64 pe1 2#5 tcr1).pstate = st.pe.pstate
    rw [writeGpr64_pstate, hp1]
  have hpc2 : pe2.pc = st.pe.pc + 8#64 := by
    change (Arm64.writeGpr64 pe1 2#5 tcr1).pc + 4#64 = st.pe.pc + 8#64
    rw [writeGpr64_pc, hpc1, BitVec.add_assoc]; rfl
  have ha2 : Arm64.isAligned (st.pe.pc + 8#64) 4 = true := by
    have : st.pe.pc + 8#64 = (st.pe.pc + 4#64) + 4#64 := by rw [BitVec.add_assoc]; rfl
    rw [this]; exact isAligned_4_add4 _ ha1
  let pe3 : Arm64.ArchState := { Arm64.writeSysReg pe2 Arm64.SysRegId.TCR_EL1 tcr1 with pc := pe2.pc + 4#64 }
  have hs2 : Arm64.stepPe { st with pe := pe2 } = { st with pe := pe3 } := by
    refine stepPe_branchSys_none { st with pe := pe2 } (.msrReg Arm64.SysRegId.TCR_EL1 2#5) (bootLinkedChunk_15.getD 15 0#32)
      (by rw [pendingIrqFiring_of_pstate_eq { st with pe := pe2 } st hp2 rfl rfl rfl]; exact hirq)
      (by rw [hp2]; exact hil) (by rw [hpc2]; exact ha2) hno_mmu
      (by rw [hp2]; exact hbtype) (by rw [hpc2]; exact hf2) (by decide) pe3 ?_
    have hr2 : Arm64.readGpr64 pe2 2#5 = tcr1 := by
      change Arm64.readGpr64 (Arm64.writeGpr64 pe1 2#5 tcr1) 2#5 = tcr1
      exact writeGpr64_read_self pe1 2#5 tcr1 (by decide)
    have hchk : Arm64.checkIllegalState pe2 = Except.ok () := by simp [Arm64.checkIllegalState, hp2, hil]
    have hge : decide (pe2.pstate.el.toNat ≥ Arm64.SysRegId.TCR_EL1.minEL.toNat) = true := by
      rw [hp2]; exact decide_eq_true hel
    have hro : Arm64.isReadOnlySysReg Arm64.SysRegId.TCR_EL1 = false := by decide
    have hw : Arm64.writeSysRegArch pe2 Arm64.SysRegId.TCR_EL1 tcr1 = Arm64.writeSysReg pe2 Arm64.SysRegId.TCR_EL1 tcr1 :=
      writeSysRegArch_eq_writeSysReg Arm64.SysRegId.TCR_EL1 hro (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) pe2 tcr1
    unfold Arm64.execBranchSys
    rw [hchk]
    dsimp only
    simp only [hge, hro, Bool.not_false, Bool.and_self, ite_true, hr2, hw]
    rfl
  have hp3 : pe3.pstate = st.pe.pstate := by simp [pe3, Arm64.writeSysReg, hp2]
  have hpc3 : pe3.pc = st.pe.pc + 12#64 := by
    change pe2.pc + 4#64 = st.pe.pc + 12#64; rw [hpc2, BitVec.add_assoc]; rfl
  have ha3 : Arm64.isAligned (st.pe.pc + 12#64) 4 = true := by
    have : st.pe.pc + 12#64 = (st.pe.pc + 8#64) + 4#64 := by rw [BitVec.add_assoc]; rfl
    rw [this]; exact isAligned_4_add4 _ ha2
  let pe4 : Arm64.ArchState := { pe3 with pc := pe3.pc + 4#64 }
  have hs3 : Arm64.stepPe { st with pe := pe3 } = { st with pe := pe4 } :=
    stepPe_branchSys_isb { st with pe := pe3 } (bootLinkedChunk_16.getD 0 0#32)
      (by rw [pendingIrqFiring_of_pstate_eq { st with pe := pe3 } st hp3 rfl rfl rfl]; exact hirq)
      (by rw [hp3]; exact hil) (by rw [hpc3]; exact ha3) hno_mmu
      (by rw [hp3]; exact hbtype) (by rw [hpc3]; exact hf3) (by decide)
  have hp4 : pe4.pstate = st.pe.pstate := hp3
  have hpc4 : pe4.pc = st.pe.pc + 16#64 := by
    change pe3.pc + 4#64 = st.pe.pc + 16#64; rw [hpc3, BitVec.add_assoc]; rfl
  have ha4 : Arm64.isAligned (st.pe.pc + 16#64) 4 = true := by
    have : st.pe.pc + 16#64 = (st.pe.pc + 12#64) + 4#64 := by rw [BitVec.add_assoc]; rfl
    rw [this]; exact isAligned_4_add4 _ ha3
  let pe5 : Arm64.ArchState := { Arm64.writeSysReg pe4 Arm64.SysRegId.TTBR0_EL1 0#64 with pc := pe4.pc + 4#64 }
  have hs4 : Arm64.stepPe { st with pe := pe4 } = { st with pe := pe5 } := by
    refine stepPe_branchSys_none { st with pe := pe4 } (.msrReg Arm64.SysRegId.TTBR0_EL1 31#5) (bootLinkedChunk_16.getD 1 0#32)
      (by rw [pendingIrqFiring_of_pstate_eq { st with pe := pe4 } st hp4 rfl rfl rfl]; exact hirq)
      (by rw [hp4]; exact hil) (by rw [hpc4]; exact ha4) hno_mmu
      (by rw [hp4]; exact hbtype) (by rw [hpc4]; exact hf4) (by decide) pe5 ?_
    have hchk : Arm64.checkIllegalState pe4 = Except.ok () := by simp [Arm64.checkIllegalState, hp4, hil]
    have hge : decide (pe4.pstate.el.toNat ≥ Arm64.SysRegId.TTBR0_EL1.minEL.toNat) = true := by
      rw [hp4]; exact decide_eq_true hel
    have hro : Arm64.isReadOnlySysReg Arm64.SysRegId.TTBR0_EL1 = false := by decide
    have hw : Arm64.writeSysRegArch pe4 Arm64.SysRegId.TTBR0_EL1 0#64 = Arm64.writeSysReg pe4 Arm64.SysRegId.TTBR0_EL1 0#64 :=
      writeSysRegArch_eq_writeSysReg Arm64.SysRegId.TTBR0_EL1 hro (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) pe4 0#64
    unfold Arm64.execBranchSys
    rw [hchk]
    dsimp only
    simp only [hge, hro, Bool.not_false, Bool.and_self, ite_true, Arm64.readGpr64]
    rfl
  rw [Arm64.runSteps_succ, hs0, Arm64.runSteps_succ, hs1, Arm64.runSteps_succ, hs2,
      Arm64.runSteps_succ, hs3, Arm64.runSteps_succ, hs4, Arm64.runSteps_zero]
  constructor
  · have hne : Arm64.SysRegId.TCR_EL1 ≠ Arm64.SysRegId.TTBR0_EL1 := by decide
    simp [pe5, pe4, pe3, Arm64.readSysReg, Arm64.writeSysReg, hne, tcr1]
  · simp [pe5, Arm64.readSysReg, Arm64.writeSysReg]

theorem boot_cpacr_el1_disables_fpen_zen_exact :
    Arm64.decodeInst (bootLinkedChunk_4.getD 14 0#32) =
      some (.branchSys (.mrs 2#5 Arm64.SysRegId.CPACR_EL1)) ∧
    Arm64.decodeInst (bootLinkedChunk_4.getD 15 0#32) =
      some (.dataProcImm (.movz true 1#2 0x0333#16 3#5)) ∧
    Arm64.decodeInst (bootLinkedChunk_5.getD 0 0#32) =
      some (.dataProcReg (.bicShifted true 2#5 2#5 3#5 .lsl 0#6)) ∧
    Arm64.decodeInst (bootLinkedChunk_5.getD 1 0#32) =
      some (.branchSys (.msrReg Arm64.SysRegId.CPACR_EL1 2#5)) ∧
    Arm64.decodeInst (bootLinkedChunk_5.getD 2 0#32) =
      some (.branchSys .isb) := by
  decide

theorem boot_vbar_el1_install_exact :
    Arm64.decodeInst (bootLinkedChunk_16.getD 7 0#32) =
      some (.branchSys (.msrReg Arm64.SysRegId.VBAR_EL1 2#5)) ∧
    Arm64.decodeInst (bootLinkedChunk_16.getD 8 0#32) =
      some (.branchSys .isb) := by
  decide

theorem boot_tpidr_el1_install_exact :
    Arm64.decodeInst (bootLinkedChunk_17.getD 0 0#32) =
      some (.branchSys (.msrReg Arm64.SysRegId.TPIDR_EL1 2#5)) := by
  decide

theorem boot_kernel_entry_call_exact :
    bootLinkedChunk_17.getD 9 0#32 = 0xaa1303e0#32 ∧
    bootLinkedChunk_17.getD 10 0#32 = 0xaa1403e1#32 ∧
    bootLinkedChunk_17.getD 11 0#32 =
      applyCall26 0x94000000#32 (selftestBootLayout.textBoot + 0x46c#64) selftestBootLayout.kernelEntry := by
  decide

theorem selftest_litpool_values_exact :
    selftestBootLitPool = [
      selftestBootLayout.textBoot + 0x3f4#64,
      selftestBootLayout.vectorsBase,
      selftestBootLayout.percpu0Base,
      selftestBootLayout.percpu0End,
      selftestBootLayout.bssStart,
      selftestBootLayout.bssEnd,
      selftestBootLayout.stackTop
    ] := by
  decide

theorem selftest_layout_guards_aligned :
    selftestBootLayout.vectorsBase.toNat % 2048 = 0 ∧
    selftestBootLayout.stackGuard.toNat % 4096 = 0 ∧
    selftestBootLayout.secStackGuard1.toNat % 4096 = 0 ∧
    selftestBootLayout.el0CodeStart.toNat % 4096 = 0 ∧
    selftestBootLayout.rxStart ≤ selftestBootLayout.el0CodeStart ∧
    selftestBootLayout.el0CodeStart < selftestBootLayout.rxEnd := by
  decide

end BraceKernel
