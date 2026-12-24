import InductiveFourier.Domain.Numeric

/-!
# Executable Unit Tests for the Numeric (`Float`) Domain

Verifies DIF FFT basis concentration (`bitrev`), IFFT round trips, quantum FFT
`ℓ²` norm preservation, `dsinc` Kronecker delta & product formula, and `dftInner`
agreement with `fftF` at `bitrev n m`.
-/

namespace InductiveFourier.Tests

open InductiveFourier.Numeric

private def eps : Float := 1e-10

private def check (name : String) (ok : Bool) : IO Unit := do
  if ok then
    IO.println s!"[PASS] {name}"
  else
    throw <| IO.userError s!"[FAIL] {name}"

private def approxFloat (a b : Float) : Bool :=
  Float.abs (a - b) < eps

private def approxC64 (a b : C64) : Bool :=
  C64.dist a b < eps

/-- Test 1: `fftF n 0.5 (FF n k)` concentrates unit weight at `bitrev n k`. -/
def testFFTConcentratesAtBitrev : IO Unit := do
  let n := 4
  let ok := (List.range 16).all fun k =>
    let out := fftF n 0.5 (FF n k)
    let target := bitrev n k
    (List.finRange 16).all fun j =>
      let expected := if j.val == target then C64.one else C64.zero
      approxC64 (out j) expected
  check "fftF (n=4, c=0.5) concentrates FF n k at bitrev n k" ok

/-- Test 2: Averaged `ifftF n 1.0 (fftF n 0.5 x) ≈ x` on an arbitrary non-basis signal. -/
def testIFFTRoundtrip : IO Unit := do
  let n := 4
  let x : Fin 16 → C64 := fun j =>
    ⟨Float.sin (Float.ofNat j.val * 0.7), Float.cos (Float.ofNat j.val * 1.3)⟩
  let recov := ifftF n 1.0 (fftF n 0.5 x)
  let ok := (List.finRange 16).all fun j => approxC64 (recov j) (x j)
  check "ifftF (c'=1) ∘ fftF (c=0.5) recovers arbitrary length-16 signal" ok

/-- Test 3: Quantum FFT (`c = 1/√2`) preserves squared `ℓ²` norm and normalizes `FhatF`. -/
def testQFFTUnitarity : IO Unit := do
  let n := 4
  let x : Fin 16 → C64 := fun j =>
    ⟨Float.ofNat (j.val + 1) * 0.25, -Float.ofNat ((j.val * 3) % 7) * 0.4⟩
  let normIn := sqNormF x
  let normOut := sqNormF (qfftF n x)
  let basisUnit := (List.range 16).all fun k => approxFloat (sqNormF (FhatF n k)) 1.0
  check "qfftF preserves squared ℓ² norm" (approxFloat normIn normOut)
  check "FhatF n k has unit ℓ² norm for all k < 16" basisUnit

/-- Test 4: `dsincF` is a Kronecker delta on integer bins and matches `dsincProdF` on real κ. -/
def testDsincAndProduct : IO Unit := do
  let n := 4
  let deltaOk := (List.range 16).all fun k =>
    (List.range 16).all fun m =>
      let expected := if m == k then C64.one else C64.zero
      approxC64 (dsincF n (Float.ofNat k) m) expected
  let κ := 5.37
  let prodOk := (List.range 16).all fun k =>
    approxC64 (dsincF n κ k) (dsincProdF n κ k)
  check "dsincF n k m = δ_{m,k} for integer bins (n=4)" deltaOk
  check "dsincProdF n 5.37 k = dsincF n 5.37 k for all k < 16" prodOk

/-- Test 5: `dftInnerF m x = c⁻ⁿ * fftF n c x (bitrev n m)` (e.g. `n=4, m=13 → slot 11`). -/
def testDFTBridge : IO Unit := do
  let n := 4
  let c := 0.5
  let scale := Float.pow (1.0 / c) (Float.ofNat n)
  let x : Fin 16 → C64 := fun j =>
    ⟨Float.ofNat ((j.val * 5 + 2) % 11) * 0.3, Float.ofNat ((j.val * 7 + 1) % 13) * 0.2⟩
  let y := fftF n c x
  let ok := (List.range 16).all fun m =>
    if h : bitrev n m < 16 then
      approxC64 (dftInnerF (n := 4) m x) (C64.scale scale (y ⟨bitrev n m, h⟩))
    else
      false
  check "dftInnerF m x = c⁻ⁿ * fftF n c x (bitrev n m) for all m < 16" ok

/-- Test 6: Single butterfly stage maps `FRealF (n + 1) v` to scaled `FRealF n (v / 2)`
    and `FRealF n ((v - 1) / 2)` with `cos(πv/2)` and `-i sin(πv/2)` envelopes. -/
def testButterflyRealStage : IO Unit := do
  let n := 3
  let cases : List (Float × Float) := [(13.3, 0.5), (5.37, 0.5), (13.3, isqrt2)]
  let ok := cases.all fun (v, c) =>
    let (outL, outR) := butterflyStageF n c (FRealF (n + 1) v)
    let phase := cisF (pi * v / 2.0)
    let coeffL := C64.scale (2.0 * c * Float.cos (pi * v / 2.0)) phase
    let coeffR := C64.neg C64.I * C64.scale (2.0 * c * Float.sin (pi * v / 2.0)) phase
    let fEven := FRealF n (v / 2.0)
    let fOdd  := FRealF n ((v - 1.0) / 2.0)
    (List.finRange 8).all fun j =>
      approxC64 (outL j) (coeffL * fEven j) &&
      approxC64 (outR j) (coeffR * fOdd j)
  check "butterflyStageF maps FRealF (n+1) v to scaled FRealF n (v/2) and FRealF n ((v-1)/2)" ok

def runAllTests : IO Unit := do
  testFFTConcentratesAtBitrev
  testIFFTRoundtrip
  testQFFTUnitarity
  testDsincAndProduct
  testDFTBridge
  testButterflyRealStage
  IO.println "All domain unit tests passed."

end InductiveFourier.Tests
