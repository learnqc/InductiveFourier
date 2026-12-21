import InductiveFourier.Domain.Binary
import InductiveFourier.Domain.Signal

/-!
# Executable Numeric Domain (`Float`)

Pure functional, zero-Mathlib executable implementation of the inductive DIF FFT,
inverse FFT, unitary QFT, discrete sinc (`dsinc`), and DFT inner product over IEEE-754
double-precision complex numbers (`C64`).
-/

namespace InductiveFourier.Numeric

/-- IEEE-754 double-precision complex number. -/
structure C64 where
  re : Float
  im : Float
  deriving Repr, BEq

namespace C64

def zero : C64 := ⟨0.0, 0.0⟩
def one  : C64 := ⟨1.0, 0.0⟩
def I    : C64 := ⟨0.0, 1.0⟩

def ofFloat (r : Float) : C64 := ⟨r, 0.0⟩
def neg (z : C64) : C64 := ⟨-z.re, -z.im⟩
def conj (z : C64) : C64 := ⟨z.re, -z.im⟩
def add (a b : C64) : C64 := ⟨a.re + b.re, a.im + b.im⟩
def sub (a b : C64) : C64 := ⟨a.re - b.re, a.im - b.im⟩
def mul (a b : C64) : C64 := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
def scale (c : Float) (z : C64) : C64 := ⟨c * z.re, c * z.im⟩
def normSq (z : C64) : Float := z.re * z.re + z.im * z.im
def abs (z : C64) : Float := Float.sqrt (normSq z)

def pow (z : C64) : Nat → C64
  | 0 => one
  | n + 1 => mul (pow z n) z

instance : Add C64 := ⟨add⟩
instance : Sub C64 := ⟨sub⟩
instance : Mul C64 := ⟨mul⟩
instance : Neg C64 := ⟨neg⟩

def dist (a b : C64) : Float := abs (a - b)

end C64

def pi : Float := 3.14159265358979323846
def isqrt2 : Float := 1.0 / Float.sqrt 2.0

/-- Unit-circle point `cos θ + i sin θ`. -/
def cisF (θ : Float) : C64 := ⟨Float.cos θ, Float.sin θ⟩

/-- Covering `k * L` in `2^n` equal steps. -/
def stepF (n k : Nat) (L : Float) : Float :=
  (Float.ofNat k) / (Float.ofNat (2 ^ n)) * L

/-- The `k`-th of the `2^n` equal steps around the unit circle. -/
def wF (n k : Nat) : C64 := cisF (stepF n k (2.0 * pi))

/-- Integer Fourier basis sequence of length `2^n`. -/
def FF (n k : Nat) : Fin (2 ^ n) → C64 :=
  fun j => (wF n k).pow j.val

/-- Real-frequency Fourier basis sequence of length `2^n`. -/
def FRealF (n : Nat) (κ : Float) : Fin (2 ^ n) → C64 :=
  fun j => cisF ((2.0 * pi * κ / Float.ofNat (2 ^ n)) * Float.ofNat j.val)

/-- Normalized quantum basis `Fhat n k = (1 / √2)^n * F n k`. -/
def FhatF (n k : Nat) : Fin (2 ^ n) → C64 :=
  let s := Float.pow isqrt2 (Float.ofNat n)
  fun j => C64.scale s (FF n k j)

/-- Base twiddle `τ n = cis (π / 2^n)`. -/
def τF (n : Nat) : C64 := cisF (pi / Float.ofNat (2 ^ n))

/-- Single DIF butterfly stage scaled by `c`. -/
def butterflyStageF (n : Nat) (c : Float) (x : Fin (2 ^ (n + 1)) → C64) :
    (Fin (2 ^ n) → C64) × (Fin (2 ^ n) → C64) :=
  let (xL, xR) := halves x
  let τinv := (τF n).conj
  (fun j => C64.scale c (xL j + xR j),
   fun j => C64.scale c (τinv.pow j.val * (xL j - xR j)))

/-- Recursive full DIF FFT. -/
def fftF : (n : Nat) → Float → (Fin (2 ^ n) → C64) → (Fin (2 ^ n) → C64)
  | 0, _, x => x
  | n + 1, c, x =>
    let (yL, yR) := butterflyStageF n c x
    concat (fftF n c yL) (fftF n c yR)

/-- Inverse pre-twiddled butterfly stage scaled by `c'`. -/
def invButterflyStageF (n : Nat) (c' : Float) (a b : Fin (2 ^ n) → C64) :
    Fin (2 ^ (n + 1)) → C64 :=
  let τ := τF n
  concat
    (fun j => C64.scale c' (a j + τ.pow j.val * b j))
    (fun j => C64.scale c' (a j - τ.pow j.val * b j))

/-- Recursive inverse FFT. -/
def ifftF : (n : Nat) → Float → (Fin (2 ^ n) → C64) → (Fin (2 ^ n) → C64)
  | 0, _, y => y
  | n + 1, c', y =>
    let (yL, yR) := halves y
    invButterflyStageF n c' (ifftF n c' yL) (ifftF n c' yR)

/-- Quantum FFT (`c = 1 / √2`). -/
def qfftF (n : Nat) (x : Fin (2 ^ n) → C64) : Fin (2 ^ n) → C64 :=
  fftF n isqrt2 x

/-- Squared `ℓ²` norm of a length-`M` signal. -/
def sqNormF {M : Nat} (x : Fin M → C64) : Float :=
  (List.finRange M).foldl (fun acc j => acc + (x j).normSq) 0.0

/-- Unnormalized DFT inner product `∑ j, conj (F n m j) * x j`. -/
def dftInnerF {n : Nat} (m : Nat) (x : Fin (2 ^ n) → C64) : C64 :=
  (List.finRange (2 ^ n)).foldl (fun acc j => acc + (FF n m j).conj * x j) C64.zero

/-- Normalized discrete sinc (`1 / 2^n`-averaged DFT of `FRealF n κ` at bin `m`). -/
def dsincF (n : Nat) (κ : Float) (m : Nat) : C64 :=
  let invN := 1.0 / Float.ofNat (2 ^ n)
  let s := (List.finRange (2 ^ n)).foldl (fun acc j =>
    acc + cisF ((2.0 * pi * (κ - Float.ofNat m) / Float.ofNat (2 ^ n)) * Float.ofNat j.val)) C64.zero
  C64.scale invN s

/-- `m`-stage product form of `dsinc` along the LSB-first binary path of `k`. -/
def dsincProdF : Nat → Float → Nat → C64
  | 0, _, _ => C64.one
  | m + 1, v, k =>
    if k % 2 == 0 then
      C64.scale (Float.cos (pi * v / 2.0)) (cisF (pi * v / 2.0)) * dsincProdF m (v / 2.0) (k / 2)
    else
      C64.scale (Float.sin (pi * v / 2.0)) (cisF (pi * (v - 1.0) / 2.0)) *
        dsincProdF m ((v - 1.0) / 2.0) (k / 2)

end InductiveFourier.Numeric
