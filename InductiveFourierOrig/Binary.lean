module
import Mathlib

/-!
# Binary construction / deconstruction of natural numbers

The unifying picture: a number `k < N = 2^n` is reached by `n` successive
"halving" steps `k = 2 * q + r`.  Each step peels off one bit `r` (LSB first)
and leaves a coarser index `q < 2^(n-1)`.  The same recursion drives the
Fourier construction in `FourierBase.lean` and the FFT in `FFT.lean`.
-/

namespace InductiveFourier

/-- One deconstruction step: `k ↦ (q, r)` with `k = 2 * q + r`. -/
def decomp (k : Nat) : Nat × Fin 2 := (k / 2, ⟨k % 2, Nat.mod_lt _ (by omega)⟩)

/-- One construction step: `(q, r) ↦ 2 * q + r`. -/
def recomp (q : Nat) (r : Fin 2) : Nat := 2 * q + r.val

theorem recomp_decomp (k : Nat) : recomp (decomp k).1 (decomp k).2 = k := by
  simp only [recomp, decomp]; omega

theorem decomp_recomp (q : Nat) (r : Fin 2) : decomp (recomp q r) = (q, r) := by
  have := r.isLt
  refine Prod.ext ?_ (Fin.ext ?_) <;> simp only [decomp, recomp] <;> omega

/-- The length-`n`, LSB-first binary path of `k` (bounded recursion on `n`). -/
def bits : Nat → Nat → List (Fin 2)
  | 0, _ => []
  | n + 1, k => (decomp k).2 :: bits n (decomp k).1

/-- Rebuild a number from an LSB-first bit path. -/
def ofBits : List (Fin 2) → Nat
  | [] => 0
  | r :: rs => recomp (ofBits rs) r

theorem bits_length (n k : Nat) : (bits n k).length = n := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => simp [bits, ih]

/-- For `k < 2^n`, the `n`-step binary path determines `k` exactly. -/
theorem ofBits_bits (n k : Nat) (hk : k < 2 ^ n) : ofBits (bits n k) = k := by
  induction n generalizing k with
  | zero => simp at hk; subst hk; rfl
  | succ n ih =>
    rw [pow_succ] at hk
    simp only [bits, ofBits]
    rw [ih _ (by simp only [decomp]; omega)]
    exact recomp_decomp k

end InductiveFourier
