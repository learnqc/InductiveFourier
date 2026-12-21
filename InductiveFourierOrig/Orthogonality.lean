import InductiveFourier.Dsinc

/-!
# `L²` orthonormality of the integer Fourier basis

Connects the discrete sinc Kronecker-delta theorem (`dsinc_nat_eq_ite`) to the
`1 / 2^n`-averaged and unnormalized `L²` inner products on `Fin (2^n) → Complex`.
-/

namespace InductiveFourier

noncomputable section

/-- `1 / 2^n`-averaged discrete `L²` inner product on `Fin (2^n) → Complex`. -/
def innerL2 {n : Nat} (u v : Fin (2 ^ n) → Complex) : Complex :=
  (((2 ^ n : Real)⁻¹ : Real) : Complex) * ∑ j : Fin (2 ^ n), starRingEnd Complex (u j) * v j

/-- Express the power-form basis `F n k j = (w n k) ^ j` directly as a single `cis`. -/
lemma F_eq_cis (n k : Nat) (j : Fin (2 ^ n)) :
    F n k j = cis ((2 * Real.pi * (k : Real) / (2 ^ n : Real)) * (j.val : Real)) := by
  unfold F w step
  rw [cis_pow]
  congr 1
  ring

/-- Pointwise inner-product kernel equals the `dsinc` summand. -/
private lemma conj_F_mul_F (n m k : Nat) (j : Fin (2 ^ n)) :
    starRingEnd Complex (F n m j) * F n k j =
      cis ((2 * Real.pi * ((k : Real) - (m : Real)) / (2 ^ n : Real)) * (j.val : Real)) := by
  rw [F_eq_cis, F_eq_cis, conj_cis, ← cis_add]
  congr 1
  ring

/-- Orthonormality of the integer Fourier basis `F n k` in the averaged `L²` inner product,
proved directly from `dsinc_nat_eq_ite`. -/
theorem F_orthonormal_innerL2 (n m k : Nat) (hm : m < 2 ^ n) (hk : k < 2 ^ n) :
    innerL2 (F n m) (F n k) = if m = k then 1 else 0 := by
  unfold innerL2
  simp_rw [conj_F_mul_F]
  exact dsinc_nat_eq_ite n k m hm hk

/-- Unnormalized `L²` Gram identity: `∑ j, conj (F n m j) * F n k j = if m = k then 2^n else 0`. -/
theorem sum_conj_F_mul_F (n m k : Nat) (hm : m < 2 ^ n) (hk : k < 2 ^ n) :
    (∑ j : Fin (2 ^ n), starRingEnd Complex (F n m j) * F n k j) =
      if m = k then ((2 ^ n : Nat) : Complex) else 0 := by
  have h := F_orthonormal_innerL2 n m k hm hk
  unfold innerL2 at h
  have hpow : (((2 ^ n : Real)⁻¹ : Real) : Complex) ≠ 0 := by
    have : (2 ^ n : Real) ≠ 0 := by positivity
    exact_mod_cast inv_ne_zero this
  by_cases hmk : m = k
  · subst hmk
    simp only [↓reduceIte] at h ⊢
    have hmul := congrArg (fun z => ((2 ^ n : Nat) : Complex) * z) h
    have hinv : ((2 ^ n : Nat) : Complex) * (((2 ^ n : Real)⁻¹ : Real) : Complex) = 1 := by
      push_cast
      have : ((2 : Complex) ^ n) ≠ 0 := pow_ne_zero _ (by norm_num)
      field_simp
    simpa [← mul_assoc, hinv] using hmul
  · simp only [hmk, ↓reduceIte] at h ⊢
    exact (mul_eq_zero.mp h).resolve_left hpow

end

end InductiveFourier
