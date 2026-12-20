import InductiveFourier.InverseFFT

/-!
# Quantum norm preservation

With scale `1/√2` and unimodular twiddles, every butterfly stage is unitary:
the `ℓ²` mass of the two halves is redistributed, never created or lost.
Induction over the `n` binary refinement levels lifts this to the whole QFT.
-/

namespace InductiveFourier

noncomputable section

/-- Squared `ℓ²` norm. -/
def sqNorm {M : Nat} (x : Fin M → Complex) : Real :=
  ∑ j : Fin M, Complex.normSq (x j)

/-- Two-point butterfly identity (parallelogram law with a unimodular twist). -/
theorem butterfly_norm (a b t : Complex) (ht : Complex.normSq t = 1) :
    Complex.normSq ((a + b) / Real.sqrt 2) + Complex.normSq (t * (a - b) / Real.sqrt 2)
      = Complex.normSq a + Complex.normSq b := by
  have h2 : Complex.normSq (Real.sqrt 2 : Complex) = 2 := by
    rw [Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num)]
  rw [Complex.normSq_div, Complex.normSq_div, Complex.normSq_mul, ht, h2, one_mul,
    Complex.normSq_add, Complex.normSq_sub]
  ring

lemma sqNorm_split {n : Nat} (x : Fin (2 ^ (n + 1)) → Complex) :
    sqNorm x = sqNorm (halves x).1 + sqNorm (halves x).2 := by
  have h : 2 ^ n + 2 ^ n = 2 ^ (n + 1) := (two_pow_succ' n).symm
  unfold sqNorm halves
  rw [← (finCongr h).sum_comp, Fin.sum_univ_add]
  congr 1 ; refine Finset.sum_congr rfl fun i _ => ?_ ;
    exact congrArg (fun t => Complex.normSq (x t)) (Fin.ext (by simp []))

lemma sqNorm_concat {n : Nat} (a b : Fin (2 ^ n) → Complex) :
    sqNorm (concat a b) = sqNorm a + sqNorm b := by
  rw [sqNorm_split, halves_concat]

lemma normSq_tau_inv_pow (n j : Nat) : Complex.normSq ((τ n)⁻¹ ^ j) = 1 := by
  rw [map_pow, map_inv₀, τ, normSq_cis]; simp

/-- Stage-level norm preservation for the unitary scale `1/√2`. -/
theorem stage_norm (n : Nat) (x : Fin (2 ^ (n + 1)) → Complex) :
    sqNorm (butterflyStage n (Real.sqrt 2)⁻¹ x).1 + sqNorm (butterflyStage n (Real.sqrt 2)⁻¹ x).2
      = sqNorm (halves x).1 + sqNorm (halves x).2 := by
  unfold sqNorm
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← butterfly_norm ((halves x).1 j) ((halves x).2 j) _ (normSq_tau_inv_pow n j.val)]
  simp only [butterflyStage]
  congr 2 <;> push_cast <;> ring

/-- The normalized basis vectors are unit vectors (`1/√N` convention, `N = 2^n`). -/
theorem sqNorm_Fhat (n k : Nat) : sqNorm (Fhat n k) = 1 := by
  have hs : Complex.normSq (((Real.sqrt 2)⁻¹ : Real) : Complex) = 1 / 2 := by
    rw [Complex.normSq_ofReal, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  have : ∀ j : Fin (2 ^ n), Complex.normSq (Fhat n k j) = (1 / 2) ^ n := by
    intro j
    rw [Fhat, F, map_mul, map_pow, map_pow, normSq_w, one_pow, mul_one, hs]
  unfold sqNorm
  simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  rw [← mul_pow]; norm_num

/-- Quantum FFT: all stages at the unitary scale `1/√2`. -/
def qfft (n : Nat) (x : Fin (2 ^ n) → Complex) : Fin (2 ^ n) → Complex :=
  fft n (Real.sqrt 2)⁻¹ x

theorem fft_isqrt_norm : ∀ (n : Nat) (x : Fin (2 ^ n) → Complex),
    sqNorm (fft n (Real.sqrt 2)⁻¹ x) = sqNorm x
  | 0, _ => rfl
  | n + 1, x => by
    rw [fft, sqNorm_concat, fft_isqrt_norm n, fft_isqrt_norm n, stage_norm, ← sqNorm_split]

/-- Full quantum FFT preserves the `ℓ²` norm. -/
theorem qfft_norm (n : Nat) (x : Fin (2 ^ n) → Complex) : sqNorm (qfft n x) = sqNorm x :=
  fft_isqrt_norm n x

end

end InductiveFourier
