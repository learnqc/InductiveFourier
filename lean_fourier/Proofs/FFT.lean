import InductiveFourier.Proofs.Butterfly

/-!
# Proofs for Full DIF FFT, Inverse FFT & Unitarity
-/

namespace InductiveFourier

noncomputable section

lemma butterflyStage_zero (n : Nat) (c : Real) : butterflyStage n c 0 = (0, 0) := by
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;> simp [butterflyStage, halves]

theorem fft_zero : ∀ (n : Nat) (c : Real), fft n c 0 = 0
  | 0, _ => rfl
  | n + 1, c => by
    simp only [fft, butterflyStage_zero, fft_zero n c]
    funext i; unfold concat; split <;> rfl

theorem fft_F : ∀ (n k : Nat) (j : Fin (2 ^ n)),
    fft n (1 / 2) (F n k) j = if j.val = bitrev n k then 1 else 0
  | 0, k, j => by
    have h : j.val = 0 := by have := j.isLt; have : 2 ^ 0 = 1 := rfl; omega
    simp [fft, F, bitrev]
  | n + 1, k, j => by
    have hlt := bitrev_lt n (k / 2)
    obtain ⟨q, rfl | rfl⟩ := Nat.even_or_odd' k
    · have hb : bitrev (n + 1) (2 * q) = bitrev n q := by
        simp only [bitrev]
        rw [show 2 * q % 2 = 0 by omega, show 2 * q / 2 = q by omega]; simp
      have hq : 2 * q / 2 = q := by omega
      rw [hq] at hlt
      simp only [fft, butterfly_even_avg, fft_zero, hb]
      unfold concat
      split
      · rw [fft_F n q]
      · rw [ite_eq_right (by omega)]; rfl
    · have hb : bitrev (n + 1) (2 * q + 1) = 2 ^ n + bitrev n q := by
        simp only [bitrev]
        rw [show (2 * q + 1) % 2 = 1 by omega, show (2 * q + 1) / 2 = q by omega]; simp
      have hq : (2 * q + 1) / 2 = q := by omega
      rw [hq] at hlt
      simp only [fft, butterfly_odd_avg, fft_zero, hb]
      unfold concat
      split
      · rw [ite_eq_right (by omega)]; rfl
      · rw [fft_F n q]
        by_cases hj : j.val - 2 ^ n = bitrev n q
        · rw [ite_eq_left hj, ite_eq_left (by omega)]
        · rw [ite_eq_right hj, ite_eq_right (by omega)]

theorem fft_F_orthogonal (n k k' : Nat) (hk : k < 2 ^ n) (hk' : k' < 2 ^ n) (hne : k ≠ k')
    (j : Fin (2 ^ n)) : fft n (1 / 2) (F n k) j * fft n (1 / 2) (F n k') j = 0 := by
  rw [fft_F, fft_F]
  by_cases h1 : j.val = bitrev n k
  · have : j.val ≠ bitrev n k' := fun h2 =>
      hne (bitrev_injective n hk hk' (h1 ▸ h2))
    simp [this]
  · simp [h1]

/-! ### Inverse FFT & Adjoint Stages -/

theorem invButterfly_even (n q : Nat) (c : Real) :
    invButterflyStage n c (F n q) 0 = fun i => c * F (n + 1) (2 * q) i := by
  rw [← concat_halves (fun i => (c : Complex) * F (n + 1) (2 * q) i)]
  have := F_succ_even n q
  simp only [invButterflyStage, halves] at this ⊢
  congr 1 <;> funext j
  · have h := congrFun (congrArg Prod.fst this) j; simp only at h; rw [h, Pi.zero_apply]; ring
  · have h := congrFun (congrArg Prod.snd this) j; simp only at h; rw [h, Pi.zero_apply]; ring

theorem invButterfly_odd (n q : Nat) (c : Real) :
    invButterflyStage n c 0 (F n q) = fun i => c * F (n + 1) (2 * q + 1) i := by
  rw [← concat_halves (fun i => (c : Complex) * F (n + 1) (2 * q + 1) i)]
  have := F_succ_odd n q
  simp only [invButterflyStage, halves] at this ⊢
  congr 1 <;> funext j
  · have h := congrFun (congrArg Prod.fst this) j; simp only at h; rw [h, Pi.zero_apply]; ring
  · have h := congrFun (congrArg Prod.snd this) j; simp only at h; rw [h, Pi.zero_apply]; ring

theorem invButterfly_butterfly (n : Nat) (c c' : Real) (hc : 2 * c * c' = 1)
    (x : Fin (2 ^ (n + 1)) → Complex) :
    invButterflyStage n c' (butterflyStage n c x).1 (butterflyStage n c x).2 = x := by
  have hC : (2 : Complex) * c * c' = 1 := by exact_mod_cast hc
  conv_rhs => rw [← concat_halves x]
  unfold invButterflyStage butterflyStage
  congr 1 <;> funext j
  · linear_combination ((halves x).1 j) * hC
      + ((c' : Complex) * c * ((halves x).1 j - (halves x).2 j)) * tau_inv_pow_mul n j.val
  · linear_combination ((halves x).2 j) * hC
      - ((c' : Complex) * c * ((halves x).1 j - (halves x).2 j)) * tau_inv_pow_mul n j.val

theorem butterfly_invButterfly (n : Nat) (c c' : Real) (hc : 2 * c * c' = 1)
    (a b : Fin (2 ^ n) → Complex) :
    butterflyStage n c (invButterflyStage n c' a b) = (a, b) := by
  have hC : (2 : Complex) * c * c' = 1 := by exact_mod_cast hc
  unfold butterflyStage invButterflyStage
  rw [halves_concat]
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
  · simp only; linear_combination (a j) * hC
  · simp only
    linear_combination (b j) * hC + (2 * (c : Complex) * c' * b j) * tau_inv_pow_mul n j.val

theorem ifft_fft_roundtrip (c c' : Real) (hc : 2 * c * c' = 1) :
    ∀ (n : Nat) (x : Fin (2 ^ n) → Complex), ifft n c' (fft n c x) = x
  | 0, _ => rfl
  | n + 1, x => by
    simp only [ifft, fft, halves_concat, ifft_fft_roundtrip c c' hc n]
    exact invButterfly_butterfly n c c' hc x

theorem fft_ifft_roundtrip (c c' : Real) (hc : 2 * c * c' = 1) :
    ∀ (n : Nat) (y : Fin (2 ^ n) → Complex), fft n c (ifft n c' y) = y
  | 0, _ => rfl
  | n + 1, y => by
    simp only [ifft, fft, butterfly_invButterfly n c c' hc, fft_ifft_roundtrip c c' hc n]
    exact concat_halves y

theorem ifft_fft_avg (n : Nat) (x : Fin (2 ^ n) → Complex) :
    ifft n 1 (fft n (1 / 2) x) = x := ifft_fft_roundtrip _ _ (by norm_num) n x

lemma two_isqrt_sq : 2 * (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 := by
  rw [mul_assoc, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num

lemma conj_tau_inv (n : Nat) : starRingEnd ℂ (τ n)⁻¹ = τ n := by
  rw [τ, ← cis_neg, conj_cis, neg_neg]

lemma qftDaggerStage_eq (n : Nat) (a b : Fin (2 ^ n) → Complex) :
    qftDaggerStage n a b = invButterflyStage n (Real.sqrt 2)⁻¹ a b := by
  simp only [qftDaggerStage, invButterflyStage, conj_tau_inv]

theorem qftDagger_qft (n : Nat) (x : Fin (2 ^ (n + 1)) → Complex) :
    qftDaggerStage n (qftStage n x).1 (qftStage n x).2 = x := by
  rw [qftDaggerStage_eq]; exact invButterfly_butterfly n _ _ two_isqrt_sq x

theorem qft_qftDagger (n : Nat) (a b : Fin (2 ^ n) → Complex) :
    qftStage n (qftDaggerStage n a b) = (a, b) := by
  rw [qftDaggerStage_eq]; exact butterfly_invButterfly n _ _ two_isqrt_sq a b

/-! ### Quantum Norm Preservation & Unitarity -/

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
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  exact congrArg (fun t => Complex.normSq (x t)) (Fin.ext (by simp))

lemma sqNorm_concat {n : Nat} (a b : Fin (2 ^ n) → Complex) :
    sqNorm (concat a b) = sqNorm a + sqNorm b := by
  rw [sqNorm_split, halves_concat]

lemma normSq_tau_inv_pow (n j : Nat) : Complex.normSq ((τ n)⁻¹ ^ j) = 1 := by
  rw [map_pow, map_inv₀, τ, normSq_cis]; simp

theorem stage_norm (n : Nat) (x : Fin (2 ^ (n + 1)) → Complex) :
    sqNorm (butterflyStage n (Real.sqrt 2)⁻¹ x).1 + sqNorm (butterflyStage n (Real.sqrt 2)⁻¹ x).2
      = sqNorm (halves x).1 + sqNorm (halves x).2 := by
  unfold sqNorm
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← butterfly_norm ((halves x).1 j) ((halves x).2 j) _ (normSq_tau_inv_pow n j.val)]
  simp only [butterflyStage]
  congr 2 <;> push_cast <;> ring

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

theorem fft_isqrt_norm : ∀ (n : Nat) (x : Fin (2 ^ n) → Complex),
    sqNorm (fft n (Real.sqrt 2)⁻¹ x) = sqNorm x
  | 0, _ => rfl
  | n + 1, x => by
    rw [fft, sqNorm_concat, fft_isqrt_norm n, fft_isqrt_norm n, stage_norm, ← sqNorm_split]

theorem qfft_norm (n : Nat) (x : Fin (2 ^ n) → Complex) : sqNorm (qfft n x) = sqNorm x :=
  fft_isqrt_norm n x

end

end InductiveFourier
