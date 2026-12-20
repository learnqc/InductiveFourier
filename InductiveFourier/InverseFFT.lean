import InductiveFourier.FFT

/-!
# Inverse FFT and adjoint (QFT†) stages

The inverse stage re-applies one binary refinement: it rebuilds a length-`2^(n+1)`
signal from its even part `a` and odd part `b` via `a ± τ^j b`.  Whenever the
forward and inverse scales satisfy `2 * c * c' = 1` (e.g. `1/2` with `1`, or
`1/√2` on both sides) the two stages are mutually inverse.
-/

namespace InductiveFourier

noncomputable section

/-- Inverse butterfly: forward-rotated twiddle `τ n`, sum/difference, scale `c`. -/
def invButterflyStage (n : Nat) (c : Real) (a b : Fin (2 ^ n) → Complex) :
    Fin (2 ^ (n + 1)) → Complex :=
  concat (fun j => c * (a j + τ n ^ j.val * b j)) (fun j => c * (a j - τ n ^ j.val * b j))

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

/-- Stage round-trip: inverse after forward. -/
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

/-- Stage round-trip: forward after inverse. -/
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

/-- Inverse FFT: recurse on both halves, then one inverse stage. -/
def ifft : (n : Nat) → Real → (Fin (2 ^ n) → Complex) → (Fin (2 ^ n) → Complex)
  | 0, _, y => y
  | n + 1, c, y => invButterflyStage n c (ifft n c (halves y).1) (ifft n c (halves y).2)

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

/-- Averaged forward `fft n (1/2)` is undone by `ifft n 1`. -/
theorem ifft_fft_avg (n : Nat) (x : Fin (2 ^ n) → Complex) :
    ifft n 1 (fft n (1 / 2) x) = x := ifft_fft_roundtrip _ _ (by norm_num) n x

/-! ### Quantum convention -/

lemma two_isqrt_sq : 2 * (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 := by
  rw [mul_assoc, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num

/-- The forward twiddle is the complex conjugate of the inverse twiddle. -/
lemma conj_tau_inv (n : Nat) : starRingEnd ℂ (τ n)⁻¹ = τ n := by
  rw [τ, ← cis_neg, conj_cis, neg_neg]

/-- QFT stage (unitary scale `1/√2`, twiddle `τ⁻¹`). -/
def qftStage (n : Nat) (x : Fin (2 ^ (n + 1)) → Complex) :=
  butterflyStage n (Real.sqrt 2)⁻¹ x

/-- QFT† stage: same scale, conjugated twiddles `conj (τ⁻¹) = τ`. -/
def qftDaggerStage (n : Nat) (a b : Fin (2 ^ n) → Complex) : Fin (2 ^ (n + 1)) → Complex :=
  concat (fun j => ((Real.sqrt 2)⁻¹ : Real) * (a j + starRingEnd ℂ (τ n)⁻¹ ^ j.val * b j))
    (fun j => ((Real.sqrt 2)⁻¹ : Real) * (a j - starRingEnd ℂ (τ n)⁻¹ ^ j.val * b j))

lemma qftDaggerStage_eq (n : Nat) (a b : Fin (2 ^ n) → Complex) :
    qftDaggerStage n a b = invButterflyStage n (Real.sqrt 2)⁻¹ a b := by
  simp only [qftDaggerStage, invButterflyStage, conj_tau_inv]

theorem qftDagger_qft (n : Nat) (x : Fin (2 ^ (n + 1)) → Complex) :
    qftDaggerStage n (qftStage n x).1 (qftStage n x).2 = x := by
  rw [qftDaggerStage_eq]; exact invButterfly_butterfly n _ _ two_isqrt_sq x

theorem qft_qftDagger (n : Nat) (a b : Fin (2 ^ n) → Complex) :
    qftStage n (qftDaggerStage n a b) = (a, b) := by
  rw [qftDaggerStage_eq]; exact butterfly_invButterfly n _ _ two_isqrt_sq a b

end

end InductiveFourier
