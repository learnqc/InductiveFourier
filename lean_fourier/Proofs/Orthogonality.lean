import InductiveFourier.Proofs.Dsinc
import InductiveFourier.Proofs.FFT

/-!
# Proofs for `L²` Orthonormality, DFT Bridge & Unwrapped Line Frame
-/

namespace InductiveFourier

noncomputable section

/-! ### `L²` Orthonormality -/

lemma F_eq_cis (n k : Nat) (j : Fin (2 ^ n)) :
    F n k j = cis ((2 * Real.pi * (k : Real) / (2 ^ n : Real)) * (j.val : Real)) := by
  unfold F w step
  rw [cis_pow]
  congr 1
  ring

private lemma conj_F_mul_F (n m k : Nat) (j : Fin (2 ^ n)) :
    starRingEnd Complex (F n m j) * F n k j =
      cis ((2 * Real.pi * ((k : Real) - (m : Real)) / (2 ^ n : Real)) * (j.val : Real)) := by
  rw [F_eq_cis, F_eq_cis, conj_cis, ← cis_add]
  congr 1
  ring

theorem F_orthonormal_innerL2 (n m k : Nat) (hm : m < 2 ^ n) (hk : k < 2 ^ n) :
    innerL2 (F n m) (F n k) = if m = k then 1 else 0 := by
  unfold innerL2
  simp_rw [conj_F_mul_F]
  exact dsinc_nat_eq_ite n k m hm hk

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

/-! ### DFT Inner-Product Bridge -/

lemma conj_twiddle_eq_inv (n j : Nat) :
    starRingEnd Complex (twiddle n j) = (twiddle n j)⁻¹ := by
  unfold twiddle
  rw [conj_cis, cis_neg]

private lemma conj_tau_pow (n j : Nat) :
    starRingEnd Complex (τ n ^ j) = (τ n)⁻¹ ^ j := by
  rw [map_pow, τ, conj_cis, cis_neg]

private lemma sum_halves {n : Nat} (f : Fin (2 ^ (n + 1)) → Complex) :
    (∑ j : Fin (2 ^ (n + 1)), f j) =
      (∑ j : Fin (2 ^ n), (halves f).1 j) + (∑ j : Fin (2 ^ n), (halves f).2 j) := by
  have h : 2 ^ n + 2 ^ n = 2 ^ (n + 1) := (two_pow_succ' n).symm
  rw [← (finCongr h).sum_comp, Fin.sum_univ_add]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  exact congrArg f (Fin.ext (by simp))

theorem dftInner_butterflyStage (n q : Nat) (c : Real) (hc : (c : Complex) ≠ 0)
    (x : Fin (2 ^ (n + 1)) → Complex) :
    let y := butterflyStage n c x
    (dftInner (2 * q) x = ((c : Complex)⁻¹) * dftInner q y.1) ∧
    (dftInner (2 * q + 1) x = ((c : Complex)⁻¹) * dftInner q y.2) := by
  have hcancel : ((c : Complex)⁻¹) * (c : Complex) = 1 := inv_mul_cancel₀ hc
  constructor
  · have hL : ∀ j : Fin (2 ^ n), (halves (F (n + 1) (2 * q))).1 j = F n q j :=
      fun j => congrFun (congrArg Prod.fst (F_succ_even n q)) j
    have hR : ∀ j : Fin (2 ^ n), (halves (F (n + 1) (2 * q))).2 j = F n q j :=
      fun j => congrFun (congrArg Prod.snd (F_succ_even n q)) j
    dsimp only [dftInner]
    rw [sum_halves, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [halves, butterflyStage] at hL hR ⊢
    rw [hL j, hR j]
    calc
      starRingEnd Complex (F n q j) * x ⟨j.val, _⟩ +
          starRingEnd Complex (F n q j) * x ⟨j.val + 2 ^ n, _⟩
        = (((c : Complex)⁻¹) * (c : Complex)) *
            (starRingEnd Complex (F n q j) * (x ⟨j.val, _⟩ + x ⟨j.val + 2 ^ n, _⟩)) := by
          rw [hcancel]; ring
      _ = ((c : Complex)⁻¹) *
            (starRingEnd Complex (F n q j) *
              ((c : Complex) * (x ⟨j.val, _⟩ + x ⟨j.val + 2 ^ n, _⟩))) := by
          ring
  · have hL : ∀ j : Fin (2 ^ n),
        (halves (F (n + 1) (2 * q + 1))).1 j = τ n ^ j.val * F n q j :=
      fun j => congrFun (congrArg Prod.fst (F_succ_odd n q)) j
    have hR : ∀ j : Fin (2 ^ n),
        (halves (F (n + 1) (2 * q + 1))).2 j = -(τ n ^ j.val * F n q j) :=
      fun j => congrFun (congrArg Prod.snd (F_succ_odd n q)) j
    dsimp only [dftInner]
    rw [sum_halves, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [halves, butterflyStage] at hL hR ⊢
    rw [hL j, hR j, map_neg, map_mul, conj_tau_pow]
    calc
      (τ n)⁻¹ ^ j.val * starRingEnd Complex (F n q j) * x ⟨j.val, _⟩ +
          -((τ n)⁻¹ ^ j.val * starRingEnd Complex (F n q j)) * x ⟨j.val + 2 ^ n, _⟩
        = (((c : Complex)⁻¹) * (c : Complex)) *
            (starRingEnd Complex (F n q j) *
              ((τ n)⁻¹ ^ j.val * (x ⟨j.val, _⟩ - x ⟨j.val + 2 ^ n, _⟩))) := by
          rw [hcancel]; ring
      _ = ((c : Complex)⁻¹) *
            (starRingEnd Complex (F n q j) *
              ((c : Complex) * ((τ n)⁻¹ ^ j.val * (x ⟨j.val, _⟩ - x ⟨j.val + 2 ^ n, _⟩)))) := by
          ring

theorem dftInner_eq_fft (n : Nat) (c : Real) (hc : (c : Complex) ≠ 0)
    (m : Nat) (x : Fin (2 ^ n) → Complex) :
    dftInner m x =
      ((c : Complex)⁻¹) ^ n * fft n c x ⟨bitrev n m, bitrev_lt n m⟩ := by
  induction n generalizing m with
  | zero =>
    simp [dftInner, fft, bitrev, F]
  | succ k ih =>
    have hstep := dftInner_butterflyStage k (m / 2) c hc x
    have hlt := bitrev_lt k (m / 2)
    rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
    · have hm_eq : m = 2 * (m / 2) := by omega
      conv_lhs => rw [hm_eq]
      rw [hstep.1, ih (m / 2) (butterflyStage k c x).1]
      simp only [fft, concat, bitrev, h0, zero_mul, zero_add, hlt, ↓reduceDIte]
      rw [pow_succ]
      ring
    · have hm_eq : m = 2 * (m / 2) + 1 := by omega
      conv_lhs => rw [hm_eq]
      rw [hstep.2, ih (m / 2) (butterflyStage k c x).2]
      have hnotlt : ¬ (2 ^ k + bitrev k (m / 2) < 2 ^ k) := by omega
      simp only [fft, concat, bitrev, h1, one_mul, hnotlt, ↓reduceDIte, Nat.add_sub_cancel_left]
      rw [pow_succ]
      ring

/-! ### Unwrapped Line Frame -/

theorem weight_sq_inv_dir (v : ℝ) (stage : Nat) :
    (cosWeight v stage) ^ 2 + (sinWeight v stage) ^ 2 = 1 := by
  simp [cosWeight, sinWeight]

end

end InductiveFourier
