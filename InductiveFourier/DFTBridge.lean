import InductiveFourier.Orthogonality
import InductiveFourier.FFT

/-!
# DFT inner product bridge to `butterflyStage`

Shows that the unnormalized DFT inner product `dftInner m x = ∑ j, conj (F n m j) * x j`
at length `2^(n+1)` factors through a single DIF `butterflyStage n c x` for both even
bins `m = 2q` and odd bins `m = 2q + 1`, up to the stage scale `c⁻¹`.
-/

namespace InductiveFourier

noncomputable section

/-- Unnormalized DFT inner product `∑ j, conj (F n m j) * x j`. -/
def dftInner {n : Nat} (m : Nat) (x : Fin (2 ^ n) → Complex) : Complex :=
  ∑ j : Fin (2 ^ n), starRingEnd Complex (F n m j) * x j

/-- Half-step twiddle factor `τ_n(j) = cis (2 * π * j / 2^(n+1))`. -/
def twiddle (n j : Nat) : Complex :=
  cis ((2 * Real.pi * (j : Real)) / (2 ^ (n + 1) : Real))

/-- Conjugating `twiddle n j` equals its inverse `(twiddle n j)⁻¹`. -/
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

/-- Stage-1 DFT inner product identity in terms of the left and right halves
of `butterflyStage n c x`, for both even (`m = 2 * q`) and odd (`m = 2 * q + 1`) bins. -/
theorem dftInner_butterflyStage (n q : Nat) (c : Real) (hc : (c : Complex) ≠ 0)
    (x : Fin (2 ^ (n + 1)) → Complex) :
    let y := butterflyStage n c x
    (dftInner (2 * q) x = ((c : Complex)⁻¹) * dftInner q y.1) ∧
    (dftInner (2 * q + 1) x = ((c : Complex)⁻¹) * dftInner q y.2) := by
  have hcancel : ((c : Complex)⁻¹) * (c : Complex) = 1 := inv_mul_cancel₀ hc
  constructor
  · -- Even branch: `y.1 j = c * (xL j + xR j)`
    have hL : ∀ j : Fin (2 ^ n), (halves (F (n + 1) (2 * q))).1 j = F n q j :=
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
  · -- Odd branch: `y.2 j = c * ((τ n)⁻¹ ^ j * (xL j - xR j))`
    have hL : ∀ j : Fin (2 ^ n),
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

/-- Full `n`-stage induction: `dftInner m x` equals `c⁻ⁿ` times the single leaf entry
at `fft n c x` index `bitrev n m` (e.g. for `n = 4, m = 13`, slot `11`). -/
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
    · -- Even `m = 2 * (m / 2)`: routes to left half `y.1`
      have hm_eq : m = 2 * (m / 2) := by omega
      conv_lhs => rw [hm_eq]
      rw [hstep.1, ih (m / 2) (butterflyStage k c x).1]
      simp only [fft, concat, bitrev, h0, zero_mul, zero_add, hlt, ↓reduceDIte]
      rw [pow_succ]
      ring
    · -- Odd `m = 2 * (m / 2) + 1`: routes to right half `y.2`
      have hm_eq : m = 2 * (m / 2) + 1 := by omega
      conv_lhs => rw [hm_eq]
      rw [hstep.2, ih (m / 2) (butterflyStage k c x).2]
      have hnotlt : ¬ (2 ^ k + bitrev k (m / 2) < 2 ^ k) := by omega
      simp only [fft, concat, bitrev, h1, one_mul, hnotlt, ↓reduceDIte, Nat.add_sub_cancel_left]
      rw [pow_succ]
      ring

end

end InductiveFourier
