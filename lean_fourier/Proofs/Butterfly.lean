import InductiveFourier.Proofs.FourierBase

/-!
# Proofs for Single-Stage DIF Butterfly & Peeling
-/

namespace InductiveFourier

noncomputable section

lemma tau_inv_pow_mul (n j : Nat) : (τ n)⁻¹ ^ j * τ n ^ j = 1 := by
  rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero _ (τ_ne_zero n))]

theorem butterfly_even (n q : Nat) (c : Real) :
    butterflyStage n c (F (n + 1) (2 * q)) = (fun j => (2 * c) * F n q j, 0) := by
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;>
    simp only [butterflyStage, F_succ_even]
  · ring
  · simp

theorem butterfly_odd (n q : Nat) (c : Real) :
    butterflyStage n c (F (n + 1) (2 * q + 1)) = (0, fun j => (2 * c) * F n q j) := by
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;>
    simp only [butterflyStage, F_succ_odd]
  · simp
  · linear_combination (2 * (c : Complex) * F n q j) * tau_inv_pow_mul n j.val

lemma butterflyStage_smul (n : Nat) (c : Real) (a : Complex) (x : Fin (2 ^ (n + 1)) → Complex) :
    butterflyStage n c (fun i => a * x i)
      = (fun j => a * (butterflyStage n c x).1 j, fun j => a * (butterflyStage n c x).2 j) := by
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;>
    simp only [butterflyStage, halves] <;> ring

theorem butterfly_even_unnorm (n q : Nat) :
    butterflyStage n 1 (F (n + 1) (2 * q)) = (fun j => 2 * F n q j, 0) := by
  rw [butterfly_even]; congr 1; funext j; push_cast; ring

theorem butterfly_odd_unnorm (n q : Nat) :
    butterflyStage n 1 (F (n + 1) (2 * q + 1)) = (0, fun j => 2 * F n q j) := by
  rw [butterfly_odd]; congr 1; funext j; push_cast; ring

theorem butterfly_even_avg (n q : Nat) :
    butterflyStage n (1 / 2) (F (n + 1) (2 * q)) = (F n q, 0) := by
  rw [butterfly_even]; congr 1; funext j; push_cast; ring

theorem butterfly_odd_avg (n q : Nat) :
    butterflyStage n (1 / 2) (F (n + 1) (2 * q + 1)) = (0, F n q) := by
  rw [butterfly_odd]; congr 1; funext j; push_cast; ring

lemma two_mul_isqrt_sq : (2 : Complex) * (((Real.sqrt 2)⁻¹ : Real) : Complex)
    * (((Real.sqrt 2)⁻¹ : Real) : Complex) = 1 := by
  have : (2 : Real) * (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 := by
    rw [mul_assoc, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  exact_mod_cast this

theorem butterfly_even_quantum (n q : Nat) :
    butterflyStage n (Real.sqrt 2)⁻¹ (Fhat (n + 1) (2 * q)) = (Fhat n q, 0) := by
  unfold Fhat
  rw [butterflyStage_smul, butterfly_even]
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
  · simp only
    linear_combination ((((Real.sqrt 2)⁻¹ : Real) : Complex) ^ n * F n q j) * two_mul_isqrt_sq
  · simp

theorem butterfly_odd_quantum (n q : Nat) :
    butterflyStage n (Real.sqrt 2)⁻¹ (Fhat (n + 1) (2 * q + 1)) = (0, Fhat n q) := by
  unfold Fhat
  rw [butterflyStage_smul, butterfly_odd]
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
  · simp
  · simp only
    linear_combination ((((Real.sqrt 2)⁻¹ : Real) : Complex) ^ n * F n q j) * two_mul_isqrt_sq

lemma peelStep_even (n q : Nat) (c : Real) :
    let (q', choice, masked) := peelStep n (2 * q) c
    q' = q ∧
    choice = HalfChoice.left ∧
    masked.1 = (fun j => ((2 * c : Real) : Complex) * F n q j) ∧
    masked.2 = (fun _ => 0) := by
  have hdiv : (2 * q) / 2 = q := by omega
  have hmod : (2 * q) % 2 = 0 := by omega
  simp [peelStep, hdiv, hmod, halfChoiceOfRemainder, butterfly_even]

lemma peelStep_odd (n q : Nat) (c : Real) :
    let (q', choice, masked) := peelStep n (2 * q + 1) c
    q' = q ∧
    choice = HalfChoice.right ∧
    masked.1 = (fun _ => 0) ∧
    masked.2 = (fun j => ((2 * c : Real) : Complex) * F n q j) := by
  have hdiv : (2 * q + 1) / 2 = q := by omega
  have hmod : (2 * q + 1) % 2 = 1 := by omega
  simp [peelStep, hdiv, hmod, halfChoiceOfRemainder, butterfly_odd]

lemma peelStep_zeroes_opposite_and_passes_up (n q : Nat) (r : Fin 2) (c : Real) :
    let (q', choice, masked) := peelStep n (2 * q + r.val) c
    q' = q ∧
    choice = halfChoiceOfRemainder r ∧
    (if r.val = 0 then
       masked.1 = (fun j => ((2 * c : Real) : Complex) * F n q j) ∧
       masked.2 = (fun _ => 0)
     else
       masked.1 = (fun _ => 0) ∧
       masked.2 = (fun j => ((2 * c : Real) : Complex) * F n q j)) := by
  fin_cases r
  · have h0 := peelStep_even n q c
    simpa [halfChoiceOfRemainder] using h0
  · have h1 := peelStep_odd n q c
    simpa [halfChoiceOfRemainder] using h1

lemma peelStep_avg (n q : Nat) (r : Fin 2) :
    let (q', choice, masked) := peelStep n (2 * q + r.val) (1 / 2)
    q' = q ∧
    choice = halfChoiceOfRemainder r ∧
    (if r.val = 0 then
       masked.1 = F n q ∧ masked.2 = (fun _ => 0)
     else
       masked.1 = (fun _ => 0) ∧ masked.2 = F n q) := by
  have h := peelStep_zeroes_opposite_and_passes_up n q r (1 / 2)
  have hscale : (fun j => (((2 * (1 / 2 : Real)) : Real) : Complex) * F n q j) = F n q := by
    ext j
    norm_num
  simpa [hscale] using h

end

end InductiveFourier
