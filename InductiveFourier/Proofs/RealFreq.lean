import InductiveFourier.Proofs.Butterfly

/-!
# Proofs for Real-Frequency Butterfly Action
-/

namespace InductiveFourier

noncomputable section

/-- Half-angle sum identity for `1 + cis (π * κ)`. -/
lemma one_add_cis_pi_mul (κ : Real) :
    (1 : Complex) + cis (Real.pi * κ) =
      ((2 * Real.cos (Real.pi * κ / 2) : Real) : Complex) * cis (Real.pi * κ / 2) := by
  set θ : Real := Real.pi * κ / 2 with hθ
  have h2 : Real.pi * κ = 2 * θ := by
    rw [hθ]; ring
  rw [h2]
  simp only [cis, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  apply Complex.ext
  · simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
    rw [Real.cos_two_mul]
    ring
  · simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
    rw [Real.sin_two_mul]
    ring

/-- Half-angle difference identity for `1 - cis (π * κ)`. -/
lemma one_sub_cis_pi_mul (κ : Real) :
    (1 : Complex) - cis (Real.pi * κ) =
      (-Complex.I) * ((2 * Real.sin (Real.pi * κ / 2) : Real) : Complex) *
        cis (Real.pi * κ / 2) := by
  set θ : Real := Real.pi * κ / 2 with hθ
  have h2 : Real.pi * κ = 2 * θ := by
    rw [hθ]; ring
  rw [h2]
  simp only [cis, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  apply Complex.ext
  · simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
    rw [Real.cos_two_mul']
    linarith [Real.sin_sq_add_cos_sq θ]
  · simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
    rw [Real.sin_two_mul]

private lemma halves_FReal_left (n : Nat) (κ : Real) (j : Fin (2 ^ n)) :
    (halves (FReal (n + 1) κ)).1 j =
      cis ((2 * Real.pi * (κ / 2) / (2 ^ n : Real)) * (j.val : Real)) := by
  simp only [halves, FReal]
  congr 1
  rw [pow_succ]
  field_simp

private lemma halves_FReal_right (n : Nat) (κ : Real) (j : Fin (2 ^ n)) :
    (halves (FReal (n + 1) κ)).2 j =
      cis (Real.pi * κ) *
        cis ((2 * Real.pi * (κ / 2) / (2 ^ n : Real)) * (j.val : Real)) := by
  simp only [halves, FReal, ← cis_add]
  congr 1
  push_cast
  rw [pow_succ]
  field_simp
  ring

lemma butterfly_real_left (n : Nat) (κ : Real) (c : Real) (j : Fin (2 ^ n)) :
    (butterflyStage n c (FReal (n + 1) κ)).1 j =
      ((2 * c * Real.cos (Real.pi * κ / 2) : Real) : Complex) *
        cis (Real.pi * κ / 2) *
        cis ((2 * Real.pi * (κ / 2) / (2 ^ n : Real)) * (j.val : Real)) := by
  simp only [butterflyStage, halves_FReal_left, halves_FReal_right]
  have h : ∀ x : Complex, x + cis (Real.pi * κ) * x = (1 + cis (Real.pi * κ)) * x := by
    intro x; ring
  rw [h, one_add_cis_pi_mul]
  push_cast
  ring

lemma butterfly_real_right (n : Nat) (κ : Real) (c : Real) (j : Fin (2 ^ n)) :
    (butterflyStage n c (FReal (n + 1) κ)).2 j =
      (-Complex.I) * ((2 * c * Real.sin (Real.pi * κ / 2) : Real) : Complex) *
        cis (Real.pi * κ / 2) *
        cis ((2 * Real.pi * ((κ - 1) / 2) / (2 ^ n : Real)) * (j.val : Real)) := by
  have htau : (τ n)⁻¹ ^ j.val =
      cis (-(Real.pi * (j.val : Real) / (2 ^ n : Real))) := by
    unfold τ
    rw [← cis_neg, cis_pow]
    congr 1
    ring
  simp only [butterflyStage, halves_FReal_left, halves_FReal_right, htau]
  have h : ∀ x : Complex, x - cis (Real.pi * κ) * x = (1 - cis (Real.pi * κ)) * x := by
    intro x; ring
  rw [h, one_sub_cis_pi_mul]
  have hphase :
      cis (-(Real.pi * (j.val : Real) / (2 ^ n : Real))) *
        cis ((2 * Real.pi * (κ / 2) / (2 ^ n : Real)) * (j.val : Real)) =
      cis ((2 * Real.pi * ((κ - 1) / 2) / (2 ^ n : Real)) * (j.val : Real)) := by
    rw [← cis_add]
    congr 1
    field_simp
    ring
  calc
    (c : Complex) *
        (cis (-(Real.pi * (j.val : Real) / (2 ^ n : Real))) *
          (-Complex.I * ↑(2 * Real.sin (Real.pi * κ / 2)) * cis (Real.pi * κ / 2) *
            cis ((2 * Real.pi * (κ / 2) / (2 ^ n : Real)) * (j.val : Real))))
      = (-Complex.I) * ((2 * c * Real.sin (Real.pi * κ / 2) : Real) : Complex) *
          cis (Real.pi * κ / 2) *
          (cis (-(Real.pi * (j.val : Real) / (2 ^ n : Real))) *
            cis ((2 * Real.pi * (κ / 2) / (2 ^ n : Real)) * (j.val : Real))) := by
        push_cast; ring
    _ = (-Complex.I) * ((2 * c * Real.sin (Real.pi * κ / 2) : Real) : Complex) *
          cis (Real.pi * κ / 2) *
          cis ((2 * Real.pi * ((κ - 1) / 2) / (2 ^ n : Real)) * (j.val : Real)) := by
        rw [hphase]

theorem butterfly_real_stage (n : Nat) (κ : Real) (c : Real) :
    butterflyStage n c (FReal (n + 1) κ) =
      (fun j =>
        ((2 * c * Real.cos (Real.pi * κ / 2) : Real) : Complex) *
          cis (Real.pi * κ / 2) *
          cis ((2 * Real.pi * (κ / 2) / (2 ^ n : Real)) * (j.val : Real)),
       fun j =>
        (-Complex.I) * ((2 * c * Real.sin (Real.pi * κ / 2) : Real) : Complex) *
          cis (Real.pi * κ / 2) *
          cis ((2 * Real.pi * ((κ - 1) / 2) / (2 ^ n : Real)) * (j.val : Real))) := by
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
  · exact butterfly_real_left n κ c j
  · exact butterfly_real_right n κ c j

/-- Restates `butterfly_real_stage` directly in terms of `FReal`, `stageWeight`,
    and `stepPosParity`: a signal with `v` turns splits into two signals with
    `v / 2` and `(v - 1) / 2` turns, scaled by `2 * c * stageWeight v .even` (with
    phase `cis (πv / 2)`) and `-i * 2 * c * stageWeight v .odd` (with phase `cis (πv / 2)`). -/
theorem butterfly_real_stage_FReal (n : Nat) (v c : Real) :
    butterflyStage n c (FReal (n + 1) v) =
      (fun j =>
        ((2 * c * stageWeight v .even : Real) : Complex) *
          cis (Real.pi * v / 2) *
          FReal n (stepPosParity v .even) j,
       fun j =>
        (-Complex.I) * ((2 * c * stageWeight v .odd : Real) : Complex) *
          cis (Real.pi * v / 2) *
          FReal n (stepPosParity v .odd) j) := by
  rw [butterfly_real_stage]
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
  · simp [FReal, stageWeight, stepPosParity, stepPos, StageParity.bit]
  · simp [FReal, stageWeight, stepPosParity, stepPos, StageParity.bit]

/-- Averaged (`c = 1/2`) specialization: `butterflyStage n (1/2) (FReal (n + 1) v)` splits
    a `v`-turn signal into `FReal n (v / 2)` scaled by `stageWeight v .even * cis (πv / 2)`
    and `FReal n ((v - 1) / 2)` scaled by `(-I) * stageWeight v .odd * cis (πv / 2)`. -/
theorem butterfly_real_stage_avg (n : Nat) (v : Real) :
    butterflyStage n (1 / 2) (FReal (n + 1) v) =
      (fun j =>
        ((stageWeight v .even : Real) : Complex) *
          cis (Real.pi * v / 2) *
          FReal n (stepPosParity v .even) j,
       fun j =>
        (-Complex.I) * ((stageWeight v .odd : Real) : Complex) *
          cis (Real.pi * v / 2) *
          FReal n (stepPosParity v .odd) j) := by
  rw [butterfly_real_stage_FReal]
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;>
    · push_cast; ring

end

end InductiveFourier
