import InductiveFourier.Butterfly

/-!
# Real-frequency butterfly action

Extends the integer-frequency basis `F n k` to arbitrary real frequencies `κ : ℝ`.
A single DIF butterfly stage on `FReal (n + 1) κ` produces a `cos (π κ / 2)`
envelope on the even branch (frequency `κ / 2`) and a quadrature `sin (π κ / 2)`
envelope on the odd branch (shifted frequency `(κ - 1) / 2`).
-/

namespace InductiveFourier

noncomputable section

/-- Real-frequency basis of length `2^n`: `FReal n κ j = cis ((2 * π * κ / 2^n) * j)`. -/
def FReal (n : Nat) (κ : Real) : Fin (2 ^ n) → Complex :=
  fun j => cis ((2 * Real.pi * κ / (2 ^ n : Real)) * (j.val : Real))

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
  · -- Real part: 1 + cos (2θ) = 2 * cos² θ
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
    rw [Real.cos_two_mul]
    ring
  · -- Imaginary part: sin (2θ) = 2 * cos θ * sin θ
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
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
  · -- Real part: 1 - cos (2θ) = 2 * sin² θ
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
    rw [Real.cos_two_mul']
    linarith [Real.sin_sq_add_cos_sq θ]
  · -- Imaginary part: -sin (2θ) = -2 * sin θ * cos θ
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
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

/-- Left half of `butterflyStage` on a real-frequency `cis` sequence of length `2^(n+1)`. -/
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

/-- Right half of `butterflyStage` on a real-frequency `cis` sequence of length `2^(n+1)`,
showing the `sin (π * κ / 2)` quadrature factor and the `-1/2` frequency shift (`κ - 1`). -/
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

/-- Combined theorem: both halves of `butterflyStage` on `FReal (n + 1) κ` factor into
their respective `cos (π * κ / 2)` and `sin (π * κ / 2)` envelopes. -/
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

end

end InductiveFourier
