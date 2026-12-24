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

/-! ### General Even-Length (`N = 2 * half`) Unitary DIF Butterfly Proofs -/

/-- Euler identity: `1 + cis (2θ) = 2 * cos θ * cis θ`. -/
lemma one_add_cis_two_mul (θ : ℝ) :
    (1 : ℂ) + cis (2 * θ) = (2 : ℂ) * (Real.cos θ : ℂ) * cis θ := by
  have h1 : Real.pi * (2 * θ / Real.pi) = 2 * θ := mul_div_cancel₀ _ Real.pi_ne_zero
  have h2 : 2 * θ / 2 = θ := by ring
  have h := one_add_cis_pi_mul (2 * θ / Real.pi)
  rw [h1, h2] at h
  rw [h]
  push_cast
  ring

/-- Euler identity: `1 - cis (2θ) = (-I) * 2 * sin θ * cis θ`. -/
lemma one_sub_cis_two_mul (θ : ℝ) :
    (1 : ℂ) - cis (2 * θ) = (-Complex.I) * (2 : ℂ) * (Real.sin θ : ℂ) * cis θ := by
  have h1 : Real.pi * (2 * θ / Real.pi) = 2 * θ := mul_div_cancel₀ _ Real.pi_ne_zero
  have h2 : 2 * θ / 2 = θ := by ring
  have h := one_sub_cis_pi_mul (2 * θ / Real.pi)
  rw [h1, h2] at h
  rw [h]
  push_cast
  ring

/-- **Main Theorem (Even branch):** For `N = 2 * half` with `half ≠ 0`, the sum
    butterfly on `signalSample N v` equals the scaled `v / 2` branch. -/
theorem difButterflyEven_eq_scaledEvenBranch
    (half k : ℕ) (v : ℝ) (hhalf : (half : ℝ) ≠ 0) :
    difButterflyEven
      (signalSample (2 * half) v k)
      (signalSample (2 * half) v (k + half))
      = scaledEvenBranch (2 * half) v k := by
  have hdiv : (2 * half) / 2 = half := by omega
  have hsqrt : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hshift :
      signalSample (2 * half) v (k + half) =
        cis (Real.pi * v) * signalSample (2 * half) v k := by
    simp only [signalSample, Nat.cast_add, Nat.cast_mul, ← cis_add]
    congr 1
    push_cast
    field_simp [hhalf]
    ring
  have hrate :
      signalSample (2 * half) v k = signalSample half (v / 2) k := by
    simp only [signalSample, Nat.cast_mul]
    congr 1
    push_cast
    field_simp [hhalf]
  rw [difButterflyEven, scaledEvenBranch, hdiv, hshift, hrate]
  have hEuler :
      (1 : ℂ) + cis (Real.pi * v) =
        (2 : ℂ) * (Real.cos (Real.pi * v / 2) : ℂ) * cis (Real.pi * v / 2) := by
    have h2 : 2 * (Real.pi * v / 2) = Real.pi * v := by ring
    simpa [h2] using one_add_cis_two_mul (Real.pi * v / 2)
  have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = (2 : ℂ) := by
    exact_mod_cast (Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2))
  calc
    (signalSample half (v / 2) k +
        cis (Real.pi * v) * signalSample half (v / 2) k) / (Real.sqrt 2 : ℂ)
        = (((1 : ℂ) + cis (Real.pi * v)) * signalSample half (v / 2) k) / (Real.sqrt 2 : ℂ) := by
          ring
    _ = (((2 : ℂ) * (Real.cos (Real.pi * v / 2) : ℂ) * cis (Real.pi * v / 2)) *
          signalSample half (v / 2) k) / (Real.sqrt 2 : ℂ) := by
          rw [hEuler]
    _ = (Real.sqrt 2 : ℂ) * (Real.cos (Real.pi * v / 2) : ℂ) * cis (Real.pi * v / 2) *
          signalSample half (v / 2) k := by
          rw [← hsq]
          field_simp [hsqrt]

/-- **Main Theorem (Odd branch):** With the twiddle `cis (-2π k / N)`, the difference
    butterfly equals the scaled `(v - 1) / 2` branch. -/
theorem difButterflyOdd_eq_scaledOddBranch
    (half k : ℕ) (v : ℝ) (hhalf : (half : ℝ) ≠ 0) :
    difButterflyOdd (2 * half) k
      (signalSample (2 * half) v k)
      (signalSample (2 * half) v (k + half))
      = scaledOddBranch (2 * half) v k := by
  have hdiv : (2 * half) / 2 = half := by omega
  have hsqrt : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hshift :
      signalSample (2 * half) v (k + half) =
        cis (Real.pi * v) * signalSample (2 * half) v k := by
    simp only [signalSample, Nat.cast_add, Nat.cast_mul, ← cis_add]
    congr 1
    push_cast
    field_simp [hhalf]
    ring
  have htwid :
      signalSample (2 * half) v k * cis (-2 * Real.pi * (k : ℝ) / ((2 * half : ℕ) : ℝ)) =
        signalSample half ((v - 1) / 2) k := by
    simp only [signalSample, Nat.cast_mul, ← cis_add]
    congr 1
    push_cast
    field_simp [hhalf]
    ring
  have hEuler :
      (1 : ℂ) - cis (Real.pi * v) =
        (-Complex.I) * (2 : ℂ) * (Real.sin (Real.pi * v / 2) : ℂ) * cis (Real.pi * v / 2) := by
    have h2 : 2 * (Real.pi * v / 2) = Real.pi * v := by ring
    simpa [h2] using one_sub_cis_two_mul (Real.pi * v / 2)
  have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = (2 : ℂ) := by
    exact_mod_cast (Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2))
  rw [difButterflyOdd, scaledOddBranch, hdiv, hshift]
  calc
    ((signalSample (2 * half) v k - cis (Real.pi * v) * signalSample (2 * half) v k) *
        cis (-2 * Real.pi * (k : ℝ) / ((2 * half : ℕ) : ℝ))) / (Real.sqrt 2 : ℂ)
        = (((1 : ℂ) - cis (Real.pi * v)) *
            (signalSample (2 * half) v k *
              cis (-2 * Real.pi * (k : ℝ) / ((2 * half : ℕ) : ℝ)))) / (Real.sqrt 2 : ℂ) := by
          ring
    _ = (((-Complex.I) * (2 : ℂ) * (Real.sin (Real.pi * v / 2) : ℂ) * cis (Real.pi * v / 2)) *
          signalSample half ((v - 1) / 2) k) / (Real.sqrt 2 : ℂ) := by
          rw [hEuler, htwid]
    _ = (Real.sqrt 2 : ℂ) * (Real.sin (Real.pi * v / 2) : ℂ) * (-Complex.I) *
          cis (Real.pi * v / 2) * signalSample half ((v - 1) / 2) k := by
          rw [← hsq]
          field_simp [hsqrt]

/-- `difButterflyEven` is `ℂ`-linear in its pair of input samples. -/
theorem difButterflyEven_linear (a₁ a₂ x₁ y₁ x₂ y₂ : ℂ) :
    difButterflyEven (a₁ * x₁ + a₂ * x₂) (a₁ * y₁ + a₂ * y₂) =
      a₁ * difButterflyEven x₁ y₁ + a₂ * difButterflyEven x₂ y₂ := by
  simp only [difButterflyEven]
  ring

/-- `difButterflyOdd` is `ℂ`-linear in its pair of input samples. -/
theorem difButterflyOdd_linear (N k : ℕ) (a₁ a₂ x₁ y₁ x₂ y₂ : ℂ) :
    difButterflyOdd N k (a₁ * x₁ + a₂ * x₂) (a₁ * y₁ + a₂ * y₂) =
      a₁ * difButterflyOdd N k x₁ y₁ + a₂ * difButterflyOdd N k x₂ y₂ := by
  simp only [difButterflyOdd]
  ring

/-- **Two-tone superposition theorem (even branch):** Applying `difButterflyEven` to
    `a₁ * x_{v₁} + a₂ * x_{v₂}` yields the exact same linear combination of the
    scaled `v₁/2` and `v₂/2` branches—with no cross-terms between `v₁` and `v₂`. -/
theorem difButterflyEven_superposition
    (half k : ℕ) (a₁ a₂ : ℂ) (v₁ v₂ : ℝ) (hhalf : (half : ℝ) ≠ 0) :
    difButterflyEven
      (a₁ * signalSample (2 * half) v₁ k + a₂ * signalSample (2 * half) v₂ k)
      (a₁ * signalSample (2 * half) v₁ (k + half) + a₂ * signalSample (2 * half) v₂ (k + half))
      = a₁ * scaledEvenBranch (2 * half) v₁ k + a₂ * scaledEvenBranch (2 * half) v₂ k := by
  rw [difButterflyEven_linear]
  rw [difButterflyEven_eq_scaledEvenBranch half k v₁ hhalf]
  rw [difButterflyEven_eq_scaledEvenBranch half k v₂ hhalf]

/-- **Two-tone superposition theorem (odd branch):** Applying `difButterflyOdd` to
    `a₁ * x_{v₁} + a₂ * x_{v₂}` yields the exact same linear combination of the
    scaled `(v₁ - 1)/2` and `(v₂ - 1)/2` branches—with no cross-terms. -/
theorem difButterflyOdd_superposition
    (half k : ℕ) (a₁ a₂ : ℂ) (v₁ v₂ : ℝ) (hhalf : (half : ℝ) ≠ 0) :
    difButterflyOdd (2 * half) k
      (a₁ * signalSample (2 * half) v₁ k + a₂ * signalSample (2 * half) v₂ k)
      (a₁ * signalSample (2 * half) v₁ (k + half) + a₂ * signalSample (2 * half) v₂ (k + half))
      = a₁ * scaledOddBranch (2 * half) v₁ k + a₂ * scaledOddBranch (2 * half) v₂ k := by
  rw [difButterflyOdd_linear]
  rw [difButterflyOdd_eq_scaledOddBranch half k v₁ hhalf]
  rw [difButterflyOdd_eq_scaledOddBranch half k v₂ hhalf]

/-! ### `GeomSignal` Structural Invariants -/

theorem difStage_lengths (g : GeomSignal) :
    (difStage g).1.N = g.N / 2 ∧ (difStage g).2.N = g.N / 2 :=
  ⟨rfl, rfl⟩

theorem difStage_turns (g : GeomSignal) :
    (difStage g).1.v = g.v / 2 ∧ (difStage g).2.v = (g.v - 1) / 2 :=
  ⟨rfl, rfl⟩

theorem difStage_dirs (g : GeomSignal) :
    (difStage g).1.s = g.s ∧ (difStage g).2.s = g.s :=
  ⟨rfl, rfl⟩

/-- Energy-squared sum across the two DIF branches (before `N -> N/2` grid scaling). -/
theorem difStage_mag_sq_sum (g : GeomSignal) :
    (difStage g).1.mag ^ 2 + (difStage g).2.mag ^ 2 =
      2 * g.mag ^ 2 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have htrig :
      Real.cos (Real.pi * g.v / 2) ^ 2 + Real.sin (Real.pi * g.v / 2) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq (Real.pi * g.v / 2)
  simp only [difStage, mul_pow]
  rw [hsq]
  calc
    g.mag ^ 2 * 2 * Real.cos (Real.pi * g.v / 2) ^ 2 +
        g.mag ^ 2 * 2 * Real.sin (Real.pi * g.v / 2) ^ 2
        = 2 * g.mag ^ 2 *
            (Real.cos (Real.pi * g.v / 2) ^ 2 + Real.sin (Real.pi * g.v / 2) ^ 2) := by
          ring
    _ = 2 * g.mag ^ 2 := by rw [htrig, mul_one]

end

end InductiveFourier
