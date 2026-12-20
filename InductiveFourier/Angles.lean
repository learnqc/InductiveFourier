import InductiveFourier.Binary

/-!
# Linear step function

`step n k L` is the position reached after `k` of the `N = 2^n` equal steps that
cover a total length `k * L / N`.  Refining `n ↦ n + 1` splits each step in two;
an index `2 * q + r` lands at the coarse position of `q` plus `r` fine half-steps.
-/

namespace InductiveFourier

/-- Covering `k * L` in `N = 2^n` steps: the `k`-th grid point `k / 2^n * L`. -/
noncomputable def step (n k : Nat) (L : Real) : Real := (k : Real) / (2 ^ n : Real) * L

/-- Inductive refinement: `step (n+1) (2q + r) = step n q + r` fine half-steps. -/
theorem step_succ (n q : Nat) (r : Fin 2) (L : Real) :
    step (n + 1) (2 * q + r.val) L
      = step n q L + (r.val : Real) * L / (2 ^ (n + 1) : Real) := by
  unfold step; push_cast; rw [pow_succ]; field_simp

end InductiveFourier
