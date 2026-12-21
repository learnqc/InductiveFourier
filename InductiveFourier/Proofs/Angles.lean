import InductiveFourier.Domain.Fourier

/-!
# Proofs for Linear Step Function (`Angles`)
-/

namespace InductiveFourier

/-- Inductive refinement: `step (n+1) (2q + r) = step n q + r` fine half-steps. -/
theorem step_succ (n q : Nat) (r : Fin 2) (L : Real) :
    step (n + 1) (2 * q + r.val) L
      = step n q L + (r.val : Real) * L / (2 ^ (n + 1) : Real) := by
  unfold step; push_cast; rw [pow_succ]; field_simp

end InductiveFourier
