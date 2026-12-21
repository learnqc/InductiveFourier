import InductiveFourier.FourierBase

/-!
# One FFT butterfly stage

A stage undoes one binary refinement: from a length-`2^(n+1)` signal it forms
the sum of halves (picks out even `k = 2q`) and the twiddled difference
(picks out odd `k = 2q + 1`), each a length-`2^n` signal indexed by `q`.
-/

namespace InductiveFourier

noncomputable section

/-- Generic split of a length-`2N` signal into halves. -/
def split {N : Nat} (x : Fin (2 * N) → Complex) :
    (Fin N → Complex) × (Fin N → Complex) :=
  (fun j => x ⟨j.val, by omega⟩, fun j => x ⟨j.val + N, by omega⟩)

lemma split_eq_halves {n : Nat} (x : Fin (2 ^ (n + 1)) → Complex) :
    split (fun i : Fin (2 * 2 ^ n) => x (Fin.cast (by ring) i)) = halves x := rfl

/-- Butterfly stage scaled by `c`: sum of halves, and `τ⁻¹`-twiddled difference. -/
def butterflyStage (n : Nat) (c : Real) (x : Fin (2 ^ (n + 1)) → Complex) :
    (Fin (2 ^ n) → Complex) × (Fin (2 ^ n) → Complex) :=
  (fun j => c * ((halves x).1 j + (halves x).2 j),
   fun j => c * ((τ n)⁻¹ ^ j.val * ((halves x).1 j - (halves x).2 j)))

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

/-! ### Unnormalized (`c = 1`) -/

theorem butterfly_even_unnorm (n q : Nat) :
    butterflyStage n 1 (F (n + 1) (2 * q)) = (fun j => 2 * F n q j, 0) := by
  rw [butterfly_even]; congr 1; funext j; push_cast; ring

theorem butterfly_odd_unnorm (n q : Nat) :
    butterflyStage n 1 (F (n + 1) (2 * q + 1)) = (0, fun j => 2 * F n q j) := by
  rw [butterfly_odd]; congr 1; funext j; push_cast; ring

/-! ### Averaged (`c = 1/2`) -/

theorem butterfly_even_avg (n q : Nat) :
    butterflyStage n (1 / 2) (F (n + 1) (2 * q)) = (F n q, 0) := by
  rw [butterfly_even]; congr 1; funext j; push_cast; ring

theorem butterfly_odd_avg (n q : Nat) :
    butterflyStage n (1 / 2) (F (n + 1) (2 * q + 1)) = (0, F n q) := by
  rw [butterfly_odd]; congr 1; funext j; push_cast; ring

/-! ### Quantum / unitary (`c = 1/√2`) -/

/-- Normalized basis vector `F n k / √(2^n)`. -/
def Fhat (n k : Nat) (j : Fin (2 ^ n)) : Complex :=
  (((Real.sqrt 2)⁻¹ : Real) : Complex) ^ n * F n k j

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

end

end InductiveFourier
