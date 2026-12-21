import InductiveFourier.Angles

/-!
# Fourier bases of length `N = 2^n`

`w n k` is the unit-circle point reached after `k` of the `2^n` equal angular
steps covering a full turn `L = 2π`; `F n k` walks around the circle by that
step.  Refining `n ↦ n + 1` mirrors the binary step `k = 2q + r`:
even `k` repeats `F n q` twice, odd `k` twists it by the base twiddle `τ n`.
-/

namespace InductiveFourier

noncomputable section

/-- The point at angle `θ` on the unit circle. -/
def cis (θ : Real) : Complex := Complex.cos θ + Complex.sin θ * Complex.I

lemma cis_eq_exp (θ : Real) : cis θ = Complex.exp (θ * Complex.I) := by
  rw [Complex.exp_mul_I]; rfl

@[simp] lemma cis_zero : cis 0 = 1 := by simp [cis_eq_exp]

lemma cis_add (a b : Real) : cis (a + b) = cis a * cis b := by
  simp only [cis_eq_exp]; push_cast; rw [add_mul, Complex.exp_add]

lemma cis_mul (a b : Real) : cis a * cis b = cis (a + b) := (cis_add a b).symm

lemma cis_pi : cis Real.pi = -1 := by rw [cis_eq_exp]; exact Complex.exp_pi_mul_I

lemma cis_pow (θ : Real) (m : Nat) : cis θ ^ m = cis (m * θ) := by
  simp only [cis_eq_exp]; rw [← Complex.exp_nat_mul]; push_cast; ring_nf

lemma cis_neg (θ : Real) : cis (-θ) = (cis θ)⁻¹ := by
  simp only [cis_eq_exp]; push_cast; rw [neg_mul, Complex.exp_neg]

lemma cis_ne_zero (θ : Real) : cis θ ≠ 0 := by
  rw [cis_eq_exp]; exact Complex.exp_ne_zero _

lemma normSq_cis (θ : Real) : Complex.normSq (cis θ) = 1 := by
  rw [cis_eq_exp, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]; norm_num

lemma conj_cis (θ : Real) : starRingEnd ℂ (cis θ) = cis (-θ) := by
  rw [cis_eq_exp, cis_eq_exp, ← Complex.exp_conj]
  congr 1
  simp [Complex.conj_ofReal]

/-- The `k`-th of the `2^n` equal steps around a circle of length `L` (default `2π`). -/
def w (n k : Nat) (L : Real := 2 * Real.pi) : Complex := cis (step n k L)

/-- The Fourier basis sequence: walk `j` steps of size `w n k`. -/
def F (n k : Nat) : Fin (2 ^ n) → Complex := fun j => (w n k) ^ j.val

/-- Base twiddle: one fine half-step `π / 2^n`. -/
def τ (n : Nat) : Complex := cis (Real.pi / (2 ^ n : Real))

lemma τ_ne_zero (n : Nat) : τ n ≠ 0 := cis_ne_zero _

lemma normSq_w (n k : Nat) : Complex.normSq (w n k) = 1 := normSq_cis _

theorem twiddle_step (n q : Nat) (r : Fin 2) :
    w (n + 1) (2 * q + r.val) = w n q * cis ((r.val : Real) * Real.pi / (2 ^ n : Real)) := by
  unfold w; rw [step_succ, cis_add]; congr 2; rw [pow_succ]; field_simp

lemma twiddle_even (n q : Nat) : w (n + 1) (2 * q) = w n q := by
  simpa using twiddle_step n q 0

lemma twiddle_odd (n q : Nat) : w (n + 1) (2 * q + 1) = w n q * τ n := by
  simpa [τ] using twiddle_step n q 1

/-- `2^n` fine steps = `k` half-turns. -/
lemma w_succ_pow_half (n k : Nat) : w (n + 1) k ^ (2 ^ n) = (-1) ^ k := by
  unfold w step
  rw [cis_pow]
  have : ((2 ^ n : Nat) : Real) * ((k : Real) / 2 ^ (n + 1) * (2 * Real.pi))
      = (k : Real) * Real.pi := by
    push_cast; rw [pow_succ]; field_simp
  rw [this, ← cis_pow, cis_pi]

theorem half_period (n k j : Nat) (hn : 1 ≤ n) (_hj : j + 2 ^ (n - 1) < 2 ^ n) :
    (w n k) ^ (j + 2 ^ (n - 1)) = (-1 : Complex) ^ k * (w n k) ^ j := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [pow_add, Nat.add_sub_cancel, w_succ_pow_half]; ring

lemma two_pow_succ' (n : Nat) : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ]; ring

/-- Split a length-`2^(n+1)` signal into its left and right halves. -/
def halves {n : Nat} (x : Fin (2 ^ (n + 1)) → Complex) :
    (Fin (2 ^ n) → Complex) × (Fin (2 ^ n) → Complex) :=
  (fun j => x ⟨j.val, by have := j.isLt; have := two_pow_succ' n; omega⟩,
   fun j => x ⟨j.val + 2 ^ n, by have := j.isLt; have := two_pow_succ' n; omega⟩)

/-- Glue two halves back together (inverse of `halves`). -/
def concat {n : Nat} (a b : Fin (2 ^ n) → Complex) : Fin (2 ^ (n + 1)) → Complex :=
  fun i => if h : i.val < 2 ^ n then a ⟨i.val, h⟩
    else b ⟨i.val - 2 ^ n, by have := i.isLt; have := two_pow_succ' n; omega⟩

lemma halves_concat {n : Nat} (a b : Fin (2 ^ n) → Complex) :
    halves (concat a b) = (a, b) := by
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
  · simp [halves, concat]
  · simp [halves, concat]

lemma concat_halves {n : Nat} (x : Fin (2 ^ (n + 1)) → Complex) :
    concat (halves x).1 (halves x).2 = x := by
  funext i
  unfold concat halves
  split
  · rfl
  · exact congrArg x (Fin.ext (by dsimp only; omega))

theorem F_succ_even (n q : Nat) : halves (F (n + 1) (2 * q)) = (F n q, F n q) := by
  have h : (-1 : Complex) ^ (2 * q) = 1 := by rw [pow_mul]; simp
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
  · simp [halves, F, twiddle_even]
  · simp only [halves, F]
    rw [pow_add, w_succ_pow_half, twiddle_even, h, mul_one]

theorem F_succ_odd (n q : Nat) :
    halves (F (n + 1) (2 * q + 1))
      = (fun j => τ n ^ j.val * F n q j, fun j => -(τ n ^ j.val * F n q j)) := by
  have h : (-1 : Complex) ^ (2 * q + 1) = -1 := by rw [pow_succ, pow_mul]; simp
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
  · simp only [halves, F]; rw [twiddle_odd, mul_pow]; ring
  · simp only [halves, F]
    rw [pow_add, w_succ_pow_half, twiddle_odd, h, mul_pow]; ring

end

end InductiveFourier
