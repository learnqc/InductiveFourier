import InductiveFourier.RealFreq

/-!
# Inductive discrete sinc (Dirichlet kernel)

`dsinc n κ m` is the `1 / 2^n`-averaged DFT of the real-frequency signal `FReal n κ`
at frequency bin `m`.  Splitting the length-`2^(n+1)` sum into its two halves reproduces
the exact cosine/sine half-angle recurrences for even bins `2q` and odd bins `2q + 1`.
-/

namespace InductiveFourier

noncomputable section

/-- Normalized discrete sinc (`1 / 2^n`-averaged DFT of `FReal n κ` at bin `m`). -/
def dsinc (n : Nat) (κ : Real) (m : Nat) : Complex :=
  (((2 ^ n : Real)⁻¹ : Real) : Complex) *
    ∑ j : Fin (2 ^ n),
      cis ((2 * Real.pi * (κ - (m : Real)) / (2 ^ n : Real)) * (j.val : Real))

/-- Splitting a sum over `Fin (2 ^ (n + 1))` into left and right `2^n`-halves. -/
lemma sum_split_pow_succ (n : Nat) (f : Nat → Complex) :
    (∑ j : Fin (2 ^ (n + 1)), f j.val) =
      (∑ j : Fin (2 ^ n), f j.val) +
      (∑ j : Fin (2 ^ n), f (j.val + 2 ^ n)) := by
  have h : 2 ^ n + 2 ^ n = 2 ^ (n + 1) := (two_pow_succ' n).symm
  rw [← (finCongr h).sum_comp, Fin.sum_univ_add]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

private lemma cis_sub_nat_mul_two_pi (θ : Real) (q : Nat) :
    cis (θ - (q : Real) * (2 * Real.pi)) = cis θ := by
  rw [sub_eq_add_neg, cis_add, cis_neg, ← cis_pow]
  have h2pi : cis (2 * Real.pi) = 1 := by
    rw [show (2 * Real.pi : Real) = Real.pi + Real.pi by ring, cis_add, cis_pi]
    norm_num
  rw [h2pi, one_pow, inv_one, mul_one]

/-- Even-bin construction: `S_{n+1}(κ)[2q]` scales `S_n(κ/2)[q]` by `cos(πκ/2) * cis(πκ/2)`. -/
theorem dsinc_succ_even (n q : Nat) (κ : Real) :
    dsinc (n + 1) κ (2 * q) =
      ((Real.cos (Real.pi * κ / 2) : Real) : Complex) *
        cis (Real.pi * κ / 2) *
        dsinc n (κ / 2) q := by
  unfold dsinc
  rw [sum_split_pow_succ n (fun j =>
    cis ((2 * Real.pi * (κ - ((2 * q : Nat) : Real)) / (2 ^ (n + 1) : Real)) * (j : Real)))]
  have hpow : (2 ^ (n + 1) : Real) = 2 * (2 ^ n : Real) := by
    rw [pow_succ]; ring
  have hL : ∀ j : Fin (2 ^ n),
      cis ((2 * Real.pi * (κ - ((2 * q : Nat) : Real)) / (2 ^ (n + 1) : Real)) * (j.val : Real)) =
      cis ((2 * Real.pi * (κ / 2 - (q : Real)) / (2 ^ n : Real)) * (j.val : Real)) := by
    intro j
    congr 1
    push_cast
    rw [hpow]
    field_simp
  have hR : ∀ j : Fin (2 ^ n),
      cis ((2 * Real.pi * (κ - ((2 * q : Nat) : Real)) / (2 ^ (n + 1) : Real)) *
          ((j.val + 2 ^ n : Nat) : Real)) =
      cis (Real.pi * κ) *
        cis ((2 * Real.pi * (κ / 2 - (q : Real)) / (2 ^ n : Real)) * (j.val : Real)) := by
    intro j
    have hshift :
        (2 * Real.pi * (κ - ((2 * q : Nat) : Real)) / (2 ^ (n + 1) : Real)) *
          ((j.val + 2 ^ n : Nat) : Real) =
        (Real.pi * κ - (q : Real) * (2 * Real.pi)) +
          (2 * Real.pi * (κ / 2 - (q : Real)) / (2 ^ n : Real)) * (j.val : Real) := by
      push_cast
      rw [hpow]
      field_simp
      ring
    rw [hshift, cis_add, cis_sub_nat_mul_two_pi]
  simp_rw [hL, hR, ← Finset.mul_sum]
  set S : Complex :=
    ∑ j : Fin (2 ^ n),
      cis ((2 * Real.pi * (κ / 2 - (q : Real)) / (2 ^ n : Real)) * (j.val : Real))
  have hfac : S + cis (Real.pi * κ) * S = ((1 : Complex) + cis (Real.pi * κ)) * S := by ring
  rw [hfac, one_add_cis_pi_mul, hpow]
  push_cast
  have h2ne : ((2 : Complex) ^ n) ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp

/-- Odd-bin construction: `S_{n+1}(κ)[2q+1]` scales `S_n((κ-1)/2)[q]` by
`-I * sin(πκ/2) * cis(πκ/2)`. -/
theorem dsinc_succ_odd (n q : Nat) (κ : Real) :
    dsinc (n + 1) κ (2 * q + 1) =
      (-Complex.I) * ((Real.sin (Real.pi * κ / 2) : Real) : Complex) *
        cis (Real.pi * κ / 2) *
        dsinc n ((κ - 1) / 2) q := by
  unfold dsinc
  rw [sum_split_pow_succ n (fun j =>
    cis ((2 * Real.pi * (κ - ((2 * q + 1 : Nat) : Real)) / (2 ^ (n + 1) : Real)) * (j : Real)))]
  have hpow : (2 ^ (n + 1) : Real) = 2 * (2 ^ n : Real) := by
    rw [pow_succ]; ring
  have hL : ∀ j : Fin (2 ^ n),
      cis ((2 * Real.pi * (κ - ((2 * q + 1 : Nat) : Real)) / (2 ^ (n + 1) : Real)) * (j.val : Real)) =
      cis ((2 * Real.pi * ((κ - 1) / 2 - (q : Real)) / (2 ^ n : Real)) * (j.val : Real)) := by
    intro j
    congr 1
    push_cast
    rw [hpow]
    field_simp
    ring
  have hR : ∀ j : Fin (2 ^ n),
      cis ((2 * Real.pi * (κ - ((2 * q + 1 : Nat) : Real)) / (2 ^ (n + 1) : Real)) *
          ((j.val + 2 ^ n : Nat) : Real)) =
      -cis (Real.pi * κ) *
        cis ((2 * Real.pi * ((κ - 1) / 2 - (q : Real)) / (2 ^ n : Real)) * (j.val : Real)) := by
    intro j
    have hshift :
        (2 * Real.pi * (κ - ((2 * q + 1 : Nat) : Real)) / (2 ^ (n + 1) : Real)) *
          ((j.val + 2 ^ n : Nat) : Real) =
        ((Real.pi * κ - Real.pi) - (q : Real) * (2 * Real.pi)) +
          (2 * Real.pi * ((κ - 1) / 2 - (q : Real)) / (2 ^ n : Real)) * (j.val : Real) := by
      push_cast
      rw [hpow]
      field_simp
      ring
    rw [hshift, cis_add, cis_sub_nat_mul_two_pi]
    congr 1
    rw [sub_eq_add_neg, cis_add, cis_neg, cis_pi]
    ring
  simp_rw [hL, hR, ← Finset.mul_sum]
  set S : Complex :=
    ∑ j : Fin (2 ^ n),
      cis ((2 * Real.pi * ((κ - 1) / 2 - (q : Real)) / (2 ^ n : Real)) * (j.val : Real))
  have hfac : S + -cis (Real.pi * κ) * S = ((1 : Complex) - cis (Real.pi * κ)) * S := by ring
  rw [hfac, one_sub_cis_pi_mul, hpow]
  push_cast
  have h2ne : ((2 : Complex) ^ n) ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp

/-- Helper: `cis (2 * π * (d : Int)) = 1`. -/
private lemma cis_two_pi_int_mul (d : Int) :
    cis (2 * Real.pi * (d : Real)) = 1 := by
  rw [cis_eq_exp]
  have h : ((2 * Real.pi * (d : Real) : Real) : Complex) * Complex.I =
      (d : Complex) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h]
  exact Complex.exp_int_mul_two_pi_mul_I d

/-- Diagonal case (`m = k`): `dsinc n k k = 1`. -/
theorem dsinc_nat_diag (n k : Nat) :
    dsinc n k k = 1 := by
  unfold dsinc
  have hsum :
      (∑ j : Fin (2 ^ n),
        cis ((2 * Real.pi * ((k : Real) - (k : Real)) / (2 ^ n : Real)) * (j.val : Real))) =
        ((2 ^ n : Nat) : Complex) := by
    simp [cis]
  rw [hsum]
  push_cast
  have hpow : ((2 : Complex) ^ n) ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp

/-- Off-diagonal case (`m < 2^n`, `k < 2^n`, `m ≠ k`): `dsinc n k m = 0`. -/
theorem dsinc_nat_off_diag (n k m : Nat) (hm : m < 2 ^ n) (hk : k < 2 ^ n) (hne : m ≠ k) :
    dsinc n k m = 0 := by
  unfold dsinc
  set N : Nat := 2 ^ n
  have hNpos : 0 < N := by positivity
  have hNne : (N : Real) ≠ 0 := by exact_mod_cast hNpos.ne'
  set d : Int := (k : Int) - (m : Int)
  have hd_ne : d ≠ 0 := by omega
  have hd_lt : |d| < (N : Int) := by
    rw [abs_lt]
    constructor <;> omega
  set ω : Complex := cis (2 * Real.pi * (d : Real) / (N : Real))
  have hω_ne_one : ω ≠ 1 := by
    intro h1
    rw [show ω = Complex.exp (((2 * Real.pi * (d : Real) / (N : Real) : Real) : Complex) * Complex.I)
      from cis_eq_exp _] at h1
    rcases Complex.exp_eq_one_iff.mp h1 with ⟨z, hz⟩
    have hz_im : (2 * Real.pi * (d : Real) / (N : Real)) = (z : Real) * (2 * Real.pi) := by
      have := congrArg Complex.im hz
      simpa using this
    have hpi : (Real.pi : Real) ≠ 0 := Real.pi_ne_zero
    have hd_eq : (d : Real) = ((z * (N : Int) : Int) : Real) := by
      push_cast
      have h' := congrArg (fun x => x * (N : Real) / (2 * Real.pi)) hz_im
      field_simp [hNne, hpi] at h'
      linarith
    have hd_int : d = z * (N : Int) := Int.cast_injective hd_eq
    have hz_ne : z ≠ 0 := by
      intro hz0; apply hd_ne; simp [hd_int, hz0]
    have hle : (N : Int) ≤ |d| := by
      rw [hd_int, abs_mul, abs_of_nonneg (Int.natCast_nonneg N)]
      have h1z : (1 : Int) ≤ |z| := by
        rcases lt_or_gt_of_ne hz_ne with h | h
        · rw [abs_of_neg h]; omega
        · rw [abs_of_pos h]; omega
      nlinarith
    linarith
  have hpowN : ω ^ N = 1 := by
    rw [cis_pow]
    have hmul : (N : Real) * (2 * Real.pi * (d : Real) / (N : Real)) = 2 * Real.pi * (d : Real) := by
      field_simp [hNne]
    rw [hmul, cis_two_pi_int_mul]
  have hsum_fin : (∑ j : Fin N, ω ^ j.val) = ∑ j ∈ Finset.range N, ω ^ j := by
    rw [Fin.sum_univ_eq_sum_range]
  have hgeom : (∑ j ∈ Finset.range N, ω ^ j) = (ω ^ N - 1) / (ω - 1) := by
    exact geom_sum_eq hω_ne_one N
  have hsum_zero :
      (∑ j : Fin (2 ^ n),
        cis ((2 * Real.pi * ((k : Real) - (m : Real)) / (2 ^ n : Real)) * (j.val : Real))) = 0 := by
    have hterm : ∀ j : Fin N,
        cis ((2 * Real.pi * ((k : Real) - (m : Real)) / (2 ^ n : Real)) * (j.val : Real)) =
          ω ^ j.val := by
      intro j
      rw [cis_pow]
      congr 1
      have hsub : ((k : Real) - (m : Real)) = (d : Real) := by simp [d]
      rw [hsub]
      simp only [N]
      push_cast
      ring
    calc
      (∑ j : Fin (2 ^ n),
          cis ((2 * Real.pi * ((k : Real) - (m : Real)) / (2 ^ n : Real)) * (j.val : Real)))
        = ∑ j : Fin N, ω ^ j.val := Finset.sum_congr rfl fun j _ => hterm j
      _ = (ω ^ N - 1) / (ω - 1) := by rw [hsum_fin, hgeom]
      _ = 0 := by rw [hpowN]; simp
  rw [hsum_zero, mul_zero]

/-- Combined Kronecker-delta theorem for `dsinc` on integer bins `m < 2^n`, `k < 2^n`. -/
theorem dsinc_nat_eq_ite (n k m : Nat) (hm : m < 2 ^ n) (hk : k < 2 ^ n) :
    dsinc n k m = if m = k then 1 else 0 := by
  by_cases h : m = k
  · subst h
    simp [dsinc_nat_diag]
  · simp [h, dsinc_nat_off_diag n k m hm hk h]

end

end InductiveFourier
