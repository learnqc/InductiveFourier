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

/-- Uniform phase identity: `-I * cis (π * v / 2) = cis (π * (v - 1) / 2)`. -/
lemma neg_I_mul_cis_eq_cis_sub_one (v : Real) :
    (-Complex.I) * cis (Real.pi * v / 2) = cis (Real.pi * (v - 1) / 2) := by
  have h : Real.pi * (v - 1) / 2 = Real.pi * v / 2 + -(Real.pi / 2) := by ring
  have hpi2 : cis (-(Real.pi / 2)) = -Complex.I := by
    simp [cis, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [h, cis_add, hpi2, mul_comm]

/-- Odd-bin recursion written in the uniform `cis (π * (v - 1) / 2)` form. -/
theorem dsinc_succ_odd_uniform (m q : Nat) (v : Real) :
    dsinc (m + 1) v (2 * q + 1) =
      ((Real.sin (Real.pi * v / 2) : Real) : Complex) *
        cis (Real.pi * (v - 1) / 2) *
        dsinc m ((v - 1) / 2) q := by
  rw [dsinc_succ_odd]
  have h :
      (-Complex.I) * ((Real.sin (Real.pi * v / 2) : Real) : Complex) *
        cis (Real.pi * v / 2) =
      ((Real.sin (Real.pi * v / 2) : Real) : Complex) *
        cis (Real.pi * (v - 1) / 2) := by
    rw [← neg_I_mul_cis_eq_cis_sub_one v]
    ring
  rw [h]

/-- Recursive `m`-stage product of `cos`/`sin` envelopes and uniform `cis` phases
along the LSB-first binary path of `k`. -/
def dsincProd : Nat → Real → Nat → Complex
  | 0, _, _ => 1
  | m + 1, v, k =>
    if k % 2 = 0 then
      ((Real.cos (Real.pi * v / 2) : Real) : Complex) *
        cis (Real.pi * v / 2) *
        dsincProd m (v / 2) (k / 2)
    else
      ((Real.sin (Real.pi * v / 2) : Real) : Complex) *
        cis (Real.pi * (v - 1) / 2) *
        dsincProd m ((v - 1) / 2) (k / 2)

/-- Base case: for `m = 0` (`2^0 = 1`), `dsinc 0 v k = 1` for every real `v` and `k : Nat`. -/
lemma dsinc_zero (v : Real) (k : Nat) :
    dsinc 0 v k = 1 := by
  unfold dsinc
  simp [cis]

/-- Main theorem: the `m`-stage product of `cos`/`sin` and `cis` factors
equals `dsinc m v k` for every `m : Nat`, real frequency `v`, and bin `k : Nat`. -/
theorem dsincProd_eq_dsinc (m : Nat) (v : Real) (k : Nat) :
    dsincProd m v k = dsinc m v k := by
  induction m generalizing v k with
  | zero =>
    rw [dsincProd, dsinc_zero]
  | succ m ih =>
    by_cases hpar : k % 2 = 0
    · -- Even branch: `k = 2 * (k / 2)`
      have hk : k = 2 * (k / 2) := by omega
      rw [dsincProd, if_pos hpar, ih (v / 2) (k / 2)]
      conv_rhs => rw [hk]
      rw [dsinc_succ_even]
    · -- Odd branch: `k = 2 * (k / 2) + 1`
      have hk : k = 2 * (k / 2) + 1 := by omega
      rw [dsincProd, if_neg hpar, ih ((v - 1) / 2) (k / 2)]
      conv_rhs => rw [hk]
      rw [dsinc_succ_odd_uniform]

private lemma norm_cis (θ : Real) : ‖cis θ‖ = 1 := by
  rw [cis_eq_exp, Complex.norm_exp_ofReal_mul_I]

private lemma one_sub_cis_half_angle (α : Real) :
    (1 : Complex) - cis α =
      (-Complex.I) * ((2 * Real.sin (α / 2) : Real) : Complex) * cis (α / 2) := by
  have h1 : Real.pi * (α / Real.pi) = α := mul_div_cancel₀ α Real.pi_ne_zero
  have h2 : Real.pi * (α / Real.pi) / 2 = α / 2 := by rw [h1]
  simpa only [h1, h2] using one_sub_cis_pi_mul (α / Real.pi)

/-- Magnitude of the `m`-stage product equals the closed-form Dirichlet ratio
when `sin (π * (v - k) / 2^m) ≠ 0`. -/
theorem norm_dsincProd_eq_dirichlet (m : Nat) (v : Real) (k : Nat)
    (hden : Real.sin (Real.pi * ((v - (k : Real)) / (2 ^ m : Real))) ≠ 0) :
    ‖dsincProd m v k‖ =
      |Real.sin (Real.pi * v) /
        ((2 ^ m : Real) * Real.sin (Real.pi * ((v - (k : Real)) / (2 ^ m : Real))))| := by
  rw [dsincProd_eq_dsinc]
  unfold dsinc
  set N : Nat := 2 ^ m
  have hNpos : (0 : Real) < (N : Real) := by positivity
  have hNne : (N : Real) ≠ 0 := hNpos.ne'
  set δ : Real := v - (k : Real)
  set θ : Real := 2 * Real.pi * δ / (N : Real)
  have hθ2 : θ / 2 = Real.pi * (δ / (N : Real)) := by
    dsimp [θ]; ring
  have hsin_half_ne : Real.sin (θ / 2) ≠ 0 := by
    rw [hθ2]
    simpa [δ, N] using hden
  have hcis_ne_one : cis θ ≠ 1 := by
    intro h1
    have hsub : (1 : Complex) - cis θ = 0 := sub_eq_zero.mpr h1.symm
    have hfa := one_sub_cis_half_angle θ
    rw [hsub] at hfa
    have hnorm := congrArg (fun z : Complex => ‖z‖) hfa
    simp only [norm_zero, norm_mul, norm_neg, Complex.norm_I, norm_cis, Complex.norm_real,
      Real.norm_eq_abs, one_mul, mul_one, abs_of_pos (show (0 : Real) < 2 by norm_num)] at hnorm
    have hsin0 : Real.sin (θ / 2) = 0 := by
      have : |Real.sin (θ / 2)| = 0 := by linarith
      exact abs_eq_zero.mp this
    exact hsin_half_ne hsin0
  have hterm : ∀ j : Fin N,
      cis ((2 * Real.pi * (v - (k : Real)) / (2 ^ m : Real)) * (j.val : Real)) =
        (cis θ) ^ j.val := by
    intro j
    rw [cis_pow]
    congr 1
    simp only [θ, δ, N]
    push_cast
    ring
  have hsum :
      (∑ j : Fin (2 ^ m),
        cis ((2 * Real.pi * (v - (k : Real)) / (2 ^ m : Real)) * (j.val : Real))) =
        (cis θ ^ N - 1) / (cis θ - 1) := by
    calc
      (∑ j : Fin (2 ^ m),
          cis ((2 * Real.pi * (v - (k : Real)) / (2 ^ m : Real)) * (j.val : Real)))
        = ∑ j : Fin N, (cis θ) ^ j.val := Finset.sum_congr rfl fun j _ => hterm j
      _ = ∑ j ∈ Finset.range N, (cis θ) ^ j := Fin.sum_univ_eq_sum_range _ N
      _ = (cis θ ^ N - 1) / (cis θ - 1) := geom_sum_eq hcis_ne_one N
  have hnum_ratio :
      ‖(cis θ ^ N - 1) / (cis θ - 1)‖ =
        |Real.sin (Real.pi * δ)| / |Real.sin (Real.pi * (δ / (N : Real)))| := by
    have hneg_num : (cis θ ^ N - 1) = -((1 : Complex) - cis ((N : Real) * θ)) := by
      rw [← cis_pow]; ring
    have hneg_den : (cis θ - 1) = -((1 : Complex) - cis θ) := by ring
    have hratio : (cis θ ^ N - 1) / (cis θ - 1) =
        ((1 : Complex) - cis ((N : Real) * θ)) / ((1 : Complex) - cis θ) := by
      rw [hneg_num, hneg_den, neg_div_neg_eq]
    rw [hratio, norm_div, one_sub_cis_half_angle ((N : Real) * θ), one_sub_cis_half_angle θ]
    simp only [norm_mul, norm_neg, Complex.norm_I, norm_cis, Complex.norm_real, Real.norm_eq_abs,
      one_mul, mul_one, abs_of_pos (show (0 : Real) < 2 by norm_num)]
    have hNθ : ((N : Real) * θ) / 2 = Real.pi * δ := by
      dsimp [θ]
      field_simp [hNne]
    rw [hNθ, hθ2, mul_div_mul_left _ _ (by norm_num : (2 : Real) ≠ 0)]
  have hsin_shift : |Real.sin (Real.pi * δ)| = |Real.sin (Real.pi * v)| := by
    have hδ : Real.pi * δ = Real.pi * v - (k : Real) * Real.pi := by
      dsimp [δ]; ring
    rw [hδ]
    have hpow_neg : ∀ n : Nat, |Real.sin (Real.pi * v - (n : Real) * Real.pi)| =
        |Real.sin (Real.pi * v)| := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have hstep : Real.pi * v - ((n + 1 : Nat) : Real) * Real.pi =
            (Real.pi * v - (n : Real) * Real.pi) - Real.pi := by
          push_cast; ring
        rw [hstep, Real.sin_sub_pi, abs_neg]
        exact ih
    exact hpow_neg k
  rw [hsum, norm_mul, Complex.norm_real, Real.norm_eq_abs, hnum_ratio, hsin_shift]
  have h2m_eq : (2 ^ m : Real) = (N : Real) := by simp [N]
  rw [h2m_eq, abs_inv, abs_of_pos hNpos, abs_div, abs_mul, abs_of_pos hNpos]
  dsimp [δ]
  ring

end

end InductiveFourier
