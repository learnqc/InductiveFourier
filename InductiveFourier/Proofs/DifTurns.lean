import InductiveFourier.Domain.Fourier

/-!
# Proofs for DIF Stage Turn Tracking (`difStep`, `branchOffset`, `difTurns`)
-/

namespace InductiveFourier

/-- **Theorem 1 (Per-branch turn value after `m` DIF stages):**
    For any list of `m` stage choices `bs`, the resulting turn value is
    `(v - k_b) / 2^m`, where `k_b = branchOffset bs`. -/
theorem difTurns_eq (v : ℝ) (bs : List Bool) :
    difTurns v bs = (v - (branchOffset bs : ℝ)) / (2 : ℝ) ^ bs.length := by
  induction bs generalizing v with
  | nil =>
    simp [difTurns, branchOffset]
  | cons b bs ih =>
    simp only [difTurns, branchOffset, List.length_cons]
    rw [ih (difStep v b)]
    cases b <;> simp [difStep] <;> ring

/-- **Helper lemma:** Sum of the first `M` natural numbers in `ℝ` is `M * (M - 1) / 2`. -/
theorem sum_range_nat_real (M : Nat) :
    (∑ k ∈ Finset.range M, (k : ℝ)) = (M : ℝ) * ((M : ℝ) - 1) / 2 := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- **Theorem 2 (Total turn value across all `2^m` branches after `m` stages):**
    Summing `(v - k) / 2^m` over all `k ∈ {0, …, 2^m - 1}` yields `v - (2^m - 1) / 2`. -/
theorem sum_difTurns_eq (v : ℝ) (m : Nat) :
    (∑ k ∈ Finset.range (2 ^ m), (v - (k : ℝ)) / (2 : ℝ) ^ m)
      = v - ((2 : ℝ) ^ m - 1) / 2 := by
  have hpow : (2 : ℝ) ^ m ≠ 0 := by positivity
  rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, sum_range_nat_real]
  push_cast
  field_simp [hpow]

/-- **Theorem 2 (Alternative inductive proof directly on `m`):**
    Splits `Finset.range (2^(m+1))` into its lower half `k` and upper half `2^m + k`:
    pairing `(v - k) / 2^(m+1)` with `(v - (2^m + k)) / 2^(m+1)` yields
    `(v - k) / 2^m - 1 / 2`, reducing the total turn sum by `2^m / 2`. -/
theorem sum_difTurns_eq_inductive (v : ℝ) (m : Nat) :
    (∑ k ∈ Finset.range (2 ^ m), (v - (k : ℝ)) / (2 : ℝ) ^ m)
      = v - ((2 : ℝ) ^ m - 1) / 2 := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have hcard : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ]; ring
    rw [hcard, Finset.sum_range_add, ← Finset.sum_add_distrib]
    have hterm :
        ∀ k : Nat,
          (v - (k : ℝ)) / (2 : ℝ) ^ (m + 1) + (v - ((2 ^ m + k : Nat) : ℝ)) / (2 : ℝ) ^ (m + 1)
            = (v - (k : ℝ)) / (2 : ℝ) ^ m - 1 / 2 := by
      intro k
      push_cast
      have hpow : (2 : ℝ) ^ m ≠ 0 := by positivity
      rw [pow_succ]
      field_simp [hpow]
      ring
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, ih, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    rw [pow_succ]
    ring

/-! ### `StageParity` Path & `PathFrame` Invariants -/

/-- **Core invariant:** `difTurnsParity v ps` matches `(v - parityOffset ps) / 2^m`. -/
theorem difTurnsParity_eq (v : ℝ) (ps : List StageParity) :
    difTurnsParity v ps = (v - (parityOffset ps : ℝ)) / (2 : ℝ) ^ ps.length := by
  induction ps generalizing v with
  | nil =>
    simp [difTurnsParity, parityOffset]
  | cons p ps ih =>
    simp only [difTurnsParity, parityOffset, List.length_cons]
    rw [ih (stepPosParity v p)]
    cases p <;> simp [stepPosParity, stepPos, StageParity.bit] <;> ring

/-- Appending a parity choice `p` at the end of an LSB-first path
    places `p.bit` at weight `2^ps.length`. -/
theorem parityOffset_append_singleton (ps : List StageParity) (p : StageParity) :
    parityOffset (ps ++ [p]) = parityOffset ps + p.bit * 2 ^ ps.length := by
  induction ps with
  | nil =>
    simp [parityOffset]
  | cons q qs ih =>
    simp only [List.cons_append, parityOffset, List.length_cons, ih]
    ring

/-- **PathFrame invariant:** If a frame satisfies `f.pos = (v - parityOffset f.path) / 2^m`,
    then peeling one more stage `p` preserves the invariant at stage `m + 1`. -/
theorem peelFrame_pos_eq {m : Nat} (v : ℝ) (f : PathFrame m) (p : StageParity)
    (hf : f.pos = (v - (parityOffset f.path : ℝ)) / (2 : ℝ) ^ m) :
    (peelFrame f p).pos = (v - (parityOffset (peelFrame f p).path : ℝ)) / (2 : ℝ) ^ (m + 1) := by
  simp only [peelFrame, stepPosParity, stepPos, parityOffset_append_singleton, f.hlen]
  rw [hf]
  push_cast
  have hpow : (2 : ℝ) ^ m ≠ 0 := by positivity
  rw [pow_succ]
  field_simp [hpow]
  ring

/-- **Frame-to-turn bridge:** `peelFrame` keeps `f.pos` synchronized with `difTurnsParity`. -/
theorem peelFrame_eq_difTurns {m : Nat} (v : ℝ) (f : PathFrame m) (p : StageParity)
    (hf : f.pos = (v - (parityOffset f.path : ℝ)) / (2 : ℝ) ^ m) :
    (peelFrame f p).pos = difTurnsParity v (peelFrame f p).path := by
  rw [peelFrame_pos_eq v f p hf, difTurnsParity_eq]
  simp [peelFrame, f.hlen]

/-- **Frame-level total turn sum (`LineFrame`):** If a family of `LineFrame m` states
    realizes every offset `k < 2^m` with `pos = (v - k) / 2^m`, their `pos` values
    sum to `v - (2^m - 1) / 2`. -/
theorem sum_frame_pos_eq (v : ℝ) (m : Nat)
    (frames : Fin (2 ^ m) → LineFrame m)
    (hpos : ∀ k : Fin (2 ^ m), (frames k).pos = (v - (k.val : ℝ)) / (2 : ℝ) ^ m) :
    (∑ k : Fin (2 ^ m), (frames k).pos) = v - ((2 : ℝ) ^ m - 1) / 2 := by
  simp_rw [hpos]
  rw [Fin.sum_univ_eq_sum_range (fun k : Nat => (v - (k : ℝ)) / (2 : ℝ) ^ m) (2 ^ m)]
  exact sum_difTurns_eq v m

/-- **Frame-level total turn sum (`PathFrame`):** Same total turn sum for a family of
    `PathFrame m` states. -/
theorem sum_pathFrame_pos_eq (v : ℝ) (m : Nat)
    (frames : Fin (2 ^ m) → PathFrame m)
    (hpos : ∀ k : Fin (2 ^ m), (frames k).pos = (v - (k.val : ℝ)) / (2 : ℝ) ^ m) :
    (∑ k : Fin (2 ^ m), (frames k).pos) = v - ((2 : ℝ) ^ m - 1) / 2 := by
  simp_rw [hpos]
  rw [Fin.sum_univ_eq_sum_range (fun k : Nat => (v - (k : ℝ)) / (2 : ℝ) ^ m) (2 ^ m)]
  exact sum_difTurns_eq v m

section TraceF13_4

/-- Trace of `v = 13` (`1101_2`) across `m = 4` DIF peeling stages.
    At each stage, we pick `.odd` when the integer part is odd and `.even` when even:
    - Stage 0: `pos = 13`     (odd  → peel `.odd`)
    - Stage 1: `pos = 6`      (even → peel `.even`)
    - Stage 2: `pos = 3`      (odd  → peel `.odd`)
    - Stage 3: `pos = 1`      (odd  → peel `.odd`)
    - Stage 4: `pos = 0`      (exact match, `parityOffset = 13`) -/
noncomputable def f13_stage0 : PathFrame 0 := initFrame 13
noncomputable def f13_stage1 : PathFrame 1 := peelFrame f13_stage0 .odd
noncomputable def f13_stage2 : PathFrame 2 := peelFrame f13_stage1 .even
noncomputable def f13_stage3 : PathFrame 3 := peelFrame f13_stage2 .odd
noncomputable def f13_stage4 : PathFrame 4 := peelFrame f13_stage3 .odd

/-- Step-by-step verification of `pos` and `path` at each stage. -/
example : f13_stage0.pos = 13 := rfl
example : f13_stage1.pos = 6  := by norm_num [f13_stage1, f13_stage0, peelFrame, initFrame, stepPosParity, stepPos, StageParity.bit]
example : f13_stage2.pos = 3  := by norm_num [f13_stage2, f13_stage1, f13_stage0, peelFrame, initFrame, stepPosParity, stepPos, StageParity.bit]
example : f13_stage3.pos = 1  := by norm_num [f13_stage3, f13_stage2, f13_stage1, f13_stage0, peelFrame, initFrame, stepPosParity, stepPos, StageParity.bit]
example : f13_stage4.pos = 0  := by norm_num [f13_stage4, f13_stage3, f13_stage2, f13_stage1, f13_stage0, peelFrame, initFrame, stepPosParity, stepPos, StageParity.bit]

/-- The accumulated LSB-first path is `[.odd, .even, .odd, .odd]`,
    whose `parityOffset` equals `13` (`1 + 0*2 + 1*4 + 1*8`). -/
example : f13_stage4.path = [.odd, .even, .odd, .odd] := rfl
example : parityOffset f13_stage4.path = 13 := rfl

/-- Checking the `PathFrame` invariant directly at stage 4:
    `f13_stage4.pos = (13 - parityOffset f13_stage4.path) / 2^4 = 0`. -/
example : f13_stage4.pos = (13 - (parityOffset f13_stage4.path : ℝ)) / (2 : ℝ) ^ 4 := by
  have h0 : f13_stage0.pos = (13 - (parityOffset f13_stage0.path : ℝ)) / (2 : ℝ) ^ 0 := by
    simp [f13_stage0, initFrame, parityOffset]
  have h1 := peelFrame_pos_eq 13 f13_stage0 .odd  h0
  have h2 := peelFrame_pos_eq 13 f13_stage1 .even h1
  have h3 := peelFrame_pos_eq 13 f13_stage2 .odd  h2
  exact      peelFrame_pos_eq 13 f13_stage3 .odd  h3

/-- Bridge check: `f13_stage4.pos` matches `difTurnsParity 13 f13_stage4.path`. -/
example : f13_stage4.pos = difTurnsParity 13 f13_stage4.path := by
  have h0 : f13_stage0.pos = (13 - (parityOffset f13_stage0.path : ℝ)) / (2 : ℝ) ^ 0 := by
    simp [f13_stage0, initFrame, parityOffset]
  have h1 := peelFrame_pos_eq 13 f13_stage0 .odd  h0
  have h2 := peelFrame_pos_eq 13 f13_stage1 .even h1
  have h3 := peelFrame_pos_eq 13 f13_stage2 .odd  h2
  exact peelFrame_eq_difTurns 13 f13_stage3 .odd h3

end TraceF13_4

section TraceF13_3_4

/-- Trace of the non-integer frequency `v = 13.3` across `m = 4` DIF peeling stages,
    following the nearest integer path `13 = 1101_2` (LSB-first: `.odd, .even, .odd, .odd`).
    The fractional mismatch `δ = 0.3` simply halves at every stage:
    - Stage 0: `pos = 13.3`       (integer part 13, odd  → peel `.odd`)
    - Stage 1: `pos = 6.15`       (integer part 6,  even → peel `.even`)
    - Stage 2: `pos = 3.075`      (integer part 3,  odd  → peel `.odd`)
    - Stage 3: `pos = 1.0375`     (integer part 1,  odd  → peel `.odd`)
    - Stage 4: `pos = 0.01875`    (remainder `0.3 / 16` at `parityOffset = 13`) -/
noncomputable def f133_stage0 : PathFrame 0 := initFrame (133 / 10 : ℝ)
noncomputable def f133_stage1 : PathFrame 1 := peelFrame f133_stage0 .odd
noncomputable def f133_stage2 : PathFrame 2 := peelFrame f133_stage1 .even
noncomputable def f133_stage3 : PathFrame 3 := peelFrame f133_stage2 .odd
noncomputable def f133_stage4 : PathFrame 4 := peelFrame f133_stage3 .odd

/-- Step-by-step verification of `pos` at each stage (exact rationals in `ℝ`). -/
example : f133_stage0.pos = 133 / 10 := rfl
example : f133_stage1.pos = 123 / 20 := by
  norm_num [f133_stage1, f133_stage0, peelFrame, initFrame, stepPosParity, stepPos, StageParity.bit]
example : f133_stage2.pos = 123 / 40 := by
  norm_num [f133_stage2, f133_stage1, f133_stage0, peelFrame, initFrame, stepPosParity, stepPos, StageParity.bit]
example : f133_stage3.pos = 83 / 80 := by
  norm_num [f133_stage3, f133_stage2, f133_stage1, f133_stage0, peelFrame, initFrame, stepPosParity, stepPos, StageParity.bit]
example : f133_stage4.pos = 3 / 160 := by
  norm_num [f133_stage4, f133_stage3, f133_stage2, f133_stage1, f133_stage0, peelFrame, initFrame, stepPosParity, stepPos, StageParity.bit]

/-- Checking that `3 / 160` equals the scaled fractional mismatch `0.3 / 2^4 = 0.01875`. -/
example : f133_stage4.pos = (3 / 10 : ℝ) / (2 : ℝ) ^ 4 := by
  norm_num [f133_stage4, f133_stage3, f133_stage2, f133_stage1, f133_stage0, peelFrame, initFrame, stepPosParity, stepPos, StageParity.bit]

/-- The accumulated path and `parityOffset` match the integer trace `k_b = 13`. -/
example : f133_stage4.path = [.odd, .even, .odd, .odd] := rfl
example : parityOffset f133_stage4.path = 13 := rfl

/-- Checking the `PathFrame` invariant directly at stage 4:
    `f133_stage4.pos = (13.3 - 13) / 2^4 = 0.3 / 16`. -/
example : f133_stage4.pos = ((133 / 10 : ℝ) - (parityOffset f133_stage4.path : ℝ)) / (2 : ℝ) ^ 4 := by
  have h0 : f133_stage0.pos = ((133 / 10 : ℝ) - (parityOffset f133_stage0.path : ℝ)) / (2 : ℝ) ^ 0 := by
    simp [f133_stage0, initFrame, parityOffset]
  have h1 := peelFrame_pos_eq (133 / 10 : ℝ) f133_stage0 .odd  h0
  have h2 := peelFrame_pos_eq (133 / 10 : ℝ) f133_stage1 .even h1
  have h3 := peelFrame_pos_eq (133 / 10 : ℝ) f133_stage2 .odd  h2
  exact      peelFrame_pos_eq (133 / 10 : ℝ) f133_stage3 .odd  h3

/-- Bridge check: `f133_stage4.pos` matches `difTurnsParity 13.3 f133_stage4.path`. -/
example : f133_stage4.pos = difTurnsParity (133 / 10 : ℝ) f133_stage4.path := by
  have h0 : f133_stage0.pos = ((133 / 10 : ℝ) - (parityOffset f133_stage0.path : ℝ)) / (2 : ℝ) ^ 0 := by
    simp [f133_stage0, initFrame, parityOffset]
  have h1 := peelFrame_pos_eq (133 / 10 : ℝ) f133_stage0 .odd  h0
  have h2 := peelFrame_pos_eq (133 / 10 : ℝ) f133_stage1 .even h1
  have h3 := peelFrame_pos_eq (133 / 10 : ℝ) f133_stage2 .odd  h2
  exact peelFrame_eq_difTurns (133 / 10 : ℝ) f133_stage3 .odd h3

end TraceF13_3_4

/-! ### `parityPath` & General `v = k + δ` Peeling Theorem -/

@[simp]
theorem parityPath_length (m k : Nat) : (parityPath m k).length = m := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih => simp [parityPath, ih]

/-- **Path-offset roundtrip:** For any `k < 2^m`, taking `parityOffset` of `k`'s
    `m`-bit parity path recovers `k` exactly. -/
theorem parityOffset_parityPath (m k : Nat) (hk : k < 2 ^ m) :
    parityOffset (parityPath m k) = k := by
  induction m generalizing k with
  | zero =>
    have : k = 0 := by omega
    simp [parityPath, parityOffset, this]
  | succ m ih =>
    have hdiv : k / 2 < 2 ^ m := by
      rw [Nat.pow_succ] at hk
      omega
    simp only [parityPath, parityOffset, ih (k / 2) hdiv]
    by_cases hpar : k % 2 = 0
    · simp [hpar, StageParity.bit]
      omega
    · simp [hpar, StageParity.bit]
      omega

/-- **Main theorem (`v = k + δ`):** Peeling `v = k + δ` along `k`'s `m`-bit parity path
    (for `k < 2^m`) always ends at `δ / 2^m`. -/
theorem difTurnsParity_nat_add_delta (m k : Nat) (δ : ℝ) (hk : k < 2 ^ m) :
    difTurnsParity ((k : ℝ) + δ) (parityPath m k) = δ / (2 : ℝ) ^ m := by
  rw [difTurnsParity_eq, parityPath_length, parityOffset_parityPath m k hk]
  ring

/-- **PathFrame corollary:** Starting from `initFrame (k + δ)` and peeling through
    `parityPath m k` produces a `PathFrame m` with `pos = δ / 2^m`. -/
theorem foldl_peelFrame_nat_add_delta (m k : Nat) (δ : ℝ) (hk : k < 2 ^ m)
    (f : PathFrame m)
    (hpath : f.path = parityPath m k)
    (hf : f.pos = (((k : ℝ) + δ) - (parityOffset f.path : ℝ)) / (2 : ℝ) ^ m) :
    f.pos = δ / (2 : ℝ) ^ m := by
  rw [hf, hpath, parityOffset_parityPath m k hk]
  ring

/-! ### Stage Weights & Energy Conservation Across `2^m` Branches -/

/-- Single-stage energy conservation: the squared weights of the two branches sum to `1`. -/
theorem stageWeight_sq_sum (u : ℝ) :
    (stageWeight u .even) ^ 2 + (stageWeight u .odd) ^ 2 = 1 := by
  simp [stageWeight]

/-- Unfolding `weightProd` on `parityPath (m + 1) k`. -/
theorem weightProd_parityPath_succ (m k : Nat) (v : ℝ) :
    weightProd v (parityPath (m + 1) k) =
      stageWeight v (if k % 2 = 0 then .even else .odd) *
      weightProd (stepPosParity v (if k % 2 = 0 then .even else .odd)) (parityPath m (k / 2)) := by
  simp [parityPath, weightProd]

private lemma sum_range_two_mul (M : Nat) (f : Nat → ℝ) :
    (∑ k ∈ Finset.range (2 * M), f k) =
      (∑ j ∈ Finset.range M, f (2 * j)) + (∑ j ∈ Finset.range M, f (2 * j + 1)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 2 * (M + 1) = (2 * M + 1) + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ, ih,
        Finset.sum_range_succ, Finset.sum_range_succ]
    ring

/-- **Energy conservation across all `2^m` branches:**
    Summing `(weightProd v (parityPath m k))^2` over all `k ∈ {0, …, 2^m - 1}` yields `1`. -/
theorem sum_sq_weightProd_parityPath (m : Nat) (v : ℝ) :
    (∑ k ∈ Finset.range (2 ^ m), (weightProd v (parityPath m k)) ^ 2) = 1 := by
  induction m generalizing v with
  | zero =>
    simp [parityPath, weightProd]
  | succ m ih =>
    have hcard : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
    rw [hcard, sum_range_two_mul]
    have heven :
        ∀ j : Nat,
          (weightProd v (parityPath (m + 1) (2 * j))) ^ 2 =
            (stageWeight v .even) ^ 2 * (weightProd (stepPosParity v .even) (parityPath m j)) ^ 2 := by
      intro j
      simp [weightProd_parityPath_succ, mul_pow]
    have hodd :
        ∀ j : Nat,
          (weightProd v (parityPath (m + 1) (2 * j + 1))) ^ 2 =
            (stageWeight v .odd) ^ 2 * (weightProd (stepPosParity v .odd) (parityPath m j)) ^ 2 := by
      intro j
      have hmod : (2 * j + 1) % 2 ≠ 0 := by omega
      have hdiv : (2 * j + 1) / 2 = j := by omega
      simp [weightProd_parityPath_succ, hdiv, mul_pow]
    simp_rw [heven, hodd]
    rw [← Finset.mul_sum, ← Finset.mul_sum, ih (stepPosParity v .even), ih (stepPosParity v .odd)]
    simpa [mul_one] using stageWeight_sq_sum v

/-! ### Closed-Form Accumulated Phase (`difPhase`) -/

/-- Verify that `stepPhase` matches the exact `phase` field of `difStage`. -/
theorem difStage_phase_eq_stepPhase (g : GeomSignal) :
    (difStage g).1.phase = stepPhase g.s g.phase g.v .even ∧
    (difStage g).2.phase = stepPhase g.s g.phase g.v .odd := by
  constructor <;> simp [difStage, stepPhase, StageParity.bit] <;> ring

/-- **Main Theorem (Closed-form `phase_m`):**
    After applying `m = ps.length` DIF stages along any LSB-first parity path `ps`,
    the accumulated global phase equals:
    `phase + s * π * (v - difTurnsParity v ps - bitSum ps)`
    where `difTurnsParity v ps = (v - parityOffset ps) / 2^m`. -/
theorem difPhase_eq_closed_form (s phase v : ℝ) (ps : List StageParity) :
    difPhase s phase v ps =
      phase + s * Real.pi * (v - difTurnsParity v ps - (bitSum ps : ℝ)) := by
  induction ps generalizing phase v with
  | nil =>
    simp [difPhase, difTurnsParity, bitSum]
  | cons p ps ih =>
    simp only [difPhase, difTurnsParity, bitSum]
    rw [ih (stepPhase s phase v p) (stepPosParity v p)]
    simp only [stepPhase, stepPosParity, stepPos]
    push_cast
    ring

/-- **Expanded Corollary (Explicit `k_b` and `2^m`):**
    Rewrites `difTurnsParity v ps` into `(v - parityOffset ps) / 2^ps.length`. -/
theorem difPhase_eq_offset_form (s phase v : ℝ) (ps : List StageParity) :
    difPhase s phase v ps =
      phase + s * Real.pi *
        (v - (v - (parityOffset ps : ℝ)) / (2 : ℝ) ^ ps.length - (bitSum ps : ℝ)) := by
  rw [difPhase_eq_closed_form, difTurnsParity_eq]

/-! ### `LatticeSignal` Properties -/

namespace LatticeSignal

/-- `shiftPos` adds `Δ` to every coordinate. -/
theorem shiftPos_pos (s : LatticeSignal) (Δ : ℝ) (k : ℕ) :
    (s.shiftPos Δ).pos k = s.pos k + Δ := rfl

/-- `shiftPos` preserves every weight. -/
theorem shiftPos_weight (s : LatticeSignal) (Δ : ℝ) (k : ℕ) :
    (s.shiftPos Δ).weight k = s.weight k := rfl

end LatticeSignal

end InductiveFourier
