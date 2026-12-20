import InductiveFourier.Butterfly

namespace InductiveFourier

/-- Which half survives a single decomposition step (`r = 0` keeps left, `r = 1` keeps right). -/
inductive HalfChoice : Type
  | left   -- `r = 0`: `(F, 0)`
  | right  -- `r = 1`: `(0, F)`
  deriving DecidableEq, Repr

def halfChoiceOfRemainder (r : Fin 2) : HalfChoice :=
  if r.val = 0 then HalfChoice.left else HalfChoice.right

def remainderOfHalfChoice : HalfChoice → Fin 2
  | HalfChoice.left  => ⟨0, by decide⟩
  | HalfChoice.right => ⟨1, by decide⟩

/-- One step of leaf-to-root peeling: returns `(quotient, choice)` and the zero-filled halves. -/
noncomputable def peelStep (n k : Nat) (c : Real) :
    Nat × HalfChoice × ((Fin (2 ^ n) → Complex) × (Fin (2 ^ n) → Complex)) :=
  let q := k / 2
  let r : Fin 2 := ⟨k % 2, Nat.mod_lt _ (by omega)⟩
  let choice := halfChoiceOfRemainder r
  let (outL, outR) := butterflyStage n c (F (n + 1) k)
  let masked :=
    match choice with
    | HalfChoice.left  => (outL, fun _ => (0 : Complex))
    | HalfChoice.right => (fun _ => (0 : Complex), outR)
  (q, choice, masked)

/-- Recorded path from leaf `(n, k)` up to root `(0, 0)`, LSB-first (leaf to root). -/
def peelChoices : (n : Nat) → Nat → List HalfChoice
  | 0, _ => []
  | n + 1, k =>
    let q := k / 2
    let r : Fin 2 := ⟨k % 2, Nat.mod_lt _ (by omega)⟩
    halfChoiceOfRemainder r :: peelChoices n q

/-- Reconstruct `k` (mod `2^n`) from a list of leaf-to-root parity choices. -/
def rebuildFromChoices : List HalfChoice → Nat
  | [] => 0
  | c :: cs => (remainderOfHalfChoice c).val + 2 * rebuildFromChoices cs

lemma remainderOf_halfChoiceOfRemainder (r : Fin 2) :
    remainderOfHalfChoice (halfChoiceOfRemainder r) = r := by
  fin_cases r <;> rfl

lemma peelChoices_length (n k : Nat) :
    (peelChoices n k).length = n := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => simp [peelChoices, ih]

/-- Recursive decomposition theorem: peeling `F (n + 1) (2 * q + r)` records `r`'s half-choice
and hands `F n q` up toward the root (up to the stage scalar `2 * c`). -/
lemma peelStep_even (n q : Nat) (c : Real) :
    let (q', choice, masked) := peelStep n (2 * q) c
    q' = q ∧
    choice = HalfChoice.left ∧
    masked.1 = (fun j => ((2 * c : Real) : Complex) * F n q j) ∧
    masked.2 = (fun _ => 0) := by
  have hdiv : (2 * q) / 2 = q := by omega
  have hmod : (2 * q) % 2 = 0 := by omega
  simp [peelStep, hdiv, hmod, halfChoiceOfRemainder, butterfly_even]

lemma peelStep_odd (n q : Nat) (c : Real) :
    let (q', choice, masked) := peelStep n (2 * q + 1) c
    q' = q ∧
    choice = HalfChoice.right ∧
    masked.1 = (fun _ => 0) ∧
    masked.2 = (fun j => ((2 * c : Real) : Complex) * F n q j) := by
  have hdiv : (2 * q + 1) / 2 = q := by omega
  have hmod : (2 * q + 1) % 2 = 1 := by omega
  simp [peelStep, hdiv, hmod, halfChoiceOfRemainder, butterfly_odd]

/-- Round-trip: rebuilding from `peelChoices n k` recovers `k % 2^n`. -/
lemma rebuild_peelChoices (n k : Nat) :
    rebuildFromChoices (peelChoices n k) = k % 2 ^ n := by
  induction n generalizing k with
  | zero =>
    simp [peelChoices, rebuildFromChoices]
    omega
  | succ n ih =>
    simp only [peelChoices, rebuildFromChoices]
    rw [remainderOf_halfChoiceOfRemainder, ih (k / 2), pow_succ']
    dsimp only
    have hlt : k % 2 + 2 * (k / 2 % 2 ^ n) < 2 * 2 ^ n := by
      have := Nat.mod_lt (k / 2) (Nat.two_pow_pos n)
      omega
    have heq : k = (2 * 2 ^ n) * (k / 2 / 2 ^ n) + (k % 2 + 2 * (k / 2 % 2 ^ n)) := by
      have h1 := Nat.div_add_mod k 2
      have h2 := Nat.div_add_mod (k / 2) (2 ^ n)
      linarith
    conv_rhs => rw [heq]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

/-- Unified single-stage peeling theorem:
for any `q : Nat`, `r : Fin 2`, and scalar `c : Real`, peeling `F (n + 1) (2 * q + r.val)`:
1. Hands the quotient `q` and parent basis `F n q` (scaled by `2 * c`) upward.
2. Records `halfChoiceOfRemainder r` (`left` for `r = 0`, `right` for `r = 1`).
3. Zeroes out the opposite half (`masked.2 = 0` when `r = 0`, `masked.1 = 0` when `r = 1`). -/
lemma peelStep_zeroes_opposite_and_passes_up (n q : Nat) (r : Fin 2) (c : Real) :
    let (q', choice, masked) := peelStep n (2 * q + r.val) c
    q' = q ∧
    choice = halfChoiceOfRemainder r ∧
    (if r.val = 0 then
       masked.1 = (fun j => ((2 * c : Real) : Complex) * F n q j) ∧
       masked.2 = (fun _ => 0)
     else
       masked.1 = (fun _ => 0) ∧
       masked.2 = (fun j => ((2 * c : Real) : Complex) * F n q j)) := by
  fin_cases r
  · -- r = 0 (even): left half keeps `F n q`, right half is zeroed
    have h0 := peelStep_even n q c
    simpa [halfChoiceOfRemainder] using h0
  · -- r = 1 (odd): left half is zeroed, right half keeps `F n q`
    have h1 := peelStep_odd n q c
    simpa [halfChoiceOfRemainder] using h1

/-- Averaged specialization (`c = 1 / 2`): passes `F n q` upward with exact coefficient `1`. -/
lemma peelStep_avg (n q : Nat) (r : Fin 2) :
    let (q', choice, masked) := peelStep n (2 * q + r.val) (1 / 2)
    q' = q ∧
    choice = halfChoiceOfRemainder r ∧
    (if r.val = 0 then
       masked.1 = F n q ∧ masked.2 = (fun _ => 0)
     else
       masked.1 = (fun _ => 0) ∧ masked.2 = F n q) := by
  have h := peelStep_zeroes_opposite_and_passes_up n q r (1 / 2)
  have hscale : (fun j => (((2 * (1 / 2 : Real)) : Real) : Complex) * F n q j) = F n q := by
    ext j
    norm_num
  simpa [hscale] using h

end InductiveFourier
