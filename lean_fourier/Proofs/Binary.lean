import Mathlib
import InductiveFourier.Domain.Binary
import InductiveFourier.Domain.Signal

/-!
# Proofs for Binary & Signal Domains
-/

namespace InductiveFourier

theorem recomp_decomp (k : Nat) : recomp (decomp k).1 (decomp k).2 = k := by
  simp only [recomp, decomp]; omega

theorem decomp_recomp (q : Nat) (r : Fin 2) : decomp (recomp q r) = (q, r) := by
  have := r.isLt
  refine Prod.ext ?_ (Fin.ext ?_) <;> simp only [decomp, recomp] <;> omega

theorem bits_length (n k : Nat) : (bits n k).length = n := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => simp [bits, ih]

theorem ofBits_bits (n k : Nat) (hk : k < 2 ^ n) : ofBits (bits n k) = k := by
  induction n generalizing k with
  | zero => simp at hk; subst hk; rfl
  | succ n ih =>
    rw [pow_succ] at hk
    simp only [bits, ofBits]
    rw [ih _ (by simp only [decomp]; omega)]
    exact recomp_decomp k

lemma bitrev_lt (n k : Nat) : bitrev n k < 2 ^ n := by
  induction n generalizing k with
  | zero => simp [bitrev]
  | succ n ih =>
    rw [bitrev, pow_succ]
    have := ih (k / 2)
    rcases Nat.mod_two_eq_zero_or_one k with h | h <;> rw [h] <;> omega

lemma bitrev_injective (n : Nat) {k k' : Nat} (hk : k < 2 ^ n) (hk' : k' < 2 ^ n)
    (h : bitrev n k = bitrev n k') : k = k' := by
  induction n generalizing k k' with
  | zero => simp at hk hk'; omega
  | succ n ih =>
    rw [pow_succ] at hk hk'
    simp only [bitrev] at h
    have h1 := bitrev_lt n (k / 2)
    have h2 := bitrev_lt n (k' / 2)
    have hr : k % 2 = k' % 2 := by
      rcases Nat.mod_two_eq_zero_or_one k with a | a <;>
        rcases Nat.mod_two_eq_zero_or_one k' with b | b <;> rw [a, b] at h <;> omega
    have hq : k / 2 = k' / 2 := ih (by omega) (by omega) (by rw [hr] at h; omega)
    omega

lemma two_pow_succ' (n : Nat) : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by
  rw [pow_succ]; ring

lemma halves_concat {α : Type _} {n : Nat} (a b : Fin (2 ^ n) → α) :
    halves (concat a b) = (a, b) := by
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
  · simp [halves, concat]
  · simp [halves, concat]

lemma concat_halves {α : Type _} {n : Nat} (x : Fin (2 ^ (n + 1)) → α) :
    concat (halves x).1 (halves x).2 = x := by
  funext i
  unfold concat halves
  split
  · rfl
  · exact congrArg x (Fin.ext (by dsimp only; omega))

lemma split_eq_halves {α : Type _} {n : Nat} (x : Fin (2 ^ (n + 1)) → α) :
    split (fun i : Fin (2 * 2 ^ n) => x (Fin.cast (by ring) i)) = halves x := rfl

lemma remainderOf_halfChoiceOfRemainder (r : Fin 2) :
    remainderOfHalfChoice (halfChoiceOfRemainder r) = r := by
  fin_cases r <;> rfl

lemma peelChoices_length (n k : Nat) :
    (peelChoices n k).length = n := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => simp [peelChoices, ih]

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

end InductiveFourier
