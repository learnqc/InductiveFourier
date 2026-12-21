/-!
# Signal Domain

Polymorphic signal splitting and concatenation for power-of-two lengths `2 ^ n`.
Shared by both the executable `Float` implementation and the exact `Complex` model.
Zero Mathlib or proof code.
-/

namespace InductiveFourier

/-- Generic split of a length-`2 * N` signal into left and right halves. -/
def split {α : Type _} {N : Nat} (x : Fin (2 * N) → α) :
    (Fin N → α) × (Fin N → α) :=
  (fun j => x ⟨j.val, by have := j.isLt; omega⟩,
   fun j => x ⟨j.val + N, by have := j.isLt; omega⟩)

/-- Split a length-`2^(n+1)` signal into its left and right halves of length `2^n`. -/
def halves {α : Type _} {n : Nat} (x : Fin (2 ^ (n + 1)) → α) :
    (Fin (2 ^ n) → α) × (Fin (2 ^ n) → α) :=
  (fun j => x ⟨j.val, by have := j.isLt; have := Nat.pow_succ 2 n; omega⟩,
   fun j => x ⟨j.val + 2 ^ n, by have := j.isLt; have := Nat.pow_succ 2 n; omega⟩)

/-- Concatenate two length-`2^n` halves into a length-`2^(n+1)` signal. -/
def concat {α : Type _} {n : Nat} (a b : Fin (2 ^ n) → α) : Fin (2 ^ (n + 1)) → α :=
  fun i =>
    if h : i.val < 2 ^ n then
      a ⟨i.val, h⟩
    else
      b ⟨i.val - 2 ^ n, by have := i.isLt; have := Nat.pow_succ 2 n; omega⟩

end InductiveFourier
