/-!
# Binary Domain

Pure functional binary construction/deconstruction of natural numbers, bit paths,
bit reversal, and leaf-to-root parity choices. Zero Mathlib or proof code.
-/

namespace InductiveFourier

/-- One deconstruction step: `k ↦ (q, r)` with `k = 2 * q + r`. -/
def decomp (k : Nat) : Nat × Fin 2 :=
  (k / 2, ⟨k % 2, Nat.mod_lt _ (by decide)⟩)

/-- One construction step: `(q, r) ↦ 2 * q + r`. -/
def recomp (q : Nat) (r : Fin 2) : Nat :=
  2 * q + r.val

/-- Length-`n`, LSB-first binary path of `k`. -/
def bits : Nat → Nat → List (Fin 2)
  | 0, _ => []
  | n + 1, k => (decomp k).2 :: bits n (decomp k).1

/-- Rebuild a natural number from an LSB-first bit path. -/
def ofBits : List (Fin 2) → Nat
  | [] => 0
  | r :: rs => recomp (ofBits rs) r

/-- Bit reversal of the low `n` bits of `k`: LSB first in, MSB first out. -/
def bitrev : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, k => k % 2 * 2 ^ n + bitrev n (k / 2)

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

/-- Recorded path from leaf `(n, k)` up to root `(0, 0)`, LSB-first (leaf to root). -/
def peelChoices : Nat → Nat → List HalfChoice
  | 0, _ => []
  | n + 1, k =>
    let q := k / 2
    let r : Fin 2 := ⟨k % 2, Nat.mod_lt _ (by decide)⟩
    halfChoiceOfRemainder r :: peelChoices n q

/-- Reconstruct `k` (mod `2^n`) from a list of leaf-to-root parity choices. -/
def rebuildFromChoices : List HalfChoice → Nat
  | [] => 0
  | c :: cs => (remainderOfHalfChoice c).val + 2 * rebuildFromChoices cs

/-- Bit-reversed integer offset `k_b` accumulated over `m` DIF stage choices
    (LSB-first: the first element of the list is the `2^0` bit). -/
def branchOffset : List Bool → Nat
  | []      => 0
  | b :: bs => (if b then 1 else 0) + 2 * branchOffset bs

end InductiveFourier
