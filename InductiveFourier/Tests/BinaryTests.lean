import InductiveFourier.Domain.Binary
import InductiveFourier.Domain.Signal

/-!
# Compile-time Unit Tests for Binary & Signal Domains

Uses `#guard` so every check is evaluated by the Lean compiler at build time.
-/

namespace InductiveFourier.Tests

-- `decomp` / `recomp` round trips
#guard decomp 0 == (0, ⟨0, by decide⟩)
#guard decomp 13 == (6, ⟨1, by decide⟩)
#guard recomp (decomp 13).1 (decomp 13).2 == 13
#guard (List.range 64).all fun k => recomp (decomp k).1 (decomp k).2 == k

-- `bits` / `ofBits` round trips
#guard (bits 4 13).map Fin.val == [1, 0, 1, 1]
#guard ofBits (bits 4 13) == 13
#guard (List.range 16).all fun k => ofBits (bits 4 k) == k

-- `bitrev` (e.g., 4-bit reversal of 13 = 0b1101 is 11 = 0b1011)
#guard bitrev 4 13 == 11
#guard bitrev 4 11 == 13
#guard (List.range 16).all fun k => bitrev 4 (bitrev 4 k) == k
#guard (List.range 8).all fun k => bitrev 3 k < 8

-- `peelChoices` / `rebuildFromChoices`
#guard peelChoices 4 13 == [.right, .left, .right, .right]
#guard rebuildFromChoices (peelChoices 4 13) == 13
#guard (List.range 32).all fun k => rebuildFromChoices (peelChoices 4 k) == k % 16

-- `branchOffset` (LSB-first Bool list)
#guard branchOffset [] == 0
#guard branchOffset [true, false, true, true] == 13

-- `halves` / `concat` round trip on a concrete length-8 signal
private def sampleSig : Fin 8 → Nat := fun i => i.val * 10 + 1
#guard (List.finRange 4).all fun j => (halves (n := 2) sampleSig).1 j == sampleSig ⟨j.val, by omega⟩
#guard (List.finRange 4).all fun j => (halves (n := 2) sampleSig).2 j == sampleSig ⟨j.val + 4, by omega⟩
#guard (List.finRange 8).all fun i =>
  concat (n := 2) (halves (n := 2) sampleSig).1 (halves (n := 2) sampleSig).2 i == sampleSig i

end InductiveFourier.Tests
