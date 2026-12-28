import Church.Two

/-! Public statements. BBλ is used only through the lower-bound predicate
below. No maximization oracle or imported table is needed. -/
namespace Church.Records
open Beta Buchholz

/-- The six BLC strings are in order of increasing source size. -/
theorem literals :
    [linear 2, extra (linear 2), linear 3, square 2, candidate 2, candidate 3].map encode =
    ["0001010101011000000000010101010110111101111011101101010101010",
     "00010101010101100000000001010101011011110111101110110101010101010",
     "00010101010110000000000101010101011011110111101111011101101010101010",
     "000101010101011001100000000001010101011011110111101110110101010101010",
     "010001010101010101101010000000000101010101101111011110111011010101010100000011100111010",
     "0100010101010101011010100000000001010101010110111101111011110111011010101010100000011100111010"].map
      (fun s => s.toList.map (fun b => b == '1')) := by decide

/-- A witness of exactly the specified size also works for the ≤ convention. -/
def BBLower (size bound : Nat) : Prop :=
  ∃ f t : Beta.T, Closed f ∧ bits f = size ∧ Red f t ∧ Closed t ∧ Normal t ∧ bound ≤ bits t

def target (i : Nat) := 5 * 2 ^ CountableOT.iter (Readout.tower i).F 4 4 + 6

theorem witness {f : Beta.T} {size p i : Nat} (h : Results.ClosedBound f size p i) :
    BBLower size (target i) := by
  refine ⟨f, C p, h.closed, h.length, h.answer.1, h.answer.2.1, h.answer.2.2.1, ?_⟩
  rw [target, Readout.iter_same]
  exact h.lower

theorem bb87 : BBLower 87 (target 11) := by
  obtain ⟨_,h⟩ := Two.bound87
  exact witness h

theorem bb94 : BBLower 94 (target 12) := by
  obtain ⟨_,h⟩ := Three.bound94
  exact witness h

/-- This comparison concerns syntactic indices only. -/
theorem index_order :
    (Readout.tower 2).val < (Readout.tower 11).val ∧
    (Readout.tower 11).val < (Readout.tower 12).val :=
  ⟨Less.arg (Less.index (by decide)), Less.arg (Less.index (by decide))⟩

end Church.Records
