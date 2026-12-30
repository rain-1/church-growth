import Std

/-! Report 535. A lower bound on the integer costs of the *sourcewise*
inequalities. These are assumptions about a proposed simulation, not
assumptions about the behavior of the lambda term. -/
namespace Church.FieldCost

/-- Discount for a path going up i edges then down j. These three
strict tests compare the first new link with the two old intermediates.
Only distances up to four are needed. -/
structure Strict (C : Nat → Nat → Int) : Prop where
  copied (j : Nat) (hj : j ≤ 2) : C 2 j < C 0 (j+2)
  middle (j : Nat) (hj : j ≤ 2) : C 1 j < C 2 j
  side (j : Nat) (hj : j ≤ 3) : C 0 (j+1) < C 1 j

theorem gap {C : Nat → Nat → Int} (h : Strict C) :
    C 2 0 + 8 ≤ C 1 3 := by
  have a := h.copied 0 (by decide)
  have b := h.side 1 (by decide)
  have d := h.middle 1 (by decide)
  have e := h.copied 1 (by decide)
  have f := h.side 2 (by decide)
  have g := h.middle 2 (by decide)
  have j := h.copied 2 (by decide)
  have k := h.side 3 (by decide)
  simp only [Nat.reduceAdd] at a b e f j k
  omega

/-- The extra weak test protects a receiver one step inside the copy
from the new second link. Here m is the value of one raw decrement. -/
theorem slope {C : Nat → Nat → Int} {m : Int} (h : Strict C)
    (protect : C 1 3 ≤ C 2 0 + m) : 8 ≤ m := by
  have := gap h
  omega

/-- The constant is exact for these tests. This is not a certificate
that every other invariant required for a simulation holds. -/
theorem attained :
    ∃ C : Nat → Nat → Int, Strict C ∧ C 1 3 = C 2 0 + 8 := by
  refine ⟨fun i j => (if i = 0 then 0 else (i : Int) + 3) + 3 * j, ?_, rfl⟩
  constructor <;> intro j _ <;> simp <;> omega

variable {P : Type} {D : P → Nat → Nat → Int} {w : P → Nat → Int}
    {next : P → P}

/-- Source phase, nonlinear label weight, and an arbitrary successor
on phases. A copied old source keeps its phase. The new second link
takes the successor of the old head's phase. -/
structure Field (D : P → Nat → Nat → Int) (w : P → Nat → Int)
    (next : P → P) : Prop where
  strict (p : P) : Strict (D p)
  protect (p : P) (b : Nat) :
    w (next p) b - D (next p) 2 0 ≤ w p (b+1) - D p 1 3

def adjusted (D : P → Nat → Nat → Int) (w : P → Nat → Int)
    (p : P) (b : Nat) := w p b - D p 2 0

theorem step (h : Field D w next) (p : P) (b : Nat) :
    adjusted D w (next p) b + 8 ≤ adjusted D w p (b+1) := by
  have bound := gap (h.strict p)
  have := h.protect p b
  unfold adjusted
  omega

/-- The arity-three, two-copy machine moves old sources five edges.
A full phase cycle cancels every phase-dependent offset. -/
theorem cycle (h : Field D w next) (p : P)
    (period : next (next (next (next (next p)))) = p) (b : Nat) :
    w p b + 40 ≤ w p (b+5) := by
  have a := step h p (b+4)
  have d := step h (next p) (b+3)
  have e := step h (next (next p)) (b+2)
  have f := step h (next (next (next p))) (b+1)
  have g := step h (next (next (next (next p)))) b
  rw [period] at g
  unfold adjusted at *
  simp only [Nat.add_assoc, Nat.reduceAdd] at a d e f
  omega

end Church.FieldCost
