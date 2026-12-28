import Bridge.Base

/-! The three least-closure clauses of Buchholz (1986), p. 197.
An index is either a finite ordinal (some i) or ω (none). -/
noncomputable section
namespace Bridge
open Ordinal

abbrev Idx := Option Nat
def base : Idx → O
  | some i => Ω i
  | none => Ordinal.omega ω
def ceiling : Idx → O
  | some i => Ω (i+1)
  | none => Ordinal.omega (ω+1)

inductive Hull (p : Idx → O → O) (i : Idx) (a : O) : O → Prop
  | seed {x} (h : x < base i) : Hull p i a x
  | add {x y} : Hull p i a x → Hull p i a y → Hull p i a (x+y)
  | close {j x} : x < a → Hull p i a x → Hull p i a (p j x)

theorem base_pos (i : Idx) : 0 < base i := by
  cases i with
  | none => exact omega_pos _
  | some j => exact Ω_pos j

end Bridge
