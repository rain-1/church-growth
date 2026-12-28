import Bridge.Occurrence
import Bridge.Collapse

/-! Suffixes of generated ordinals are generated. We also record
closure under addition of the ordinals with finite-index notations. -/
namespace Bridge
open Ordinal

def Good (x : O) : Prop := ∃ a : Church.Buchholz.Term,
  Church.Buchholz.OT a ∧ concrete.value a = x

variable {i : Idx} {x y z p t d : O}

theorem good_zero : Good 0 := ⟨_, .nil, rfl⟩

theorem good_add (hx : Good x) (hy : Good y) : Good (x+y) := by
  obtain ⟨a,oa,rfl⟩ := hx
  obtain ⟨b,ob,rfl⟩ := hy
  exact concrete.value_add oa ob

theorem suffix_left (h : d ≤ x) : x + y - d = (x - d) + y := by
  apply Ordinal.sub_eq_of_add_eq
  rw [← add_assoc, Ordinal.add_sub_cancel_of_le h]

theorem suffix_right (h : x ≤ d) : x + y - d = y - (d - x) := by
  rw [← Ordinal.add_sub_add_cancel x y (d - x), Ordinal.add_sub_cancel_of_le h]

theorem suffix_head (pp : IsPrincipal (· + ·) p) (h : d < p) : p - d = p :=
  Ordinal.sub_eq_of_add_eq (pp.add_eq_right h)

theorem cut (h : C i z t) (d : O) : C i z (t-d) := by
  induction h generalizing d with
  | seed l => exact .seed ((Ordinal.sub_le_self _ _).trans_lt l)
  | @add x y cx cy ix iy =>
    rcases le_total d x with l | l
    · rw [suffix_left l]
      exact .add (ix _) cy
    · rw [suffix_right l]
      exact iy _
  | @close k y yz cy =>
    rcases lt_or_ge d (ψ k y) with l | l
    · rw [suffix_head (principal k y) l]
      exact .close yz cy
    · rw [Ordinal.sub_eq_zero_iff_le.mpr l]
      exact .seed (base_pos _)

end Bridge
