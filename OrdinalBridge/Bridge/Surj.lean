import Bridge.Support
import Bridge.Pull
import Church.WellFounded

/-! The finite-index notation system represents precisely the part of
the zeroth hull at Ω_ω below Ω_ω. Its countable part is an initial
segment of the true ordinals, bounded by the outer collapse ψ₀(Ω_ω). -/
namespace Bridge
open Church.Buchholz Church.Buchholz.Term

theorem good_psi_active
    (seen : ∀ {i : Nat} {z : O} {a e : Term}, OT a →
      concrete.C i z (concrete.value a) → Seen i a e → concrete.value e < z)
    {j : Nat} {y : O} (hy : Good y) (active : C (some j) y y) : Good (ψ (some j) y) := by
  obtain ⟨a,oa,rfl⟩ := hy
  have ok : Below j a a := by
    intro e h
    exact (concrete.value_lt_iff (System.seen_OT oa h) oa).mp
      (seen (i:=j) (z:=concrete.value a) oa active h)
  exact ⟨D j a, .single oa ok, concrete.value_D _ _⟩

theorem good_mem {x : O} (h : Good x) : C (some 0) (base none) x ∧ x < base none := by
  obtain ⟨a,_,rfl⟩ := h
  exact ⟨concrete.generated (i:=0) (fun e _ => value_below_top e), value_below_top _⟩

variable (close : ∀ k : Nat, ∀ x, Good x → Good (ψ (some k) x))

include close in
theorem good_iff {x : O} : Good x ↔ C (some 0) (base none) x ∧ x < base none := by
  refine ⟨good_mem, ?_⟩
  rintro ⟨h,lt⟩
  induction h with
  | @seed x h =>
    have zero : x = 0 := by simpa using (show x < 1 from h)
    exact zero.symm ▸ good_zero
  | add _ _ u v =>
    exact good_add (u (le_self_add.trans_lt lt)) (v (le_add_self.trans_lt lt))
  | @close k x l _ ih =>
    cases k with
    | none => exact (lt.not_ge (lo none _)).elim
    | some k => exact close k x (ih l)

include close in
theorem good_countable_iff {x : O} :
    (Good x ∧ x < Ω 1) ↔ x < ψ (some 0) (base none) := by
  constructor
  · intro h
    exact initial h.2 (good_mem h.1).1
  · intro h
    have low : x < Ω 1 := h.trans (hi (some 0) _)
    exact ⟨(good_iff close).mpr ⟨mem h, low.trans (Ω_top 1)⟩,low⟩

theorem countable_val {a : Term} (oa : OT a) : concrete.value a < Ω 1 ↔ a < D 1 nil := by
  have ok : OT (D 1 nil) := .single .nil (by intro e h; cases h)
  have cut : concrete.value (D 1 nil) = Ω 1 := by
    rw [System.value_D, System.value_nil]
    exact ψ_zero (some 1)
  rw [← cut, concrete.value_lt_iff oa ok]

/-- Every legal notation below D₁0 denotes an ordinal below ψ₀(Ω_ω). -/
noncomputable def countableValue (a : CountableOT) : Set.Iio (ψ (some 0) (base none)) :=
  ⟨concrete.value a.val, initial ((countable_val a.property.1).mpr a.property.2)
    (good_mem ⟨a.val,a.property.1,rfl⟩).1⟩

include close in
theorem countable_bijective : Function.Bijective countableValue := by
  constructor
  · intro a b eq
    exact Subtype.ext (concrete.value_injective a.property.1 b.property.1
      (congrArg Subtype.val eq))
  · intro x
    obtain ⟨⟨a,oa,e⟩,lt⟩ := (good_countable_iff close).mpr x.property
    exact ⟨⟨a,oa,(countable_val oa).mp (e.trans_lt lt)⟩,Subtype.ext e⟩

/-- An isomorphism for the exact strict relation driving CountableOT.F. -/
noncomputable def countableIso :
    (fun a b : CountableOT => a.val < b.val) ≃r
    (fun x y : Set.Iio (ψ (some 0) (base none)) => x.val < y.val) where
  toEquiv := Equiv.ofBijective countableValue (countable_bijective close)
  map_rel_iff' {a b} := concrete.value_lt_iff a.property.1 b.property.1

end Bridge
