import Bridge.Hull

/-! A hull has at most max(ℵ₀, |Ωᵢ|) distinct elements. The code only needs
to cover the hull, so we can ignore the admissibility test on collapses. -/
noncomputable section
namespace Bridge
open Ordinal Cardinal

private abbrev Token (i : Idx) := (base i).ToType ⊕ Option Idx

private def step {i : Idx} (p : Idx → O → O) : Token i → List O → List O
  | .inl x, s => x.toOrd.val :: s
  | .inr none, x :: y :: s => (x+y) :: s
  | .inr (some j), x :: s => p j x :: s
  | _, _ => []

private theorem encode {i : Idx} {a x : O} {p : Idx → O → O} (h : Hull p i a x) :
    ∃ c : List (Token i), ∀ s, c.foldr (step p) s = x :: s := by
  induction h with
  | seed h =>
    refine ⟨[.inl (ToType.mk ⟨_, h⟩)], fun s => ?_⟩
    simp [step, ToType.toOrd]
  | add _ _ ihx ihy =>
    obtain ⟨cx, hx⟩ := ihx
    obtain ⟨cy, hy⟩ := ihy
    refine ⟨.inr none :: (cx ++ cy), fun s => ?_⟩
    rw [List.foldr_cons, List.foldr_append, hy, hx]
    rfl
  | @close j x _ _ ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨.inr (some j) :: c, fun s => ?_⟩
    rw [List.foldr_cons, hc]
    rfl

private theorem code_lt (i : Idx) : #(List (Token i)) < (ceiling i).card := by
  have bigger : ℵ₀ < (ceiling i).card := by
    cases i with
    | none => rw [ceiling, card_omega, aleph0_lt_aleph]; exact add_pos_of_nonneg_of_pos zero_le zero_lt_one
    | some j =>
      simp only [ceiling, Ω, Nat.succ_ne_zero, ite_false, card_omega, aleph0_lt_aleph]
      simpa only [Nat.cast_zero] using (Nat.cast_lt (α := O)).mpr (Nat.succ_pos j)
  have above : (base i).card < (ceiling i).card := by
    cases i with
    | none => rw [base, ceiling, card_omega, card_omega, aleph_lt_aleph]; exact lt_add_one _
    | some j =>
      by_cases hj : j = 0
      · rw [base, Ω, ite_eq_left hj, card_one]
        exact one_le_aleph0.trans_lt bigger
      simp only [base, ceiling, Ω, ite_eq_right hj, Nat.succ_ne_zero, ite_false, card_omega, aleph_lt_aleph]
      exact Nat.cast_lt.mpr (Nat.lt_succ_self j)
  apply (mk_list_le_max _).trans_lt
  apply max_lt bigger
  simp only [Token, Idx, mk_sum, Cardinal.lift_id, mk_toType, mk_option, mk_nat,
    Cardinal.add_one_eq le_rfl, add_eq_max' le_rfl]
  exact max_lt above bigger

/-- Some ordinal below the next initial ordinal is omitted, for arbitrary
candidate functions. No properties of the recursion are needed. -/
theorem small {i : Idx} {a : O} {p : Idx → O → O} :
    ∃ x : O, x < ceiling i ∧ ¬ Hull p i a x := by
  by_contra absent
  have code (x : (ceiling i).ToType) :
      ∃ c : List (Token i), c.foldr (step p) [] = [x.toOrd.val] := by
    have mem : Hull p i a x.toOrd.val := by
      by_contra h
      exact absent ⟨_, x.toOrd.property, h⟩
    obtain ⟨c, hc⟩ := encode mem
    exact ⟨c, hc []⟩
  let f := fun x => (code x).choose
  have inj : Function.Injective f := by
    intro x y heq
    have eq : [x.toOrd.val] = [y.toOrd.val] := by
      rw [← (code x).choose_spec, ← (code y).choose_spec]
      exact congrArg (fun c : List (Token i) => c.foldr (step p) []) heq
    apply ToType.mk.symm.injective
    exact Subtype.ext (List.cons.inj eq).1
  have le := mk_le_of_injective inj
  rw [mk_toType] at le
  exact (code_lt i).not_ge le

end Bridge
