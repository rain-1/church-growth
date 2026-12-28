import Bridge.Meaning
import Bridge.Hull

/-! Locating a principal in a sum without converting ordinals to Cantor
normal form. Its suffix must lie below every strictly larger principal. -/
namespace Bridge
open Ordinal Church.Buchholz Church.Buchholz.Term

def Occurs (p t : O) : Prop :=
  ∃ r s, t = r + (p+s) ∧ ∀ q : O, IsPrincipal (· + ·) q → p < q → s < q

variable {p t x y : O}

theorem Occurs.le (h : Occurs p t) : p ≤ t := by
  obtain ⟨_,_,rfl,_⟩ := h
  exact le_trans le_self_add le_add_self

theorem Occurs.add (hp : IsPrincipal (· + ·) p) (h : Occurs p (x+y)) :
    Occurs p x ∨ Occurs p y := by
  obtain ⟨r,s,e,hs⟩ := h
  rcases le_total x r with hr|hr
  · right
    refine ⟨r-x,s,?_,hs⟩
    apply add_left_cancel (a := x)
    rw [e, ← add_assoc x, Ordinal.add_sub_cancel_of_le hr]
  · have eq : (x-r)+y = p+s := by
      apply add_left_cancel (a := r)
      rw [← add_assoc, Ordinal.add_sub_cancel_of_le hr, e]
    rcases lt_or_ge (x-r) p with lt|ge
    · have py : p ≤ y := by
        by_contra! h
        have l := hp lt h
        exact (not_lt.mpr le_self_add) (eq.symm.trans_lt l)
      rw [hp.add_eq_right_of_le lt py] at eq
      exact .inr ⟨0,s,by rw [zero_add,eq],hs⟩
    · left
      refine ⟨r,(x-r)-p,?_,?_⟩
      · rw [Ordinal.add_sub_cancel_of_le ge, Ordinal.add_sub_cancel_of_le hr]
      · intro q hq pq
        have le : (x-r)-p ≤ s := by
          apply (add_le_add_iff_left p).mp
          rw [Ordinal.add_sub_cancel_of_le ge,← eq]
          exact le_self_add
        exact le.trans_lt (hs q hq pq)

theorem Occurs.principal (h : Occurs p t) (pp : 0 < p) (ht : IsPrincipal (· + ·) t) :
    p = t := by
  refine h.le.eq_or_lt.resolve_right ?_
  intro lt
  obtain ⟨r,s,e,hs⟩ := h
  have rlt : r < t := by
    have := lt_add_of_pos_right r (pp.trans_le (show p ≤ p+s from le_self_add))
    exact this.trans_eq e.symm
  exact (ht rlt (ht lt (hs t ht lt))).ne e.symm

theorem Occurs.refl (p : O) : Occurs p p :=
  ⟨0,0,by simp, fun _ _ h => zero_le.trans_lt h⟩

theorem Occurs.prefix (h : Occurs p t) (u : O) : Occurs p (u+t) := by
  obtain ⟨r,s,e,hs⟩ := h
  exact ⟨u+r,s,by rw [e,add_assoc],hs⟩

theorem Hull.extract {ψ : Idx → O → O} (hψ : ∀ i x, IsPrincipal (· + ·) (ψ i x))
    {i : Idx} {z : O} (h : Hull ψ i z t) (hp : IsPrincipal (· + ·) p)
    (bound : base i ≤ p) (e : Occurs p t) :
    ∃ k y, y < z ∧ Hull ψ i z y ∧ ψ k y = p := by
  induction h with
  | seed lt => exact False.elim ((bound.trans e.le).not_gt lt)
  | add _ _ il ir => exact (e.add hp).elim il ir
  | @close k y yz hy =>
    exact ⟨k,y,yz,hy,(e.principal ((base_pos _).trans_le bound) (hψ _ _)).symm⟩

theorem Hull.invert {ψ : Idx → O → O} (hψ : ∀ i x, IsPrincipal (· + ·) (ψ i x))
    {i : Idx} {z : O} (h : Hull ψ i z p) (hp : IsPrincipal (· + ·) p)
    (bound : base i ≤ p) : ∃ k y, y < z ∧ Hull ψ i z y ∧ ψ k y = p :=
  h.extract hψ hp bound (.refl p)

namespace System
variable (S : System) {a b d e : Term} {i j : Nat}

theorem active (oa : OT a) (ok : Below i a a) : S.C i (S.value a) (S.value a) :=
  S.generated (fun _ h => S.value_lt (seen_OT oa h) oa (ok _ h))

theorem label_eq (h : S.ψ i x = S.ψ j y) : i = j := by
  rcases Nat.lt_trichotomy i j with l|e|g
  · exact False.elim ((S.separate l x).not_ge (h ▸ S.lo j y))
  · exact e
  · exact False.elim ((S.separate g y).not_ge (h ▸ S.lo i x))

theorem head_occurs (h : OT (cons j a b)) : Occurs (S.ψ j (S.value a)) (S.value (cons j a b)) := by
  rw [value]
  refine ⟨0, _, (zero_add _).symm, ?_⟩
  intro q hq lt
  cases h with
  | cons oa ok ob order =>
    have hd := OT.single oa ok
    clear ok oa
    induction ob generalizing j a with
    | nil => exact (S.pos _ _).trans lt
    | @cons k d t od vd ot tx _ ih =>
      have l : S.ψ k (S.value d) < q := by
        have eq : S.value (D k d) ≤ S.value (D j a) := by
          change D k d ≤ D j a at order
          rcases order with h|h
          · exact (S.value_lt (.single od vd) hd h).le
          · rw [h]
        rw [value_D,value_D] at eq
        exact eq.trans_lt lt
      rw [value]
      exact hq l (ih l tx (.single od vd))

/-- Canonical arguments can be recovered from any occurrence of their
principal in the hull. The normalization hypothesis also applies when
the actual generating argument y was not canonical. -/
theorem seen_lt
    (pull : ∀ {i z j x}, i ≤ j → S.C i z x → ∀ {y}, Occurs (S.ψ j y) x →
      ∃ r, r < z ∧ S.C i z r ∧ S.ψ j r = S.ψ j y)
    {z : O} (normalize : ∀ {i j x y}, i ≤ j → S.C j x x → S.C i z y → y < z →
      S.ψ j y = S.ψ j x → x < z ∧ S.C i z x)
    (h : OT a) (c : S.C i z (S.value a)) (s : Seen i a e) :
    S.value e < z := by
  have aux {a : Term} (oa : OT a) (se : Seen i a e)
      (w : ∀ {j y}, i ≤ j → S.C j y y → Occurs (S.ψ j y) (S.value a) →
        y < z ∧ S.C i z y) : S.value e < z := by
    clear h c s
    induction se with
    | top l =>
      have occurs := S.head_occurs oa
      cases oa with
      | cons p ok => exact (w l (S.active p ok) occurs).1
    | body l _ ih =>
      have occurs := S.head_occurs oa
      cases oa with
      | cons p ok =>
        have body := (w l (S.active p ok) occurs).2
        apply ih p
        intro j y le can occ
        obtain ⟨r,lt,cr,eq⟩ := pull le body occ
        exact normalize le can cr lt eq
    | tail _ ih =>
      cases oa with
      | cons _ _ t =>
        apply ih t
        intro j y le can occ
        rw [value] at w
        exact w le can (occ.prefix _)
  apply aux h s
  intro j y le can occ
  obtain ⟨r,lt,cr,eq⟩ := pull le c occ
  exact normalize le can cr lt eq

/-- A collapsed principal below the singular base cannot have come from
the omega-indexed operator. Distinct finite indices have disjoint ranges. -/
theorem systemPull {ψ : Idx → O → O}
    (principal : ∀ k x, IsPrincipal (· + ·) (ψ k x))
    (top : ∀ k x, Ω k ≤ ψ none x)
    (matchψ : ∀ k x, ψ (some k) x = S.ψ k x)
    (matchC : ∀ k z x, S.C k z x ↔ Hull ψ (some k) z x)
    {i : Nat} {z : O} {j : Nat} {x : O} (ij : i ≤ j) (c : S.C i z x)
    {y : O} (occ : Occurs (S.ψ j y) x) :
    ∃ r, r < z ∧ S.C i z r ∧ S.ψ j r = S.ψ j y := by
  have lower : base (some i) ≤ S.ψ j y := (Ω_mono.monotone ij).trans (S.lo _ _)
  obtain ⟨k,r,l,cr,e⟩ :=
    ((matchC _ _ _).mp c).extract principal (S.principal j y) lower occ
  cases k with
  | none => exact False.elim ((S.hi j y).not_ge ((top (j+1) r).trans_eq e))
  | some k =>
    rw [matchψ] at e
    have := S.label_eq e
    subst k
    exact ⟨r,l,(matchC _ _ _).mpr cr,e⟩

end System
end Bridge
