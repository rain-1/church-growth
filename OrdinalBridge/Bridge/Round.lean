import Bridge.Support

/-! Rounding a generated ordinal up into a second hull. We retain a
second predicate P on the rounded result. It can assert either membership
in the original hull or representability by a legal notation. -/
namespace Bridge
open Ordinal

variable {P : O → Prop} {j k : Nat} {a x y z : O}

def Up (P : O → Prop) (j : Nat) (a x : O) : Prop :=
  ∃ r, C (some j) a r ∧ x ≤ r ∧ (∀ t, C (some j) a t → x ≤ t → r ≤ t) ∧ P r

def Rounded (P : O → Prop) (j : Nat) (a x : O) : Prop :=
  ∀ d : O, Up P j a (x-d)

theorem Up.exact (c : C (some j) a x) (h : P x) : Up P j a x :=
  ⟨x,c,le_rfl,fun _ _ l => l,h⟩

theorem Rounded.whole (h : Rounded P j a x) : Up P j a x := by
  simpa only [sub_zero] using h 0

/-- If the left summand rounds past the entire sum, we are done.
Otherwise round the part of the right summand still sticking out. -/
theorem Rounded.add (plus : ∀ {u v}, P u → P v → P (u+v))
    (h : Rounded P j a x) (g : Rounded P j a y) : Rounded P j a (x+y) := by
  intro d
  rcases le_total x d with l | l
  · rw [suffix_right l]
    exact g _
  rw [suffix_left l]
  obtain ⟨r,cr,xr,mr,pr⟩ := h d
  rcases le_total (x-d+y) r with u|u
  · exact ⟨r,cr,u,fun t ht lt => mr t ht (le_self_add.trans lt),pr⟩
  have hh : Up P j a (x-d+y-r) := by
    rw [suffix_right xr]
    exact g _
  obtain ⟨s,cs,ys,ms,ps⟩ := hh
  refine ⟨r+s,.add cr cs,Ordinal.sub_le.mp ys,?_,plus pr ps⟩
  intro t ct lt
  have rt := u.trans lt
  have le : x-d+y-r ≤ t-r := by
    apply Ordinal.sub_le.mpr
    rw [Ordinal.add_sub_cancel_of_le rt]
    exact lt
  exact (add_le_add_right (ms _ (cut ct r) le) r).trans_eq (Ordinal.add_sub_cancel_of_le rt)

private theorem compare_head (nc : ¬ C (some j) a (ψ (some k) x))
    (cr : C (some j) a y) (l : ψ (some k) x ≤ y) :
    Ω (k+1) ≤ y ∨ ∃ t, C (some j) a t ∧ t < a ∧ x ≤ t ∧ ψ (some k) t ≤ y := by
  induction cr with
  | seed s => exact (nc (.seed (l.trans_lt s))).elim
  | @add u v _ _ hu hv =>
    have cases : ψ (some k) x ≤ u ∨ ψ (some k) x ≤ v := by
      by_contra! h
      exact l.not_gt (principal _ _ h.1 h.2)
    rcases cases with h|h
    · rcases hu h with g|⟨t,c,b,r,e⟩
      · exact .inl (g.trans le_self_add)
      · exact .inr ⟨t,c,b,r,e.trans le_self_add⟩
    · rcases hv h with g|⟨t,c,b,r,e⟩
      · exact .inl (g.trans le_add_self)
      · exact .inr ⟨t,c,b,r,e.trans le_add_self⟩
  | @close i t h c =>
    cases i with
    | none => exact .inl ((Ω_top _).le.trans (lo none t))
    | some i =>
      rcases lt_trichotomy i k with lt|rfl|gt
      · exact (l.not_gt ((concrete.separate lt _).trans_le (lo _ _))).elim
      · have ge : x ≤ t := by
          by_contra! bad
          apply nc
          rw [l.antisymm (mono bad.le)]
          exact .close h c
        exact .inr ⟨t,c,h,ge,le_rfl⟩
      · exact .inl ((Ω_mono.monotone gt).trans (lo (some i) t))

/-- The extra closure hypothesis only applies below the target cutoff.
This permits recursive calls on strictly smaller ordinal arguments. -/
theorem Rounded.psi (ha : 0 < a) (zero : P 0)
    (step : ∀ (k : Nat) {r}, r < a → P r → P (ψ (some k) r))
    (hx : P (ψ (some k) x)) (h : Rounded P j a x) :
    Rounded P j a (ψ (some k) x) := by
  intro d
  rcases lt_or_ge d (ψ (some k) x) with l | l
  · rw [suffix_head (principal _ _) l]
    by_cases c : C (some j) a (ψ (some k) x)
    · exact Up.exact c hx
    obtain ⟨r,cr,xr,mr,pr⟩ := h.whole
    rcases lt_or_ge r a with lt|ge
    · refine ⟨ψ (some k) r,.close lt cr,mono xr,?_,step _ lt pr⟩
      intro t ct le
      rcases compare_head c ct le with g | ⟨s,cs,_,xs,u⟩
      · exact (hi (some k) r).le.trans g
      · exact (mono (mr _ cs xs)).trans u
    · have h0 := step (k+1) ha zero
      have h1 : C (some j) a (ψ (some (k+1)) 0) := .close ha (.seed (Ω_pos j))
      rw [ψ_zero] at h0 h1
      refine ⟨Ω (k+1),h1,(hi (some k) x).le,?_,h0⟩
      intro t ct le
      rcases compare_head c ct le with g | ⟨s,cs,sa,xs,_⟩
      · exact g
      · exact (sa.not_ge (ge.trans (mr _ cs xs))).elim
  · rw [Ordinal.sub_eq_zero_iff_le.mpr l]
    exact Up.exact (.seed (Ω_pos _)) zero

theorem round_hull {i j : Nat} {z a y : O} (ij : i ≤ j) (ha : 0 < a)
    (hz : z ≤ base none) (c : C (some i) z y) (hy : y < base none) :
    ∃ r, C (some j) a r ∧ y ≤ r ∧ (∀ t, C (some j) a t → y ≤ t → r ≤ t) ∧ C (some i) z r := by
  rcases lt_or_ge z a with za|za
  · have aux : C (some j) a y := by
      clear hy
      induction c with
      | seed s => exact .seed (s.trans_le (Ω_mono.monotone ij))
      | add _ _ h g => exact .add h g
      | close l _ h => exact .close (l.trans za) h
    exact Up.exact aux c
  apply Rounded.whole (P:=C (some i) z) (j:=j) (a:=a) (x:=y)
  induction c with
  | seed s =>
    intro d
    have le := (Ordinal.sub_le_self _ d).trans_lt s
    exact Up.exact (.seed (le.trans_le (Ω_mono.monotone ij))) (.seed le)
  | add _ _ h g =>
    exact Rounded.add (fun u v => .add u v) (h (le_self_add.trans_lt hy)) (g (le_add_self.trans_lt hy))
  | @close k x l cx h =>
    cases k with
    | none => exact (hy.not_ge (lo none _)).elim
    | some k =>
      exact Rounded.psi ha (.seed (Ω_pos i)) (fun k _ l r => .close (l.trans_le za) r)
        (.close l cx) (h (l.trans_le hz))

end Bridge
