import Bridge.Round
import Bridge.Surj

/-! A canonical notation for every countable ordinal below the collapse of
Ω_ω, even when the generating expression was noncanonical. -/
namespace Bridge
open Church.Buchholz

theorem exposed_iff {a : Term} (oa : OT a) (i : Nat) (z : O) :
    C (some i) z (concrete.value a) ↔ ∀ e, Seen i a e → concrete.value e < z :=
  ⟨fun h _ s => seen_lt round_hull oa h s, fun h => concrete.generated h⟩

theorem plateau {j : Nat} {x r : O} (h : x ≤ r)
    (low : ∀ t, C (some j) x t → x ≤ t → r ≤ t) :
    ψ (some j) r = ψ (some j) x := by
  refine le_antisymm (least ?_) (mono h)
  intro bad
  apply miss (some j) x
  generalize ψ (some j) x = t at bad ⊢
  induction bad with
  | seed s => exact .seed s
  | add _ _ u v => exact .add u v
  | close l _ u =>
    exact .close (lt_of_not_ge (fun ge => l.not_ge (low _ u ge))) u

theorem round_good {j : Nat} {a x : O} (ha : 0 < a)
    (step : ∀ (k : Nat) {r}, r < a → Good r → Good (ψ (some k) r))
    (h : Good x) : Rounded Good j a x := by
  obtain ⟨t,ot,rfl⟩ := h
  induction ot with
  | nil =>
    intro d
    rw [System.value_nil, Ordinal.sub_eq_zero_iff_le.mpr zero_le]
    exact Up.exact (.seed (Ω_pos _)) good_zero
  | @cons i b t ob ok _ _ u v =>
    rw [System.value]
    have head : Good (ψ (some i) (concrete.value b)) :=
      ⟨D i b,.single ob ok,concrete.value_D _ _⟩
    exact Rounded.add good_add (Rounded.psi ha good_zero step head u) v

/-- Only smaller arguments are needed to construct the canonical replacement.
The replacement itself can be larger than the original argument. -/
theorem good_collapse (k : Nat) (x : O) (h : Good x) : Good (ψ (some k) x) := by
  induction x using WellFoundedLT.induction generalizing k with
  | ind x ih =>
    by_cases active : C (some k) x x
    · exact good_psi_active (seen_lt round_hull) h active
    have pos : 0 < x := by
      by_contra! h0
      exact active (.seed (h0.trans_lt (Ω_pos _)))
    obtain ⟨r,cr,xr,mr,pr⟩ :=
      (round_good (j:=k) pos (fun i y l g => ih y l i g) h).whole
    rw [← plateau xr mr]
    exact good_psi_active (seen_lt round_hull) pr (include_hull xr cr)

theorem exact_range {x : O} : (Good x ∧ x < Ω 1) ↔ x < ψ (some 0) (base none) :=
  good_countable_iff good_collapse

noncomputable def notationIso :
    (fun a b : CountableOT => a.val < b.val) ≃r
    (fun x y : Set.Iio (ψ (some 0) (base none)) => x.val < y.val) :=
  countableIso good_collapse

theorem notationIso_value (a : CountableOT) :
    (notationIso a).val = concrete.value a.val := rfl

end Bridge
