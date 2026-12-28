import Bridge.Small

/-! Buchholz (1986), §1. The least excluded ordinal is defined by
well-founded recursion on the argument, simultaneously at all indices.
The omega index participates even when a finite collapse is evaluated. -/
noncomputable section
namespace Bridge
open Ordinal

private def excluded (p : Idx → O → O) (i : Idx) (a : O) : Set O :=
  {x | ¬ Hull p i a x}

private def atStage (a : O) (earlier : (x : O) → x < a → Idx → O) : Idx → O :=
  fun i => sInf (excluded (fun j x => if h : x < a then earlier x h j else 0) i a)

def ψ (i : Idx) (a : O) : O :=
  (wellFounded_lt : WellFounded ((· < ·) : O → O → Prop)).fix atStage a i

abbrev C := Hull ψ

variable {i j : Idx} {a b x y : O}

theorem hull_map {p q : Idx → O → O} (h : Hull p i a x)
    (e : ∀ j t, t < a → p j t = q j t) : Hull q i a x := by
  induction h with
  | seed s => exact .seed s
  | add _ _ u v => exact .add u v
  | close l _ ih => rw [e _ _ l]; exact .close l ih

theorem equation (i : Idx) (a : O) : ψ i a = sInf {x | ¬ C i a x} := by
  let p : Idx → O → O := fun j x => if x < a then ψ j x else 0
  have eq : ∀ j t, t < a → p j t = ψ j t := fun j t h => ite_eq_left h
  have ex : excluded p i a = excluded ψ i a := by
    ext x
    exact not_congr ⟨fun h => hull_map h eq, fun h => hull_map h fun j t h => (eq j t h).symm⟩
  change _ = sInf (excluded ψ i a)
  rw [← ex]
  unfold ψ
  rw [WellFounded.fix_eq]
  simp only [atStage, p, ψ, dite_eq_ite]

theorem miss (i : Idx) (a : O) : ¬ C i a (ψ i a) := by
  obtain ⟨x, _, hx⟩ := small (i:=i) (p:=ψ) (a:=a)
  rw [equation]
  exact csInf_mem (s:={y | ¬ C i a y}) ⟨x,hx⟩

theorem least (h : ¬ C i a x) : ψ i a ≤ x := by
  rw [equation]
  exact csInf_le (OrderBot.bddBelow _) h

theorem mem (h : x < ψ i a) : C i a x := by
  by_contra he
  exact h.not_ge (least he)

theorem lo (i : Idx) (a : O) : base i ≤ ψ i a := by
  by_contra! h
  exact miss i a (.seed h)

theorem hi (i : Idx) (a : O) : ψ i a < ceiling i := by
  obtain ⟨_,lt,h⟩ := small (i:=i) (p:=ψ) (a:=a)
  exact (least h).trans_lt lt

theorem principal (i : Idx) (a : O) : IsPrincipal (· + ·) (ψ i a) := by
  intro x y hx hy
  by_contra! bad
  have sm := (Ordinal.sub_le.mpr bad).trans_lt hy
  have h := Hull.add (mem hx) (mem sm)
  rw [Ordinal.add_sub_cancel_of_le hx.le] at h
  exact miss _ _ h

theorem include_hull (h : a ≤ b) (hx : C i a x) : C i b x := by
  induction hx with
  | seed s => exact .seed s
  | add _ _ u v => exact .add u v
  | close l _ u => exact .close (l.trans_le h) u

theorem mono (h : a ≤ b) : ψ i a ≤ ψ i b :=
  least (fun ht => miss i b (include_hull h ht))

/-- The extra premise is essential. On arbitrary ordinals ψ has plateaus. -/
theorem strict (h : a < b) (ha : C i b a) : ψ i a < ψ i b := by
  refine lt_of_le_of_ne (mono h.le) ?_
  intro e
  apply miss i b
  rw [← e]
  exact .close h ha

theorem base_principal (i : Idx) : IsPrincipal (· + ·) (base i) := by
  cases i with
  | none => exact Ordinal.isPrincipal_add_omega _
  | some i =>
    change IsPrincipal (· + ·) (Ω i)
    unfold Ω
    split
    · exact isPrincipal_add_one
    · exact Ordinal.isPrincipal_add_omega _

@[simp] theorem ψ_zero (i : Idx) : ψ i 0 = base i := by
  refine le_antisymm (least ?_) (lo i 0)
  have aux {x : O} (h : C i 0 x) : x < base i := by
    induction h with
    | seed s => exact s
    | add _ _ u v => exact base_principal i u v
    | close l => exact (not_lt_of_ge bot_le l).elim
  exact fun h => (lt_irrefl _) (aux h)

theorem Ω_top (i : Nat) : Ω i < base none := by
  apply lt_of_le_of_lt (b:=Ordinal.omega (i : O))
  · unfold Ω
    split
    · exact one_lt_omega0.le.trans (omega0_le_omega _)
    · exact le_rfl
  · exact omega_lt_omega.mpr (natCast_lt_omega0 _)

theorem initial {i : Nat} (hx : x < Ω (i+1)) (h : C (some i) a x) :
    x < ψ (some i) a := by
  induction h with
  | seed s => exact s.trans_le (lo _ _)
  | add _ _ u v => exact principal _ _ (u (le_self_add.trans_lt hx)) (v (le_add_self.trans_lt hx))
  | @close j t l ht =>
    cases j with
    | none => exact (hx.not_ge ((Ω_top _).le.trans (lo none t))).elim
    | some j =>
      rcases lt_trichotomy j i with lt | rfl | gt
      · exact (hi (some j) t).trans_le ((Ω_mono.monotone lt).trans (lo (some i) a))
      · exact strict l ht
      · exact (hx.not_ge ((Ω_mono.monotone gt).trans (lo (some j) t))).elim

def concrete : System where
  ψ i := ψ (some i)
  C i := C (some i)
  lo i := lo (some i)
  hi i := hi (some i)
  principal i := principal (some i)
  seed h := .seed h
  add h k := .add h k
  close h k := .close (j:=some _) h k
  strict h k := strict h k

end Bridge
