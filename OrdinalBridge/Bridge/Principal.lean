import Bridge.Epsilon
import Bridge.Collapse

/-! Locating the least missing ordinal of a level-(k+1) hull. If that
ordinal is below a proposed bound, additive principality gives a smaller
address at which this ordinal should already have been generated. -/
namespace Bridge
open Ordinal

variable (k : ℕ)

theorem principal_address {x : O} (lo : Ω (k+1) ≤ x) (hi : x < E k)
    (pr : IsPrincipal (· + ·) x) :
    ∃ t, t < E k ∧ t < x ∧ ω ^ (Ω (k+1) + t) = x := by
  have pos := (Ω_pos _).trans_le lo
  obtain ⟨a,eq⟩ := (isPrincipal_add_iff_zero_or_omega0_opow.mp pr).resolve_left pos.ne'
  change ω ^ a = x at eq
  have le : Ω (k+1) ≤ a := (isNormal_opow one_lt_omega0).strictMono.le_iff_le.mp
    (by rw [omega_fixed, eq]; exact lo)
  have ae : a < E k := (opow_lt_opow_iff_right one_lt_omega0).mp
    (by rw [eq,E_fixed]; exact hi)
  have te : a - Ω (k+1) < E k := (Ordinal.sub_le_self _ _).trans_lt ae
  have tx : ω ^ (Ω (k+1) + (a - Ω (k+1))) = x := by rw [Ordinal.add_sub_cancel_of_le le,eq]
  exact ⟨_,te,(lt_p k te).trans_eq tx,tx⟩

theorem p_le_psi {s : O} (hs : s < E k) : ω ^ (Ω (k+1) + s) ≤ ψ (some (k+1)) s := by
  induction s using WellFoundedLT.induction with
  | ind s ih =>
    by_contra! h
    obtain ⟨t,te,tx,eq⟩ := principal_address k (lo (some (k+1)) s)
      (h.trans (p_lt k hs)) (principal _ _)
    have ts : t < s := (add_lt_add_iff_left (Ω (k+1))).mp
      ((opow_lt_opow_iff_right one_lt_omega0).mp (eq.trans_lt h))
    exact (strict ts (mem tx)).not_ge (eq.symm.trans_le (ih t ts te))

theorem E_le_psi {s : O} (hs : E k ≤ s) : E k ≤ ψ (some (k+1)) s := by
  by_contra! h
  obtain ⟨t,te,tx,eq⟩ := principal_address k (lo (some (k+1)) s) h (principal _ _)
  exact (strict (te.trans_le hs) (mem tx)).not_ge (eq.symm.trans_le (p_le_psi k te))

/-- Between Ω_(k+1) and Ω_(k+2) just one index can contribute. -/
theorem bound_hull {x a b : O} {i : Nat} (ha : a ≤ Ω (k+2)) (seed : Ω i ≤ b)
    (low : Ω (k+1) ≤ b) (pr : IsPrincipal (· + ·) b)
    (step : ∀ y, y < a → y < b → ψ (some (k+1)) y < b)
    (m : C (some i) a x) (hx : x < Ω (k+2)) : x < b := by
  induction m with
  | seed h => exact h.trans_le seed
  | add _ _ u v =>
    exact pr (u (le_self_add.trans_lt hx)) (v (le_add_self.trans_lt hx))
  | @close j y hy _ ih =>
    cases j with
    | none => exact (hx.not_ge ((Ω_top _).le.trans (lo none y))).elim
    | some j =>
      rcases lt_trichotomy j (k+1) with lt|rfl|gt
      · exact (hi (some j) y).trans_le ((Ω_mono.monotone lt).trans low)
      · exact step y hy (ih (hy.trans_le ha))
      · exact (hx.not_ge ((Ω_mono.monotone gt).trans (lo (some j) y))).elim

theorem psi_small {a : O} (h : a < E k) : ψ (some (k+1)) a = ω ^ (Ω (k+1)+a) := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    refine le_antisymm ?_ (p_le_psi k h)
    by_contra! contra
    have low : Ω (k+1) ≤ ω ^ (Ω (k+1)+a) :=
      (omega_fixed k).symm.trans_le ((isNormal_opow one_lt_omega0).monotone le_self_add)
    refine lt_irrefl _ (bound_hull k (h.trans (E_lt_next k)).le low low
      (isPrincipal_add_omega0_opow _) ?_ (mem contra) ((p_lt k h).trans (E_lt_next k)))
    intro t ht _
    rw [ih t ht (ht.trans h), opow_lt_opow_iff_right one_lt_omega0, add_lt_add_iff_left]
    exact ht

theorem hull_gap {i : Nat} (le : i ≤ k+1) {x : O} (h : C (some i) (Ω (k+2)) x)
    (hx : x < Ω (k+2)) : x < E k := by
  refine bound_hull k le_rfl ((Ω_mono.monotone le).trans (omega_lt_E k).le)
    (omega_lt_E k).le (E_principal k) ?_ h hx
  intro t _ ht
  rw [psi_small k ht]
  exact p_lt k ht

theorem psi_next : ψ (some (k+1)) (Ω (k+2)) = E k := by
  refine le_antisymm ?_ (E_le_psi k (E_lt_next k).le)
  by_contra! contra
  exact lt_irrefl _ (hull_gap k le_rfl (mem contra) (E_lt_next k))

/-- Moving the bound up from the next ε-number to the next initial
ordinal enables no new applications, even for values above the gap. -/
theorem hull_eq {i : Nat} (le : i ≤ k+1) : C (some i) (Ω (k+2)) = C (some i) (E k) := by
  funext x
  apply propext
  constructor
  · intro hx
    induction hx with
    | seed h => exact .seed h
    | add _ _ u v => exact .add u v
    | close h m ih => exact .close (hull_gap k le m h) ih
  · exact include_hull (E_lt_next k).le

theorem collapse_level {i : Nat} (le : i ≤ k+1) : ψ (some i) (Ω (k+2)) = ψ (some i) (E k) := by
  rw [equation, equation, hull_eq k le]

end Bridge
