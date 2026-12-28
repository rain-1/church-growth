import Bridge.Endpoint

/-! The Cantor normal form fragment of the notation system. Below the
first epsilon number the only collapse is exponentiation with base ω. -/
namespace Bridge.Peano
open Church.Buchholz Church.Buchholz.Term Ordinal Order

theorem small : (epsilon 0 : O) < Ω 1 := by
  simpa [Ω] using epsilon_lt_omega_of_lt_omega (one_ne_zero : (1 : O) ≠ 0) (omega_pos 1)

theorem power_lt {x : O} (h : x < epsilon 0) : ω ^ x < epsilon 0 :=
  ((isNormal_opow one_lt_omega0).strictMono h).trans_eq (omega0_opow_epsilon _)

theorem lt_power {x : O} (h : x < epsilon 0) : x < ω ^ x := by
  by_contra! h'
  rw [epsilon_zero_eq_nfp] at h
  exact h.not_ge (nfp_le_fp (isNormal_opow one_lt_omega0).monotone zero_le h')

private theorem lower {x : O} (h : x < epsilon 0) : ω ^ x ≤ ψ (some 0) x := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    by_contra! bad
    obtain ⟨t,eq⟩ := (isPrincipal_add_iff_zero_or_omega0_opow.mp
      (principal (some 0) x)).resolve_left (concrete.pos 0 x).ne'
    change ω ^ t = ψ (some 0) x at eq
    have tx := (opow_lt_opow_iff_right one_lt_omega0).mp (eq.trans_lt bad)
    have te := tx.trans h
    exact (strict tx (mem ((lt_power te).trans_eq eq))).not_ge (eq.symm.trans_le (ih t tx te))

theorem lower_after {x : O} (h : epsilon 0 ≤ x) : epsilon 0 ≤ ψ (some 0) x := by
  by_contra! bad
  obtain ⟨t,eq⟩ := (isPrincipal_add_iff_zero_or_omega0_opow.mp
    (principal (some 0) x)).resolve_left (concrete.pos 0 x).ne'
  change ω ^ t = ψ (some 0) x at eq
  have te := (opow_lt_opow_iff_right one_lt_omega0).mp
    ((eq.trans_lt bad).trans_eq (omega0_opow_epsilon _).symm)
  exact (strict (te.trans_le h) (mem ((lt_power te).trans_eq eq))).not_ge
    (eq.symm.trans_le (lower te))

private theorem bound {a x b : O} (ha : a ≤ Ω 1) (pos : 0 < b)
    (pr : IsPrincipal (· + ·) b) (rec : ∀ t, t < a → t < b → ψ (some 0) t < b)
    (hx : C (some 0) a x) (lt : x < Ω 1) : x < b := by
  induction hx with
  | @seed x s =>
    have : x = (0 : O) := by simpa using (show x < 1 from s)
    exact this.trans_lt pos
  | add _ _ u v => exact pr (u (le_self_add.trans_lt lt)) (v (le_add_self.trans_lt lt))
  | @close j t l _ ih =>
    cases j with
    | none => exact (lt.not_ge ((Ω_top _).le.trans (lo none t))).elim
    | some j =>
      cases j with
      | zero => exact rec t l (ih (l.trans_le ha))
      | succ j => exact (lt.not_ge ((Ω_mono.monotone (Nat.succ_pos j)).trans (lo (some (j+1)) t))).elim

theorem psi_power {a : O} (h : a < epsilon 0) : ψ (some 0) a = ω ^ a := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    refine le_antisymm ?_ (lower h)
    by_contra! bad
    refine lt_irrefl _ (bound (h.trans small).le (zero_le.trans_lt (lt_power h))
      (isPrincipal_add_omega0_opow _) ?_ (mem bad) ((power_lt h).trans small))
    intro t ht _
    rw [ih t ht (ht.trans h), opow_lt_opow_iff_right one_lt_omega0]
    exact ht

theorem eps_pr : IsPrincipal (· + ·) (epsilon 0 : O) := by
  simpa only [omega0_opow_epsilon] using isPrincipal_add_omega0_opow (epsilon 0 : O)

theorem first : B 1 = epsilon 0 := by
  rw [B_eq le_rfl]
  refine le_antisymm ?_ (lower_after small.le)
  by_contra! bad
  refine lt_irrefl _ (bound le_rfl (epsilon_pos _) eps_pr ?_ (mem bad) small)
  intro t _ lt
  rw [psi_power lt]
  exact power_lt lt

inductive Plain : Term → Prop
  | nil : Plain nil
  | cons {a t} : Plain a → Plain t → Plain (cons 0 a t)

variable {a t : Term}

theorem plain_iff (a : Term) : Plain a ↔ concrete.value a < epsilon 0 := by
  induction a with
  | nil => exact ⟨fun _ => epsilon_pos _, fun _ => .nil⟩
  | cons i a t u v =>
    rw [System.value]
    constructor
    · intro p
      cases p with
      | cons ha ht =>
        exact eps_pr ((psi_power (u.mp ha)).trans_lt (power_lt (u.mp ha))) (v.mp ht)
    · intro h
      have l := le_self_add.trans_lt h
      cases i with
      | succ i => exact ((l.trans small).not_ge
          ((Ω_mono.monotone (Nat.succ_pos i)).trans (concrete.lo _ _))).elim
      | zero =>
        exact .cons (u.mpr (lt_of_not_ge (fun ge => l.not_ge (lower_after ge))))
          (v.mpr (le_add_self.trans_lt h))

theorem cons_value (ha : Plain a) :
    concrete.value (cons 0 a t) = ω ^ concrete.value a + concrete.value t :=
  congrArg (· + concrete.value t) (psi_power ((plain_iff _).mp ha))

end Bridge.Peano
