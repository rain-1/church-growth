import Bridge.Base

/-! E k is the first ε-number above Ω_(k+1). The shift encodes positivity
of the level. The case k = 0 provides the Bachmann–Howard address. -/
namespace Bridge
open Ordinal Order

variable (k : ℕ)

/-- Every uncountable initial ordinal used here is fixed by ε. -/
theorem epsilon_omega : epsilon (Ω (k+1)) = Ω (k+1) := by
  have nrm : IsNormal (epsilon : O → O) := isNormal_veblen 1
  refine le_antisymm ?_ nrm.strictMono.le_apply
  have lim : IsSuccLimit (Ω (k+1)) := by
    simpa [Ω] using Cardinal.isSuccLimit_omega ((k+1 : ℕ) : O)
  refine (nrm.le_iff_forall_le lim).mpr ?_
  intro a ha
  simp only [Ω, Nat.succ_ne_zero, ↓reduceIte] at ha ⊢
  exact (epsilon_lt_omega_of_lt_omega (by simp) ha).le

theorem omega_fixed : ω ^ Ω (k+1) = Ω (k+1) := by
  simpa only [epsilon_omega] using omega0_opow_epsilon (Ω (k+1))

noncomputable def E : O := nfp (fun a ↦ ω ^ a) (Ω (k+1) + 1)

theorem E_eq_epsilon : E k = epsilon (Ω (k+1) + 1) := by
  rw [epsilon_add_one_eq_nfp, epsilon_omega]
  rfl

theorem omega_lt_E : Ω (k+1) < E k := (lt_add_one _).trans_le (le_nfp _ _)

theorem E_fixed : ω ^ E k = E k := nfp_fp (isNormal_opow one_lt_omega0) _

theorem E_le {a : O} (h : Ω (k+1) < a) (eq : ω ^ a = a) : E k ≤ a :=
  nfp_le_fp (isNormal_opow one_lt_omega0).monotone (add_one_le_iff.mpr h) eq.le

theorem E_lt_next : E k < Ω (k+2) := by
  rw [E_eq_epsilon]
  simp only [Ω, Nat.succ_ne_zero, ↓reduceIte]
  exact epsilon_lt_omega_of_lt_omega (by simp)
    ((Cardinal.isSuccLimit_omega _).add_one_lt (omega_lt_omega.mpr (Nat.cast_lt.mpr (by omega))))

theorem E_principal : IsPrincipal (· + ·) (E k) := by
  simpa only [E_fixed] using isPrincipal_add_omega0_opow (E k)

theorem p_lt {a : O} (h : a < E k) : ω ^ (Ω (k+1) + a) < E k :=
  ((isNormal_opow one_lt_omega0).strictMono (E_principal k (omega_lt_E k) h)).trans_eq (E_fixed k)

theorem lt_p {a : O} (h : a < E k) : a < ω ^ (Ω (k+1) + a) := by
  have nrm := isNormal_opow (one_lt_omega0 : 1 < (ω : O))
  have inflation : Ω (k+1) + a ≤ ω ^ (Ω (k+1) + a) := nrm.strictMono.le_apply
  rcases lt_trichotomy a (Ω (k+1)) with ha | rfl | ha
  · exact lt_of_lt_of_le ha (le_self_add.trans inflation)
  · exact lt_of_lt_of_le (lt_add_of_pos_right _ (Ω_pos _)) inflation
  · have ge : a ≤ ω ^ a := nrm.strictMono.le_apply
    have ne : a ≠ ω ^ a := fun e => h.not_ge (E_le k ha e.symm)
    exact (lt_of_le_of_ne ge ne).trans_le (nrm.monotone le_add_self)

end Bridge
