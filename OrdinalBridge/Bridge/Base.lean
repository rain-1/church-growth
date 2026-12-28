import Bridge.Ordinals

/-! The finite part of the interface. System is instantiated below by
the least-omitted ordinal construction over all indices up to ω. -/
noncomputable section
namespace Bridge
open Ordinal

abbrev O := Ordinal.{0}

def Ω (i : Nat) : O := if i = 0 then 1 else Ordinal.omega (i : O)

theorem Ω_pos (i : Nat) : 0 < Ω i := by
  unfold Ω
  split
  · exact zero_lt_one
  · exact omega_pos _

theorem Ω_mono : StrictMono Ω := by
  intro i j h
  have nj : j ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt h)
  simp only [Ω, ite_eq_right nj]
  split
  · exact one_lt_omega0.trans_le (omega0_le_omega _)
  · exact omega_lt_omega.mpr (Nat.cast_lt.mpr h)

structure System where
  ψ : Nat → O → O
  C : Nat → O → O → Prop
  lo : ∀ i a, Ω i ≤ ψ i a
  hi : ∀ i a, ψ i a < Ω (i+1)
  principal : ∀ i a, Ordinal.IsPrincipal (· + ·) (ψ i a)
  seed : ∀ {i a x}, x < Ω i → C i a x
  add : ∀ {i a x y}, C i a x → C i a y → C i a (x+y)
  close : ∀ {i a j x}, x < a → C i a x → C i a (ψ j x)
  strict : ∀ {i a b}, a < b → C i b a → ψ i a < ψ i b

end Bridge
