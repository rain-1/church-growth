import Bridge.Principal

/-! The finite positive levels of equation (4) in Theorem 3.7 of
Buchholz (1986). Countable cofinality of the outer collapse here comes
from the finite derivation of each element of the hull. -/
namespace Bridge
open Ordinal

variable (k : ℕ)

noncomputable def address (k n : ℕ) : O := (ψ (some (k+1)))^[n] 0

theorem address_zero : address k 0 = 0 := rfl
theorem address_succ (n : ℕ) :
    address k (n+1) = ψ (some (k+1)) (address k n) :=
  Function.iterate_succ_apply' _ _ _

theorem address_lt_E (n : ℕ) : address k n < E k := by
  induction n with
  | zero => exact (Ω_pos _).trans (omega_lt_E k)
  | succ n ih =>
    rw [address_succ, psi_small k ih]
    exact p_lt k ih

theorem address_strict : StrictMono (address k) := by
  apply strictMono_nat_of_lt_succ
  intro n
  have hn := address_lt_E k n
  rw [address_succ, psi_small k hn]
  exact lt_p k hn

theorem address_iSup : (⨆ n, address k n) = E k := by
  refine le_antisymm (Ordinal.iSup_le (fun n => (address_lt_E k n).le)) ?_
  have gt : Ω (k+1) < ⨆ n, address k n := by
    have le : Ω (k+1) ≤ address k 1 := lo (some (k+1)) 0
    exact (le.trans_lt (address_strict k (Nat.lt_succ_self 1))).trans_le
      (Ordinal.le_iSup _ _)
  apply E_le k gt
  have nrm := isNormal_opow (one_lt_omega0 : 1 < (ω : O))
  refine le_antisymm ?_ nrm.strictMono.le_apply
  rw [nrm.leftOrdContinuous.map_ciSup bddAbove_of_small]
  apply Ordinal.iSup_le
  intro n
  refine le_trans ?_ (Ordinal.le_iSup (address k) (n+1))
  rw [address_succ, psi_small k (address_lt_E k n)]
  exact nrm.monotone le_add_self

theorem address_mem (n : ℕ) {b : O} (h : address k n < b) : C (some 0) b (address k n) := by
  induction n with
  | zero => exact .seed (Ω_pos 0)
  | succ n ih =>
    have lt := (address_strict k (Nat.lt_succ_self n)).trans h
    rw [address_succ]
    exact .close lt (ih lt)

theorem psi_address_strict : StrictMono (fun n => ψ (some 0) (address k n)) := by
  intro a b h
  have lt := address_strict k h
  exact strict lt (address_mem k a lt)

/-- Every finite derivation fits into some finite stage. -/
theorem finite_address {x : O} (hx : C (some 0) (E k) x) :
    ∃ n, C (some 0) (address k n) x := by
  have asc := (address_strict k).monotone
  induction hx with
  | seed h => exact ⟨0,.seed h⟩
  | add _ _ u v =>
    obtain ⟨m,hm⟩ := u
    obtain ⟨n,hn⟩ := v
    exact ⟨max m n, .add (include_hull (asc (Nat.le_max_left m n)) hm)
      (include_hull (asc (Nat.le_max_right m n)) hn)⟩
  | close h _ ih =>
    obtain ⟨n,hn⟩ := ih
    rw [← address_iSup k, Ordinal.lt_iSup_iff] at h
    obtain ⟨m,hm⟩ := h
    exact ⟨max m n, .close (hm.trans_le (asc (Nat.le_max_left m n)))
      (include_hull (asc (Nat.le_max_right m n)) hn)⟩

theorem psi_address_iSup : ψ (some 0) (E k) = ⨆ n, ψ (some 0) (address k n) := by
  apply le_antisymm
  · apply le_of_forall_lt
    intro x h
    obtain ⟨n,hn⟩ := finite_address k (mem h)
    exact Ordinal.lt_iSup_iff.mpr ⟨n,initial (i:=0) (h.trans (hi (some 0) _)) hn⟩
  · refine Ordinal.iSup_le (fun n => ?_)
    have lt := address_lt_E k n
    exact (strict lt (address_mem k n lt)).le

end Bridge
