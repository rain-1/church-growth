import Bridge.Reset
import Church.OrderedRepair

/-! Report 538. Starting after the first expansion. The physical
simulation supplies the Chain premise of the numerical comparison. -/
namespace Bridge.AfterFirst
open Church Church.OrderedRepair Church.Reserve Church.Buchholz
open Control (Chain up Fits)
open Readout (tower)

variable {n t k m : ℕ} {a : CountableOT}

/-- For the final three positions of the six-node path, allow the
second coordinate to exceed the largest physical paint. -/
def high (h : ℕ) : F := ⟨h,h+3,h⟩

theorem initial (hn : 2 ≤ n) :
    let h := 4*n-4
    let r := flat (h-1)
    let w := flat h
    let s := high h
    OrderedRepair.Good h r 0 ∧ OrderedRepair.Good h w 0 ∧ Edge r w ∧ Edge w w ∧ Edge w s ∧ Edge s s ∧
    Grand r 0 w ∧ Grand w 0 s ∧
    ∀ i < n, OrderedRepair.Good h s i ∧ Grand s i s := by
  simp only [OrderedRepair.Good, Grand, eff, high, flat, Edge, Box, floor]
  repeat' apply And.intro
  all_goals first | omega | (intro i hi; cases i <;> simp only <;> omega)

private theorem paid {x S : ℕ} (hx : 6 ≤ x) (hS : S ≤ 3*x) :
    2*S*S+4 ≤ x^x := by
  have sq : 36 ≤ x*x := Nat.mul_le_mul hx hx
  calc
    2*S*S+4 ≤ 2*(3*x)*(3*x)+4 := Nat.add_le_add_right
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ hS) hS) 4
    _ = 18*(x*x)+4 := by rw [show 18 = 2*3*3 from rfl]; ac_rfl
    _ ≤ 36*(x*x) := by omega
    _ ≤ x*x*(x*x) := Nat.mul_le_mul_right _ sq
    _ = x^4 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    _ ≤ x^x := Nat.pow_le_pow_right (by omega) (by omega)

/-- A pair of calls one row below the target absorbs the larger initial
tree without an initial hypothesis that its charge is at most 4n-2. -/
theorem ceiling (hn : 2 ≤ n) (tn : t ≤ n)
    (chain : Chain (2*n) a (6*n+1) k) (lt : a.val < (tower (4*n-3)).val)
    (mk : m ≤ k) : t^(t^m) < (tower (4*n-2)).F (4*n-2) := by
  let x := 4*n-2
  let b := tower (4*n-3)
  let z := b.F x
  have hx : 6 ≤ x := by unfold x; omega
  have h : x^x ≤ z := (le_max_left ..).trans
    (Dynamic.start_fuel (by omega : 5 ≤ x) (by omega : 1 ≤ 4*n-3))
  have mass : 2*(6*n+1)*(6*n+1)+4 ≤ z :=
    (paid hx (by unfold x; omega)).trans h
  have large : 256 ≤ z := by
    have := Nat.mul_le_mul (show 26 ≤ 2*(6*n+1) by omega) (show 13 ≤ 6*n+1 by omega)
    omega
  have fit : Fits (2*n) (6*n+1) z := by
    have := (b.F_bounds x (by omega)).1
    change x+1 ≤ z at this
    unfold x at this
    exact ⟨large, by omega, mass⟩
  have first := chain.readout (by omega) fit m mk
  have pay : (up a).F z ≤ b.F z := Control.inherit_bound lt
    (by have := chain.cost_bound; omega) (by omega)
  have last : (up b).F x < (tower x).F x := by
    have l : (up b).val < (tower x).val := Less.arg (Less.index (by unfold x; omega))
    exact F_strict l (by omega) (show 3 ≤ x by omega)
  rw [(up b).F_successor b rfl] at last
  have ge : b.F z ≤ CountableOT.iter b.F x x := Reset.grow b (by omega : 2 ≤ x) (by omega : 2 ≤ x)
  have le : t^(t^m) ≤ (2*n)^((2*n)^m) :=
    (Nat.pow_le_pow_left (by omega : t ≤ 2*n) _).trans
      (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_left (by omega) m))
  exact lt_of_le_of_lt le (first.trans_le (pay.trans ge) |>.trans last)

end Bridge.AfterFirst
