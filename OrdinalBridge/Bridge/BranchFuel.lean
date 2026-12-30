import Church.Branch
import Bridge.Hydra61

/-!
Report 533. Three applications of finite row two pay for all the
iterations funded by the spare leaves of the initial hydra.
-/
namespace Bridge.Dynamic
open Church Church.Buchholz Church.Buchholz.Term

private def one : CountableOT := Control.up CountableOT.zero
private def two : CountableOT := Control.up one
private def three : CountableOT := Control.up two

private theorem exp_two (x : ℕ) (hx : 2 ≤ x) : 2^x ≤ two.F x := by
  rw [two.F_successor one rfl]
  have claim (k : ℕ) : 2^k ≤ CountableOT.iter one.F k x := by
    induction k with
    | zero => rw [CountableOT.iter, pow_zero]; omega
    | succ k ih =>
      have ge := CountableOT.iter_ge (g:=one.F) (fun u hu => (one.F_bounds u hu).1) k x hx
      have dbl := (one.F_bounds (CountableOT.iter one.F k x) (by omega)).2
        (by intro h; cases h)
      rw [Nat.pow_succ, CountableOT.iter]
      omega
  exact claim x

private theorem apply_exp {x y : ℕ} (h : x ≤ y) (hy : 2 ≤ y) :
    2^x ≤ two.F y :=
  (Nat.pow_le_pow_right (by decide) h).trans (exp_two y hy)

private theorem exp_three {x m k : ℕ} (hx : 2 ≤ x) (hk : k+3 ≤ x)
    (hm : m ≤ CountableOT.iter two.F k x) : 2^(2^(2^m)) ≤ three.F x := by
  rw [three.F_successor two rfl]
  have ge (j : ℕ) : 2 ≤ CountableOT.iter two.F j x := by
    have := CountableOT.iter_ge (g:=two.F) (fun u hu => (two.F_bounds u hu).1) j x hx
    omega
  have grow : Monotone (fun j => CountableOT.iter two.F j x) := by
    apply monotone_nat_of_le_succ
    intro j
    exact Nat.le_of_lt (two.F_bounds _ (ge j)).1
  apply le_trans _ (grow hk)
  exact apply_exp (apply_exp (apply_exp hm (ge k)) (ge (k+1))) (ge (k+2))

private theorem tower_above {i x : ℕ} (hi : 1 ≤ i) (hx : 4 ≤ x) :
    three.F x < (Readout.tower i).F x := by
  have above : three.val < (Readout.tower i).val := by
    change three.val < D 0 (D (i-1+1) Term.nil)
    rw [Nat.sub_add_cancel hi]
    exact Less.arg Less.nil
  exact F_strict above (by omega) hx

private theorem poly (m : ℕ) (hm : 5 ≤ m) : m+m*m ≤ 2^m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have := Nat.mul_le_mul_right k hk
    rw [Nat.pow_succ, Nat.succ_mul, Nat.mul_succ]
    omega

private theorem cover {m n : ℕ} (hn : 5 ≤ n) (hm : n ≤ m) :
    n^(n^m-1) ≤ 2^(2^(2^m)) := by
  have b : n ≤ 2^m := le_trans hm Nat.lt_two_pow_self.le
  have a : n^m ≤ 2^(m*m) :=
    (Nat.pow_le_pow_left b m).trans_eq (Nat.pow_mul ..).symm
  calc
    n^(n^m-1) ≤ n^(n^m) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ (2^m)^(n^m) := Nat.pow_le_pow_left b _
    _ = 2^(m*n^m) := (Nat.pow_mul ..).symm
    _ ≤ 2^(2^m * 2^(m*m)) :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul Nat.lt_two_pow_self.le a)
    _ = 2^(2^(m+m*m)) := by rw [Nat.pow_add]
    _ ≤ 2^(2^(2^m)) :=
      Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide)
        (poly m (by omega)))

/-- One tower call pays for the later requests independently of the index. -/
theorem fuel {n i : ℕ} (hn : 5 ≤ n) (hi : 1 ≤ i) :
    n^(Church.budget n - 1) < (Church.Readout.tower i).F (n^n) := by
  have hm : n ≤ n^n := by
    simpa using Nat.pow_le_pow_right (n:=n) (show n > 0 by omega) (show 1 ≤ n by omega)
  have e := exp_three (x:=n^n) (k:=0) (m:=n^n) (by omega) (by omega) (le_refl _)
  exact lt_of_le_of_lt ((cover hn hm).trans e) (tower_above hi (by omega))

/-- Starting at n itself, spend two applications of row two to reach n^n,
then three more to cover the full number of generated calls. -/
theorem start_fuel {n i : ℕ} (hn : 5 ≤ n) (hi : 1 ≤ i) :
    max (n^n) (Church.Dynamic.calls n) ≤ (Church.Readout.tower i).F n := by
  have hm : n ≤ n^n := by
    simpa using Nat.pow_le_pow_right (n:=n) (show n > 0 by omega) (show 1 ≤ n by omega)
  have pay : n^n ≤ CountableOT.iter two.F 2 n := by
    have first := exp_two n (by omega)
    have h := poly n hn
    calc
      n^n ≤ (2^n)^n := Nat.pow_le_pow_left Nat.lt_two_pow_self.le n
      _ = 2^(n*n) := (Nat.pow_mul ..).symm
      _ ≤ two.F (two.F n) := apply_exp (by omega) (by omega)
  have e := exp_three (x:=n) (k:=2) (by omega) hn pay
  have full : Church.Dynamic.calls n ≤ (Readout.tower i).F n :=
    ((cover hn hm).trans e).trans (tower_above hi (by omega)).le
  have lo : n^n ≤ Church.Dynamic.calls n := by
    have := nPlus (n:=n) (by omega)
    exact Nat.pow_le_pow_right (by omega) (show n ≤ budget n - 1 by omega)
  exact max_le (lo.trans full) full

end Bridge.Dynamic
