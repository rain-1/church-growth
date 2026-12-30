import Bridge.Width548
import Church.Seventh

/-! Report 550. The seven-constructor row crosses the diagonal three
inputs back exactly through input nine. Bounds concern the extracted row,
not a ceiling on the original program. -/
namespace Bridge.Crossover
open Church Church.Buchholz Church.Buchholz.Term CountableOT
open Readout (tower)
open Control (up)
open Reset (branch grant grow capRow Calc)
variable {n j x h : ℕ}

def ridge (j h : ℕ) : CountableOT :=
  ⟨Fifth.ceiling (j-2) h, Fifth.ceiling_ot (j-2) h, Less.index (by decide)⟩

def seven (j : ℕ) := Seventh.row (j-2)

private theorem before (hj : 2 ≤ j) (small : x ≤ h) :
    (up (branch j x)).val < (ridge j h).val := by
  have cmp (i r h : ℕ) (lt : r ≤ h) :
      seed (i+1) id r < Fifth.tower i h (cap i) := by
    induction r generalizing h with
    | zero =>
      cases h <;> exact Less.index (Nat.succ_pos i)
    | succ r ih =>
      cases h with
      | zero => omega
      | succ h => exact Less.arg (ih h (by omega))
  change cons 0 (seed (j-1) id x) _ < Fifth.ceiling (j-2) h
  rw [show j-1=j-2+1 by omega]
  exact Less.arg (cmp _ _ _ small)

/-- The diagonal index j, its request x and the larger starting value y
are independent. No row monotonicity assumption is needed. -/
theorem reach {y : ℕ} (hj : 2 ≤ j) (hx : 2 ≤ x) (le : x+4 ≤ y) (sizeH : x ≤ h) :
    (tower j).F x < (ridge j h).F y := by
  let a := branch j x
  have lim : ∀ s, (tower j).val ≠ plusOne s := by
    intro s e
    have hv : view (tower j).val = .lim (collapse 0 (j-1) id) := rfl
    rw [e,CountableOT.view_plusOne] at hv
    contradiction
  have hit : (tower j).F x = a.F x := (tower j).F_limit (by intro h; cases h) lim x
  have size : nodes a.val = x+2 := by
    change nodes (seed (j-1) id x) + 0 + 1 = _
    rw [nodes_seed (u:=j-1) .hole]
    change x*1+1+0+1 = _
    omega
  have c : cost (up a).val ≤ y := by
    refine (cost_nodes _).trans ?_
    change nodes (plusOne a.val) + 1 ≤ _
    rw [nodes_plus]; omega
  have win := F_strict (a:=ridge j h) (d:=up a) (before hj sizeH) (by omega) c
  rw [(up a).F_successor a rfl] at win
  exact lt_of_le_of_lt (hit.le.trans ((Reset.double a hx (by omega : x ≤ y) (by omega)
    (by omega)).trans (grow a (by omega : 2 ≤ y) (by omega : 2 ≤ y)))) win

theorem atFive (hx : 2 ≤ x) (le : x ≤ 6) :
    (tower 2).F x < (Seventh.row 0).F (5^5) := by
  apply reach (h:=6) (by decide : 2 ≤ 2) hx _ le
  exact (show x+4 ≤ 10 by omega).trans (by decide)

theorem enough (hn : 5 ≤ n) (hj : 2 ≤ j) (le : j ≤ n) (sizeH : j ≤ h) :
    (tower j).F j < (ridge j h).F (n^n) := by
  have sq : n*n ≤ n^n := by
    rw [← Nat.pow_two]; exact Nat.pow_le_pow_right (by omega) (by omega)
  have := Nat.mul_le_mul_right n hn
  exact reach hj hj (by omega) sizeH

theorem wins (hn : 5 ≤ n) (small : n ≤ 9) :
    (tower (n-3)).F (n-3) < (seven (n-3)).F (n^n) :=
  enough (h:=6) hn (by omega) (by omega) (by omega)

private theorem funding (hj : 6 ≤ j) (hn : n ≤ j^j+2) :
    n^n ≤ grant j ∧ Church.Dynamic.calls n + 2 ≤ grant j := by
  let f := up (capRow j)
  let t (r : ℕ) := iter f.F r j
  have ge (r : ℕ) : j + r ≤ t r := by
    have := iter_ge (g:=f.F) (fun u hu => (f.F_bounds u hu).1) r j (by omega)
    unfold t
    omega
  have pay (r : ℕ) : (t r)^(t r) + 2 ≤ t (r+1) := by
    have := ge r
    have cmp := F_strict (a:=capRow j) (d:=tower 2) (Reset.cap_above (by omega) (by omega))
      (by omega : 2 ≤ t r) (show 2 ≤ t r by omega)
    have win := Hydra61.one_call (i:=2) (x:=t r) (n:=t r) (by decide) (by omega) le_rfl
    have more : (capRow j).F (t r) ≤ t (r+1) := by
      change _ ≤ (up (capRow j)).F (t r)
      rw [(up (capRow j)).F_successor (capRow j) rfl]
      exact grow _ (by omega : 2 ≤ t r) (by omega : 1 ≤ t r)
    omega
  have step {r k : ℕ} (a : n ≤ t r) (b : k ≤ t r) : n^k + 2 ≤ t (r+1) := by
    have := ge r
    exact (Nat.add_le_add_right ((Nat.pow_le_pow_left a k).trans
      (Nat.pow_le_pow_right (by omega) b)) 2).trans (pay r)
  have big : n ≤ t 1 := hn.trans (pay 0)
  have m : n^n + 2 ≤ t 2 := step big big
  have b : n^(n^n) + 2 ≤ t 3 := step (r:=2) (big.trans (grow f (by omega : 2 ≤ j) (by decide : 1 ≤ 2)))
    (show n^n ≤ t 2 by omega)
  have c : n^(n^(n^n)-1) + 2 ≤ t 4 := step (r:=3) (big.trans (grow f (by omega : 2 ≤ j) (by decide : 1 ≤ 3))) (show n^(n^n)-1 ≤ t 3 by omega)
  have last : t 4 ≤ grant j := grow f (by omega : 2 ≤ j) (by omega : 4 ≤ j-2)
  have : t 2 ≤ t 4 := grow f (by omega : 2 ≤ j) (by decide : 2 ≤ 4)
  unfold Church.Dynamic.calls budget
  omega

theorem short (hj : 6 ≤ j) (hn : j ≤ n) (paidN : n ≤ j^j+2)
    (low : h < j) (hx : 2 ≤ x) (le : x ≤ n^n) :
    n^(n^Readout.iter (ridge j h).F (Church.Dynamic.calls n) x) < (tower j).F j := by
  let a := ridge j h
  let c := Church.Dynamic.calls n
  obtain ⟨start,paid⟩ := funding hj paidN
  have shape : a.val = D 0 (Clusters.unary (j-2+1) (h+1)) := Fifth.ceiling_eq _ _
  have aux (k : ℕ) : Width548.Front (j-1) (Clusters.unary (j-2+1) k) ∧
      nodes (Clusters.unary (j-2+1) k) = k := by
    induction k with
    | zero => exact ⟨trivial,rfl⟩
    | succ k ih =>
      refine ⟨⟨by omega, ih.1⟩, ?_⟩
      simp only [Clusters.unary,D,nodes,ih.2]
  have size : nodes a.val = h+2 := by rw [shape,D,nodes,(aux _).2]; rfl
  have bound : a.val ≤ (Width548.maxShort j).val := by
    refine Width548.short hj ?_ (.inr (by omega))
    rw [shape]
    exact ⟨Nat.zero_le _,(aux _).1⟩
  have chain (r : ℕ) : Calc j a r (iter a.F r x) := by
    induction r with
    | zero => exact .start (le.trans start)
    | succ r ih =>
      have lb := iter_ge (g:=a.F) (fun u hu => (a.F_bounds u hu).1) r x hx
      have big := Reset.grant_big (show 6 ≤ j by omega)
      have sq : j*j ≤ j^j := by
        rw [← Nat.pow_two]; exact Nat.pow_le_pow_right (by omega) (by omega)
      have := Nat.mul_le_mul_right j hj
      exact .call (d:=a) ih (by omega : 2 ≤ iter a.F r x) le_rfl (.inr rfl)
        (by omega) le_rfl
  have low : n ≤ iter a.F c x := by
    have := iter_ge (g:=a.F) (fun u hu => (a.F_bounds u hu).1) c x hx
    have pay : n ≤ c := by
      have := nPlus (n:=n) (by omega)
      exact le_trans (by omega : n ≤ budget n - 1) (Nat.lt_two_pow_self.le.trans
        (Nat.pow_le_pow_left (by omega : 2 ≤ n) _))
    omega
  have high : n ≤ n^iter a.F c x := by
    simpa using Nat.pow_le_pow_right (n:=n) (show n > 0 by omega)
      (show 1 ≤ iter a.F c x by omega)
  rw [← Readout.iter_same]
  exact Width548.ceiling (by omega) bound (Width548.include_calc (by omega)
    (.power (.power (chain c) (Nat.pow_le_pow_left low _)) (Nat.pow_le_pow_left high _))) paid

theorem threshold (hj : 6 ≤ j) (hn : j ≤ n) (paidN : n ≤ j^j+2) :
    (tower j).F j < Readout.iter (ridge j h).F (Church.Dynamic.calls n) (n^n) ↔ j ≤ h := by
  let a := ridge j h
  have sq : n*n ≤ n^n := by
    rw [← Nat.pow_two]; exact Nat.pow_le_pow_right (by omega) (by omega)
  have := Nat.mul_le_mul_right n (show 6 ≤ n by omega)
  constructor
  · intro win
    by_contra! small
    have loss := short hj hn paidN small (by omega : 2 ≤ n^n) le_rfl
    have more (k : ℕ) : k < n^k :=
      Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by omega) k)
    exact loss.not_ge (win.trans ((more _).trans (more _))).le
  · intro big
    have pos : 1 ≤ Church.Dynamic.calls n := Nat.pow_pos (by omega)
    rw [← Readout.iter_same]
    exact lt_of_lt_of_le (enough (by omega) (by omega) hn big)
      (grow a (by omega : 2 ≤ n^n) pos)

theorem loses (hn : 10 ≤ n) (hx : 2 ≤ x) (le : x ≤ n^n) :
    n^(n^Readout.iter (seven (n-3)).F (Church.Dynamic.calls n) x) < (tower (n-3)).F (n-3) := by
  have hj : 7 ≤ n-3 := by omega
  have sq : (n-3)*(n-3) ≤ (n-3)^(n-3) := by
    rw [← Nat.pow_two]; exact Nat.pow_le_pow_right (by omega) (by omega)
  have := Nat.mul_le_mul_right (n-3) hj
  exact short (h:=6) (by omega) (by omega) (by omega) (by omega) hx le

end Bridge.Crossover
