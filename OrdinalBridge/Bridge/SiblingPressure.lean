import Bridge.Reset
import Church.Pressure

/-! Report 541. The second exact cutoff. At branch n, changing the
terminal sibling count from n to n-1 is enough to lose even the
adaptive comparison of report 537. -/
namespace Bridge.SiblingPressure
open Church.Buchholz Church.Buchholz.Term CountableOT
open Church.Buchholz.Pressure (body repeat_view)
open Church.Readout (tower)
open Control (up)
open Reset (branch grant capRow grow Calc)

variable {n k r x y : ℕ} {a b d : CountableOT}

def row (n k : ℕ) : CountableOT :=
  (branch n n).next k (by intro h; cases h)

theorem shape (hn : 1 ≤ n) (k : ℕ) :
    (row n k).val = D 0 (body (n-1) k (n-1)) := by
  change step (D 0 (seed (n-1) id n)) k = _
  have aux := repeat_view (n-1) (n-1)
  rw [Nat.sub_add_cancel hn] at aux
  simp only [step, D, view, aux, consView, wrapView]

theorem hit (hn : 1 ≤ n) : (row n n).F n = (tower n).F n := by
  have towerlim : ∀ s, (tower n).val ≠ plusOne s := by
    intro s h
    have hv : view (tower n).val = .lim (collapse 0 (n-1) id) := rfl
    rw [h, CountableOT.view_plusOne] at hv
    contradiction
  have firstlim : ∀ s, (branch n n).val ≠ plusOne s := by
    intro s h
    have aux := repeat_view (n-1) (n-1)
    rw [Nat.sub_add_cancel hn] at aux
    have hv : view (branch n n).val = .lim (fun k => D 0 (body (n-1) k (n-1))) := by
      change view (D 0 (seed (n-1) id n)) = _
      simp only [D, view, aux, consView, wrapView]
    rw [h, CountableOT.view_plusOne] at hv
    contradiction
  exact (((tower n).F_limit (by intro h; cases h) towerlim n).trans
    ((branch n n).F_limit (by intro h; cases h) firstlim n)).symm

theorem one_less (hn : 3 ≤ n) (hk : k < n) :
    (up (up (row n k))).F n < (tower n).F n := by
  apply Pressure.F_strict
  · change plusOne (plusOne (row n k).val) < _
    rw [shape (by omega)]
    change cons 0 (body (n-1) k (n-1)) _ < cons 0 (cap (n-1)) _
    apply Less.arg
    cases h : n-1 with
    | zero => omega
    | succ m => exact Less.index (Nat.lt_succ_self _)
  · omega
  · change Pressure.Fits n (plusOne (plusOne (row n k).val))
    rw [shape (by omega)]
    exact Pressure.plus_two_fits hn hk

private theorem seed_lt (i m j : ℕ) : seed (i+1) id m < body (i+1) (j+1) m := by
  induction m with
  | zero => exact Less.index (Nat.zero_lt_succ i)
  | succ _ ih => exact Less.arg ih

theorem cap_lt (hn : 2 ≤ n) :
    (up (up (capRow n))).val < (row n (n-1)).val := by
  rw [shape (by omega)]
  change cons 0 (seed (n-1) id (n-1)) _ < cons 0 (body (n-1) (n-1) (n-1)) _
  apply Less.arg
  cases h : n-1 with
  | zero => omega
  | succ m => exact seed_lt _ _ _

private theorem seed_shape (u t : ℕ) :
    nesting (seed u id t) = t+1 ∧ cost (seed u id t) ≤ max 2 t := by
  induction t with
  | zero => exact ⟨rfl, le_rfl⟩
  | succ t ih =>
    simp only [seed, id, D, nesting, cost, ih.1]
    omega

private theorem funded (hn : 6 ≤ n) (lt : (up (up (capRow n))).val < a.val) :
    grant n + grant n ≤ a.F n := by
  have paid : cost (up (up (capRow n))).val ≤ n := by
    change max (nesting (seed (n-1) id (n-1))) (max (cost (seed (n-1) id (n-1))) 4) ≤ n
    have := seed_shape (n-1) (n-1)
    omega
  have win := F_strict (a:=a) (d:=up (up (capRow n))) lt
    (by omega : 2 ≤ n) paid
  let g := up (capRow n)
  have low : 2 ≤ grant n := by
    have h := iter_ge (g:=g.F) (fun u hu => (g.F_bounds u hu).1) (n-2) n (by omega)
    exact le_trans (by omega) h
  have dbl := (g.F_bounds (grant n) low).2 (by intro h; cases h)
  rw [(up g).F_successor g rfl] at win
  exact dbl.trans ((grow g (by omega : 2 ≤ n) (by omega : n-2+1 ≤ n)).trans win.le)


private theorem row_le (hn : 1 ≤ n) {i j : ℕ} (h : i ≤ j) :
    (row n i).val ≤ (row n j).val := by
  have cmp (m : ℕ) : body (n-1) i m ≤ body (n-1) j m := by
    induction m with
    | zero =>
      induction j, h using Nat.le_induction with
      | base => exact .inr rfl
      | succ j _ ih => exact .inl (le_lt ih (copies_strict _ _ _))
    | succ m ih =>
      rw [body, body]
      rcases ih with lt|eq
      · exact .inl (Less.arg lt)
      · rw [eq]; exact .inr rfl
  rw [shape hn, shape hn]
  rcases cmp (n-1) with lt|eq
  · exact .inl (Less.arg lt)
  · rw [eq]; exact .inr rfl

/-- Two calls of a larger row cover a smaller request even if
the chosen row changes at every step. -/
private theorem cover (h : d.val ≤ a.val) (hx : 2 ≤ x) (hxy : x ≤ y)
    (hy : 6 ≤ y) (sz : nodes d.val + 2 ≤ y) : d.F x ≤ a.F (a.F y) := by
  have basic := Reset.double d hx hxy hy (by omega)
  rcases h with lt|eq
  · have c : cost (up d).val ≤ y := by
      apply le_trans (cost_nodes _)
      change nodes (plusOne d.val) + 1 ≤ _
      rw [nodes_plus]
      omega
    have le : (up d).val ≤ a.val :=
      Church.Buchholz.flip (fun l => contra lt (plusOne_cut l))
    have same : (up d).F y ≤ a.F y := by
      rcases le with l|e
      · exact (F_strict (a:=a) (d:=up d) l (by omega) c).le
      · rw [show up d = a from Subtype.ext e]
    rw [(up d).F_successor d rfl] at same
    exact basic.trans ((grow d (by omega : 2 ≤ y) (by omega : 2 ≤ y)).trans
      (same.trans (grow a (by omega : 2 ≤ y) (show 1 ≤ 2 by decide))))
  · rw [← show d = a from Subtype.ext eq]
    exact basic

/-- The ceiling proof is parametric in the dominant row. -/
private theorem simulate (hn : 6 ≤ n) (p : Calc n b k x) (ba : b.val ≤ a.val)
    (large : (tower 2).val < a.val) (h : grant n ≤ y) :
    x ≤ iter a.F (2*k) y := by
  have low : 6 ≤ grant n := by
    have := iter_ge (g:=(up (capRow n)).F)
      (fun u hu => ((up (capRow n)).F_bounds u hu).1) (n-2) n (by omega)
    unfold grant
    omega
  induction p with
  | start le => exact le.trans h
  | @call k x t v d prev lo req bound size out ih =>
    have ge := iter_ge (g:=a.F) (fun u hu => (a.F_bounds u hu).1) (2*k) y (by omega)
    rw [Nat.mul_succ]
    exact out.trans (cover (a:=a) (d:=d) (le_le bound ba) lo (req.trans ih) (by omega) (by omega))
  | @power k x v prev out ih =>
    let z := iter a.F (2*k) y
    have ge : y + 2*k ≤ z := iter_ge (g:=a.F) (fun u hu => (a.F_bounds u hu).1) (2*k) y (by omega)
    have cmp := F_strict (a:=a) (d:=tower 2) large (by omega : 2 ≤ z) (show 2 ≤ z by omega)
    have win := Hydra61.one_call (i:=2) (x:=z) (n:=z) (by decide) (by omega) le_rfl
    rw [Nat.mul_succ]
    exact out.trans ((Nat.pow_le_pow_left ih _).trans
      ((Nat.pow_le_pow_right (by omega : z > 0) ih).trans ((win.trans cmp).le.trans
        (grow a (by omega : 2 ≤ z) (show 1 ≤ 2 by decide)))))

theorem budget_bound (hn : 6 ≤ n) (lt : (up (up (capRow n))).val < a.val)
    (win : (up (up a)).F n < (tower n).F n)
    (p : Calc n b k x) (ba : b.val ≤ a.val) (hk : k ≤ grant n) :
    x < (tower n).F n := by
  let g := up a
  have above : (tower 2).val < a.val := by
    have cmp := Reset.cap_above (i:=2) hn (by omega)
    exact trans (trans (trans cmp (plusOne_lt _)) (plusOne_lt _)) lt
  have paid : grant n + grant n ≤ g.F n := by
    unfold g
    rw [(up a).F_successor a rfl]
    exact (funded hn lt).trans (grow a (by omega : 2 ≤ n) (by omega : 1 ≤ n))
  have ge := (g.F_bounds n (by omega)).1
  have sim := simulate hn p ba above
    (by omega : grant n ≤ g.F n)
  have pay : x ≤ g.F (g.F n) := by
    rw [show g.F (g.F n) = iter a.F (g.F n) (g.F n) from (up a).F_successor a rfl _]
    exact sim.trans (grow a (by omega : 2 ≤ g.F n) (by omega : 2*k ≤ g.F n))
  have endgame : (up g).F n < (tower n).F n := win
  rw [(up g).F_successor g rfl] at endgame
  exact lt_of_le_of_lt (pay.trans (grow g (by omega : 2 ≤ n) (by omega : 2 ≤ n))) endgame

theorem ceiling (hn : 6 ≤ n) (hr : r < n)
    (p : Calc n (row n r) k x) (hk : k ≤ grant n) : x < (tower n).F n :=
  budget_bound (a:=row n (n-1)) hn (cap_lt (by omega)) (one_less (by omega) (by omega))
    p (row_le (by omega) (by omega)) hk

theorem nodes_body (i k m : ℕ) : nodes (body i k m) = k+m := by
  induction m with
  | zero =>
    simp only [body,nodes_copies,nodes, Nat.zero_add,Nat.mul_one, Nat.add_zero]
  | succ m ih =>
    rw [body, D, nodes, ih, nodes]
    omega

/-- For the same adaptive calculations as report 537, the threshold
persists one step deeper, now as the number of waiting siblings. -/
theorem threshold (hn : 6 ≤ n) (r : ℕ) :
    (∃ k x, k ≤ grant n ∧ Calc n (row n r) k x ∧ (tower n).F n < x) ↔ n ≤ r := by
  constructor
  · rintro ⟨k,x,hk,p,win⟩
    by_contra! h
    exact (ceiling hn h p hk).not_gt win
  · intro h
    let a := row n n
    have low : 2*n+2 ≤ grant n := by
      have g := Reset.grant_big hn
      have sq : n*n ≤ n^n := by
        rw [← Nat.pow_two]
        exact Nat.pow_le_pow_right (by omega) (by omega)
      have := Nat.mul_le_mul_right n hn
      omega
    have size : nodes a.val + 2 ≤ grant n := by
      unfold a
      rw [shape (by omega), D, nodes, nodes_body, nodes]
      omega
    have ge := (a.F_bounds n (by omega)).1
    have p : Calc n (row n r) 1 (a.F n) :=
      .call (d:=a) (.start (x:=n) (by omega)) (by omega : 2 ≤ n) le_rfl
        (row_le (by omega) h) (size.trans (le_max_left ..)) le_rfl
    refine ⟨2, a.F (a.F n), by omega, .call (d:=a) p (by omega : 2 ≤ a.F n)
      le_rfl (row_le (by omega) h) (size.trans (le_max_left ..)) le_rfl, ?_⟩
    rw [← hit (by omega : 1 ≤ n)]
    exact (a.F_bounds (a.F n) (by omega)).1

end Bridge.SiblingPressure
