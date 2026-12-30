import Bridge.BranchSize
import Bridge.BranchFuel

/-! Report 537. Simulating a smaller request with two calls,
without a monotonicity hypothesis on the row. -/
namespace Bridge.Reset
open Church Church.Buchholz Church.Buchholz.Term CountableOT
open Control (up)

variable {a b : CountableOT} {k n x y : ℕ}

theorem grow (a : CountableOT) (hy : 2 ≤ y) :
    Monotone (fun k => iter a.F k y) := by
  apply monotone_nat_of_le_succ
  intro k
  have le := iter_ge (g:=a.F) (fun u hu => (a.F_bounds u hu).1) k y hy
  exact Nat.le_of_lt (a.F_bounds (iter a.F k y) (by omega)).1

private theorem join (f : ℕ → ℕ) (u v t : ℕ) :
    iter f (u+v) t = iter f v (iter f u t) := by
  induction v with
  | zero => rfl
  | succ v ih => rw [Nat.add_succ, iter, ih, iter]

private theorem twice (a : CountableOT) (hy : 2 ≤ y) :
    a.F (a.F y) ≤ (up a).F y := by
  rw [(up a).F_successor a rfl]
  exact grow a hy hy

private def small : CountableOT := up zero
private def two : CountableOT := up small

private theorem inside (lt : b.val < a.val) (lim : ∀ s, a.val ≠ plusOne s) :
    (up b).val < a.val := by
  rcases Church.Buchholz.flip (b:=plusOne b.val) (a:=a.val)
      (fun h => contra lt (plusOne_cut h)) with l | e
  · exact l
  · exact (lim _ e.symm).elim

private theorem fuel (nz : a.val ≠ nil) (lim : ∀ s, a.val ≠ plusOne s)
    (hy : 6 ≤ y) : (y+1)*y+2 ≤ a.F y := by
  have lt0 : zero.val < a.val := (min_le a.val).resolve_right (Ne.symm nz)
  have lt2 : two.val < a.val := inside (b:=small) (inside (b:=zero) lt0 lim) lim
  have cmp := F_strict (a:=a) (d:=two) lt2 (by omega : 2 ≤ y) (show 3 ≤ y by omega)
  have exp (k : ℕ) : 2^k ≤ iter small.F k y := by
    induction k with
    | zero => rw [iter, pow_zero]; omega
    | succ k ih =>
      have ge := iter_ge (g:=small.F) (fun u hu => (small.F_bounds u hu).1) k y (by omega)
      have dbl := (small.F_bounds (iter small.F k y) (by omega)).2 (by intro h; cases h)
      rw [Nat.pow_succ, iter]
      omega
  have poly (j : ℕ) (hj : 6 ≤ j) : (j+1)*j+2 ≤ 2^j := by
    induction j, hj using Nat.le_induction with
    | base => decide
    | succ j hj ih =>
      rw [Nat.pow_succ, Nat.succ_mul, Nat.succ_mul, Nat.mul_succ]
      rw [Nat.succ_mul] at ih
      have := Nat.mul_le_mul_right j hj
      omega
  rw [two.F_successor small rfl] at cmp
  exact (poly y hy).trans ((exp y).trans cmp.le)

/-- Every smaller request can be simulated for the price of two calls.
The node count ignores index labels. -/
theorem double (a : CountableOT) (hx : 2 ≤ x) (hxy : x ≤ y) (hy : 6 ≤ y)
    (costA : nodes a.val ≤ y) : a.F x ≤ a.F (a.F y) := by
  induction a using countable_wf.induction generalizing x y with
  | h a ih =>
    by_cases nz : a.val = nil
    · have eq : a = zero := Subtype.ext nz
      rw [eq, F_zero, F_zero, F_zero]
      omega
    by_cases succ : ∃ t, a.val = plusOne t
    · obtain ⟨t,e⟩ := succ
      have l : t < a.val := e.symm ▸ plusOne_lt t
      let b : CountableOT := ⟨t,plusOne_ot (e ▸ a.property.1),trans l a.property.2⟩
      have cb : nodes b.val ≤ y := by
        rw [e,nodes_plus] at costA
        change nodes t ≤ y
        omega
      have sim (k : ℕ) : iter b.F k x ≤ iter b.F (2*k) y := by
        induction k with
        | zero => exact hxy
        | succ k step =>
          have lb := iter_ge (g:=b.F) (fun u hu => (b.F_bounds u hu).1) k x hx
          have ub := iter_ge (g:=b.F) (fun u hu => (b.F_bounds u hu).1) (2*k) y (by omega)
          rw [Nat.mul_succ]
          exact ih b l (by omega : 2 ≤ iter b.F k x) step (by omega) (by omega)
      rw [a.F_successor b e x, a.F_successor b e (a.F y),
          a.F_successor b e y, ← join]
      have ge := iter_ge (g:=b.F) (fun u hu => (b.F_bounds u hu).1) y y (by omega)
      exact (sim x).trans (grow b (by omega : 2 ≤ y) (by omega))
    · have lim := not_exists.mp succ
      let b := a.next x nz
      have l : b.val < a.val := a.next_lt x nz
      have h := (nodes_step_tight a.property.1 a.property.2 nz lim x).trans
        (Nat.mul_le_mul (by omega : x+1 ≤ y+1) costA)
      have sz : nodes b.val + 2 ≤ a.F y :=
        (Nat.add_le_add_right h 2).trans (fuel nz lim hy)
      have ge := (a.F_bounds y (by omega)).1
      have c : cost (up b).val ≤ a.F y := by
        apply le_trans (cost_nodes _)
        change nodes (plusOne b.val) + 1 ≤ _
        rw [nodes_plus]
        omega
      rw [a.F_limit nz lim x]
      exact (ih b l hx (by omega : x ≤ a.F y) (by omega) (by omega)).trans
        ((twice b (by omega)).trans
          (F_strict (a:=a) (d:=up b) (inside (b:=b) l lim) (by omega) c).le)

open Readout (tower)

def branch (n r : ℕ) := (tower n).next r (by intro h; cases h)
/-- The branch immediately preceding the one used by the diagonal. -/
def capRow (n : ℕ) := branch n (n-1)
def grant (n : ℕ) := iter (up (capRow n)).F (n-2) n

private theorem seed_shape (u t : ℕ) :
    nesting (seed u id t) = t+1 ∧ cost (seed u id t) ≤ max 2 t := by
  induction t with
  | zero => exact ⟨rfl, le_rfl⟩
  | succ t ih =>
    simp only [seed, id, D, nesting, cost, ih.1]
    omega

private theorem cap_below (hn : 6 ≤ n) : (up (up (capRow n))).F n < (tower n).F n := by
  have cmp : (up (up (capRow n))).val < (tower n).val := by
    change cons 0 (seed (n-1) id (n-1)) _ < cons 0 (cap (n-1)) _
    apply Less.arg
    cases e : n-1 with
    | zero => omega
    | succ k => exact Less.index (Nat.lt_succ_self _)
  have size : cost (up (up (capRow n))).val ≤ n := by
    change max (nesting (seed (n-1) id (n-1))) (max (cost (seed (n-1) id (n-1))) 4) ≤ n
    have := seed_shape (n-1) (n-1)
    omega
  exact F_strict cmp (by omega) size

theorem cap_above (hn : 6 ≤ n) {i : ℕ} (hi : i < n) :
    (tower i).val < (capRow n).val := by
  have lt : (tower i).val < (tower n).val := Less.arg (Less.index (by omega))
  have lim : ∀ t, (tower n).val ≠ plusOne t := by
    intro t h
    have hv : view (tower n).val = .lim (collapse 0 (n-1) id) := rfl
    rw [h, CountableOT.view_plusOne] at hv
    contradiction
  exact uniform_step (tower n).property.1 (tower n).property.2 (by intro h; cases h)
    lim (tower i).property.1 lt (show 2 ≤ n-1 by omega)

/-- A calculation can choose a fresh row and request at each step.
The output can be discarded or decreased arbitrarily. -/
inductive Calc (n : ℕ) (bound : CountableOT) : ℕ → ℕ → Prop where
  | start {x : ℕ} (h : x ≤ grant n) : Calc n bound 0 x
  | call {k x t v : ℕ} {d : CountableOT} (prev : Calc n bound k x)
      (lo : 2 ≤ t) (req : t ≤ x) (row : d.val ≤ bound.val)
      (size : nodes d.val + 2 ≤ max (grant n) x) (out : v ≤ d.F t) :
      Calc n bound (k+1) v
  | power {k x v : ℕ} (prev : Calc n bound k x) (out : v ≤ x^x) : Calc n bound (k+1) v

private theorem call_bound (h : b.val ≤ a.val) (hx : 2 ≤ x) (hxy : x ≤ y)
    (hy : 6 ≤ y) (sz : nodes b.val + 2 ≤ y) : b.F x ≤ a.F (a.F y) := by
  have basic := double b hx hxy hy (by omega)
  rcases h with lt|eq
  · have c : cost (up b).val ≤ y := by
      apply le_trans (cost_nodes _)
      change nodes (plusOne b.val) + 1 ≤ _
      rw [nodes_plus]
      omega
    have le : (up b).val ≤ a.val :=
      Church.Buchholz.flip (fun l => contra lt (plusOne_cut l))
    have same : (up b).F y ≤ a.F y := by
      rcases le with l|e
      · exact (F_strict (a:=a) (d:=up b) l (by omega) c).le
      · rw [show up b = a from Subtype.ext e]
    exact basic.trans ((twice b (by omega)).trans (same.trans
      ((grow a (by omega : 2 ≤ y)) (show 1 ≤ 2 by decide))))
  · rw [← show b = a from Subtype.ext eq]
    exact basic

theorem grant_big (hn : 6 ≤ n) : max (n^n) (Church.Dynamic.calls n) ≤ grant n := by
  have above := cap_above (i:=2) hn (by omega)
  have f := F_strict (a:=capRow n) (d:=tower 2) above (by omega : 2 ≤ n) (show 2 ≤ n by omega)
  have h : (capRow n).F n ≤ (up (capRow n)).F n := by
    rw [(up (capRow n)).F_successor (capRow n) rfl]
    exact grow (capRow n) (by omega : 2 ≤ n) (by omega : 1 ≤ n)
  exact (Dynamic.start_fuel (i:=2) (by omega : 5 ≤ n) (by decide)).trans
    (f.le.trans (h.trans (grow (up (capRow n)) (by omega : 2 ≤ n) (by omega : 1 ≤ n-2))))

private theorem grant_low (hn : 6 ≤ n) : 6 ≤ grant n := by
  have := iter_ge (g:=(up (capRow n)).F)
    (fun u hu => ((up (capRow n)).F_bounds u hu).1) (n-2) n (by omega)
  unfold grant
  omega

private theorem powers (hn : 6 ≤ n) (hy : 6 ≤ y) (le : x ≤ y) :
    x^x ≤ (capRow n).F ((capRow n).F y) := by
  have cmp := F_strict (a:=capRow n) (d:=tower 2) (cap_above hn (by omega))
    (by omega : 2 ≤ y) (show 2 ≤ y by omega)
  have win := Hydra61.one_call (i:=2) (x:=y) (n:=y) (by decide) (by omega) le_rfl
  calc
    x^x ≤ y^x := Nat.pow_le_pow_left le _
    _ ≤ y^y := Nat.pow_le_pow_right (by omega) le
    _ ≤ (capRow n).F y := (win.trans cmp).le
    _ ≤ _ := grow (capRow n) (by omega : 2 ≤ y) (show 1 ≤ 2 by decide)

private theorem simulate (hn : 6 ≤ n) (p : Calc n (capRow n) k x) (h : grant n ≤ y) :
    x ≤ iter (capRow n).F (2*k) y := by
  have low := grant_low hn
  induction p with
  | start le => exact le.trans h
  | @call k x t v d prev lo req row size out ih =>
    have ge := iter_ge (g:=(capRow n).F) (fun u hu => ((capRow n).F_bounds u hu).1)
      (2*k) y (by omega)
    rw [Nat.mul_succ]
    exact out.trans (call_bound (a:=capRow n) (b:=d) row lo (req.trans ih) (by omega) (by omega))
  | @power k x v prev out ih =>
    have ge := iter_ge (g:=(capRow n).F) (fun u hu => ((capRow n).F_bounds u hu).1)
      (2*k) y (by omega)
    rw [Nat.mul_succ]
    exact out.trans (powers hn (by omega) ih)

/-- Even a calculation using the penultimate branch, with a large
adaptive budget, stays strictly below the same-input diagonal. -/
theorem ceiling (hn : 6 ≤ n) (p : Calc n (capRow n) k x) (hk : k ≤ grant n) :
    x < (tower n).F n := by
  let a := capRow n
  let g := (up a).F
  let z := grant n
  have low : 6 ≤ z := grant_low hn
  have paid : z+z ≤ g z := ((up a).F_bounds z (by omega)).2 (by intro h; cases h)
  have sim := simulate hn p (by omega : z ≤ g z)
  have cover : x ≤ g (g z) := by
    change x ≤ (up a).F (g z)
    rw [(up a).F_successor a rfl]
    exact sim.trans (grow a (by omega : 2 ≤ g z) (by omega : 2*k ≤ g z))
  apply lt_of_le_of_lt cover
  have eq : g (g z) = (up (up a)).F n := by
    rw [(up (up a)).F_successor (up a) rfl]
    exact congrArg (fun k => iter g k n) (by omega : n-2+2 = n)
  rw [eq]
  exact cap_below hn

/-- Even replacing the generated row by B_(n-1), and allowing two
variable-base exponentiations at the end, does not bridge the gap. -/
theorem one_short (hn : 6 ≤ n) {i : ℕ} (hi : i < n) (hx : 2 ≤ x) (le : x ≤ n^n) :
    n^(n^Readout.iter (tower i).F (Church.Dynamic.calls n) x) < (tower n).F n := by
  let c := Church.Dynamic.calls n
  let a := capRow n
  have cap := cap_above (i:=2) hn (by omega)
  have f := F_strict (a:=a) (d:=tower 2) cap (by omega : 2 ≤ n) (show 2 ≤ n by omega)
  have g := F_strict (a:=up a) (d:=a) (plusOne_lt a.val) (by omega : 2 ≤ n)
    (by
      change max (nesting (seed (n-1) id (n-1))) (max (cost (seed (n-1) id (n-1))) 2) ≤ n
      have := seed_shape (n-1) (n-1)
      omega)
  have full : c ≤ (tower 2).F n :=
    (le_max_right ..).trans (Dynamic.start_fuel (i:=2) (by omega) (by decide))
  have top : (up a).F n ≤ grant n :=
    grow (up a) (by omega : 2 ≤ n) (by omega : 1 ≤ n-2)
  have hc : c+2 ≤ grant n := by omega
  have hstart : x ≤ grant n := le.trans ((le_max_left ..).trans (grant_big hn))
  have chain (j : ℕ) : Calc n (capRow n) j (iter (tower i).F j x) := by
    induction j with
    | zero => exact .start hstart
    | succ j ih =>
      have lb := iter_ge (g:=(tower i).F) (fun u hu => ((tower i).F_bounds u hu).1) j x hx
      exact .call (d:=tower i) ih (by omega : 2 ≤ iter (tower i).F j x) le_rfl
        (.inl (cap_above hn hi)) (show 4 ≤ max (grant n) _ by have := grant_low hn; omega)
        le_rfl
  have low : n ≤ iter (tower i).F c x := by
    have := iter_ge (g:=(tower i).F) (fun u hu => ((tower i).F_bounds u hu).1) c x hx
    have pay : n ≤ c := by
      have b := nPlus (n:=n) (by omega)
      exact le_trans (by omega : n ≤ budget n - 1) (Nat.lt_two_pow_self.le.trans
        (Nat.pow_le_pow_left (by omega : 2 ≤ n) _))
    omega
  have high : n ≤ n^iter (tower i).F c x := by
    simpa using Nat.pow_le_pow_right (n:=n) (show n > 0 by omega)
      (show 1 ≤ iter (tower i).F c x by omega)
  rw [← Readout.iter_same]
  exact ceiling hn (.power (.power (chain c) (Nat.pow_le_pow_left low _))
    (Nat.pow_le_pow_left high _)) hc

private theorem branch_le {r s : ℕ} (h : r ≤ s) :
    (branch n r).val ≤ (branch n s).val := by
  induction s, h using Nat.le_induction with
  | base => exact .inr rfl
  | succ s _ ih =>
    exact .inl (le_lt ih (Less.arg (seed_strict (u:=n-1) .hole s)))

private theorem widen (p : Calc n a k x) (le : a.val ≤ b.val) : Calc n b k x := by
  induction p with
  | start h => exact .start h
  | @call k x t v d prev lo req row size out ih =>
    exact .call (d:=d) ih lo req (le_le row le) size out
  | power _ out ih => exact .power ih out

/-- Exact threshold for a calculation whose available rows are bounded
by the r-th branch of B_n. Two calls already suffice on the winning side. -/
theorem threshold (hn : 6 ≤ n) (r : ℕ) :
    (∃ k x, k ≤ grant n ∧ Calc n (branch n r) k x ∧ (tower n).F n < x) ↔ n ≤ r := by
  constructor
  · rintro ⟨k,x,hk,p,win⟩
    by_contra! h
    exact (ceiling hn (widen p (branch_le (by omega : r ≤ n-1))) hk).not_gt win
  · intro h
    let a := branch n n
    have low : n+4 ≤ grant n := by
      have g := iter_ge (g:=(up (capRow n)).F)
        (fun u hu => ((up (capRow n)).F_bounds u hu).1) (n-2) n (by omega)
      unfold grant
      omega
    have shape : nodes a.val + 2 ≤ grant n := by
      change nodes (seed (n-1) id n) + 0 + 1 + 2 ≤ _
      rw [nodes_seed (u:=n-1) .hole]
      change n*1+1+0+1+2 ≤ _
      omega
    have lim : ∀ t, (tower n).val ≠ plusOne t := by
      intro t e
      have hv : view (tower n).val = .lim (collapse 0 (n-1) id) := rfl
      rw [e, CountableOT.view_plusOne] at hv
      contradiction
    have eq : (tower n).F n = a.F n :=
      (tower n).F_limit (by intro he; cases he) lim n
    have ge := (a.F_bounds n (by omega)).1
    have p : Calc n (branch n r) 1 (a.F n) :=
      .call (d:=a) (.start (x:=n) (by omega)) (by omega : 2 ≤ n) le_rfl
        (branch_le h) (shape.trans (le_max_left ..)) le_rfl
    refine ⟨2, a.F (a.F n), by omega, .call (d:=a) p (by omega : 2 ≤ a.F n)
      le_rfl (branch_le h) (shape.trans (le_max_left ..)) le_rfl, ?_⟩
    rw [eq]
    exact (a.F_bounds (a.F n) (by omega)).1

end Bridge.Reset
