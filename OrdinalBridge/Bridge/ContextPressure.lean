import Bridge.SiblingPressure

/-! Report 541. The third exact cutoff. Every copy contains a high
spine and a waiting list, but neither counts towards the cost of the
collapsing index. -/
namespace Bridge.ContextPressure
open Church.Buchholz Church.Buchholz.Term CountableOT
open Church.Buchholz.Pressure (body load run)
open Church.Readout (tower)
open Control (up)
open Reset (grant Calc)

variable {n k r i m x : ℕ} {a b d : Term}

def wait (i : ℕ) (z : Term) : ℕ → Term
  | 0 => z
  | k+1 => cons (i+1) nil (wait i z k)

def spine (i : ℕ) (z : Term) : ℕ → Term
  | 0 => z
  | k+1 => D (i+1) (spine i z k)

def ctx (i m : ℕ) (z : Term) := spine i (wait i z m) m

private theorem path (i m : ℕ) : Path i (ctx i m) := by
  have p (k : ℕ) : Path i (fun z => wait i z k) := by
    induction k with
    | zero => exact .hole
    | succ k ih => exact .pre ih _ _
  have q (k : ℕ) : Path i (fun z => spine i (wait i z m) k) := by
    induction k with
    | zero => exact p m
    | succ k ih => exact .wrap ih (Nat.lt_succ_self _)
  exact q m

private theorem form (i m : ℕ) :
    ctx i m (cap i) = body (i+1) (m+1) m := by
  have w (j : ℕ) : wait i (cap i) j = copies (i+1) nil (j+1) := by
    induction j with
    | zero => rfl
    | succ j ih => rw [wait, ih]; rfl
  have s (j : ℕ) : spine i (wait i (cap i) m) j = body (i+1) (m+1) j := by
    induction j with
    | zero => exact w m
    | succ j ih => rw [spine, ih]; rfl
  exact s m

private theorem open_view (i m : ℕ) :
    view (ctx i m (cap i)) = .openHole i (ctx i m) := by
  have w (j : ℕ) : view (wait i (cap i) j) = .openHole i (fun z => wait i z j) := by
    induction j with
    | zero => rfl
    | succ j ih => rw [wait, view, ih]; rfl
  have s (j : ℕ) : view (spine i (wait i (cap i) m) j) =
      .openHole i (fun z => spine i (wait i z m) j) := by
    induction j with
    | zero => exact w m
    | succ j ih =>
      rw [spine, D, view, ih, view, consView, wrapView, ite_eq_right (by omega)]
      rfl
  exact s m

private theorem row_view (hn : 2 ≤ n) :
    view (SiblingPressure.row n n).val = .lim (collapse 0 (n-2) (ctx (n-2) (n-1))) := by
  rw [SiblingPressure.shape (by omega)]
  have q := form (n-2) (n-1)
  rw [show n-2+1=n-1 by omega, show n-1+1=n by omega] at q
  rw [← q, D, view, open_view, view,consView,wrapView,ite_eq_left (Nat.zero_le _)]

private theorem nz (hn : 2 ≤ n) : (SiblingPressure.row n n).val ≠ nil := by
  rw [SiblingPressure.shape (by omega)]
  intro h; cases h

def Y (n r : ℕ) (hn : 2 ≤ n) := (SiblingPressure.row n n).next r (nz hn)

theorem shape (hn : 2 ≤ n) (r : ℕ) :
    (Y n r hn).val = collapse 0 (n-2) (ctx (n-2) (n-1)) r := by
  change step (SiblingPressure.row n n).val r = _
  rw [step, row_view hn]

theorem hit (hn : 2 ≤ n) : (Y n n hn).F n = (tower n).F n := by
  have lim : ∀ t, (SiblingPressure.row n n).val ≠ plusOne t := by
    intro t h
    have hv := row_view hn
    rw [h, CountableOT.view_plusOne] at hv
    contradiction
  exact ((SiblingPressure.row n n).F_limit (nz hn) lim n).symm.trans (SiblingPressure.hit (by omega))

private def Ready (n i r : ℕ) (z : Term) : Prop :=
  Pressure.Fits n z ∧ run (i+1) nil z = 0 ∧ load (i+1) z ≤ 1 ∧ ∀ u, load u z ≤ r+1

private theorem next (hn : 2 ≤ n) (hm : m < n) (hr : r < n)
    (ready : Ready n i r a) :
    Pressure.Fits n (ctx i m a) ∧ (∀ u, load u (ctx i m a) ≤ n) ∧
    ∀ u, u ≤ i → load u (ctx i m a) ≤ r+1 := by
  obtain ⟨ok,eq,hi,h⟩ := ready
  have wait_eq (j : ℕ) : run (i+1) nil (wait i a j) = j := by
    induction j with
    | zero => exact eq
    | succ j ih => simp only [wait, run, and_self, ite_true, ih]
  have wait_ok (j : ℕ) (hj : j ≤ m) : Pressure.Fits n (wait i a j) := by
    induction j with
    | zero => exact ok
    | succ j ih =>
      exact .cons .nil (ih (by omega)) (by rw [wait_eq]; omega) (fun _ _ => Nat.zero_le _)
  have short (u j : ℕ) : load u (wait i a j) ≤ max 1 (load u a) := by
    induction j with
    | zero => exact Nat.le_max_right _ _
    | succ j ih =>
      rw [wait,load,load]
      split <;> first | omega | split <;> omega
  have vertical (u j : ℕ) : load u (spine i (wait i a m) j) ≤
      if i+1 = u then j+1 else max 1 (load u a) := by
    induction j with
    | zero =>
      rw [spine]
      split
      · subst u; have := short (i+1) m; omega
      · exact short _ _
    | succ j ih =>
      rw [spine,D,load,load]
      by_cases e : i+1 = u
      · rw [ite_eq_left e] at ih
        rw [ite_eq_left e, ite_eq_left e]
        omega
      · rw [ite_eq_right e] at ih
        rw [ite_eq_right e, ite_eq_right e]
        split <;> omega
  have bound (u j : ℕ) (hj : j ≤ m) : load u (spine i (wait i a m) j) ≤ n := by
    have := vertical u j
    have := h u
    by_cases h' : i+1 = u <;> simp only [h', ite_true, ite_false] at * <;> omega
  have fits (j : ℕ) (hj : j ≤ m) : Pressure.Fits n (spine i (wait i a m) j) := by
    induction j with
    | zero => exact wait_ok m le_rfl
    | succ j ih =>
      exact .cons (ih (by omega)) .nil (show 1 < n from hn) (fun u _ => bound u j (by omega))
  refine ⟨fits m le_rfl,fun u => bound u m le_rfl,?_⟩
  intro u hu
  have l := vertical u m
  rw [ite_eq_right (by omega)] at l
  have := h u
  exact l.trans (by omega)

private theorem ready_seed (hn : 2 ≤ n) (hm : m < n) (hr : r < n) :
    Ready n i r (seed i (ctx i m) r) := by
  induction r with
  | zero =>
    refine ⟨.cons .nil .nil (show 1 < n from hn) (fun _ _ => Nat.zero_le _),?_,?_,?_⟩
    · simp [seed,one,D,run]
    · simp [seed,one,D,load]
    · intro u; simp only [seed,one,D,load]; split <;> first | omega | split <;> omega
  | succ r ih =>
    obtain ⟨ok,h,lo⟩ := next hn hm (by omega : r < n) (ih (by omega))
    rw [seed,D]
    refine ⟨.cons ok .nil (show 1 < n from hn) (fun u _ => h u),?_,?_,?_⟩
    · simp [run]
    · simp [load]
    · intro u
      rw [load,load]
      split
      · have := lo u (by omega); omega
      · split
        · have := lo u (by omega); omega
        · omega

private theorem plus_two_fits (hn : 3 ≤ n) (hm : 1 ≤ m) (small : m < n) (hr : r < n) (i : ℕ) :
    Pressure.Fits n (plusOne (plusOne (collapse 0 i (ctx i m) r))) := by
  let d := ctx i m (seed i (ctx i m) r)
  obtain ⟨ok,bd,_⟩ := next (by omega : 2 ≤ n) small hr (ready_seed (i:=i) (by omega) small hr)
  change Pressure.Fits n (cons 0 d (copies 0 nil 2))
  refine .cons ok (Pressure.fit_copies _ _ hn) ?_ (fun u _ => bd u)
  have ne : nil ≠ d := by
    intro h
    unfold d ctx at h
    cases m with
    | zero => omega
    | succ => cases h
  simp only [copies, run, ne, and_false, ite_false]
  omega

theorem one_less (hn : 3 ≤ n) (hr : r < n) :
    (up (up (Y n r (by omega)))).F n < (tower n).F n := by
  apply Pressure.F_strict
  · change plusOne (plusOne (Y n r _).val) < _
    rw [shape]
    change cons 0 (ctx (n-2) (n-1) _) _ < cons 0 (cap (n-1)) _
    apply Less.arg
    unfold ctx
    generalize wait _ _ _ = w
    have l : ∀ j, 1 ≤ j → spine (n-2) w j < cap (n-1) := by
      intro j hj
      cases j with
      | zero => omega
      | succ j => exact Less.index (by omega)
    exact l _ (by omega)
  · omega
  · change Pressure.Fits n (plusOne (plusOne (Y n r _).val))
    rw [shape]
    exact plus_two_fits hn (by omega) (by omega) hr _

private theorem base_eq (i m : ℕ) : ctx i m nil = body (i+1) m m := by
  have w (j : ℕ) : wait i nil j = copies (i+1) nil j := by
    induction j with
    | zero => rfl
    | succ j ih => rw [wait, ih]; rfl
  have s (j : ℕ) : spine i (wait i nil m) j = body (i+1) m j := by
    induction j with
    | zero => exact w m
    | succ j ih => rw [spine, ih]; rfl
  exact s m

private theorem above (hn : 2 ≤ n) (r : ℕ) :
    (SiblingPressure.row n (n-1)).val < (Y n r hn).val := by
  rw [SiblingPressure.shape (by omega),shape]
  have e := base_eq (n-2) (n-1)
  rw [show n-2+1 = n-1 by omega] at e
  rw [← e]
  apply Less.arg
  exact (path _ _).mono (by cases r <;> exact Less.nil)

private theorem y_le (hn : 2 ≤ n) {j : ℕ} (h : r ≤ j) :
    (Y n r hn).val ≤ (Y n j hn).val := by
  rw [shape,shape]
  induction j,h using Nat.le_induction with
  | base => exact .inr rfl
  | succ j hj ih => exact .inl (le_lt ih (collapse_strict (path _ _) _ _))

theorem ceiling (hn : 6 ≤ n) (hr : r < n)
    (p : Calc n (Y n r (by omega)) k x) (hk : k ≤ grant n) : x < (tower n).F n := by
  have h : 2 ≤ n := by omega
  exact SiblingPressure.budget_bound (a:=Y n r h) hn
    (trans (SiblingPressure.cap_lt h) (above h r)) (one_less (by omega) hr) p (.inr rfl) hk

private theorem nodes_ctx (i m : ℕ) (z : Term) : nodes (ctx i m z) = nodes z + m + m := by
  have w (j : ℕ) : nodes (wait i z j) = nodes z + j := by
    induction j with
    | zero => rfl
    | succ j ih => rw [wait,nodes,nodes,ih]; omega
  have s (j : ℕ) : nodes (spine i (wait i z m) j) = nodes z + m + j := by
    induction j with
    | zero => exact w m
    | succ j ih => rw [spine,D,nodes,nodes,ih]; omega
  exact s m

theorem nodes_eq (hn : 2 ≤ n) : nodes (Y n n hn).val = (2*n+1)*n := by
  rw [shape,collapse,D,nodes,nodes_ctx,nodes_seed (path _ _),nodes_ctx]
  change n*(1+(n-1)+(n-1))+1+(n-1)+(n-1)+0+1 = _
  rw [show 1+(n-1)+(n-1) = n+n-1 by omega, Nat.mul_sub, Nat.mul_one,Nat.mul_add,
    Nat.add_mul, Nat.one_mul,Nat.mul_assoc]
  have := Nat.mul_le_mul_right n hn
  omega

theorem threshold (hn : 6 ≤ n) (r : ℕ) :
    (∃ k x, k ≤ grant n ∧ Calc n (Y n r (by omega)) k x ∧ (tower n).F n < x) ↔ n ≤ r := by
  constructor
  · rintro ⟨k,x,hk,p,win⟩
    by_contra! h
    exact (ceiling hn h p hk).not_gt win
  · intro h
    have low : 2 ≤ n := by omega
    let a := Y n n low
    have cap : (2*n+1)*n+2 ≤ grant n := by
      have g := Reset.grant_big hn
      have cube : n*n*n ≤ n^n := by
        simpa [pow_succ] using Nat.pow_le_pow_right (n:=n) (by omega) (by omega : 3 ≤ n)
      have := Nat.mul_le_mul_right n hn
      have mul := Nat.mul_le_mul_right n this
      rw [Nat.mul_assoc] at mul
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
      omega
    have size : nodes a.val + 2 ≤ grant n := by
      unfold a
      rw [nodes_eq]
      exact cap
    have large : n ≤ grant n := by
      have := Nat.mul_le_mul_right n (by omega : 1 ≤ 2*n+1)
      omega
    have ge := (a.F_bounds n low).1
    have p : Calc n (Y n r low) 1 (a.F n) :=
      .call (d:=a) (.start large) low le_rfl (y_le low h) (size.trans (le_max_left ..)) le_rfl
    refine ⟨2, a.F (a.F n), by omega, .call (d:=a) p (by omega : 2 ≤ a.F n)
      le_rfl (y_le low h) (size.trans (le_max_left ..)) le_rfl, ?_⟩
    rw [← hit low]
    exact (a.F_bounds (a.F n) (by omega)).1

end Bridge.ContextPressure
