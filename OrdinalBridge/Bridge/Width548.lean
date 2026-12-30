import Bridge.SiblingPressure

/-! Report 548. A program may spend the previous output twice, as
the budget for a new notation and as the depth of nested adaptive loops.
The price for one complete loop level is one successor. -/
namespace Bridge.Width548
open Church.Buchholz Church.Buchholz.Term CountableOT
open Church.Readout (tower)
open Control (up)
open Reset (branch grant grow capRow)

variable {n k r x y z : ℕ} {a b d : CountableOT}

def allowance (n x : ℕ) := (tower (n-1)).F (max (grant n) x)

/-- A block has a fixed loop depth. The bound at entry to each
inner loop is independent of the bound at entry to its parent. -/
inductive Block (n : ℕ) (bound : CountableOT) : ℕ → ℕ → ℕ → Prop where
  | call {x t v : ℕ} {d : CountableOT} (lo : 2 ≤ t) (req : t ≤ max (grant n) x)
      (row : d.val ≤ bound.val) (size : nodes d.val + 2 ≤ allowance n x)
      (out : v ≤ d.F t) : Block n bound 0 x v
  | power {x v : ℕ} (out : v ≤ (max (grant n) x)^(max (grant n) x)) :
      Block n bound 0 x v
  | loop {x r k v : ℕ} (t : ℕ → ℕ) (init : t 0 ≤ max (grant n) x)
      (num : k ≤ max (grant n) x)
      (steps : ∀ j, j < k → Block n bound r (t j) (t (j+1))) (out : v ≤ t k) :
      Block n bound (r+1) x v

/-- Each new block can have its own result-dependent depth. -/
inductive Plan (n : ℕ) (bound : CountableOT) : ℕ → ℕ → Prop where
  | start {x : ℕ} (lo : x ≤ grant n) : Plan n bound 0 x
  | next {x v r k : ℕ} (prev : Plan n bound k x) (depth : r ≤ allowance n x)
      (block : Block n bound r x v) : Plan n bound (k+1) v

def maxShort (n : ℕ) := SiblingPressure.row n 1

theorem beyond (hn : 6 ≤ n) : (capRow n).val < (maxShort n).val := by
  have cmp (i m : ℕ) : seed (i+1) id m < Pressure.body (i+1) 1 m := by
    induction m with
    | zero => exact Less.index (Nat.zero_lt_succ i)
    | succ m ih => exact Less.arg ih
  rw [maxShort,SiblingPressure.shape (by omega)]
  change D 0 (seed (n-1) id (n-1)) < _
  apply Less.arg
  cases h : n-1 with
  | zero => omega
  | succ k => exact cmp _ _

def raised (n : ℕ) : ℕ → CountableOT
  | 0 => maxShort n
  | r+1 => up (raised n r)

def sibling (n : ℕ) := SiblingPressure.row n (n-1)

private theorem paid (hn : 6 ≤ n) : n+5 ≤ grant n := by
  have sq : n*n ≤ n^n := by
    rw [← Nat.pow_two]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have := Nat.mul_le_mul_right n hn
  have := Reset.grant_big hn
  omega

private theorem join (f : ℕ → ℕ) (u v t : ℕ) :
    iter f (u+v) t = iter f v (iter f u t) := by
  induction v with
  | zero => rfl
  | succ v ih => rw [Nat.add_succ, iter, ih, iter]

private theorem budget (hn : 6 ≤ n) (hy : max (grant n) x ≤ y) :
    allowance n x ≤ (maxShort n).F y := by
  have low := paid hn
  let d := tower (n-1)
  have lt : (up d).val < (maxShort n).val := by
    have lim : ∀ t, (tower n).val ≠ plusOne t := by
      intro t e
      have hv : view (tower n).val = .lim (collapse 0 (n-1) id) := rfl
      rw [e,CountableOT.view_plusOne] at hv
      contradiction
    refine trans ?_ (beyond hn)
    exact uniform_step (tower n).property.1 (tower n).property.2 (by intro h; cases h)
      lim (up d).property.1 (Less.arg (Less.index (by omega))) (show 3 ≤ n-1 by omega)
  have bound := F_strict (a:=maxShort n) (d:=up d) lt (by omega : 2 ≤ y) (show 3 ≤ y by omega)
  rw [(up d).F_successor d rfl] at bound
  exact (Reset.double d (by omega) hy (by omega) (show 2 ≤ y by omega)).trans
    ((grow d (by omega : 2 ≤ y) (by omega : 2 ≤ y)).trans bound.le)

private theorem cap_nodes (hn : 1 ≤ n) : nodes (maxShort n).val = n+1 := by
  rw [maxShort, SiblingPressure.shape hn,D,nodes,SiblingPressure.nodes_body,nodes]
  omega

private theorem direct (hn : 6 ≤ n) (hy : max (grant n) x ≤ y)
    (lo : 2 ≤ z) (le : z ≤ max (grant n) x) (bd : d.val ≤ (maxShort n).val)
    (size : nodes d.val + 2 ≤ allowance n x) :
    d.F z ≤ (maxShort n).F ((maxShort n).F y) := by
  have low := paid hn
  have h := size.trans (budget hn hy)
  have ge := ((maxShort n).F_bounds y (by omega)).1
  rcases bd with lt|eq
  · have c : cost (up d).val ≤ (maxShort n).F y := by
      apply le_trans (cost_nodes _)
      change nodes (plusOne d.val) + 1 ≤ _
      rw [nodes_plus]
      omega
    have b : (up d).val ≤ (maxShort n).val :=
      Church.Buchholz.flip (fun l => contra lt (plusOne_cut l))
    have same : (up d).F ((maxShort n).F y) ≤ (maxShort n).F ((maxShort n).F y) := by
      rcases b with l|e
      · exact (F_strict (a:=maxShort n) (d:=up d) l (by omega) c).le
      · rw [show up d = maxShort n from Subtype.ext e]
    rw [(up d).F_successor d rfl] at same
    exact (Reset.double d lo (by omega : z ≤ (maxShort n).F y) (by omega) (by omega)).trans
      ((grow d (by omega : 2 ≤ (maxShort n).F y) (by omega : 2 ≤ (maxShort n).F y)).trans same)
  · rw [show d = maxShort n from Subtype.ext eq]
    exact Reset.double _ lo (le.trans hy) (by omega) (by rw [cap_nodes (by omega)]; omega)


theorem simulate (hn : 6 ≤ n) (ba : b.val ≤ (maxShort n).val)
    (p : Block n b r x z) (hy : max (grant n) x ≤ y) :
    z ≤ (raised n r).F ((raised n r).F y) := by
  have low := paid hn
  induction p generalizing y with
  | call lo req row size out =>
    exact out.trans (direct hn hy lo req (le_le row ba) size)
  | @power x v out =>
    have cmp := F_strict (a:=maxShort n) (d:=tower 2) (trans (Reset.cap_above hn (by omega)) (beyond hn))
      (by omega : 2 ≤ y) (show 2 ≤ y by omega)
    have win := Hydra61.one_call (i:=2) (x:=y) (n:=y) (by decide) (by omega) le_rfl
    exact out.trans ((Nat.pow_le_pow_left hy _).trans
      ((Nat.pow_le_pow_right (by omega : y > 0) hy).trans ((win.trans cmp).le.trans
        (grow (maxShort n) (by omega : 2 ≤ y) (show 1 ≤ 2 by decide)))))
  | @loop x r k v t init num _ out ih =>
    let a := raised n r
    have sim (j : ℕ) (hj : j ≤ k) : t j ≤ iter a.F (2*j) y := by
      induction j with
      | zero => exact init.trans hy
      | succ j step =>
        have prev := step (by omega)
        have ge := iter_ge (g:=a.F) (fun u hu => (a.F_bounds u hu).1) (2*j) y (by omega)
        rw [Nat.mul_succ]
        exact ih j hj (by omega : max (grant n) (t j) ≤ iter a.F (2*j) y)
    change v ≤ (up a).F ((up a).F y)
    rw [(up a).F_successor a rfl ((up a).F y), (up a).F_successor a rfl y, ← join]
    have ge := iter_ge (g:=a.F) (fun u hu => (a.F_bounds u hu).1) y y (by omega)
    exact out.trans ((sim k le_rfl).trans (grow a (by omega : 2 ≤ y) (by omega)))

private theorem sibling_limit (hn : 6 ≤ n) : ∀ t, (sibling n).val ≠ plusOne t := by
  intro t eq
  have h : ∀ i j m, 0 < j → ∃ f, view (Pressure.body (i+1) j m) = .openHole i f := by
    intro i j m hj
    induction m with
    | zero =>
      cases j with
      | zero => omega
      | succ j =>
        induction j with
        | zero => exact ⟨id,rfl⟩
        | succ j ih =>
          obtain ⟨f,w⟩ := ih (by omega)
          change view (copies (i+1) nil (j+1)) = _ at w
          change ∃ _, view (cons (i+1) nil (copies (i+1) nil (j+1))) = _
          rw [view,w]
          exact ⟨_,rfl⟩
    | succ m ih =>
      obtain ⟨f,w⟩ := ih
      rw [Pressure.body,D,view,w,view,consView,wrapView,ite_eq_right (by omega)]
      exact ⟨_,rfl⟩
  obtain ⟨f,p⟩ := h (n-2) (n-1) (n-1) (by omega)
  rw [show n-2+1=n-1 by omega] at p
  have v := CountableOT.view_plusOne t
  rw [← eq, sibling, SiblingPressure.shape (by omega), D,view,p,view,consView,wrapView,
      ite_eq_left (Nat.zero_le _)] at v
  contradiction

theorem finite_room (hn : 6 ≤ n) (r : ℕ) :
    (raised n r).val < (sibling n).val := by
  induction r with
  | zero =>
    change (maxShort n).val < (sibling n).val
    rw [maxShort,sibling,SiblingPressure.shape (by omega),SiblingPressure.shape (by omega)]
    have cmp (j : ℕ) : Pressure.body (n-1) 1 j < Pressure.body (n-1) (n-1) j := by
      induction j with
      | zero =>
        cases e : n-1 with
        | zero => omega
        | succ k =>
          cases k with
          | zero => omega
          | succ t => exact Less.rest Less.nil
      | succ j ih => exact Less.arg ih
    exact Less.arg (cmp _)
  | succ r ih =>
    rcases Church.Buchholz.flip (b:=plusOne (raised n r).val) (a:=(sibling n).val)
      (fun h => contra ih (plusOne_cut h)) with l | e
    · exact l
    · exact (sibling_limit hn _ e.symm).elim

private theorem raised_nodes (hn : 6 ≤ n) (r : ℕ) :
    nodes (raised n r).val = n+1+r := by
  induction r with
  | zero => exact cap_nodes (by omega)
  | succ r ih =>
    change nodes (plusOne (raised n r).val) = _
    rw [nodes_plus,ih]; omega


/-- The gap to the sibling row pays for the chosen loop depth and
the description of every intermediate row, while preserving the original
two-call price of a single small primitive. -/
theorem compress (hn : 6 ≤ n) (ba : b.val ≤ (maxShort n).val)
    (p : Block n b r x z) (depth : r ≤ allowance n x) (hy : max (grant n) x ≤ y) :
    z ≤ (sibling n).F ((sibling n).F y) := by
  let a := maxShort n
  let t := (sibling n).F y
  have low := paid hn
  have ge : y+1 ≤ t := ((sibling n).F_bounds y (by omega)).1
  have big : a.F y + a.F y ≤ t := by
    have cmp : (up a).F y < t := F_strict (a:=sibling n) (d:=up a) (finite_room hn 1)
      (by omega) ((cost_nodes _).trans (by
        change nodes (raised n 1).val + 1 ≤ _
        rw [raised_nodes hn]; omega))
    have step := (a.F_bounds y (by omega)).1
    have dbl := (a.F_bounds (a.F y) (by omega)).2 (by
      unfold a maxShort; rw [SiblingPressure.shape (by omega)]; intro h; cases h)
    rw [(up a).F_successor a rfl] at cmp
    exact dbl.trans ((grow a (by omega : 2 ≤ y) (by omega : 2 ≤ y)).trans cmp.le)
  have size : cost (raised n (r+1)).val ≤ t := by
    have exp : r ≤ a.F y := depth.trans (budget hn hy)
    have step := (a.F_bounds y (by omega)).1
    apply (cost_nodes _).trans
    rw [raised_nodes hn]
    omega
  have cmp := F_strict (a:=sibling n) (d:=raised n (r+1)) (finite_room hn _) (by omega : 2 ≤ t) size
  rw [(raised n (r+1)).F_successor (raised n r) rfl t] at cmp
  exact (simulate hn ba p (by omega : max (grant n) x ≤ t)).trans
    ((grow _ (by omega : 2 ≤ t) (by omega : 2 ≤ t)).trans cmp.le)

private theorem paid_twice (hn : 6 ≤ n) : grant n + grant n ≤ (sibling n).F n := by
  have win := F_strict (a:=sibling n) (d:=up (up (capRow n)))
    (SiblingPressure.cap_lt (by omega)) (by omega : 2 ≤ n) (by
      have seed_shape (u j : ℕ) :
          nesting (seed u id j) = j+1 ∧ cost (seed u id j) ≤ max 2 j := by
        induction j with
        | zero => exact ⟨rfl,le_rfl⟩
        | succ j ih =>
          simp only [seed,id,D,nesting,cost,ih.1]
          omega
      change max (nesting (seed (n-1) id (n-1))) (max (cost (seed (n-1) id (n-1))) 4) ≤ n
      have := seed_shape (n-1) (n-1)
      omega)
  let g := up (capRow n)
  have low := paid hn
  have dbl := (g.F_bounds (grant n) (by omega)).2 (by intro h; cases h)
  rw [(up g).F_successor g rfl] at win
  exact dbl.trans ((grow g (by omega : 2 ≤ n) (by omega : n-2+1 ≤ n)).trans win.le)

private theorem run (hn : 6 ≤ n) (ba : b.val ≤ (maxShort n).val)
    (p : Plan n b k x) (h : grant n ≤ y) :
    x ≤ iter (sibling n).F (2*k) y := by
  have low := paid hn
  induction p with
  | start le => exact le.trans h
  | @next x v r k _ depth block ih =>
    have ge := iter_ge (g:=(sibling n).F) (fun u hu => ((sibling n).F_bounds u hu).1) (2*k) y (by omega)
    rw [Nat.mul_succ]
    exact compress hn ba block depth (by omega : max (grant n) x ≤ iter (sibling n).F (2*k) y)

theorem ceiling (hn : 6 ≤ n) (ba : b.val ≤ (maxShort n).val)
    (p : Plan n b k x) (hk : k ≤ grant n) : x < (tower n).F n := by
  let a := sibling n
  have low := paid hn
  have paid : grant n + grant n ≤ a.F n := paid_twice hn
  have win : (up (up a)).F n < (tower n).F n :=
    SiblingPressure.one_less (by omega) (by omega)
  have ge : a.F n ≤ (up a).F n := by
    rw [(up a).F_successor a rfl]
    exact grow a (by omega : 2 ≤ n) (by omega : 1 ≤ n)
  have sim' := run hn ba p (by omega : grant n ≤ (up a).F n)
  have final : x ≤ (up a).F ((up a).F n) := by
    rw [(up a).F_successor a rfl ((up a).F n)]
    exact sim'.trans (grow a (by omega : 2 ≤ (up a).F n) (by omega : 2*k ≤ (up a).F n))
  rw [(up (up a)).F_successor (up a) rfl] at win
  exact lt_of_le_of_lt (final.trans (grow (up a) (by omega : 2 ≤ n) (by omega : 2 ≤ n))) win


/-- The enlarged machine includes every primitive calculation of 537. -/
theorem include_calc (hn : 6 ≤ n) (p : Reset.Calc n b k x) : Plan n b k x := by
  have low := paid hn
  induction p with
  | start h => exact .start h
  | @call k x t v d prev lo req row size out ih =>
    have ge := ((tower (n-1)).F_bounds (max (grant n) x) (by omega)).1
    refine .next (r:=0) ih (Nat.zero_le _) (.call (d:=d) lo (by omega) row ?_ out)
    unfold allowance
    omega
  | @power k x v prev out ih =>
    apply Plan.next (r:=0) ih (Nat.zero_le _)
    exact .power (out.trans ((Nat.pow_le_pow_left (le_max_right (grant n) x) x).trans
      (Nat.pow_le_pow_right (by omega) (by omega))))

private theorem branch_le {j : ℕ} (h : r ≤ j) :
    (branch n r).val ≤ (branch n j).val := by
  induction j, h using Nat.le_induction with
  | base => exact .inr rfl
  | succ j _ ih =>
    exact .inl (le_lt ih (Less.arg (seed_strict (u:=n-1) .hole j)))

theorem threshold (hn : 6 ≤ n) (r : ℕ) :
    (∃ k x, k ≤ grant n ∧ Plan n (branch n r) k x ∧ (tower n).F n < x) ↔ n ≤ r := by
  constructor
  · rintro ⟨k,x,hk,p,win⟩
    by_contra! h
    exact (ceiling hn (.inl (le_lt (branch_le (by omega : r ≤ n-1)) (beyond hn))) p hk).not_gt win
  · intro h
    obtain ⟨k,x,hk,p,win⟩ := (Reset.threshold hn r).mpr h
    exact ⟨k,x,hk,include_calc hn p,win⟩

/-- Only indices on the leading path are restricted. Other branches,
including all later siblings, remain completely unrestricted. -/
def Front (i : ℕ) : Term → Prop
  | nil => True
  | cons j b _ => j ≤ i ∧ Front i b

def streak (i : ℕ) : Term → ℕ
  | nil => 0
  | cons j b _ => if j = i then streak i b + 1 else 0

def height (n : ℕ) : Term → ℕ
  | nil => 0
  | cons _ b _ => streak (n-1) b

private def unary (i : ℕ) : ℕ → Term
  | 0 => nil
  | k+1 => D i (unary i k)

private theorem full (i k : ℕ) : nodes (unary i k) = k := by
  induction k <;> simp_all [unary,D,nodes]

private theorem at_max (hn : 1 ≤ n) : (maxShort n).val = D 0 (unary (n-1) n) := by
  rw [maxShort,SiblingPressure.shape hn]
  have eq (m : ℕ) : Pressure.body (n-1) 1 m = unary (n-1) (m+1) := by
    induction m with
    | zero => rfl
    | succ m ih => rw [Pressure.body, ih]; rfl
  rw [eq, Nat.sub_add_cancel hn]

private theorem compare {s t : Term} {i : ℕ} (h : Front i s)
    (test : streak i s < k ∨ nodes s + nodes t ≤ k) :
    s < unary i k ∨ (s = unary i k ∧ t = nil) := by
  induction k generalizing s t with
  | zero =>
    cases s <;> cases t <;> simp only [nodes] at test <;> first | omega | exact .inr ⟨rfl,rfl⟩
  | succ k ih =>
    cases s with
    | nil => exact .inl Less.nil
    | cons j w q =>
      obtain ⟨le,sub⟩ := h
      rcases lt_or_eq_of_le le with lt|rfl
      · exact .inl (Less.index lt)
      · simp only [streak,ite_true,nodes] at test
        rcases ih (t:=q) sub (by omega) with l | ⟨e,rfl⟩
        · exact .inl (Less.arg l)
        · have top (m : ℕ) : streak j (unary j m) = m := by
            induction m <;> simp_all only [unary,D,streak,ite_true]
          rw [e,top,full,nodes] at test
          cases t with
          | nil => exact .inr ⟨by rw [e]; rfl,rfl⟩
          | cons => rw [nodes] at test; omega

theorem short (hn : 6 ≤ n) (front : Front (n-1) b.val)
    (test : height n b.val < n ∨ nodes b.val ≤ n+1) : b.val ≤ (maxShort n).val := by
  rw [at_max (by omega)]
  have ct := b.property.2
  generalize b.val = w at *
  cases ct with
  | nil => exact .inl Less.nil
  | arg h | rest h => cases h
  | @index j _ s _ t _ p =>
    have : j = 0 := by omega
    subst j
    rw [height,nodes] at test
    rcases compare (t:=t) (k:=n) front.2 (by omega) with l|⟨e,rfl⟩
    · exact .inl (Less.arg l)
    · exact .inr (by rw [e]; rfl)

/-- A sharp simultaneous constructor budget and leading-depth threshold
for a supplied ceiling. The winning ceiling itself is used twice. -/
theorem syntax_threshold (hn : 6 ≤ n) (m h : ℕ) :
    (∃ (b : CountableOT) (k x : ℕ), Front (n-1) b.val ∧ nodes b.val ≤ m ∧
       height n b.val ≤ h ∧ k ≤ grant n ∧ Plan n b k x ∧ (tower n).F n < x) ↔
      n+2 ≤ m ∧ n ≤ h := by
  constructor
  · rintro ⟨b,k,x,f,s,l,hk,p,win⟩
    have q : ¬ (height n b.val < n ∨ nodes b.val ≤ n+1) :=
      fun bad => (ceiling hn (short hn f bad) p hk).not_gt win
    omega
  · rintro ⟨size,width⟩
    obtain ⟨k,x,hk,p,win⟩ := (threshold hn n).mpr le_rfl
    refine ⟨branch n n,k,x,?_,?_,?_,hk,p,win⟩
    · have good (j : ℕ) : Front (n-1) (seed (n-1) id j) := by
        induction j with
        | zero => exact ⟨Nat.zero_le _,trivial⟩
        | succ j ih => exact ⟨le_rfl,ih⟩
      exact ⟨Nat.zero_le _,good n⟩
    · change nodes (seed (n-1) id n) + 0 + 1 ≤ m
      rw [nodes_seed (u:=n-1) .hole]
      change n*1+1+0+1 ≤ m
      omega
    · have height_eq (j : ℕ) : streak (n-1) (seed (n-1) id j) = j := by
        induction j with
        | zero => simp [seed,one,D,streak,show 0 ≠ n-1 by omega]
        | succ j ih => simp only [seed,id,D,streak,ite_true,ih]
      exact (height_eq n).le.trans width

end Bridge.Width548
