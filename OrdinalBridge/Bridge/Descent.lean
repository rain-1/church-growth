import Bridge.Visible

/-! A visible prefix and a fresh principal pay for any number of copies.
The inequalities here compare the raw notation trees. Legality and the
cost estimate are proved separately. -/

noncomputable section
namespace Bridge.TreeRank
variable [cut : Ceiling]
open Church Church.T Church.Paint Church.Buchholz Church.Buchholz.Term

local infixl:70 " ⊙ " => T.app
variable {a b c d : Term} {f g t u v : T} {j i : Nat}

omit cut in
private theorem cup_lt (p : a < c) (q : b < c) : cup a b < c := by
  rcases cup_case a b with h | h <;> rw [h] <;> assumption

private theorem anti (t : T) (h : i ≤ j) : M t j ≤ M t i := by
  induction t with
  | atom => exact Or.inr rfl
  | app f a hf ha =>
    refine cup_mono ?_ ha
    change vis f j ≤ vis f i
    unfold vis
    by_cases hj : j ≤ root f
    · rw [ite_eq_left hj, ite_eq_left (Nat.le_trans h hj)]
      exact cup_mono (.inr rfl) hf
    · rw [ite_eq_right hj]
      exact min_le _

private theorem push_lt (h : a ≤ b) (p : c < d) : push a c < push b d :=
  le_lt (push_mono h c) (push_strict b p)

private def Down (u v : T) := V u < V v ∧ ∀ i, vis u i ≤ vis v i

private structure Falls (u v : T) : Prop where
  same : root u = root v
  smaller : R u < R v
  hidden : ∀ i, M u i ≤ M v i

private theorem Falls.down (h : Falls u v) : Down u v := by
  have lt : A u < A v := by
    unfold A
    rw [h.same]
    exact push_lt (h.hidden _) h.smaller
  constructor
  · unfold V
    rw [h.same]
    exact Less.arg lt
  · intro r
    unfold vis
    rw [h.same]
    split
    · exact cup_mono (Or.inl lt) (h.hidden _)
    · exact Or.inr rfl

private theorem drop_falls (f a : T) : Falls a (f ⊙ a) :=
  ⟨rfl, ins_gt _ _ _, fun _ => cup_r _ _⟩

private theorem add_child (h : Down u v) (a : T) : Falls (u ⊙ a) (v ⊙ a) :=
  ⟨rfl, ins_strict h.1 _, fun i => cup_mono (h.2 i) (.inr rfl)⟩

private theorem prune_falls (p : Prune u v) : Falls u v := by
  induction p with
  | drop => exact drop_falls _ _
  | left a _ ih => exact add_child ih.down a
  | right f _ ih =>
    exact ⟨ih.same, ins_mono _ _ ih.smaller, fun i => cup_mono (.inr rfl) (ih.hidden i)⟩

private theorem repeated (a b : T) (k : Nat) :
    Falls (rep a k b) ((atom 0 ⊙ a) ⊙ b) := by
  have h := (drop_falls (atom 0) a).down
  refine ⟨root_rep _ _ _, ?_, ?_⟩
  · have eq : R (rep a k b) = insMany (root a) (A a) (R b) k := by
      induction k with
      | zero => rfl
      | succ k ih => rw [rep, R_app, ih, insMany]
    rw [eq]
    exact ins_repeat h.1 _ _
  · intro i
    induction k with
    | zero => exact cup_r _ _
    | succ k ih => exact cup_le (le_le (h.2 i) (cup_l _ _)) ih

private theorem R_change (i : Nat) (u : T) : R (changeRoot i u) = R u := by
  induction u with
  | atom => rfl
  | app _ _ _ ih => simp only [changeRoot, R_app, ih]

private theorem M_change (i : Nat) (u : T) (r : Nat) :
    M (changeRoot i u) r = M u r := by
  induction u with
  | atom => rfl
  | app _ _ _ ih => simp only [changeRoot, M_app, ih]

omit cut in
private theorem cup_extra (p : a ≤ cup b d) (c : Term) :
    cup a c ≤ cup (cup b c) d :=
  cup_le (le_le p (cup_mono (cup_l _ _) (.inr rfl))) (le_le (cup_r _ _) (cup_l _ _))

/-- At every high threshold the changed leaf is invisible. At a lower
threshold the only new candidate is a maximum from the hole. -/
private theorem context (B : Nat → Term) (j : Nat) (xs : List T) (u : T)
    (hi : ∀ t ∈ xs, j < root t) (lt : V g < V f)
    (hidden : ∀ r, j < r → vis g r ≤ vis f r)
    (extra : ∀ r, vis g r ≤ cup (vis f r) (B r)) :
    R (plug g xs ⊙ u) < R (plug f xs ⊙ u) ∧
    ∀ r, M (plug g xs ⊙ u) r ≤ cup (M (plug f xs ⊙ u) r) (B r) := by
  induction xs generalizing f g with
  | nil =>
    refine ⟨ins_strict lt _, fun r => ?_⟩
    exact cup_extra (extra r) _
  | cons a xs ih =>
    have ah := hi a (.head _)
    have rr : R (g ⊙ a) < R (f ⊙ a) := ins_strict lt _
    have above (r : Nat) (h : j < r) : M (g ⊙ a) r ≤ M (f ⊙ a) r :=
      cup_mono (hidden r h) (.inr rfl)
    have aa : A (g ⊙ a) < A (f ⊙ a) := push_lt (above _ ah) rr
    have next : V (g ⊙ a) < V (f ⊙ a) := Less.arg aa
    have high (r : Nat) (h : j < r) : vis (g ⊙ a) r ≤ vis (f ⊙ a) r := by
      simp only [vis, root]
      by_cases hr : r ≤ root a <;> simp only [hr, ↓reduceIte]
      · exact cup_mono (.inl aa) (above _ h)
      · exact Or.inr rfl
    refine ih (fun t h => hi t (.tail _ h)) next high ?_
    intro r
    simp only [vis, root]
    by_cases hr : r ≤ root a <;> simp only [hr, ↓reduceIte]
    · exact cup_le (le_le (.inl aa) (le_le (cup_l _ _) (cup_l _ _)))
        (le_le (cup_extra (extra r) (M a r)) (cup_mono (cup_r _ _) (.inr rfl)))
    · exact min_le _

/-- Each nested replacement stays below the original anchor argument,
even in the presence of side branches. The number of blocks is arbitrary. -/
private theorem copied (j : Nat) (xs : List T) (u : T) (k : Nat)
    (hi : ∀ t ∈ xs, j < root t) (lo : root u ≤ j) :
    Down (plug (nest xs (changeRoot j u) k) xs ⊙ u)
      (plug (atom (j+1)) xs ⊙ u) := by
  let z := nest xs (changeRoot j u)
  let F := fun w => plug w xs ⊙ u
  let old := F (atom (j+1))
  have prefix_lt : M old (root u) < A old := push_gt _ _
  have smaller (s : Nat) : root (z s) ≤ j := by
    cases s with
    | zero => exact Nat.zero_le _
    | succ s => exact Nat.le_of_eq (root_change j u)
  have ctx (s : Nat) : R (F (z s)) < R old ∧
      ∀ r, M (F (z s)) r ≤ cup (M old r) (vis (z s) r) := by
    apply context (fun r => vis (z s) r) j xs u hi
    · exact Less.index (Nat.lt_succ_of_le (smaller s))
    · intro r hr
      rw [vis, ite_eq_right (by have := smaller s; omega : ¬r ≤ root (z s))]
      exact min_le _
    · exact fun _ => cup_r _ _
  -- A smaller list allows another push below the same old bound.
  -- Smaller thresholds also see the waiting subtrees, so retain a
  -- separate weak bound on their whole visible maxima.
  have inv (s : Nat) : A (z s) < A old ∧
      M (z s) (root u) < A old ∧
      ∀ r, r ≤ root u → vis (z s) r ≤ vis old r := by
    induction s with
    | zero =>
      have lt : A (z 0) < A old := by
        have h : R u < R old := ins_gt _ _ _
        exact push_lt (min_le _) (le_lt (min_le _) h)
      refine ⟨lt, le_lt (min_le _) prefix_lt, ?_⟩
      intro r hr
      rw [vis, vis, ite_eq_left (show r ≤ root old from hr)]
      split
      · exact cup_le (le_le (.inl lt) (cup_l _ _)) (min_le _)
      · exact min_le _
    | succ s ih =>
      have vlt : vis (z s) (root u) < A old := by
        rw [vis]
        split
        · exact cup_lt ih.1 ih.2.1
        · exact le_lt (min_le _) prefix_lt
      have mlt : M (F (z s)) (root u) < A old :=
        le_lt ((ctx s).2 _) (cup_lt prefix_lt vlt)
      have rm : R (z (s+1)) = R (F (z s)) := by
        change R (plug (z s) xs ⊙ changeRoot j u) = _
        rw [R_app, R_change]
        rfl
      have mm (r : Nat) : M (z (s+1)) r = M (F (z s)) r := by
        change M (plug (z s) xs ⊙ changeRoot j u) r = _
        rw [M_app, M_change]
        rfl
      have lt : A (z (s+1)) < A old := by
        have rt : root (z (s+1)) = j := root_change j u
        rw [A, rt, rm, mm]
        exact push_below (ctx s).1 (le_lt (anti _ lo) mlt)
      refine ⟨lt, by rwa [mm], ?_⟩
      intro r hr
      have h := ih.2.2 r hr
      rw [vis, vis, ite_eq_left (show r ≤ root old from hr)] at h
      rw [vis, vis, ite_eq_left (show r ≤ root old from hr)]
      split
      · rw [mm]
        exact cup_le (le_le (.inl lt) (cup_l _ _))
          (le_le ((ctx s).2 _) (cup_le (cup_r _ _) h))
      · exact min_le _
  have high : vis (z k) (root u) < A old := by
    rw [vis]
    split
    · exact cup_lt (inv k).1 (inv k).2.1
    · exact le_lt (min_le _) prefix_lt
  have final : A (F (z k)) < A old :=
    push_below (ctx k).1 (le_lt ((ctx k).2 (root u)) (cup_lt prefix_lt high))
  refine ⟨Less.arg final, ?_⟩
  intro r
  change vis (F (z k)) r ≤ vis old r
  by_cases hr : r ≤ root u
  · have h := (inv k).2.2 r hr
    rw [vis, vis, ite_eq_left (show r ≤ root old from hr)] at h
    rw [vis, vis, ite_eq_left (show r ≤ root old from hr), ite_eq_left (show r ≤ root (F (z k)) from hr)]
    exact cup_le (le_le (.inl final) (cup_l _ _))
      (le_le ((ctx k).2 _) (cup_le (cup_r _ _) h))
  · rw [vis, ite_eq_right (show ¬r ≤ root (F (z k)) from hr)]
    exact min_le _

private theorem decreases (p : Phys u v) : Down u v := by
  induction p with
  | drop => exact (drop_falls _ _).down
  | left a _ ih => exact (add_child ih a).down
  | right f h => exact (prune_falls (.right f h)).down
  | «repeat» => exact (repeated _ _ _).down
  | copy j xs a k hi lo => exact copied j xs a k hi lo
  | @lower i j lt =>
    refine ⟨Less.index lt, ?_⟩
    intro r
    unfold vis
    by_cases hr : r ≤ root (atom i)
    · rw [ite_eq_left hr, ite_eq_left (show r ≤ root (atom j) from Nat.le_trans hr (Nat.le_of_lt lt))]
      exact Or.inr rfl
    · rw [ite_eq_right hr]
      exact min_le _

theorem descent (p : Relation.TransGen Phys u v) : V u < V v := by
  induction p with
  | single h => exact (decreases h).1
  | tail _ h ih => exact trans ih (decreases h).1

end Bridge.TreeRank
