import Bridge.Play

/-!
Quantitative refinement of the three-copy simulation in Church.Positive.
Every raw step has exactly one paid move. In particular, a copy can
carry at most four nested blocks, regardless of the path length.
-/
namespace Bridge.TreeRank
open Church Church.Paint Church.Game Church.T
local infixl:70 " ⊙ " => T.app
local notation "M" => T.atom 0
variable {s t u : T}

theorem Edits.left {a b : T} (h : Edits a b) (t : T) :
    Edits (app a t) (app b t) := by
  induction h with
  | refl => exact .refl _
  | single p => exact .single (.left _ p)
  | trans _ _ i j => exact .trans i j

theorem Edits.lower {i j : Nat} (le : i ≤ j) : Edits (atom j) (atom i) := by
  rcases Nat.eq_or_lt_of_le le with rfl | lt
  · exact .refl _
  · exact .single (.lower lt)

theorem Edits.drop (f a : T) : Edits (app f a) a := .single (.drop _ _)

theorem Edits.root {t : T} {i : Nat} (h : i ≤ Church.root t) : Edits t (changeRoot i t) := by
  rcases Nat.eq_or_lt_of_le h with eq | lt
  · rw [eq,change_self]; exact .refl _
  have aux (a : T) (p : i < Church.root a) : Trim (changeRoot i a) a := by
    induction a with
    | atom => exact .lower p
    | app f _ _ ih => exact .right f (ih p)
  cases t with
  | atom => exact .single (.lower lt)
  | app f _ => exact .single (.right f (aux _ lt))

/-- Prune all siblings and keep a single parent with the requested label. -/
theorem prune_edit (f t : T) {i : Nat} (h : i ≤ root t) :
    Edits (f ⊙ t) (f ⊙ atom i) := by
  induction t with
  | atom j =>
    rcases Nat.eq_or_lt_of_le h with eq | lt
    · change i = j at eq
      rw [eq]
      exact .refl _
    · exact .single (.right f (.lower lt))
  | app a b _ ih => exact .trans (.single (.right f (.drop a b))) (ih h)

theorem Edits.attach {a b : T} (h : Edits a b) {t : T} {i : Nat}
    (hi : i ≤ Church.root t) : Edits (a ⊙ t) (b ⊙ atom i) :=
  .trans (h.left t) (prune_edit b t hi)

/-- Contract an arbitrary high segment while retaining the whole subtree
at the bottom. Each contraction exposes the next residual parent. -/
theorem contract_edit (j : Nat) (xs : List T)
    (hi : ∀ t ∈ xs, j < root t) (h u : T) :
    Edits (plug h xs ⊙ changeRoot j u) (h ⊙ atom j) := by
  induction xs generalizing h with
  | nil => exact prune_edit h _ (by simp)
  | cons a xs ih =>
    have e := ih (fun t ht => hi t (.tail _ ht)) (h ⊙ a)
    have c := Edit.contract (h ⊙ a) j
      (Nat.le_of_lt (hi a (.head _)))
    exact e.trans (.trans (.single c) (prune_edit h (changeRoot j a) (by simp)))

/-- Each extra context copy supplies one more parent, of any label ≤ j. -/
theorem Edits.extra {j k : Nat} {xs : List T} {u b : T}
    (h : Edits (nest xs (changeRoot j u) k) b)
    (hi : ∀ t ∈ xs, j < Church.root t) {i : Nat} (le : i ≤ j) :
    Edits (nest xs (changeRoot j u) (k+1)) (b ⊙ atom i) :=
  .trans (contract_edit j xs hi _ u) (h.attach (t:=atom j) le)

/-- The gap to the first lower ancestor is 3 + ys.length.
Exactly 1 + max(0, 3 - ys.length) copies suffice for all gaps. -/
theorem nest_edits (j : Nat) (a b u : T) (ys : List T)
    (hi : ∀ t ∈ a :: b :: ys, j < root t) (lo : root u ≤ j)
    (W : T) (h : Edits (ys.headD u) W) (p q : Nat)
    (hp : p ≤ j ∨ 1 < ys.length ∧ p ≤ root (ys[1]?.getD u))
    (hq : q ≤ j ∨ 2 < ys.length ∧ q ≤ root (ys[2]?.getD u)) :
    Edits (nest (a :: b :: ys) (changeRoot j u) (3 - ys.length + 1))
      (W ⊙ atom p ⊙ atom q ⊙ atom j) := by
  have uj : j ≤ root (changeRoot j u) := by simp
  have z : ∀ w, Edits (atom 0 ⊙ a ⊙ b ⊙ w) w := fun _ => .drop _ _
  cases ys with
  | nil =>
    have lp : p ≤ j := by simpa using hp
    have lq : q ≤ j := by simpa using hq
    have lower := Edits.root (t:=changeRoot j u) (i:=root u) (by simpa using lo)
    rw [change_change, change_self] at lower
    have inn : Edits (nest [a,b] (changeRoot j u) 1) W :=
      (z _).trans (lower.trans h)
    exact ((inn.extra hi lp).extra hi lq).extra hi (Nat.le_refl j)
  | cons w ys =>
    have keep := (z w).trans h
    cases ys with
    | nil =>
      have lp : p ≤ j := by simpa using hp
      have lq : q ≤ j := by simpa using hq
      have inn : Edits (nest [a,b,w] (changeRoot j u) 1) (W ⊙ atom p) :=
        keep.attach (Nat.le_trans lp uj)
      exact (inn.extra hi lq).extra hi (Nat.le_refl j)
    | cons r ys =>
      have lp : p ≤ root r := hp.elim
        (fun le => Nat.le_trans le (Nat.le_of_lt (hi r (by simp)))) (fun hs => hs.2)
      have pr := keep.attach lp
      cases ys with
      | nil =>
        have lq : q ≤ j := by simpa using hq
        have inn : Edits (nest [a,b,w,r] (changeRoot j u) 1) (W ⊙ atom p ⊙ atom q) :=
          pr.attach (Nat.le_trans lq uj)
        exact inn.extra hi (Nat.le_refl j)
      | cons s ys =>
        have lq : q ≤ root s := hq.elim
          (fun le => Nat.le_trans le (Nat.le_of_lt (hi s (by simp)))) (fun hs => hs.2)
        have ht : ∀ t ∈ ys, j < root t := fun t ht => hi t (by simp [ht])
        have c := contract_edit j ys ht (atom 0 ⊙ a ⊙ b ⊙ w ⊙ r ⊙ s) u
        rw [show 3 - (w :: r :: s :: ys).length = 0 by simp]
        exact c.trans ((pr.attach lq).left _)

theorem reroot_edit {i k : Nat} (h : i ≤ k) (f a : T) :
    Edits (f ⊙ changeRoot k a) (f ⊙ changeRoot i a) := by
  rcases Nat.eq_or_lt_of_le h with rfl | lt
  · exact .refl _
  have aux (t : T) : Trim (changeRoot i t) (changeRoot k t) := by
    induction t with
    | atom => exact .lower lt
    | app f _ _ ih => exact .right f ih
  exact .single (.right f (aux a))

theorem coats_edit (f g u v : T) (xs : List T)
    (lo : ∀ i, i ≤ 2 → window i g ≤ window i f) (h : Edits u v) :
    Edits (plug u (coats f xs)) (plug v (coats g xs)) := by
  induction xs generalizing f g u v with
  | nil => exact h
  | cons x xs ih =>
    have dec (i : Nat) (hi : i ≤ 3) : window i (g ⊙ x) ≤ window i (f ⊙ x) := by
      cases i with
      | zero => exact Nat.le_refl _
      | succ k =>
        have := lo k (by omega)
        rw [window,window]
        omega
    exact ih _ _ _ _ (fun i hi => dec i (by omega))
      ((h.left _).trans (reroot_edit (dec 3 (by decide)) _ _))

theorem edits_depth (xs : List T) (h : Edits s t) :
    Edits (plug s xs) (plug t xs) := by
  induction xs generalizing s t with
  | nil => exact h
  | cons _ _ ih => exact ih (h.left _)

theorem recoverEdit (f y : T) (xs ys rest : List T)
    (e : coats f (y :: xs) = ys ++ u :: rest) : Edits (ys.headD u) (paint y) := by
  have eq : ys.headD u = changeRoot (window 3 (f ⊙ y)) (paint y) := by
    cases ys <;> exact (List.cons.inj e).1.symm
  rw [eq]
  have h : window 3 y ≤ root (changeRoot (window 3 (f ⊙ y)) (paint y)) := by
    rw [root_change, window]; exact Nat.le_max_right _ _
  have g := Edits.root h
  rw [change_change, ← root_paint y, change_self] at g
  exact g

section
variable [seed : Seed]

theorem Logical.post (p : Logical s t) (h : Edits t u) : Logical s u := by
  obtain ⟨v,q,r⟩ := p
  exact ⟨v,q,r.trans h⟩

theorem burst_depth (xs : List T) (h : Burst t s) :
    Burst (plug t xs) (plug s xs) := by
  induction xs generalizing s t with
  | nil => exact h
  | cons _ _ ih => exact ih (.left _ h)

theorem positive_paid (j : Nat) (a b y : T) (xs : List T)
    (sat : Sat 0 (plug (triple (atom (j+1)) a b y) xs)) :
    Logical (paint (plug (triple (atom (j+1)) a b y) xs))
      (paint (plug (triple (grow y j 3) a b y) xs)) := by
  let f := atom (j+1) ⊙ a ⊙ b
  let A := changeRoot (window 3 (atom (j+1) ⊙ a)) (paint a)
  let B := changeRoot (window 3 f) (paint b)
  let L := coats f (y :: xs)
  have ra : j < root A := by
    unfold A
    rw [root_change, window, window]
    omega
  have rb : j < root B := by
    unfold B f
    rw [root_change, window, window, window]
    omega
  have low : root (plug (paint f) L) ≤ j := by
    unfold L
    rw [← paint_eq,root_paint,win_sat (t:=plug f (y::xs)) sat]
    exact Nat.zero_le _
  obtain ⟨ys,u,rest,e,high,lo⟩ := firstLow j _ L (by simp [L,coats]) low
  have hi : ∀ t ∈ A :: B :: ys, j < root t := by simp [ra,rb]; exact high
  have build := nest_edits j A B u ys hi lo _
    (recoverEdit f y xs ys rest e) _ _
    (pay_link f y xs ys rest 1 (by decide) e lo high)
    (pay_link f y xs ys rest 2 (by decide) e lo high)
  change Logical (paint (plug (atom (j+1)) (a :: b :: y :: xs)))
    (paint (plug (grow y j 3) (a :: b :: y :: xs)))
  rw [paint_eq, paint_eq]
  refine Logical.post ?_ (coats_edit (atom (j+1)) _ (paint (grow y j 3)) _
    (a :: b :: y :: xs) (smaller_links j y) (.refl _))
  change Logical (plug (atom (j+1) ⊙ A ⊙ B) L)
    (plug (paint (grow y j 3) ⊙ A ⊙ B) L)
  rw [e, depth_join, depth_join, paint_links]
  have ord := burst_depth rest (Burst.copy j (A::B::ys) u
    (3 - ys.length + 1) hi lo (by omega))
  exact ⟨_,ord,edits_depth rest ((edits_depth (A::B::ys) build).left u)⟩

end

private theorem seed_window (d : Nat) (a : T) : window d (M ⊙ a) = window d a := by
  cases d with
  | zero => simp only [window]
  | succ d =>
    have h : window d M = 0 := by cases d <;> rfl
    rw [window, h, Nat.zero_max]

private theorem seed_paint (a : T) : paint (M ⊙ a) = M ⊙ paint a := by
  rw [paint, seed_window, ← root_paint, change_self]
  rfl

private theorem repeat_window (d n : Nat) (a b : T) :
    window (d+1) (rep a (n+1) b) = max (window d a) (window (d+1) b) := by
  induction n with
  | zero => rw [rep, rep, window]
  | succ n ih => rw [rep, window, ih]; omega

private theorem repeat_change (i n : Nat) (a b : T) :
    changeRoot i (rep a n b) = rep a n (changeRoot i b) := by
  induction n with
  | zero => rfl
  | succ _ ih => exact congrArg (app a) ih

private theorem repeat_paint (n : Nat) (a b : T) :
    paint (rep a (n+1) b) =
      rep (paint a) (n+1) (changeRoot (window 3 (M ⊙ a ⊙ b)) (paint b)) := by
  have win (k : Nat) : window 3 (a ⊙ rep a k b) = window 3 (M ⊙ a ⊙ b) := by
    rw [show (a ⊙ rep a k b) = rep a (k+1) b from rfl, repeat_window,
        window, seed_window]
  induction n with
  | zero => rw [rep, paint, win]; rfl
  | succ n ih => rw [rep, paint, win, ih, repeat_change, change_change]; rfl

variable [seed : Seed]

private theorem lift_spine {a b : T} (xs : List T)
    (win : ∀ d, window d a = window d b)
    (step : Burst (paint b) (paint a)) :
    Burst (paint (plug b xs)) (paint (plug a xs)) := by
  induction xs generalizing a b with
  | nil => exact step
  | cons x xs ih =>
    have eq (d : Nat) : window d (a ⊙ x) = window d (b ⊙ x) := by
      cases d with
      | zero => rfl
      | succ d => rw [window, window, win]
    apply ih eq
    rw [paint, paint, eq]
    exact .left _ step

private theorem zero_paid (a b : T) (xs : List T) :
    Burst (paint (plug (rep a (seed.pred+1) b) xs)) (paint (plug (M ⊙ a ⊙ b) xs)) := by
  apply lift_spine
  · intro d
    cases d with
    | zero => rfl
    | succ d => rw [repeat_window, window, seed_window]
  · rw [repeat_paint, paint, seed_paint]
    exact .repeat _ _ _ (Nat.le_refl _)

/-- Induction over the painted trace. One link accounts for at most one save. -/
theorem of_run {t : T} {m : Nat} {P : T → Nat → Prop}
    (terminal : P (atom 0) 0)
    (back : ∀ {u v i j}, Logical u v → i ≤ j + 1 → P v j → P u i)
    (sat : Sat 0 t) (run : Run (seed.pred+1) 3 t m) : P (paint t) m := by
  induction run with
  | done => exact terminal
  | save r ih =>
    rw [seed_paint]
    exact back ⟨_,.drop _ _,.refl _⟩ (Nat.le_refl _) (ih sat.2)
  | zero a b xs r ih =>
    exact back ⟨_,zero_paid a b xs,.refl _⟩ (Nat.le_succ _)
      (ih ((next_zero (seed.pred+1) 3 a b xs).back sat).1)
  | pos j a b y xs r ih =>
    exact back (positive_paid j a b y xs sat) (Nat.le_succ _)
      (ih ((next_pos (seed.pred+1) 3 j a b y xs).back sat).1)

end Bridge.TreeRank
