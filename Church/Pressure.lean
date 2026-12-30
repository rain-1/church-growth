import Church.WellFounded

/-!
Report 541. The fundamental sequences have two independent costs.
A repeat branch can consume only identical consecutive summands.
Each substitution consumes one occurrence of the hole's own index,
with larger labels transparent and smaller labels stopping visibility.

The fold over views follows the cofinality proof in Bridge.Uniform.
-/
namespace Church.Buchholz.Pressure
open Term

variable {a b d e t : Term} {u v i n : Nat} {C : Term → Term} {f : Nat → Term}

/-- Count only consecutive copies of a specified principal at the front. -/
def run (i : Nat) (a : Term) : Term → Nat
  | nil => 0
  | cons j b t => if j = i ∧ b = a then run i a t + 1 else 0

/-- Descend past any number of larger indices without paying for them.
A nonempty competitor always costs at least one seed iteration. -/
def load (u : Nat) : Term → Nat
  | nil => 0
  | cons i b t =>
    max (load u t) (if i = u then load u b + 1
      else if u < i then max 1 (load u b) else 1)

/-- The horizontal and vertical restrictions apply separately at every node. -/
inductive Fits (n : Nat) : Term → Prop where
  | nil : Fits n nil
  | cons {i : Nat} {a t : Term} (body : Fits n a) (tail : Fits n t)
      (copies : run i a t + 1 < n) (bands : ∀ u, i ≤ u → load u a ≤ n) :
      Fits n (cons i a t)

private theorem compare (p : Path u C) (vu : v ≤ u) (lt : d < C (cap u)) :
    (∀ x, d < C (D u x)) ∨
    (∃ e, Seen v d e ∧ load u e < load u d ∧ ∀ x, e < x → d < C (D u x)) := by
  induction p generalizing d with
  | hole =>
    change Less d (.cons (u+1) nil nil) at lt
    cases lt with
    | nil => exact .inl (fun _ => Less.nil)
    | index h =>
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with h|h
      · exact .inl (fun _ => Less.index h)
      · subst_vars
        exact .inr ⟨_, .top vu, by simp only [load, ite_true]; omega, fun _ q => Less.arg q⟩
    | arg h => cases h
    | rest h => cases h
  | wrap _ hi ih =>
    cases lt with
    | nil => exact .inl (fun _ => Less.nil)
    | index q => exact .inl (fun _ => Less.index q)
    | rest q => cases q
    | arg q =>
      rcases ih q with all | ⟨e,vis,small,win⟩
      · exact .inl (fun x => Less.arg (all x))
      · exact .inr ⟨e, .body (Nat.le_trans vu (Nat.le_of_lt hi)) vis,
          by simp only [load, Nat.ne_of_gt hi, ite_false, hi, ite_true]; omega,
          fun x l => Less.arg (win x l)⟩
  | pre _ _ _ ih =>
    cases lt with
    | nil => exact .inl (fun _ => Less.nil)
    | index q => exact .inl (fun _ => Less.index q)
    | arg q => exact .inl (fun _ => Less.arg q)
    | rest q =>
      rcases ih q with all | ⟨e,vis,small,win⟩
      · exact .inl (fun x => Less.rest (all x))
      · exact .inr ⟨e, .tail vis, by simp only [load]; omega, fun x l => Less.rest (win x l)⟩

private theorem beat (p : Path u C) (vu : v ≤ u) (lt : d < C (cap u))
    (vis : Below v d (C (cap u))) (h : load u d ≤ n) : d < C (seed u C n) := by
  induction n generalizing d with
  | zero =>
    cases d with
    | nil => exact p.positive (a:=one) Less.nil
    | cons => simp only [load] at h; split at h <;> first | omega | split at h <;> omega
  | succ n ih =>
    rcases compare p vu lt with all | ⟨e,seen,small,win⟩
    · exact all _
    · exact win _ (ih (vis e seen) (fun b sb => vis b (seen.through sb)) (by omega))

private def Uniform (f : Nat → Term) (a : Term) : Prop :=
  ∀ {d : Term}, OT d → d < a → ∀ {n : Nat}, 0 < n → Fits n d → d < f n

private theorem uniform_collapse (p : Path u C) (vu : v ≤ u) :
    Uniform (collapse v u C) (D v (C (cap u))) := by
  intro d od lt n _ h
  cases lt with
  | nil => exact Less.nil
  | index q => exact Less.index q
  | rest q => cases q
  | arg q =>
    cases od with
    | cons _ ok =>
      cases h with
      | cons _ _ _ bands =>
        exact Less.arg (beat p vu q (fun e g => trans (ok e g) q) (bands u vu))

private theorem copies_beat (ot : OT d) (fr : front i a d) (h : run i a d < n) :
    d < copies i a n := by
  induction n generalizing d with
  | zero => omega
  | succ n ih =>
    cases ot with
    | nil => exact Less.nil
    | @cons j b t _ _ tail ord =>
      change D j b ≤ D i a at fr
      rcases fr with lt|eq
      · cases lt with
        | index q => exact Less.index q
        | arg q => exact Less.arg q
        | rest q => cases q
      · unfold D at eq
        cases eq
        simp only [run, and_self, ite_true] at h
        exact Less.rest (ih tail ord (by omega))

private theorem uniform_copies (i : Nat) (a : Term) : Uniform (copies i a) (D i (plusOne a)) := by
  intro d od lt n hn h
  apply copies_beat od
  · cases lt with
    | nil => trivial
    | index q => exact Or.inl (Less.index q)
    | arg q =>
      rcases plusOne_cut q with e|rfl
      · exact Or.inl (Less.arg e)
      · exact Or.inr rfl
    | rest q => cases q
  · cases h with
    | nil => exact hn
    | @cons j b t _ _ copies _ =>
      rw [run]
      split
      · rename_i eq
        rcases eq with ⟨rfl,rfl⟩
        exact copies
      · exact hn
private theorem Uniform.pre (b : Uniform f t) (i : Nat) (a : Term) :
    Uniform (fun n => cons i a (f n)) (cons i a t) := by
  intro d od lt n hn h
  cases lt with
  | nil => exact Less.nil
  | index q => exact Less.index q
  | arg q => exact Less.arg q
  | rest q =>
    cases od with
    | cons _ _ tail =>
      cases h with
      | cons _ tl => exact Less.rest (b tail q hn tl)

private theorem Uniform.wrap (b : Uniform f t) (i : Nat) :
    Uniform (fun n => D i (f n)) (D i t) := by
  intro d od lt n hn h
  cases lt with
  | nil => exact Less.nil
  | index q => exact Less.index q
  | rest q => cases q
  | arg q =>
    cases od with
    | cons body =>
      cases h with
      | cons bd => exact Less.arg (b body q hn bd)

private def UniformView (a : Term) (x : View) : Prop :=
  ∀ f, x = .lim f → Uniform f a

private theorem uniform_wrap {x : View} (g : Good a x) (h : UniformView a x) (i : Nat) :
    UniformView (D i a) (wrapView i x) := by
  intro f eq
  cases g with
  | zero => cases i <;> cases eq
  | succ s =>
    cases eq
    exact uniform_copies i s
  | @openHole u C p =>
    simp only [wrapView] at eq
    split at eq
    · cases eq
      exact uniform_collapse p (by assumption)
    · cases eq
  | lim b =>
    cases eq
    exact Uniform.wrap (h _ rfl) i

private theorem uniform_cons {x y : View} (ga : Good a x) (gt : Good t y)
    (ha : UniformView a x) (ht : UniformView t y) (i : Nat) :
    UniformView (cons i a t) (consView i a x y) := by
  cases gt with
  | zero => exact uniform_wrap ga ha i
  | succ s => intro f eq; cases eq
  | openHole p => intro f eq; cases eq
  | lim b =>
    intro f eq
    cases eq
    exact Uniform.pre (ht _ rfl) i a

private theorem uniform_view (a : Term) : UniformView a (view a) := by
  induction a with
  | nil => intro f eq; cases eq
  | cons i a t ha ht => exact uniform_cons (view_good a) (view_good t) ha ht i

/-- All smaller legal notations meeting both restrictions lie strictly below
the nth step at any nonzero countable limit. -/
theorem uniform_step (oa : OT a) (ca : a < D 1 nil) (nz : a ≠ nil)
    (lim : ∀ s, a ≠ plusOne s) (od : OT d) (lt : d < a) {n : Nat} (hn : 0 < n) (h : Fits n d) :
    d < step a n := by
  rcases view_countable oa ca nz with ⟨s, _, eq⟩|⟨f, eq, _⟩
  · exact False.elim (lim s eq)
  · simp only [step,eq]
    exact uniform_view a f eq od lt hn h

private theorem second_iterate (a : CountableOT) (n : Nat) (hn : 2 ≤ n) :
    a.F n < CountableOT.iter a.F n n := by
  have grow (k : Nat) :
      CountableOT.iter a.F k n < CountableOT.iter a.F (k+1) n := by
    have le := CountableOT.iter_ge (g:=a.F) (fun x hx => (a.F_bounds x hx).1) k n hn
    rw [CountableOT.iter]
    exact (a.F_bounds _ (by omega)).1
  have g : ∀ k, 1 < k → a.F n < CountableOT.iter a.F k n := by
    intro k h
    induction k with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_or_lt_of_le (show 1 ≤ k by omega) with e|l
      · subst k
        exact grow 1
      · exact Nat.lt_trans (ih l) (grow k)
  exact g n hn

theorem F_strict {a d : CountableOT} {n : Nat} (lt : d.val < a.val)
    (hn : 2 ≤ n) (hd : Fits n d.val) : d.F n < a.F n := by
  induction a using countable_wf.induction with
  | h a ih =>
    have nz : a.val ≠ nil := fun e => by rw [e] at lt; exact contra lt (min_le _)
    by_cases h : ∃ t, a.val = plusOne t
    · obtain ⟨t,e⟩ := h
      have l : t < a.val := e.symm ▸ plusOne_lt t
      let b : CountableOT := ⟨t,plusOne_ot (e ▸ a.property.1),trans l a.property.2⟩
      rw [a.F_successor b e]
      apply Nat.lt_of_le_of_lt _ (second_iterate b n hn)
      rw [e] at lt
      rcases plusOne_cut lt with win|eq
      · exact Nat.le_of_lt (ih b l win)
      · have : d = b := Subtype.ext eq
        exact Nat.le_of_eq (congrArg (fun c : CountableOT => c.F n) this)
    · have lim := not_exists.mp h
      rw [a.F_limit nz lim]
      exact ih _ (a.next_lt n nz) (uniform_step a.property.1 a.property.2 nz lim d.property.1 lt (by omega) hd)

/-- A spine of m high constructors ending in k waiting siblings. -/
def body (i k : Nat) : Nat → Term
  | 0 => copies i nil k
  | m+1 => D i (body i k m)

theorem repeat_view (i m : Nat) :
    view (seed i id (m+1)) = .lim (fun k => body i k m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [seed, id, D, view, ih]
    rfl

theorem run_copies (i k : Nat) : run i nil (copies i nil k) = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [copies, run, and_self, ite_true, ih]

theorem fit_copies (i k : Nat) (hk : k < n) : Fits n (copies i nil k) := by
  induction k with
  | zero => exact .nil
  | succ k ih =>
    exact .cons .nil (ih (by omega)) (by rw [run_copies]; omega) (fun _ _ => Nat.zero_le _)

theorem load_body (i k m u : Nat) : load u (body i k m) ≤ m+1 := by
  induction m with
  | zero =>
    simp only [body]
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      simp only [copies,load]
      split <;> first | omega | split <;> omega
  | succ m ih =>
    simp only [body,D,load]
    split <;> first | omega | split <;> omega

theorem fit_body (i k m : Nat) (hn : 2 ≤ n) (hk : k < n) (hm : m < n) :
    Fits n (body i k m) := by
  induction m with
  | zero => exact fit_copies i k hk
  | succ m ih =>
    refine .cons (ih (by omega)) .nil (show 1 < n from hn) (fun u _ => ?_)
    exact Nat.le_trans (load_body i k m u) (by omega)

theorem positive {k : Nat} (hn : 2 ≤ n) :
    nil < body (n-1) k (n-1) := by
  cases h : n-1 with
  | zero => omega
  | succ m => exact Less.nil

theorem plus_two_fits (hn : 3 ≤ n) {k : Nat} (hk : k < n) :
    Fits n (plusOne (plusOne (D 0 (body (n-1) k (n-1))))) := by
  let d := body (n-1) k (n-1)
  change Fits n (cons 0 d (copies 0 nil 2))
  refine .cons (fit_body _ _ _ (by omega) hk (by omega)) (fit_copies _ _ hn) ?_ ?_
  · have ne : nil ≠ d := by
      intro h
      have l : nil < d := positive (by omega)
      exact contra l (.inr h.symm)
    simp only [copies, run, ne, and_false, ite_false]
    omega
  · intro u _
    exact Nat.le_trans (load_body _ _ _ u) (by omega)

end Church.Buchholz.Pressure
