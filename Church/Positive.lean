import Church.Nest
import Church.Saturation

/-! Window simulation at a positive leaf, for three copies. -/
namespace Church.Paint
open T
local infixl:70 " ⊙ " => T.app
variable {n j p q : Nat} {s t a b u : T}

def coats : T → List T → List T
  | _, [] => []
  | f, x :: xs => changeRoot (window 3 (f ⊙ x)) (paint x) :: coats (f ⊙ x) xs

theorem paint_eq (f : T) (xs : List T) :
    paint (plug f xs) = plug (paint f) (coats f xs) := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih => exact ih _

theorem win_mono (d : Nat) (t : T) : window d t ≤ window (d+1) t := by
  induction t generalizing d with
  | atom => cases d <;> simp [window]
  | app f a ih ig =>
    cases d with
    | zero => exact Nat.zero_le _
    | succ k =>
      have := ih k
      have := ig (k+1)
      simp only [window]
      omega

theorem win_sat {t : T} (h : Sat 0 t) : window 3 t = 0 := by
  suffices hh : ∀ t d e, Sat d t → d+e = 3 → window e t = 0 from hh t 0 3 h rfl
  intro t
  induction t with
  | atom j =>
    intro d e h he
    cases e with
    | zero => rfl
    | succ k =>
      change j = 0 ∨ 3 ≤ d at h
      rw [window]
      omega
  | app f a ih ig =>
    intro d e h he
    cases e with
    | zero => rfl
    | succ k =>
      rw [window, ih (d+1) k h.1 (by omega), ig d (k+1) h.2 he]
      rfl

theorem reroot {i k : Nat} (h : i ≤ k) (f a : T) :
    Many (f ⊙ changeRoot k a) (f ⊙ changeRoot i a) := by
  rcases Nat.eq_or_lt_of_le h with rfl | lt
  · exact .refl _
  have aux (t : T) : Trim (changeRoot i t) (changeRoot k t) := by
    induction t with
    | atom => exact .lower lt
    | app f _ _ ih => exact .right f ih
  exact .single (.right f (aux a))

theorem coats_down (f g u v : T) (xs : List T)
    (lo : ∀ i, i ≤ 2 → window i g ≤ window i f) (h : Many u v) :
    Many (plug u (coats f xs)) (plug v (coats g xs)) := by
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
      ((h.left _).trans (reroot (dec 3 (by decide)) _ _))

theorem strict_post (p : SomeSteps s t) (h : Many t u) : SomeSteps s u := by
  induction h with
  | refl => exact p
  | single e => exact Relation.TransGen.trans (.single e) p
  | trans _ _ i j => exact j (i p)

theorem at_depth (xs : List T) (h : Ordinary t s) :
    Ordinary (plug t xs) (plug s xs) := by
  induction xs generalizing s t with
  | nil => exact h
  | cons _ _ ih => exact ih (.left _ h)

theorem many_depth (xs : List T) (h : Many s t) :
    Many (plug s xs) (plug t xs) := by
  induction xs generalizing s t with
  | nil => exact h
  | cons _ _ ih => exact ih (h.left _)

theorem depth_join (s : T) (xs ys : List T) :
    plug s (xs ++ ys) = plug (plug s xs) ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons _ _ ih => exact ih _

theorem firstLow (j : Nat) (s : T) (L : List T) (ne : L ≠ [])
    (low : root (plug s L) ≤ j) :
    ∃ ys u rest, L = ys ++ u :: rest ∧ (∀ t ∈ ys, j < root t) ∧ root u ≤ j := by
  induction L generalizing s with
  | nil => contradiction
  | cons x xs ih =>
    by_cases h : root x ≤ j
    · exact ⟨[],x,xs,rfl,by simp,h⟩
    have nonempty : xs ≠ [] := by rintro rfl; exact h low
    obtain ⟨ys,u,rest,e,hi,lo⟩ := ih (s ⊙ x) nonempty low
    exact ⟨x :: ys,u,rest,by rw [e]; rfl,by simp [Nat.lt_of_not_ge h]; exact hi,lo⟩

theorem sees (f y : T) (xs : List T) (i : Nat) (w : T) (hi : i ≤ 2)
    (e : (coats f (y :: xs))[i]? = some w) : window (3-i) y ≤ root w := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
  · simp only [coats, List.getElem?_cons_zero, Option.some.injEq] at e
    subst w
    rw [root_change, window]
    exact Nat.le_max_right _ _
  · cases xs with
    | nil => contradiction
    | cons h t =>
      simp only [coats, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at e
      subst w
      rw [root_change, window, window]
      exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
  · match xs with
    | [] | [_] => contradiction
    | _ :: _ :: _ =>
      simp only [coats, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at e
      subst w
      rw [root_change, window, window, window]
      exact Nat.le_trans (Nat.le_max_right _ _)
        (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))

theorem pay_link (f y : T) (xs ys rest : List T) (i : Nat)
    (hi : i ≤ 2) (e : coats f (y :: xs) = ys ++ u :: rest) (lo : root u ≤ j)
    (high : ∀ t ∈ ys, j < root t) :
    max (window (3-i) y) j ≤ j ∨ i < ys.length ∧
      max (window (3-i) y) j ≤ root (ys[i]?.getD u) := by
  by_cases lt : i < ys.length
  · have eq : (coats f (y :: xs))[i]? = some ys[i] := by
      rw [e, List.getElem?_append_left lt, List.getElem?_eq_getElem lt]
    have := sees f y xs i _ hi eq
    have hj := high ys[i] (List.getElem_mem lt)
    rw [List.getElem?_eq_getElem lt, Option.getD_some]
    omega
  · have eq : (coats f (y :: xs))[ys.length]? = some u := by simp [e]
    have h := sees f y xs _ _ (by omega) eq
    have mono : ∀ a b, a ≤ b → window a y ≤ window b y := by
      intro a b le
      induction le with
      | refl => exact Nat.le_refl _
      | step _ ih => exact Nat.le_trans ih (win_mono _ _)
    have := mono (3-i) (3-ys.length) (by omega)
    omega

theorem paint_links (j : Nat) (y : T) :
    paint (grow y j 3) =
      paint y ⊙ atom (max (window 2 y) j) ⊙ atom (max (window 1 y) j) ⊙ atom j := by
  simp [grow,paint,window,changeRoot,Nat.max_assoc]

theorem smaller_links (j : Nat) (y : T) (i : Nat) (hi : i ≤ 2) :
    window i (grow y j 3) ≤ window i (atom (j+1)) := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
    simp [window,grow]

theorem recover (f y : T) (xs ys rest : List T)
    (e : coats f (y :: xs) = ys ++ u :: rest) : Many (ys.headD u) (paint y) := by
  have eq : ys.headD u = changeRoot (window 3 (f ⊙ y)) (paint y) := by
    cases ys <;> exact (List.cons.inj e).1.symm
  rw [eq]
  have h : window 3 y ≤ root (changeRoot (window 3 (f ⊙ y)) (paint y)) := by
    rw [root_change, window]; exact Nat.le_max_right _ _
  have g := Many.root h
  rw [change_change, ← root_paint y, change_self] at g
  exact g

theorem simulate_pos (j : Nat) (a b y : T) (xs : List T)
    (sat : Sat 0 (plug (triple (atom (j+1)) a b y) xs)) :
    SomeSteps (paint (plug (triple (atom (j+1)) a b y) xs))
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
  obtain ⟨k,build⟩ := nest_target j A B u ys hi lo _
    (recover f y xs ys rest e) _ _
    (pay_link f y xs ys rest 1 (by decide) e lo high)
    (pay_link f y xs ys rest 2 (by decide) e lo high)
  change SomeSteps (paint (plug (atom (j+1)) (a :: b :: y :: xs)))
    (paint (plug (grow y j 3) (a :: b :: y :: xs)))
  rw [paint_eq, paint_eq]
  refine strict_post ?_ (coats_down (atom (j+1)) _ (paint (grow y j 3)) _
    (a :: b :: y :: xs) (smaller_links j y) (.refl _))
  change SomeSteps (plug (atom (j+1) ⊙ A ⊙ B) L)
    (plug (paint (grow y j 3) ⊙ A ⊙ B) L)
  rw [e, depth_join, depth_join, paint_links]
  have ord := at_depth rest (Hit.copy (Allow:=fun _ _ => False) j (A::B::ys) u k hi lo)
  exact strict_post (.single ord) (many_depth rest ((many_depth (A::B::ys) build).left u))

end Church.Paint
