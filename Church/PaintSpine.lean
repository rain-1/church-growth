import Church.Window
import Church.Saturation

/-!
Report 315. A zero move preserves every window size when n is positive.
Consequently every ancestor outside the redex keeps its exact paint, and
the painted move consists of one repetition at the same position.
-/
namespace Church.Paint
open T Game
local infixl:70 " ⊙ " => T.app
local notation "M" => T.atom 0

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

private theorem lift_spine {a b : T} (xs : List T)
    (win : ∀ d, window d a = window d b)
    (step : Ordinary (paint b) (paint a)) :
    Ordinary (paint (plug b xs)) (paint (plug a xs)) := by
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

theorem simulate_zero {n : Nat} (hn : 0 < n) (a b : T) (xs : List T) :
    Ordinary (paint (plug (rep a n b) xs)) (paint (plug (M ⊙ a ⊙ b) xs)) := by
  cases n with
  | zero => contradiction
  | succ n =>
    apply lift_spine
    · intro d
      cases d with
      | zero => rfl
      | succ d => rw [repeat_window, window, seed_window]
    · rw [repeat_paint, paint, seed_paint]
      exact .repeat _ _ _

theorem simulate {n : Nat} (hn : 0 < n)
    (pos : ∀ (j : Nat) (a b y : T) (xs : List T),
      Sat 0 (plug (triple (atom (j+1)) a b y) xs) →
      SomeSteps (paint (plug (triple (atom (j+1)) a b y) xs))
        (paint (plug (triple (grow y j 3) a b y) xs)))
    {t v : T} (sat : Sat 0 t) (step : Next n 3 v t) : SomeSteps (paint t) (paint v) := by
  have eq := unspine t []
  change _ = t at eq
  unfold Next at step
  cases hsp : spine t [] with
  | mk j xs =>
    rw [hsp] at eq step
    rw [← eq] at sat ⊢
    change Sat 0 (plug (atom j) xs) at sat
    change SomeSteps (paint (plug (atom j) xs)) (paint v)
    match j,xs with
    | 0,[x] =>
      have e : x = v := Option.some.inj step
      subst v
      change SomeSteps (paint (M ⊙ x)) (paint x)
      rw [seed_paint]
      exact .single (.drop _ _)
    | 0,x::z::rs =>
      have e : plug (rep x n z) rs = v := Option.some.inj step
      subst v
      exact .single (simulate_zero hn x z rs)
    | j+1,x::z::w::rs =>
      have e : plug (triple (grow w j 3) x z w) rs = v := Option.some.inj step
      subst v
      exact pos j x z w rs sat
    | 0,[] | _+1,[] | _+1,[_] | _+1,[_,_] => contradiction

end Church.Paint
