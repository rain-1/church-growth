import Church.Game
namespace Church.Paint
open T

def window : Nat → T → Nat
  | 0, _ => 0
  | _d+1, atom i => i
  | d+1, app f a => max (window d f) (window (d+1) a)

def paint : T → T
  | atom i => atom i
  | app f a => app (paint f) (changeRoot (window 3 (app f a)) (paint a))

inductive Many : T → T → Prop
  | refl (a : T) : Many a a
  | single {a b : T} (h : Ordinary b a) : Many a b
  | trans {a b d : T} : Many a b → Many b d → Many a d
abbrev SomeSteps (a b : T) := Relation.TransGen Ordinary b a
@[simp] theorem root_change (i : Nat) (t : T) : root (changeRoot i t) = i := by
  induction t with
  | atom => rfl
  | app _ _ _ ih => exact ih

@[simp] theorem change_change (i j : Nat) (t : T) :
    changeRoot i (changeRoot j t) = changeRoot i t := by
  induction t with
  | atom => rfl
  | app f _ _ ih => exact congrArg (app f) ih

@[simp] theorem change_self (t : T) : changeRoot (root t) t = t := by
  induction t with
  | atom => rfl
  | app f _ _ ih => exact congrArg (app f) ih

@[simp] theorem root_paint (t : T) : root (paint t) = window 3 t := by
  cases t with
  | atom => rfl
  | app => exact root_change _ _

theorem Many.left {a b : T} (h : Many a b) (t : T) :
    Many (app a t) (app b t) := by
  induction h with
  | refl => exact .refl _
  | single p => exact .single (.left _ p)
  | trans _ _ i j => exact .trans i j

theorem Many.lower {i j : Nat} (le : i ≤ j) : Many (atom j) (atom i) := by
  rcases Nat.eq_or_lt_of_le le with rfl | lt
  · exact .refl _
  · exact .single (.lower lt)

theorem Many.drop (f a : T) : Many (app f a) a := .single (.drop _ _)

theorem Many.root {t : T} {i : Nat} (h : i ≤ Church.root t) : Many t (changeRoot i t) := by
  rcases Nat.eq_or_lt_of_le h with eq | lt
  · rw [eq,change_self]; exact .refl _
  have aux (a : T) (p : i < Church.root a) : Trim (changeRoot i a) a := by
    induction a with
    | atom => exact .lower p
    | app f _ _ ih => exact .right f (ih p)
  cases t with
  | atom => exact .single (.lower lt)
  | app f _ => exact .single (.right f (aux _ lt))

end Church.Paint
