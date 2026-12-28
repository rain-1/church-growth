import Std

/-! The projection calculus in reports 342 and 353, as binary applications.
The root of (app f a) is the root of a. A fan is a *derived inequality*,
not an equation in the lambda calculus. -/
namespace Church

inductive T where
  | atom (j : Nat)
  | app (op arg : T)
  deriving Repr, DecidableEq

open T

def rep (a : T) : Nat → T → T
  | 0, b => b
  | k+1, b => app a (rep a k b)

def grow (y : T) (j : Nat) : Nat → T
  | 0 => y
  | c+1 => app (grow y j c) (atom j)

def width : T → Nat
  | atom _ => 0
  | app _ a => width a + 1

def triple (h a b y : T) : T := app (app (app h a) b) y

def start (t : Nat) := triple (atom t) (atom 0) (atom 0) (atom 0)

inductive Move (n c : Nat) : T → T → Prop where
  | lower {i j : Nat} (h : i ≤ j) : Move n c (atom j) (atom i)
  | erase (f a : T) : Move n c (app f a) a
  | op {f g : T} (a : T) (h : Move n c f g) : Move n c (app f a) (app g a)
  | arg (f : T) {a b : T} (h : Move n c a b) : Move n c (app f a) (app f b)
  | zero (a b : T) : Move n c (app (app (atom 0) a) b) (rep a n b)
  | pos (j : Nat) (a b y : T) :
      Move n c (triple (atom (j+1)) a b y) (triple (grow y j c) a b y)
  | fan (j : Nat) (a b y : T) {k : Nat} (hk : 0 < k)
      (budget : k ≤ n ^ (max (n ^ n) (width y))) :
      Move n c (triple (atom (j+1)) a b y) (app (rep a k b) y)

inductive Steps (n c : Nat) : T → T → Prop where
  | refl (a : T) : Steps n c a a
  | single {a b : T} : Move n c a b → Steps n c a b
  | trans {a b d : T} : Steps n c a b → Steps n c b d → Steps n c a d

end Church
