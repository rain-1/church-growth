import Church.Evaluation
import Church.Launch

/-! Derive the fan of report 342 from raw contractions and pruning.
There is no fan constructor in Basic. -/
namespace Church
open T
local infixl:70 " ⊙ " => T.app
local notation "M" => T.atom 0

inductive Basic (n c : Nat) : T → T → Prop
  | lower {i j : Nat} (h : i ≤ j) : Basic n c (atom j) (atom i)
  | erase (f a : T) : Basic n c (f ⊙ a) a
  | both {f g a b : T} (p : Basic n c f g) (q : Basic n c a b) :
      Basic n c (f ⊙ a) (g ⊙ b)
  | zero (a b : T) : Basic n c (M ⊙ a ⊙ b) (rep a n b)
  | pos (j : Nat) (a b y : T) :
      Basic n c (triple (atom (j+1)) a b y) (triple (grow y j c) a b y)
  | trans {f g t : T} (p : Basic n c f g) (q : Basic n c g t) : Basic n c f t

variable {n c k j : Nat} {s t a b : T}

theorem Basic.refl (a : T) : Basic n c a a := by
  induction a with
  | atom => exact .lower (Nat.le_refl _)
  | app _ _ ih ig => exact .both ih ig

theorem Basic.left (h : Basic n c a b) (x : T) :
    Basic n c (a ⊙ x) (b ⊙ x) := .both h (.refl _)

theorem Basic.right (h : Basic n c a b) (x : T) :
    Basic n c (x ⊙ a) (x ⊙ b) := .both (.refl _) h

theorem Basic.seed (a : T) : Basic n c a M := by
  induction a with
  | atom => exact .lower (Nat.zero_le _)
  | app f a _ ih => exact .trans (.erase _ _) ih

theorem Basic.growBoth (h : Basic n c a b) (le : k ≤ j) (r : Nat) :
    Basic n c (grow a j r) (grow b k r) := by
  induction r with
  | zero => exact h
  | succ _ ih => exact .both ih (.lower le)

theorem Basic.plugged (h : Basic n c a b) (xs : List T) :
    Basic n c (plug a xs) (plug b xs) := by
  induction xs generalizing a b with
  | nil => exact h
  | cons _ _ ih => exact ih (h.left _)

theorem Basic.repBoth (h : Basic n c a b) (q : Basic n c s t) (r : Nat) :
    Basic n c (rep a r s) (rep b r t) := by
  induction r with
  | zero => exact q
  | succ _ ih => exact .both h ih

theorem Basic.fewer (a b : T) (lt : j ≤ k) :
    Basic n c (rep a k b) (rep a j b) := by
  induction lt with
  | refl => exact .refl _
  | step _ ih => exact .trans (.erase _ _) ih

/-- Substitution only at the root of the raw tree. -/
def mark (z : T) : T → T
  | atom _ => z
  | app f x => f ⊙ mark z x

def root : T → Nat
  | atom i => i
  | app _ a => root a

theorem mark_rep (z f b : T) (r : Nat) :
    mark z (rep f r b) = rep f r (mark z b) := by
  induction r with
  | zero => rfl
  | succ r ih => exact congrArg (app f) ih

theorem root_rep (a b : T) (r : Nat) : root (rep a r b) = root b := by
  induction r with
  | zero => rfl
  | succ _ ih => exact ih

theorem root_plug (a b : T) (xs : List T) (h : root a = root b) :
    root (plug a xs) = root (plug b xs) := by
  induction xs generalizing a b with
  | nil => exact h
  | cons _ _ ih => exact ih _ _ rfl

theorem Run.root_zero (h : Run n c a k) : root a = 0 := by
  induction h with
  | done => rfl
  | save _ ih => exact ih
  | zero a b xs _ ih => exact (root_plug (M ⊙ a ⊙ b) (rep a n b) xs (root_rep a b n).symm).trans ih
  | pos j a b y xs _ ih => exact (root_plug (triple (atom (j+1)) a b y) (triple (grow y j c) a b y) xs rfl).trans ih

theorem mark_above (z : T) (h : root a = 0) : Basic n c (mark z a) a := by
  induction a with
  | atom i => change i = 0 at h; subst i; exact .seed z
  | app f a _ ih => exact (ih h).right _

theorem mark_nonempty (a x z : T) (xs : List T) :
    mark z (plug a (x :: xs)) = plug a ((x :: xs).dropLast ++
      [mark z ((x :: xs).getLast (by simp))]) := by
  induction xs generalizing a x with
  | nil => rfl
  | cons b ys ih => simpa [List.dropLast, plug] using ih (a ⊙ x) b


/-- The operator in the operand slot survives all the way to the end of a
finite run, at the price of clearing marks from newly copied branches. -/
theorem Run.one_mark (r : Run n c a k) (z : T) :
    Basic n c (mark z a) (rep M k z) := by
  induction r with
  | done => exact .refl _
  | save r ih => exact ih.right M
  | zero a b xs r ih =>
    refine .trans ?_ ih
    cases xs with
    | nil =>
      simp only [plug, mark, mark_rep]
      exact .zero _ _
    | cons h t =>
      rw [mark_nonempty, mark_nonempty]
      exact (Basic.zero a b).plugged _
  | pos j a b y xs r ih =>
    refine .trans ?_ ih
    cases xs with
    | nil =>
      have h : root y = 0 := r.root_zero
      exact .trans (.pos j a b (mark z y))
        (((((mark_above z h).growBoth (Nat.le_refl j) c).left a).left b).left _)
    | cons h t =>
      rw [mark_nonempty, mark_nonempty]
      exact (Basic.pos j a b y).plugged _

theorem Basic.clock (n c r : Nat) (a b : T) :
    Basic n c (rep M r a ⊙ b) (rep a (n^r) b) := by
  induction r generalizing b with
  | zero => rw [Nat.pow_zero]; exact .refl _
  | succ r ih =>
    have it (k : Nat) : Basic n c (rep (rep M r a) k b) (rep a (n^r*k) b) := by
      induction k with
      | zero => rw [Nat.mul_zero]; exact .refl _
      | succ k hk =>
        rw [Nat.mul_succ, rep_add a b (n^r*k) (n^r)]
        exact .trans (hk.right _) (ih _)
    rw [Nat.pow_succ]
    exact .trans (.zero _ _) (it n)

/-- Exact algebra needed by report 353. k is supplied by the actual run
at the third argument, rather than a heuristic width estimate. -/
theorem fan_two {y : T} (r : Run n 2 (observe y) k) (j : Nat) (a b : T)
    {q : Nat} (hq : q ≤ n^k) :
    Basic n 2 (triple (atom (j+1)) a b y) (rep a q b ⊙ y) := by
  have g : Basic n 2 (grow y j 2) (grow y 0 2) :=
    (Basic.refl _).growBoth (Nat.zero_le _) _
  have f : Basic n 2 (grow y 0 2 ⊙ a) (rep M k a) := r.one_mark a
  exact .trans (.pos _ _ _ _) (((((g.left a).trans f).left b).trans
    ((Basic.clock _ _ _ _ _).trans (.fewer a b hq))).left y)

theorem fan_three {y : T} (r : Run n 3 (observe y) k) (j : Nat) (a b : T)
    {q : Nat} (hq : q ≤ n^(n^k)) :
    Basic n 3 (triple (atom (j+1)) a b y) (rep a q b ⊙ y) := by
  have g : Basic n 3 (grow y j 3) (grow y 0 3) :=
    (Basic.refl _).growBoth (Nat.zero_le _) _
  have f : Basic n 3 (grow y 0 3) (rep M k M) := r.one_mark M
  have d : Basic n 3 (rep M k M ⊙ a) (rep M (n^k) a) := Basic.clock _ _ _ _ _
  exact .trans (.pos _ _ _ _) ((((((g.trans f).left a).trans d).left b).trans
    ((Basic.clock _ _ _ _ _).trans (.fewer a b hq))).left y)

end Church
