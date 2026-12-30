import Church.Two
import Church.LastLeaf

/-! Report 546. Characterizing unrestricted folds and moving an internal
high label across the phase-four depth restriction. -/
namespace Church.Fold546
open T
local infixl:70 " ⊙ " => T.app
local notation "M" => T.atom 0

/-- Only the forward beta equations and their contextual closure.
No pruning, lowering or arbitrary-width repetition. -/
inductive Fire (n : Nat) : T → T → Prop where
  | refl (a : T) : Fire n a a
  | zero (a b : T) : Fire n (M ⊙ a ⊙ b) (rep a n b)
  | pos (j : Nat) (a b y : T) :
      Fire n (triple (atom (j+1)) a b y) (triple (grow y j 2) a b y)
  | left {a b : T} (p : Fire n a b) (t : T) : Fire n (a ⊙ t) (b ⊙ t)
  | right {a b : T} (p : Fire n a b) (t : T) : Fire n (t ⊙ a) (t ⊙ b)
  | trans {a b t : T} (p : Fire n a b) (q : Fire n b t) : Fire n a t

/-- Arbitrary mixing of the two equations with the ordinary lower-bound
calculus. Only the exact equations may be reversed. -/
inductive Mix (n : Nat) : T → T → Prop where
  | project {a b : T} (p : Basic n 2 a b) : Mix n a b
  | back {a b : T} (p : Fire n a b) : Mix n b a
  | trans {a b t : T} (p : Mix n a b) (q : Mix n b t) : Mix n a t

variable {n k l j i : Nat} {a b t : T}

theorem Mix.left (p : Mix n a b) (t : T) : Mix n (a ⊙ t) (b ⊙ t) := by
  induction p with
  | project e => exact .project (e.left t)
  | back e => exact .back (e.left t)
  | trans _ _ f g => exact .trans f g

theorem Mix.right (p : Mix n a b) (t : T) : Mix n (t ⊙ a) (t ⊙ b) := by
  induction p with
  | project e => exact .project (e.right t)
  | back e => exact .back (e.right t)
  | trans _ _ f g => exact .trans f g

theorem Fire.basic (p : Fire n a b) : Basic n 2 a b := by
  induction p with
  | refl => exact .refl _
  | zero => exact .zero _ _
  | pos => exact .pos _ _ _ _
  | left _ _ ih => exact ih.left _
  | right _ _ ih => exact ih.right _
  | trans _ _ f g => exact .trans f g

theorem Fire.exact (p : Fire n a b) : Transport.Exact n 2 a b := by
  induction p with
  | refl => exact .refl _ _ _
  | zero => exact .ofPar (.zero (.refl _ _ _) (.refl _ _ _))
  | pos => exact .ofPar (.pos _ (.refl _ _ _) (.refl _ _ _) (.refl _ _ _))
  | left _ t ih =>
    exact fun C lift _ r => ih (fun x => C (x ⊙ t)) (fun h => lift (.app h (.refl _ _ _))) r
  | right _ _ ih => exact ih.right _
  | trans _ _ f g => exact .trans f g

theorem Fire.plugged (p : Fire n a b) (xs : List T) : Fire n (plug a xs) (plug b xs) := by
  induction xs generalizing a b with
  | nil => exact p
  | cons t xs ih => exact ih (p.left t)

/-- Saving keeps the extra M outside the entire remaining reduction. -/
theorem flatten (r : Run n 2 a k) : Fire n a (rep M k M) := by
  induction r with
  | done => exact .refl _
  | save _ ih => exact ih.right M
  | zero a b xs _ ih => exact .trans ((Fire.zero a b).plugged xs) ih
  | pos j a b y xs _ ih => exact .trans ((Fire.pos j a b y).plugged xs) ih

theorem Mix.observed (hn : 2 ≤ n) (p : Mix n a b)
    (r : Run n 2 (observe a) k) (s : Run n 2 (observe b) l) : l ≤ k := by
  induction p generalizing k l with
  | project e =>
    obtain ⟨_,le,u⟩ := r.basicProjection (by omega) (((e.left M).left M).left M)
    exact (s.unique u).symm ▸ le
  | back e =>
    have same := e.exact observe (fun h => .app (.app (.app h (.atom _)) (.atom _)) (.atom _)) s
    exact Nat.le_of_eq (same.unique r)
  | @trans a b t _ _ ih ig =>
    obtain ⟨_,u⟩ := Two.observed n b
    exact Nat.le_trans (ig u s) (ih r u)

/-- Exact completeness, with the nonconstructive cost isolated in the two runs. -/
theorem comparison (hn : 2 ≤ n) (r : Run n 2 a k) (s : Run n 2 b l) :
    Mix n a b ↔ l ≤ k := by
  constructor
  · intro p
    have le := p.observed hn r.observe_count s.observe_count
    exact Nat.le_of_not_gt (fun lt => Nat.not_lt_of_ge le
      (Nat.pow_lt_pow_right hn (Nat.pow_lt_pow_right hn (Nat.pow_lt_pow_right hn lt))))
  · intro le
    exact .trans (.project ((flatten r).basic.trans (.fewer M M le))) (.back (flatten s))

theorem Mix.grow (p : Mix n a b) (d : Nat) :
    Mix n (Church.grow a 0 d) (Church.grow b 0 d) := by
  induction d with
  | zero => exact p
  | succ _ ih => exact ih.left M

/-- Two high links are enough to reach the redex S M M A under three seeds.
It copies the entire A into the active position, five places lower. -/
theorem push (n : Nat) (hi : 3 ≤ i) (a : T) :
    Basic n 2 (observe (atom i ⊙ a)) (grow (observe a) 0 5) := by
  have p : Basic n 2 (atom 3 ⊙ a ⊙ M ⊙ M) (atom 2 ⊙ atom 2 ⊙ a ⊙ M ⊙ M) :=
    .trans (.pos 2 a M M) (((((Basic.erase M (atom 2)).left (atom 2)).left a).left M).left M)
  have q : Basic n 2 (atom 2 ⊙ atom 2 ⊙ a ⊙ M) (atom 1 ⊙ M ⊙ M ⊙ a ⊙ M) :=
    .trans (.pos 1 (atom 2) a M)
      (((((Basic.erase M (atom 1)).both (.seed _)).both (.seed _)).left a).left M)
  have s : Basic n 2 (atom 1 ⊙ M ⊙ M ⊙ a) (a ⊙ M ⊙ M ⊙ M ⊙ M ⊙ M) :=
    .trans (.pos 0 M M a) ((Basic.seed a).right _)
  have cut : Basic n 2 (atom i ⊙ a ⊙ M ⊙ M) (atom 3 ⊙ a ⊙ M ⊙ M) :=
    (((Basic.lower hi).left a).left M).left M
  exact (((cut.trans p).trans (q.left M)).trans ((s.left M).left M)).left M

theorem saves_argument (hn : 2 ≤ n) (r : Run n 2 a k) (s : Nat) :
    Mix n (grow a 0 s) a := by
  induction s with
  | zero => exact .project (.refl _)
  | succ s ih =>
    have more := Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hn k)
    have one : Mix n (a ⊙ M) a := (comparison hn r.append_seed r).mpr (Nat.le_of_lt more)
    exact (ih.left M).trans one

theorem remove (hn : 2 ≤ n) (r : Run n 2 a k) :
    ∀ q d, d ≤ q → Mix n (grow a 0 q) (grow a 0 d) := by
  intro q d le
  have p := (saves_argument hn r (q-d)).grow d
  rwa [Carry.grow_plus, Nat.sub_add_cancel le] at p

/-- Pay for any number of extra arguments up to five per child. -/
theorem descend (n : Nat) (hi : 3 ≤ i) (a : T) (s : Nat) :
    Basic n 2 (observe (rep (atom i) s a)) (grow (observe a) 0 (5*s)) := by
  induction s with
  | zero => rw [Nat.mul_zero]; exact .refl _
  | succ s ih =>
    have r := ih.growBoth (Nat.le_refl 0) 5
    rw [Carry.grow_plus] at r
    rw [Nat.mul_succ]
    exact .trans (push n hi _) r

theorem transfer (hn : 2 ≤ n) (hi : 3 ≤ i) (a : T) (s d : Nat) (hd : d ≤ 5*s) :
    Mix n (observe (rep (atom i) s a)) (grow (observe a) 0 d) := by
  obtain ⟨_,r⟩ := Two.observed n a
  exact .trans (.project (descend n hi a s)) (remove hn r _ _ hd)

/-- One actual expansion supplies n high children. -/
theorem start_step (n i : Nat) :
    Fire n (start (i+1)) (observe (rep (atom i) n (atom i))) :=
  .trans (.pos i M M M) ((((Fire.zero (n:=n) (atom i) (atom i)).left M).left M).left M)

/-- d is the number of depths crossed, r the number of high children left. -/
theorem relocate (hn : 2 ≤ n) (hi : 3 ≤ i) (d r : Nat) (room : 5*r+d ≤ 5*n) :
    Mix n (start (i+1)) (grow (observe (rep (atom i) r (atom i))) 0 d) := by
  have move := transfer hn hi (rep (atom i) r (atom i)) (n-r) d (by omega)
  rw [← rep_add, Nat.add_sub_of_le (show r ≤ n by omega)] at move
  exact .trans (.project (start_step n i).basic) move

/-- A direct guard-breaking configuration of n equal children. -/
def siblings (n i : Nat) := grow (rep (atom i) n M ⊙ M ⊙ M) 0 4
def grouped (i : Nat) := grow (observe (M ⊙ atom i)) 0 4

theorem group (n i : Nat) : Fire n (grouped i) (siblings n i) :=
  ((((((Fire.zero (n:=n) (atom i) M).left M).left M).left M).left M).left M).left M

theorem reach (hn : 2 ≤ n) (hi : 3 ≤ i) (hle : j ≤ i) :
    Mix n (start (i+1)) (siblings n j) := by
  have r := relocate hn hi 4 1 (by omega)
  have cut : Basic n 2 (atom i ⊙ atom i) (M ⊙ atom j) :=
    .both (.lower (Nat.zero_le _)) (.lower hle)
  have low := (((cut.left M).left M).left M).growBoth (Nat.le_refl 0) 4
  exact r.trans (.project (low.trans (group n j).basic))

open Context540

theorem illegal (hh : 5 ≤ h) (e : h-3 ≤ j) :
    ¬ Good h 0 false (grouped j) := by
  intro g
  have le : j ≤ cap h 7 := g.1.1.1.1.1.1.1.2
  rw [(reverse_gain hh).1] at le
  omega

/-- The counterexample of 540, now reached from the actual source. -/
theorem escape (hn : 5 ≤ n) :
    Mix n (start n) (siblings n (n-3)) ∧
    Good n 0 false (siblings n (n-3)) ∧
    Fire n (grouped (n-3)) (siblings n (n-3)) ∧
    Mix n (start n) (grouped (n-3)) ∧ ¬ Good n 0 false (grouped (n-3)) := by
  have p := reach (n:=n) (by omega) (show 3 ≤ n-1 by omega) (show n-3 ≤ n-1 by omega)
  rw [show n-1+1=n by omega] at p
  have g : Good n 6 false (rep (atom (n-3)) n M) := (reverse_zero hn n).1
  have f := group n (n-3)
  exact ⟨p,⟨⟨⟨⟨⟨⟨g,Nat.zero_le _⟩,Nat.zero_le _⟩,Nat.zero_le _⟩,Nat.zero_le _⟩,
    Nat.zero_le _⟩,Nat.zero_le _⟩,f,p.trans (.back f),illegal hn (Nat.le_refl _)⟩

def bridge (j : Nat) (a : T) : T :=
  a ⊙ atom j ⊙ atom j ⊙ atom (j+1) ⊙ atom (j+2)

/-- The positive step keeps the complete original after four positive
links. Only the two discarded copied seeds are pruned. -/
theorem copy (n j : Nat) (a : T) :
    Basic n 2 (observe (atom (j+3) ⊙ a)) (observe (bridge j a ⊙ a)) := by
  let p := atom (j+2)
  let q := atom (j+1)
  have f : Basic n 2 (atom (j+3) ⊙ a ⊙ M ⊙ M) (p ⊙ p ⊙ a ⊙ M ⊙ M) :=
    .trans (.pos (j+2) a M M) (((((Basic.erase M p).left p).left a).left M).left M)
  have g : Basic n 2 (p ⊙ p ⊙ a ⊙ M) (q ⊙ q ⊙ p ⊙ a ⊙ M) :=
    .trans (.pos (j+1) p a M) (((((Basic.erase M q).left q).left p).left a).left M)
  exact ((f.trans (g.left M)).trans ((((Basic.pos j q p a).left M).left M))).left M

theorem skip (hn : 2 ≤ n) (a b : T) :
    Mix n (observe (a ⊙ b)) (observe a) := by
  obtain ⟨_,r⟩ := Two.observed n a
  exact .trans (.project (((((Basic.seed b).right a).left M).left M).left M))
    (saves_argument hn r 1)

/-- The copied argument is now at depth seven with all four preceding
levels positive for j ≥ 1. Its descendants are unaffected. -/
theorem cross (hn : 2 ≤ n) (j : Nat) (a : T) :
    Mix n (observe (atom (j+3) ⊙ a)) (observe (bridge j a)) :=
  .trans (.project (copy n j a)) (skip hn _ a)

theorem high (hn : 2 ≤ n) (j : Nat) :
    Mix n (start (j+4)) (observe (bridge j (rep (atom (j+3)) (n-1) (atom (j+3))))) := by
  have p := start_step n (j+3)
  have e (k : Nat) (v : T) (hk : k ≥ 1) : rep v k v = v ⊙ rep v (k-1) v := by
    cases k
    · omega
    · rfl
  rw [e n _ (by omega)] at p
  exact .trans (.project p.basic) (cross hn _ _)

end Church.Fold546
