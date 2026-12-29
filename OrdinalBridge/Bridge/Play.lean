import Church.Three

/-! One logical step contains exactly one expanding move or deletion,
followed by any number of edits. Physical moves may never contract.
The relations Edit, Burst, Prune and Phys place the result first. -/
namespace Bridge.TreeRank
open Church Church.T Church.Paint
local infixl:70 " ⊙ " => T.app

def mass : T → Nat
 | atom _ => 1
 | app f a => mass f + mass a

inductive Edit : T → T → Prop where
  | drop (f a : T) : Edit a (f ⊙ a)
  | lower {i j : Nat} (h : i < j) : Edit (atom i) (atom j)
  | left {f g : T} (a : T) : Edit g f → Edit (g ⊙ a) (f ⊙ a)
  | right {a b : T} (f : T) : Trim b a → Edit (f ⊙ b) (f ⊙ a)
  | contract (t : T) (i : Nat) (h : i ≤ root t) :
      Edit (changeRoot i t) (t ⊙ atom i)

/-- A positive base, written as a successor for the zero-head rule. -/
class Seed where
  pred : Nat

variable [seed : Seed]

inductive Burst : T → T → Prop where
  | drop (f a : T) : Burst a (f ⊙ a)
  | left {f g : T} (a : T) : Burst g f → Burst (g ⊙ a) (f ⊙ a)
  | repeat (a b : T) (k : Nat) (hk : k ≤ seed.pred+1) :
      Burst (rep a k b) (atom 0 ⊙ a ⊙ b)
  | copy (j : Nat) (xs : List T) (u : T) (k : Nat)
      (hi : ∀ t ∈ xs, j < root t) (lo : root u ≤ j) (hk : k ≤ 4) :
      Burst (plug (nest xs (changeRoot j u) k) xs ⊙ u)
        (plug (atom (j+1)) xs ⊙ u)

inductive Edits : T → T → Prop where
  | refl (a : T) : Edits a a
  | single {a b : T} (h : Edit b a) : Edits a b
  | trans {a b d : T} : Edits a b → Edits b d → Edits a d

def Logical (a b : T) := ∃ v, Burst v a ∧ Edits v b

inductive Prune : T → T → Prop where
  | drop (f a : T) : Prune a (f ⊙ a)
  | left {f g : T} (a : T) : Prune g f → Prune (g ⊙ a) (f ⊙ a)
  | right {a b : T} (f : T) : Prune b a → Prune (f ⊙ b) (f ⊙ a)

inductive Phys : T → T → Prop where
  | drop (f a : T) : Phys a (f ⊙ a)
  | lower {i j : Nat} (h : i < j) : Phys (atom i) (atom j)
  | left {f g : T} (a : T) : Phys g f → Phys (g ⊙ a) (f ⊙ a)
  | right {a b : T} (f : T) : Prune b a → Phys (f ⊙ b) (f ⊙ a)
  | repeat (a b : T) (k : Nat) :
      Phys (rep a k b) (atom 0 ⊙ a ⊙ b)
  | copy (j : Nat) (xs : List T) (u : T) (k : Nat)
      (hi : ∀ t ∈ xs, j < root t) (lo : root u ≤ j) :
      Phys (plug (nest xs (changeRoot j u) k) xs ⊙ u)
        (plug (atom (j+1)) xs ⊙ u)

end Bridge.TreeRank
