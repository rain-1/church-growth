import Church.Fan

namespace Church.Paint
open T
local infixl:70 " ⊙ " => T.app

def changeRoot (i : Nat) : T → T
  | atom _ => atom i
  | app f a => app f (changeRoot i a)

def nest (xs : List T) (u : T) : Nat → T
  | 0 => atom 0
  | k+1 => plug (nest xs u k) xs ⊙ u

inductive Trim : T → T → Prop
  | drop (f a : T) : Trim a (f ⊙ a)
  | lower {i j : Nat} (h : i < j) : Trim (atom i) (atom j)
  | left {f g : T} (a : T) : Trim g f → Trim (g ⊙ a) (f ⊙ a)
  | right {a b : T} (f : T) : Trim b a → Trim (f ⊙ b) (f ⊙ a)

/-- Single-component game. The last child is active. -/
inductive Hit (Allow : Nat → T → Prop) : T → T → Prop
  | drop (f a : T) : Hit Allow a (f ⊙ a)
  | lower {i j : Nat} (h : i < j) : Hit Allow (atom i) (atom j)
  | left {f g : T} (a : T) : Hit Allow g f → Hit Allow (g ⊙ a) (f ⊙ a)
  | right {a b : T} (f : T) : Trim b a → Hit Allow (f ⊙ b) (f ⊙ a)
  | contract (t : T) (i : Nat) (h : i ≤ root t) :
      Hit Allow (changeRoot i t) (t ⊙ atom i)
  | repeat (a b : T) (k : Nat) :
      Hit Allow (rep a k b) (atom 0 ⊙ a ⊙ b)
  | copy (j : Nat) (xs : List T) (u : T) (k : Nat)
      (hi : ∀ t ∈ xs, j < root t) (lo : root u ≤ j) :
      Hit Allow (plug (nest xs (changeRoot j u) k) xs ⊙ u)
        (plug (atom (j+1)) xs ⊙ u)
  | special (j : Nat) (xs : List T) (z : T)
      (hi : ∀ t ∈ xs, j < root t) (lo : root z ≤ j) (ok : Allow j z) :
      Hit Allow (plug z xs) (plug (atom (j+1)) xs)

abbrev Ordinary := Hit (fun _ _ => False)

end Church.Paint
