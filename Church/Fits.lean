import Church.Field
import Church.Window

namespace Church.Reserve
open T Paint
local infixl:70 " ⊙ " => T.app

/-- The outer guard of the root is stored by its parent. -/
inductive Fits (h : Nat) : T → F → T → Prop
  | leaf {i r : Nat} {s : F} (le : i ≤ h) (box : Box s) (base : 10*i ≤ s.a)
      (fund : rate h s ≤ r) : Fits h (atom i) s (atom r)
  | app {a b A B : T} {f g : F} {G : Nat}
      (op : Fits h a f A) (arg : Fits h b g B) (edge : Edge g f)
      (outer : root A ≤ G) (inheritance : charge h g (root a) ≤ G) :
      Fits h (a ⊙ b) g (A ⊙ atom G ⊙ B)

end Church.Reserve
