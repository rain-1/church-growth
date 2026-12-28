import Church.Edits
import Church.Carry

/-! The positive-terminal edit of report 353, starting before descent.
The paying argument stays outside the edited region. Temporary copies pay
for the next descent and are all removed before the marking phase. -/
namespace Church.Stairs
open T
local infixl:70 " ⊙ " => T.app
local notation "S" => T.atom 1
variable {n c x l : Nat} {a U V : T} {fs : List T}

theorem four (hn : 2 ≤ n) (hc : c = 2 ∨ c = 3) : Carry.Four n c :=
  fun A B Y => paid_width (V:=Y) hn hc (Nat.zero_le _) A B

/-- Two initial labels of the terminal, keeping a single trimmed child S. -/
def terminal (l : Nat) : T := Carry.ready [atom (l+1), atom (l+1)] S

/-- A paying argument one level below the residual parent suffices.
Unlike Edit, this intermediate comparison does not restore either spare. -/
def Spend (n c x : Nat) (U V : T) : Prop :=
  ∀ A Y, Paid n c x Y → Basic n c (U ⊙ A ⊙ Y) (V ⊙ A ⊙ Y)

/-- Keep one active copy and let the other x+3 copies pay the next fan. -/
theorem Spend.paid (hn : 2 ≤ n) (hc : c = 2 ∨ c = 3)
    (h : ∀ W, Paid n c x W → Basic n c (U ⊙ W) (V ⊙ W)) : Spend n c x (S ⊙ U) V := by
  intro A Y pay
  let W := rep U (x+3) A
  have ww (k : Nat) : k ≤ width (rep U k A) := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih => exact Nat.succ_le_succ ih
  have pw : Paid n c x W := paid_width hn hc
    (Nat.le_trans (show x ≤ x+3 by omega) (ww _))
  have drop : Basic n c W A := Basic.fewer U A (Nat.zero_le _)
  exact (pay _ _).trans (((h W pw).left Y).trans ((drop.right _).left Y))

theorem Spend.step (hn : 2 ≤ n) (hc : c = 2 ∨ c = 3)
    (h : Spend n c x U V) (a : T) : Spend n c x (S ⊙ (U ⊙ a)) (V ⊙ a) :=
  Spend.paid hn hc (h a)

theorem Spend.path (hn : 2 ≤ n) (hc : c = 2 ∨ c = 3)
    (h : Spend n c x U V) (fs : List T) :
    Spend n c x (Carry.ready fs U) (Carry.path fs V) := by
  induction fs with
  | nil => exact h
  | cons a _ ih => exact ih.step hn hc a

theorem tokens (hn : 2 ≤ n) (hc : c = 2 ∨ c = 3) (l x : Nat) :
    Spend n c x (terminal l) (rep S (x+2) (atom (l+1))) := by
  let P := atom (l+1)
  refine Spend.paid hn hc (U:=S ⊙ (S ⊙ P) ⊙ P) ?_
  intro W pw
  have trim : Basic n c (S ⊙ P) S := .trans (.erase _ _) (.lower (Nat.succ_pos l))
  exact (pw.fan (S ⊙ P) P (show x+2 ≤ x+4 by omega)).trans
    ((trim.repBoth (.refl P) (x+2)).left W)

/-- Descent, token purchase, x rounds of context replication and the return
at the anchor's parent. The earlier children encoded by a and fs survive
in all copies. -/
theorem anchor (hn : 2 ≤ n) (hc : c = 2 ∨ c = 3) (hl : 0 < l)
    (ha : root a = l) (hf : Carry.high l fs) (hm : 5 ≤ fs.length) (hx : 2 ≤ x) :
    Edit n c x (Carry.ready (a :: fs) (terminal l) ⊙ atom l)
      (Carry.result a fs l c x ⊙ atom l) := by
  intro V p
  have d := ((tokens hn hc l x).path hn hc (a :: fs)) (atom l) V p
  have f := four hn hc
  have r := Carry.positive f hl (y:=atom l) (Nat.le_refl l) ha hf hm x V
  have t : 0 < root (Carry.result a fs l c x) := by
    have h : 0 < root a := by omega
    cases x <;> exact h
  exact d.trans (r.trans (Carry.fan_pad f t (atom l) V))

end Church.Stairs
