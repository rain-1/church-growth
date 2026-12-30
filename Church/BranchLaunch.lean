import Church.Evaluation
import Church.Launch

/-! Report 533. Keep the final spare until the actual operand is present. -/
namespace Church.Dynamic
open T
local infixl:70 " ⊙ " => T.app
local notation "Z" => T.atom 0
local notation "S" => T.atom 1

/-- A fixed five-node tree. Its spare will fan the three-node chunk. -/
def generator (i : Nat) := (S ⊙ chunk i) ⊙ atom i

/-- The first fan retains two spares. Only the outer one is spent to put
the z zero leaves after the generator. -/
theorem launch {n c i z : Nat} (hn : 2 ≤ n) (hz : z+1 ≤ budget n)
    (hc : c = 2 ∨ c = 3) :
    Steps n c (start (i+(6-c))) (observe (rep Z z (generator i))) := by
  let p := atom (i+1)
  have init : Steps n c (start (i+(6-c)))
      (observe (rep p 2 p ⊙ p ⊙ atom i)) := by
    rcases hc with rfl | rfl
    · exact prepare_two i hn
    · exact prepare_three i hn
  have two : Steps n c (p ⊙ p) S :=
    .trans (.drop _ _) (.lower (show 1 ≤ i+1 by omega))
  have a : Steps n c (rep p 2 p ⊙ p ⊙ atom i)
      (S ⊙ (S ⊙ chunk i) ⊙ atom i) :=
    .trans (Steps.smallFan (j:=i) (k:=3) (p ⊙ p) p (atom i) hn (by decide)
      (by have := nPlus hn; omega))
      ((two.both (two.left (chunk i))).left (atom i))
  have b := Steps.smallFan (c:=c) (j:=0) (k:=z+1) (S ⊙ chunk i) (atom i) Z hn
    (by omega) hz
  have cut : Steps n c (S ⊙ chunk i) Z :=
    .trans (.drop _ _) (.trans (.drop _ _) (.lower (Nat.zero_le _)))
  have d : Steps n c (rep (S ⊙ chunk i) (z+1) (atom i)) (rep Z z (generator i)) := by
    rw [Nat.add_comm z 1, rep_add]
    exact cut.repBoth (.refl _) z
  exact init.trans (a.observe.trans (((b.trans (d.left Z)).left Z).left Z))

/-- A ready list code from a path, leaving its operand completely unchanged. -/
theorem path {n c i k : Nat} {js : List Nat} (hn : 2 ≤ n) (hi : 1 ≤ i)
    (hk : js.length+2 ≤ 5*k) (hc : 2 ≤ c) (hjs : ∀ j ∈ js, 1 ≤ j ∧ j ≤ i)
    (v : T) : Steps n c (stack i k ⊙ v) (ready 1 js ⊙ v) := by
  have room := Nat.mul_le_mul_right k (show 5 ≤ c+3 by omega)
  refine .trans ((stack_path i k).left v) ?_
  cases he : (c+3)*k with
  | zero => omega
  | succ r =>
    cases js with
    | nil =>
      have cut : Steps n c (grow (atom i) i r) S := by
        cases r with
        | zero => exact .lower hi
        | succ _ => exact .trans (.drop _ _) (.lower hi)
      exact (cut.both (.lower hi)).left v
    | cons j js =>
      simp only [List.length_cons] at hk
      have hj := hjs j (by simp)
      have a := prepare_path (c:=c) i r hn hi j js hj
        (by intro a ha; exact hjs a (by simp [ha])) (by omega) (atom i) v
      have b : Steps n c (S ⊙ ready j js ⊙ atom i ⊙ v) (S ⊙ ready j js ⊙ S ⊙ v) :=
        ((Steps.lower hi).right _).left _
      have d := Steps.smallFan (c:=c) (k:=2) (j:=0) (ready j js) S v hn
        (by decide) (by have := nPlus hn; omega)
      have e : Steps n c (ready j js) S := ready_low hj.1 js
      exact ((a.trans b).trans d).trans ((e.left (ready j js ⊙ S)).left v)

end Church.Dynamic
