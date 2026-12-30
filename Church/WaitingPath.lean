import Church.Edits
import Church.BranchCode
import Church.BranchLaunch

/-! Report 542. Generate a fundamental branch after an arbitrary
protected prefix of waiting siblings. -/
namespace Church.Waiting
open T Buchholz Buchholz.Term Stairs
local infixl:70 " ⊙ " => T.app
local notation "S" => T.atom 1
variable {n c i x y k j : Nat} {A B Z V : T}

structure Funds (n c x : Nat) (V : T) : Prop where
  paid : Paid n c x V
  extra : ∀ (i : Nat), i+1 ≤ n → ∀ A B, Basic n c (S ⊙ A ⊙ B ⊙ V)
    (rep A (i+x+1) B ⊙ V)

private theorem funds_le (hn : 2 ≤ n) (hx : 2 ≤ x) (hi : i+1 ≤ n) (le : x ≤ y) :
    i+x+1 ≤ n^y := by
  have aux (t : Nat) (ht : 2 ≤ t) : n+t ≤ n^t := by
    induction ht with
    | refl =>
      have h := Nat.mul_le_mul_left n hn
      rw [Nat.pow_succ, Nat.pow_one]
      omega
    | @step t ht ih => have := Nat.mul_le_mul_left (n^t) hn; rw [Nat.pow_succ]; omega
  have := aux y (by omega)
  omega

theorem funds_run (hn : 2 ≤ n) (hc : c = 2 ∨ c = 3) (hx : 2 ≤ x)
    (r : Run n c (observe V) y) (le : x ≤ y) : Funds n c x V :=
  ⟨paid_run hn hc r le, fun _ hi a b =>
    Transport.paidFan hn hc (.refl V) r 0 a b (funds_le hn hx hi le)⟩

theorem funds_width (hn : 2 ≤ n) (hc : c = 2 ∨ c = 3) (hx : 2 ≤ x)
    (le : x ≤ width V) : Funds n c x V := by
  refine ⟨paid_width hn hc le, fun i hi a b => ?_⟩
  exact Steps.toBasic (.single (.fan 0 a b V (by omega)
    (funds_le hn hx hi (Nat.le_trans le (Nat.le_max_right _ _))))) hn hc

/-- Only the copy of the old list is trimmed to a bare label.
The original keeps every earlier child. -/
theorem path (hn : 2 ≤ n) (hc : c = 2 ∨ c = 3) (p : Basic n c A (atom i)) (k : Nat) :
    Basic n c (rep (chunk i) (k+1) A)
      (grow (atom i) i ((c+3)*k+(c+2)) ⊙ A) := by
  have main := ((Basic.refl (n:=n) (c:=c) (chunk i)).repBoth p k).trans
    ((stack_path i k).toBasic hn hc)
  have go (r : Nat) : Basic n c (grow (rep (chunk i) k A) i r)
      (grow (atom i) i ((c+3)*k+r)) := by
    induction r with
    | zero => exact main
    | succ _ e => exact e.left _
  have w : Basic n c (rep (chunk i) k A) A := Basic.fewer _ _ (Nat.zero_le _)
  have a : Basic n c (atom (i+1)) (atom i) := .lower (by omega)
  exact .trans (.pos i (atom (i+1)) (atom (i+1)) (rep (chunk i) k A))
    ((((go c).both a).both a).both w)

def branch (i x : Nat) := (Readout.tower i).next x (by intro h; cases h)

theorem generate (hn : 2 ≤ n) (hc : c = 2 ∨ c = 3) (hx : 2 ≤ x)
    (hi : 1 ≤ i) (cap : i+1 ≤ n) (p : Basic n c A (atom i)) :
    ∃ B, Enc (i-1) (branch i x).val A B ∧
      ∀ V, Funds n c x V → Basic n c (S ⊙ chunk i ⊙ A ⊙ V) (S ⊙ (S ⊙ B) ⊙ V) := by
  obtain ⟨js,len,ne,labels,code⟩ := Dynamic.exact_branch hi hx
  obtain ⟨Z,enc,eq⟩ := code
  cases js with
  | nil => contradiction
  | cons j js =>
    have enc' : Enc (i-1) (D 0 (seed (i-1) id x)) S Z := enc
    have pos := labels j (by simp)
    have h : Enc (i-1) (branch i x).val A (ready j js ⊙ A) := by
      cases enc' with
      | cons sh arg tail =>
        cases tail
        simp only [ready] at eq
        have eq' := (T.app.inj (T.app.inj eq).2).1
        rw [eq']
        exact .cons sh arg (.empty _)
    refine ⟨_,h, fun V pay => ?_⟩
    have room : js.length+2 ≤ (c+3)*(i+x)+(c+2) := by
      have := Nat.mul_le_mul_right (i+x) (show 5 ≤ c+3 by omega)
      simp only [List.length_cons] at len
      omega
    have g := prepare_path (c:=c) i _ hn hi j js pos
      (fun a ha => labels a (by simp [ha])) room A V
    have low := (ready_low (c:=c) (n:=n) pos.1 js).toBasic hn hc
    exact (pay.extra i cap _ _).trans (((path hn hc p (i+x)).left V).trans
      ((g.toBasic hn hc).trans (finish pay.paid low A (show 1 ≤ x+2 by omega))))

end Church.Waiting
