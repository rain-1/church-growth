import Church.Beta

/-! A weak-head divergence certificate for the reassociation in report 384. -/
namespace Church.Beta.Brackets
open T
local infixl:70 " ⬝ " => T.app

def other := lam (var 0 ⬝ (var 0 ⬝ lam (var 0 ⬝ var 0 ⬝ var 1)) ⬝ H 2) ⬝ C 2

/-- One normal-order head contraction. Do not descend under lambdas
or into operands. A result of none means weak-head normal form. -/
def head : T → Option T
  | lam b ⬝ x => some (sub x 0 b)
  | f ⬝ x => (head f).map (fun g => g ⬝ x)
  | _ => none

def advance : Nat → Option T → Option T
  | 0, t => t
  | n+1, t => advance n (t.bind head)

def Diverges (t : T) : Prop := ∀ n, advance n (some t) ≠ none

def five := copies (H 2) 4 (H 2)
def lead : T → Bool
  | f ⬝ x => decide (f ⬝ x = five) || lead f
  | _ => false

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem opening : (advance 72 (some other)).map lead = some true := by rfl

private theorem left {a b : T} (h : head a = some b) (x : T) :
    head (a ⬝ x) = some (b ⬝ x) := by
  cases a with
  | lam => contradiction
  | var => contradiction
  | app f y => change (head (f ⬝ y)).map _ = _; rw [h]; rfl

theorem under_args {a b : T} {n : Nat} (h : advance n (some a) = some b) (x : T) :
    advance n (some (a ⬝ x)) = some (b ⬝ x) := by
  have stop (i : Nat) : advance i none = none := by
    induction i with
    | zero => rfl
    | succ i ih => exact ih
  induction n generalizing a with
  | zero => rw [advance] at h ⊢; cases h; rfl
  | succ i ih =>
    change advance i (head a) = _ at h
    change advance i (head (a ⬝ x)) = _
    cases e : head a with
    | none => rw [e,stop] at h; contradiction
    | some c => rw [left e]; exact ih (by rwa [e] at h)

theorem grow {a : T} (h : lead a = true) :
    ∃ b, advance 4 (some a) = some b ∧ lead b = true := by
  induction a with
  | lam | var => contradiction
  | app f x ih _ =>
    rw [lead,Bool.or_eq_true,decide_eq_true_eq] at h
    rcases h with eq | h
    · rw [eq]
      exact ⟨five ⬝ H 2,rfl,rfl⟩
    · obtain ⟨b,r,hb⟩ := ih h
      exact ⟨b ⬝ x,under_args r x,by simp [lead,hb]⟩

theorem split (m n : Nat) (t : Option T) :
    advance (m+n) t = advance n (advance m t) := by
  induction m generalizing t with
  | zero => rw [Nat.zero_add,advance]
  | succ i ih => rw [Nat.succ_add]; exact ih (t.bind head)

theorem unbounded (i : Nat) :
    ∃ b, advance (72+4*i) (some other) = some b ∧ lead b = true := by
  induction i with
  | zero =>
    have h := opening
    cases e : advance 72 (some other) with
    | none => rw [e] at h; contradiction
    | some b => exact ⟨b,rfl,by simpa [e] using h⟩
  | succ i ih =>
    obtain ⟨a,r,h⟩ := ih
    obtain ⟨b,s,hb⟩ := grow h
    exact ⟨b,by rw [Nat.mul_succ,← Nat.add_assoc,split,r,s],hb⟩

theorem all_steps : Diverges other := by
  intro i e
  obtain ⟨b,r,_⟩ := unbounded i
  obtain ⟨d,h⟩ := Nat.exists_eq_add_of_le (by omega : i ≤ 72+4*i)
  rw [h,split,e] at r
  have stop : advance d none = none := by
    clear h r
    induction d with
    | zero => rfl
    | succ d ih => exact ih
  rw [stop] at r
  contradiction

theorem review :
    encode other =
      ("0100010110011000010110101100000000001010101011011110111101110110100000011100111010".toList.map
        (fun ch => ch == '1')) ∧ Closed other ∧ bits other = 82 ∧ Diverges other := by
  refine ⟨by decide,?_,by decide,all_steps⟩
  simp [Closed,Scoped,other,C,iter,H,copies]

end Church.Beta.Brackets
