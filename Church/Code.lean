import Church.OrdRead
import Church.Transport

/-! Staircase representations, including arbitrary extra copies of a first
label. A term of index zero alone can also use the short unit. When the
whole alphabet is zero we allow a one-node block for every principal. -/
namespace Church.Stairs
open T Buchholz Buchholz.Term
local infixl:70 " ⊙ " => T.app
local notation "S" => T.atom 1
local notation "M" => T.atom 0

def stairs (R i extra : Nat) : List Nat :=
  List.replicate extra (i+1) ++
    ((List.range (R-i+1)).flatMap fun j => List.replicate 5 (i+j+1))

inductive Shape (R i : Nat) (b : Term) (xs : List Nat) (j : Nat) : Prop
  | long (le : i ≤ R) (extra : Nat) (path : xs ++ [j] = stairs R i extra)
  | unit (hi : i = 0) (hb : b = nil) (empty : xs = []) (last : j = 1)
  | plain (hr : R = 0) (hi : i = 0) (empty : xs = []) (last : j = 1)

/-- Full block, including its final spare. z already contains the last
label and all the children encoding the argument of the principal. -/
def wrap : List Nat → T → T
  | [], z => S ⊙ z
  | i :: is, z => S ⊙ (wrap is z ⊙ atom i)

inductive Enc (R : Nat) : Term → T → T → Prop
  | empty (a : T) : Enc R nil a a
  | cons {i j : Nat} {b t : Term} {xs : List Nat} {A Z B : T}
      (sh : Shape R i b xs j) (arg : Enc R b (atom j) Z)
      (tail : Enc R t (wrap xs Z ⊙ A) B) : Enc R (.cons i b t) A B

def Code (R : Nat) (a : CountableOT) (P : T) :=
  ∃ B, Enc R a.val S B ∧ P = S ⊙ B

variable {i j R n c : Nat} {b a t : Term} {xs : List Nat} {A B Z : T}

theorem Shape.pos (h : Shape R i b xs j) :
    1 ≤ j ∧ ∀ k ∈ xs, 1 ≤ k := by
  cases h with
  | long _ r eq =>
    have pos (v : Nat) (hv : v ∈ xs ++ [j]) : 1 ≤ v := by
      rw [eq] at hv
      simp [stairs] at hv
      rcases hv with a|⟨k, _, e⟩ <;> omega
    exact ⟨pos j (by simp), fun k h => pos k (by simp [h])⟩
  | unit _ _ e l | plain _ _ e l => simp [e,l]

theorem Shape.replace (h : Shape R i b xs j) (ne : b ≠ nil) (d : Term) :
    Shape R i d xs j := by
  cases h with
  | long l k e => exact .long l k e
  | unit _ hb => contradiction
  | plain r h e l => exact .plain r h e l

theorem Enc.trim (h : Enc R a A B) : Basic n c B A := by
  induction h with
  | empty => exact .refl _
  | cons _ _ _ _ ih => exact ih.trans (.erase _ _)

theorem wrap_unit (h : Shape R i b xs j) (arg : Enc R b (atom j) Z) :
    Basic n c (wrap xs Z) (S ⊙ S) := by
  obtain ⟨hl, hp⟩ := h.pos
  cases xs with
  | nil => exact (arg.trim.trans (.lower hl)).right _
  | cons k ks => exact ((Basic.erase _ _).trans (.lower (hp k (by simp)))).right _

theorem Enc.split (h : Enc R (plusOne a) A B) (n c : Nat) :
    ∃ Q, Enc R a A Q ∧ Basic n c B (S ⊙ S ⊙ Q) := by
  induction a generalizing A with
  | nil =>
    cases h with
    | cons sh arg tail =>
      cases tail
      exact ⟨_, .empty _, (wrap_unit sh arg).left _⟩
  | cons i b t _ ih =>
    cases h with
    | cons sh arg tail =>
      obtain ⟨Q,hq,p⟩ := ih tail
      exact ⟨Q,.cons sh arg hq,p⟩

theorem wrap_ready (xs : List Nat) (j : Nat) (ys : List Nat) :
    ∀ k ks, xs ++ j :: ys = k :: ks →
      wrap xs (match ys with
        | [] => atom j
        | y :: ys => ready y ys ⊙ atom j) = ready k ks := by
  induction xs with
  | nil =>
    intro k ks eq
    cases eq
    cases ys <;> rfl
  | cons x xs ih =>
    intro k ks eq
    cases eq
    obtain ⟨a,as,h⟩ : ∃ a as, xs ++ j :: ys = a :: as := by
      cases xs <;> exact ⟨_, _, rfl⟩
    rw [wrap, ih _ _ h]
    change _ = ready x (xs ++ j :: ys)
    rw [h]; rfl

theorem tower_code (hi : 1 ≤ i) : Code i (Readout.tower i) (row i) := by
  let L := (List.range (i+1)).flatMap fun j => List.replicate 5 (j+1)
  have ex : ∃ xs j, L = xs ++ [j] := by
    have ne : L ≠ [] := by
      have len := (ladder_good i).1
      change (L ++ _).length = _ at len
      intro e
      simp only [e, List.nil_append, List.length_replicate] at len
      omega
    have aux (ys : List Nat) (h : ys ≠ []) : ∃ xs j, ys = xs ++ [j] := by
      induction ys with
      | nil => contradiction
      | cons a t ih =>
        by_cases ht : t = []
        · exact ⟨[], a, by rw [ht]; rfl⟩
        obtain ⟨zs,j,e⟩ := ih ht
        exact ⟨a :: zs, j, by rw [e]; rfl⟩
    exact aux L ne
  obtain ⟨xs,j,eq⟩ := ex
  have sh : Shape i 0 (D i nil) xs j := .long (Nat.zero_le _) 0 (by
    simp [stairs, L] at eq ⊢
    exact eq.symm)
  have tail : Shape i i nil (List.replicate 4 (i+1)) (i+1) :=
    .long (Nat.le_refl _) 0 (by simp [stairs])
  have e : (Readout.tower i).val = D 0 (D i nil) := by
    change D 0 (D (i-1+1) nil) = _
    rw [show i - 1 + 1 = i by omega]
  unfold Code
  rw [e]
  refine ⟨_, .cons sh (.cons tail (.empty _) (.empty _)) (.empty _), ?_⟩
  have ep : ladder i = xs ++ j :: List.replicate 5 (i+1) := by
    change L ++ _ = _
    rw [eq, List.append_assoc]
    rfl
  unfold row
  rw [ep]
  obtain ⟨a,as,h⟩ : ∃ a as, xs ++ j :: List.replicate 5 (i+1) = a :: as := by
    cases xs <;> exact ⟨_, _, rfl⟩
  rw [h, ready, ← wrap_ready xs j _ _ _ h]
  rfl

end Church.Stairs
