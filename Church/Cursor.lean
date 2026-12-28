import Std

/-! Report 421. A finite list of exponents suffices for an infinite run.
This file starts at the abstract queue. The compilation of the BLC program
to the queue and the two finite reduction traces are separate arguments. -/
namespace Church.Cursor

/-- Only indices strictly below n are valid. -/
structure Strip where
  n : Nat
  v : Nat → Nat

def Ready (s : Strip) : Prop := s.v 0 + 5 ≤ s.n

structure Good (s : Strip) (a d : Nat) : Prop where
  ready : s.v 0 + 5 ≤ s.n
  adj : ∀ i, i+1 < s.n →
    s.v i ≤ s.v (i+1) ∧ s.v (i+1) ≤ s.v i + a + d
  localGap : s.v (s.v 0+3) ≤ s.v (s.v 0+2) + d

structure Block (e : Strip) (a d : Nat) : Prop where
  start : e.v 0 = a
  width : a + d + 3 ≤ e.n
  adj : ∀ i, i+1 < e.n →
    e.v i ≤ e.v (i+1) ∧ e.v (i+1) ≤ e.v i + d

/-- Drop the head. Replace the old term at p = k₀+3 and the entire tail
with that term shifted by the exponents e. The new block starts at p−1. -/
def next (e s : Strip) : Strip :=
  let b := s.v 0 + 2
  ⟨b + e.n, fun i => if i < b then s.v (i+1)
                     else s.v (b+1) + e.v (i-b)⟩

theorem preserve {s e : Strip} {a d : Nat} (he : Block e a d)
    (hs : Good s a d) : Good (next e s) a d := by
  have hn := hs.ready
  have hw := he.width
  have h0 := hs.adj 0 (by omega)
  change s.v 0 ≤ s.v 1 ∧ s.v 1 ≤ s.v 0 + a + d at h0
  have hg := hs.localGap
  change s.v (s.v 0+2+1) ≤ s.v (s.v 0+2) + d at hg
  have hq : (next e s).v 0 = s.v 1 := by simp [next]
  constructor
  · rw [hq]
    simp only [next]
    omega
  · intro i hi
    simp only [next] at hi ⊢
    by_cases h : i+1 < s.v 0+2
    · rw [ite_eq_left (show i < s.v 0+2 by omega), ite_eq_left h]
      exact hs.adj (i+1) (by omega)
    rw [ite_eq_right h]
    by_cases j : i < s.v 0+2
    · have eq : i+1 = s.v 0+2 := by omega
      rw [ite_eq_left j, eq, Nat.sub_self, he.start]
      have hlast := hs.adj (s.v 0+2) (by omega)
      omega
    rw [ite_eq_right j]
    have hgap := he.adj (i - (s.v 0+2)) (by omega)
    rw [show i+1-(s.v 0+2) = i-(s.v 0+2)+1 by omega]
    omega
  · rw [hq]
    simp only [next]
    rw [ite_eq_right (show ¬ s.v 1+3 < s.v 0+2 by omega),
        ite_eq_right (show ¬ s.v 1+2 < s.v 0+2 by omega)]
    have inside := he.adj (s.v 1+2-(s.v 0+2)) (by omega)
    rw [show s.v 1+3-(s.v 0+2) = s.v 1+2-(s.v 0+2)+1 by omega]
    omega

def run (e s : Strip) : Nat → Strip
  | 0 => s
  | n+1 => next e (run e s n)

theorem forever {s e : Strip} {a d : Nat} (he : Block e a d)
    (hs : Good s a d) (n : Nat) : Good (run e s n) a d := by
  induction n with
  | zero => exact hs
  | succ n ih => exact preserve he ih

def indices : List Nat :=
  [8, 16, 20, 39, 43, 50, 54, 57, 80, 84, 91, 95, 98, 109, 113, 120, 136,
   140, 147, 151, 154, 177, 181, 188, 192, 207, 211, 218, 222, 225, 236, 240, 247, 251]

def witness : Strip := ⟨indices.length, fun i => indices[i]?.getD 0⟩

theorem block148 : Block witness 8 23 := by
  refine ⟨rfl, by decide, ?_⟩
  have check : ∀ i : Fin 33, witness.v i.val ≤ witness.v (i.val+1) ∧
      witness.v (i.val+1) ≤ witness.v i.val + 23 := by decide
  intro i hi
  change i+1 < 34 at hi
  exact check ⟨i, by omega⟩

theorem seed148 : Good witness 8 23 := by
  refine ⟨by decide, ?_, by decide⟩
  intro i hi
  have h := block148.adj i hi
  omega

/-- At every step the current cursor and its successor are inside the
represented prefix. Even the shortest retained prefix pays the next call. -/
theorem ready148 (n : Nat) : Ready (run witness witness n) :=
  (forever block148 seed148 n).ready

end Church.Cursor
