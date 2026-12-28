import Std
namespace Church.Reserve

structure F where
  a : Nat
  b : Nat
  c : Nat

def Box (s : F) : Prop := s.a ≤ s.c ∧ s.c ≤ s.b ∧ s.b ≤ s.a + 3
def Edge (p s : F) : Prop :=
  s.b ≤ p.a + 3 ∧ p.b ≤ s.a + 4 ∧ p.c ≤ s.b + 1 ∧ p.a ≤ s.c + 1

def flat (k : Nat) : F := ⟨k,k,k⟩
def rate (h : Nat) (s : F) := (h+1)*s.a
def charge (h : Nat) (s : F) (i : Nat) := if i = 0 then 0 else rate h s + i - h

/-- Payments needed for the two links above the copy. -/
structure Links (h i : Nat) (w b a : F) (H rb ra : Nat) where
  x : F
  y : F
  j : Nat
  q : Nat
  bx : Box x
  by' : Box y
  ex : Edge a x
  ey : Edge x y
  ew : Edge y (flat w.a)
  sx : 10*i ≤ x.a
  sy : 10*i ≤ y.a
  jx : rate h x ≤ j
  jy : rate h y ≤ q
  ja : j < ra
  jb : j < rb
  jH : j < H
  outer : charge h a i < H
  inner : j ≤ q
  paid : q ≤ j ∨ q ≤ (h+1)*(w.a-3)

end Church.Reserve
