import Bridge.Visible

/-! Any nonempty physical simulation preserves the paint ceiling
and a zero root. It may raise or lower the height of the tree. -/

namespace Bridge.TreeRank
variable [cut : Ceiling]
open Church Church.T Church.Paint
local infixl:70 " ⊙ " => T.app

variable {u v t : T} {j : Nat} {xs : List T}

theorem Safe.change (h : Safe u) (b : j < (cut.offset+2)) : Safe (changeRoot j u) := by
  induction u with
  | atom => exact b
  | app _ _ _ ih => exact ⟨h.1, ih h.2⟩

theorem Safe.copies (h : Safe u) (g : Safe v) (k : Nat) : Safe (rep u k v) := by
  induction k with
  | zero => exact g
  | succ _ ih => exact ⟨h,ih⟩

theorem Safe.split (h : Safe (plug t xs)) : Safe t ∧ ∀ x ∈ xs, Safe x := by
  induction xs generalizing t with
  | nil => exact ⟨h, by simp⟩
  | cons x xs ih =>
    obtain ⟨s,r⟩ := ih h
    exact ⟨s.1,by simpa using And.intro s.2 r⟩

theorem Safe.fill (s : Safe t) (h : ∀ x ∈ xs, Safe x) : Safe (plug t xs) := by
  induction xs generalizing t with
  | nil => exact s
  | cons x xs ih => exact ih ⟨s,h x (.head _)⟩ (fun u m => h u (.tail x m))

theorem Safe.nested (s : Safe u) (h : ∀ x ∈ xs, Safe x) (k : Nat) : Safe (nest xs u k) := by
  induction k with
  | zero => exact Nat.zero_lt_succ _
  | succ _ ih => exact ⟨ih.fill h,s⟩

theorem Prune.keep (h : Prune u v) (s : Safe v) : Safe u ∧ root u = root v := by
  induction h with
  | drop => exact ⟨s.2,rfl⟩
  | left _ _ ih => exact ⟨⟨(ih s.1).1,s.2⟩,rfl⟩
  | right _ _ ih => exact ⟨⟨s.1,(ih s.2).1⟩,(ih s.2).2⟩

omit cut in
private theorem root_rep (a b : T) (k : Nat) : root (rep a k b) = root b := by
  induction k with
  | zero => rfl
  | succ _ ih => exact ih

theorem Phys.keep (h : Phys u v) (s : Safe v) : Safe u ∧ root u ≤ root v := by
  induction h with
  | drop => exact ⟨s.2,Nat.le_refl _⟩
  | lower lt => exact ⟨Nat.lt_trans lt s,Nat.le_of_lt lt⟩
  | left _ _ ih => exact ⟨⟨(ih s.1).1,s.2⟩,Nat.le_refl _⟩
  | right _ e =>
    obtain ⟨p,q⟩ := e.keep s.2
    exact ⟨⟨s.1,p⟩,Nat.le_of_eq q⟩
  | «repeat» a b k =>
    exact ⟨Safe.copies s.1.2 s.2 k,Nat.le_of_eq (root_rep a b k)⟩
  | copy j xs a k _ _ =>
    have sp : Safe (plug (atom (j+1)) xs) := s.1
    obtain ⟨head,all⟩ := sp.split
    have low : Safe (changeRoot j a) := Safe.change s.2 (Nat.lt_of_succ_lt head)
    exact ⟨⟨(low.nested all k).fill all,s.2⟩,Nat.le_refl _⟩

theorem keeps {u v : T} (h : Relation.TransGen Phys u v) (s : Safe v) (z : root v = 0) :
    Safe u ∧ root u = 0 := by
  induction h with
  | single e =>
    obtain ⟨q,r⟩ := e.keep s
    exact ⟨q,by omega⟩
  | tail _ e ih =>
    obtain ⟨q,r⟩ := e.keep s
    exact ih q (by omega)

end Bridge.TreeRank
