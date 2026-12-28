import Church.Edits
import Church.Carry

/-! Extract the path above an exposed positive terminal. The first frame
contains every earlier sibling. Its root, rather than the whole frame,
is invariant under prepending an ordinal summand. -/
namespace Church.Stairs
open T Buchholz Buchholz.Term
local infixl:70 " ⊙ " => T.app
local notation "S" => T.atom 1
variable {R i j u n c : Nat} {b : Term} {A Z : T} {xs : List Nat} {C : Term → Term}

theorem shape_above (sh : Shape R i b xs j) (hi : 0 < i) :
    i ≤ R ∧ 4 ≤ xs.length ∧ i < j ∧ ∀ k ∈ xs, i < k := by
  cases sh with
  | plain _ h | unit h => omega
  | long le extra eq =>
    have len : 5 ≤ (xs ++ [j]).length := by
      rw [eq, stairs, List.range_succ, List.flatMap_append]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append,
        List.length_replicate]
      omega
    have big (k : Nat) (h : k ∈ xs ++ [j]) : i < k := by
      rw [eq] at h
      simp [stairs] at h
      rcases h with p | ⟨v, _, e⟩ <;> omega
    simp only [List.length_append, List.length_cons, List.length_nil] at len
    exact ⟨le, by omega, big j (by simp), fun k h => big k (by simp [h])⟩

theorem ready_join (as bs : List T) (t : T) :
    Carry.ready (as ++ bs) t = Carry.ready as (Carry.ready bs t) := by
  induction as with
  | nil => rfl
  | cons a as ih => simp only [List.cons_append, Carry.ready, ih]

theorem ready_wrap (xs : List Nat) (Z : T) :
    Carry.ready (xs.map atom) (S ⊙ Z) = wrap xs Z := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp only [List.map_cons, Carry.ready, ih, wrap]

theorem ready_lift {X Y : T} (p : Basic n c X Y) (fs : List T) :
    Basic n c (Carry.ready fs X) (Carry.ready fs Y) := by
  induction fs with
  | nil => exact p
  | cons a fs ih => exact (ih.left a).right S

theorem trim_terminal (sh : Shape R (u+1) nil xs j) (n c : Nat) :
    Basic n c (wrap xs (atom j)) (Carry.ready [atom (u+2), atom (u+2)] S) := by
  obtain ⟨_,len,_,big⟩ := shape_above sh (Nat.succ_pos _)
  obtain ⟨p,q,ys,rfl⟩ : ∃ p q ys, xs = p :: q :: ys := by
    cases xs with
    | nil => contradiction
    | cons p xs =>
      cases xs with
      | nil => contradiction
      | cons q ys => exact ⟨_, _, _, rfl⟩
  have p' := big p (by simp)
  have q' := big q (by simp)
  have rem : Basic n c (wrap ys (atom j)) S := by
    cases ys with
    | nil => exact .trans (.erase _ _) (.lower sh.pos.1)
    | cons k ks =>
      exact .trans (.erase _ _) (.trans (.erase _ _) (.lower (sh.pos.2 k (by simp))))
  exact (((rem.both (.lower q')).right S).both (.lower p')).right S

/-- The suffix exposed to the replication lemma is independent of the term
plugged into the ordinal hole. Both the initial trimming and the universal
plugging invariant are witnessed by the very same list of raw frames. -/
theorem frames (h : Enc R b A Z) (v : view b = .openHole u C) (n c : Nat) :
    u < R ∧ ∃ (a : T) (fs : List T), root a = root A ∧ Carry.high (u+1) fs ∧
      Basic n c (S ⊙ Z)
        (Carry.ready (a :: fs) (Carry.ready [atom (u+2), atom (u+2)] S)) ∧
      ∀ (z : Term) (U : T), (∀ B, Enc R z B (U ⊙ B)) →
        ∃ Q, Enc R (C z) A Q ∧ S ⊙ Q = Carry.ready (a :: fs) U := by
  induction h generalizing C with
  | empty => contradiction
  | @cons i j b t xs A Z B sh arg tail ih it =>
    rw [view] at v
    cases vt : view t with
    | succ | lim => rw [vt] at v; contradiction
    | openHole w G =>
      rw [vt,consView] at v
      cases v
      obtain ⟨lt,a,fs,r,hf,trim,plug⟩ := it vt
      refine ⟨lt,a,fs,r,hf,trim,?_⟩
      intro z U p
      obtain ⟨Q,hq,e⟩ := plug z U p
      exact ⟨Q,.cons sh arg hq,e⟩
    | zero =>
      have tz := view_good t
      rw [vt] at tz
      cases tz
      cases tail
      rw [vt, consView] at v
      cases vb : view b with
      | succ | lim => rw [vb] at v; contradiction
      | zero =>
        rw [vb] at v
        have bz := view_good b
        rw [vb] at bz
        cases bz
        cases arg
        cases i with
        | zero => contradiction
        | succ w =>
          rw [wrapView] at v
          cases v
          obtain ⟨le,_,_,_⟩ := shape_above sh (Nat.succ_pos _)
          exact ⟨le,A,[],rfl,(by intro f hf; cases hf),
            ((trim_terminal sh n c).left A).right S,
            fun _ _ p => ⟨_,p A,rfl⟩⟩
      | openHole w G =>
        rw [vb, wrapView] at v
        split at v
        · contradiction
        rename_i hi
        cases v
        obtain ⟨lt,a,fs,r,hf,trim,plug⟩ := ih vb
        obtain ⟨_,_,hj,big⟩ := shape_above sh (by omega)
        refine ⟨lt,A,xs.map atom ++ a :: fs,rfl,?_,?_,?_⟩
        · intro f h
          rcases List.mem_append.mp h with left|right
          · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp left
            change u+1 < k
            have := big k hk
            omega
          rcases List.mem_cons.mp right with rfl|g
          · simp only [root] at r
            omega
          exact hf f g
        · rw [Carry.ready, ready_join, ← ready_wrap]
          exact ((ready_lift trim _).left A).right S
        · intro z U p
          obtain ⟨Q,hq,e⟩ := plug z U p
          have nz : b ≠ nil := by rintro rfl; contradiction
          refine ⟨_,.cons (sh.replace nz _) hq (.empty _),?_⟩
          rw [Carry.ready, ready_join, ← e, ready_wrap]

end Church.Stairs
