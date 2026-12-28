import Church.Frames
import Church.Anchor

/-! Locating the last occurrence of a requested label and fitting the
actual number of links produced by a carry back into a staircase. -/
namespace Church.Stairs
open T Buchholz Buchholz.Term
local infixl:70 " ⊙ " => T.app
local notation "S" => T.atom 1
variable {R i u j m c : Nat} {b : Term} {xs : List Nat} {Z : T}

theorem concatRep (m n v : Nat) :
    List.replicate (m+n) v = List.replicate m v ++ List.replicate n v := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_add, List.replicate_succ, ih, List.replicate_succ]; rfl

theorem stairs_step (hr : i < R) (m : Nat) :
    stairs R i m = List.replicate (m+5) (i+1) ++ stairs R (i+1) 0 := by
  simp only [stairs, show R-i+1 = (R-(i+1)+1)+1 by omega]
  rw [List.range_succ_eq_map]
  simp [List.flatMap_map, Nat.add_assoc, Nat.add_left_comm,
    concatRep]

theorem stairs_anchor (hi : i ≤ u) (hu : u < R) (m : Nat) :
    ∃ pre, stairs R i m = pre ++ [u+1,u+1] ++ stairs R (u+1) 0 := by
  induction d : u-i generalizing i m with
  | zero =>
    have : i = u := by omega
    subst i
    rw [stairs_step hu]
    refine ⟨List.replicate (m+3) (u+1), ?_⟩
    rw [show m+5 = (m+3)+2 by omega, concatRep]
    rfl
  | succ d ih =>
    obtain ⟨pre,e⟩ := ih (i:=i+1) (by omega) 0 (by omega)
    rw [stairs_step (by omega : i < R), e]
    exact ⟨List.replicate (m+5) (i+1) ++ pre, by simp only [List.append_assoc]⟩

theorem stairs_top (R u : Nat) :
    ∃ rest j, stairs R u 0 = rest ++ [j] ∧ 5 ≤ rest.length+1 ∧
       ∀ k ∈ rest ++ [j], u < k := by
  have high (k : Nat) (h : k ∈ stairs R u 0) : u < k := by
    simp [stairs] at h
    obtain ⟨a,_,_⟩ := h
    omega
  have len : (stairs R u 0).length = 5*(R-u+1) := by
    have aux (l : List Nat) :
        (l.flatMap fun v => List.replicate 5 (u+v+1)).length = 5*l.length := by
      induction l with
      | nil => rfl
      | cons h t ih =>
        rw [List.flatMap_cons, List.length_append, List.length_replicate, ih, List.length_cons]
        omega
    simp only [stairs, List.replicate_zero, List.nil_append, aux, List.length_range]
  have split (l : List Nat) (ne : 1 ≤ l.length) : ∃ t j, l = t ++ [j] := by
    induction l with
    | nil => contradiction
    | cons a t ih =>
      cases t with
      | nil => exact ⟨[],a,rfl⟩
      | cons b s =>
        obtain ⟨w,j,e⟩ := ih (by simp)
        exact ⟨a :: w,j, by rw [e]; rfl⟩
  obtain ⟨t,j,e⟩ := split (stairs R u 0) (by omega)
  rw [e, List.length_append, List.length_singleton] at len
  rw [e] at high
  exact ⟨_,_,e,by omega,high⟩

theorem Shape.cut (h : Shape R i b xs j) (ne : b ≠ nil) (hi : i ≤ u) (hu : u < R) :
    ∃ pre rest, xs = pre ++ [u+1,u+1] ++ rest ∧ stairs R (u+1) 0 = rest ++ [j] ∧
       5 ≤ rest.length + 1 ∧ ∀ k ∈ rest ++ [j], u+1 < k := by
  cases h with
  | unit => contradiction
  | plain => omega
  | long _ m e =>
    obtain ⟨pre,he⟩ := stairs_anchor hi hu m
    obtain ⟨rest,k,hk,len,high⟩ := stairs_top R (u+1)
    rw [he,hk,← List.append_assoc] at e
    have le := congrArg List.length e
    simp only [List.length_append,List.length_singleton] at le
    have eq := List.append_inj_left e (by simp only [List.length_append]; omega)
    rw [eq] at e
    have : j = k := by simpa using e
    subst k
    exact ⟨pre,rest,eq,hk,len,high⟩

theorem wrap_more (m l : Nat) (xs : List Nat) (z : T) :
    wrap (List.replicate m l ++ xs) z = Carry.readyGrow l m (wrap xs z) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [List.replicate_succ, List.cons_append, wrap, ih]; rfl

theorem wrap_pre (pre : List Nat) (l : Nat) (ys : List Nat) (z : T) :
    wrap (pre ++ [l,l] ++ ys) z =
    wrap pre (S ⊙ (wrap ys z ⊙ atom l) ⊙ atom l) := by
  induction pre with
  | nil => rfl
  | cons _ _ ih => simp only [List.cons_append, wrap, ih]

def Principal (R : Nat) (t : Term) (U : T) := ∀ A, Enc R t A (U ⊙ A)

variable {C : Term → Term} {a : T} {fs : List T} {rest : List Nat}

theorem copied (hc : 5 ≤ fs.length) (hu : u < R)
    (tail : stairs R (u+1) 0 = rest ++ [j]) (c : Nat)
    (hq : Enc R b (atom j) Z)
    {U : T} (eq : Carry.ready fs U = wrap rest Z) :
    Principal R (D u b) (Carry.readyGrow (u+1) (Carry.width c fs)
      (Carry.ready (atom (u+1) :: fs) U)) := by
  let w := Carry.width c fs
  have hw : 5 ≤ w + 1 := (Carry.width_length c hc).1
  have sh : Shape R u b (List.replicate w (u+1) ++ (u+1) :: rest) j := by
    refine .long (by omega) (w-4) ?_
    rw [stairs_step hu, tail, show w-4+5 = w+1 by omega, concatRep]
    simp
  intro A
  have h := Enc.cons (A:=A) sh hq (.empty _)
  rw [wrap_more, wrap, ← eq] at h
  exact h

/-- Re-read a physical result from the inside out. The new initial
run is allowed to be longer than the old one. -/
theorem recode (hc : 5 ≤ fs.length) (hu : u < R)
    (tail : stairs R (u+1) 0 = rest ++ [j]) (c : Nat)
    (lift : ∀ t U, Principal R t U →
      ∃ Q, Enc R (C t) (atom j) Q ∧ Carry.ready fs U = wrap rest Q)
    (x : Nat) :
    ∃ Q, Enc R (C (seed u C x)) (atom j) Q ∧
      Carry.result (atom (u+1)) fs (u+1) c x = S ⊙ (wrap rest Q ⊙ atom (u+1)) := by
  suffices h : ∃ U, Principal R (seed u C x) U ∧
      Carry.result (atom (u+1)) fs (u+1) c x =
        Carry.ready (atom (u+1) :: fs) U by
    obtain ⟨U,hu',e⟩ := h
    obtain ⟨Q,hq,eq⟩ := lift _ U hu'
    exact ⟨Q,hq,by rw [e, Carry.ready, eq]⟩
  induction x with
  | zero =>
    exact ⟨S ⊙ S, fun _ =>
      .cons (xs:=[]) (.unit rfl rfl rfl rfl) (.empty _) (.empty _), rfl⟩
  | succ x ih =>
    obtain ⟨U, pu, e⟩ := ih
    obtain ⟨Q,hq,eq⟩ := lift _ U pu
    exact ⟨_, copied hc hu tail c hq eq, by rw [Carry.result, e]⟩

theorem holes {n c : Nat} (hn : 2 ≤ n) (hc : c = 2 ∨ c = 3) : Hole R n c := by
  intro i j u b xs Z C sh arg vb le A x hx
  obtain ⟨lt, a, fs, r, hf, trim, plug⟩ := frames arg vb n c
  have ne : b ≠ nil := by rintro rfl; contradiction
  obtain ⟨pre,rest,e,tail,len,high⟩ := sh.cut ne le lt
  subst xs
  let L := rest.map atom ++ a :: fs
  have hl : Carry.high (u+1) L := by
    intro w hw
    rcases List.mem_append.mp hw with hh | hh
    · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hh
      exact high k (by simp [hk])
    · rcases List.mem_cons.mp hh with rfl | hh
      · rw [r]
        exact high j (by simp)
      · exact hf w hh
  have enough : 5 ≤ L.length := by
    simp only [L, List.length_append, List.length_map, List.length_cons]
    omega
  have lift : ∀ t U, Principal R t U →
      ∃ Q, Enc R (C t) (atom j) Q ∧ Carry.ready L U = wrap rest Q := by
    intro t U h
    obtain ⟨Q,hq,eq⟩ := plug t U h
    exact ⟨Q,hq,by unfold L; rw [ready_join, ← eq, ready_wrap]⟩
  obtain ⟨Q,hq,eq⟩ := recode enough lt tail c lift x
  have beginPath : Basic n c (wrap rest Z) (Carry.ready L (terminal (u+1))) := by
    unfold L
    rw [ready_join, ← ready_wrap]
    exact ready_lift trim _
  have act := anchor hn hc (Nat.zero_lt_succ u) (a:=atom (u+1)) rfl hl enough hx
  rw [eq, Carry.ready] at act
  have move : Edit n c x (S ⊙ (wrap rest Z ⊙ atom (u+1)) ⊙ atom (u+1))
      (S ⊙ (wrap rest Q ⊙ atom (u+1)) ⊙ atom (u+1)) :=
    fun V p => (((((beginPath.left _).right S).left _).left V)).trans (act V p)
  refine ⟨_, .cons (sh.replace ne (C (seed u C x))) hq (.empty _), ?_⟩
  rw [wrap_pre, wrap_pre]
  exact move.lift hn hc ((Basic.erase _ _).trans (.lower (Nat.succ_pos u)))
    (fun k h => sh.pos.2 k (by simp [h])) A (show 1 ≤ x+2 by omega)

end Church.Stairs
