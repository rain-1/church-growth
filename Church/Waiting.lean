import Church.WaitingPath
import Church.Finite

/-! Report 542. A nested code for D₀(Dᵢ0 + b). The resident list is
unchanged when a block generates its first fundamental branch. -/
namespace Church.Waiting
open T Buchholz Buchholz.Term Stairs
local infixl:70 " ⊙ " => T.app
local notation "S" => T.atom 1
local notation "M" => T.atom 0

def cat : Term → Term → Term
  | nil, b => b
  | cons j z a, b => cons j z (cat a b)

def box (i : Nat) (b : Term) := D 0 (cons i nil b)

inductive Tape (n : Nat) : Term → T → T → Prop
  | empty (A) : Tape n nil A A
  | plain {a : Term} {b : CountableOT} {A P Q : T} {R : Nat}
      (pre : Tape n a A P) (ne : b.val ≠ nil) (code : Enc R b.val P Q) :
      Tape n (cat a b.val) A Q
  | tag {a b : Term} {A P Z : T} {i : Nat}
      (pre : Tape n a A P) (arg : Tape n b (chunk i) Z)
      (pos : 1 ≤ i) (hi : i+1 ≤ n) (room : i ≤ root P) :
      Tape n (cat a (box i b)) A (S ⊙ Z ⊙ P)

variable {a b d : Term} {n i c x R : Nat} {A P Q Z V : T}

theorem cat_nil (a : Term) : cat a nil = a := by
  induction a <;> simp_all [cat]

theorem cat_assoc (a b d : Term) : cat (cat a b) d = cat a (cat b d) := by
  induction a <;> simp_all [cat]

private theorem cat_lim {f : Nat → Term} (v : view b = .lim f) (a : Term) :
    view (cat a b) = .lim (fun t => cat a (f t)) := by
  induction a with
  | nil => exact v
  | cons i z a _ ih => rw [cat,view,ih]; rfl

private theorem cat_succ (v : view b = .succ d) (a : Term) :
    view (cat a b) = .succ (cat a d) := by
  induction a with
  | nil => exact v
  | cons i z a _ ih => rw [cat,view,ih]; rfl

theorem Tape.base (h : Tape n a A P) : root P = root A := by
  induction h with
  | empty => rfl
  | @plain a b A X Q R _ _ code ih =>
    have same {u : Term} {Y W : T} (g : Enc R u Y W) : root W = root Y := by
      induction g with
      | empty => rfl
      | cons _ _ _ _ it => exact it
    exact (same code).trans ih
  | tag _ _ _ _ _ ih _ => exact ih

theorem Tape.extend {b : CountableOT} (p : Tape n a A P) (code : Enc R b.val P Q) :
    Tape n (cat a b.val) A Q := by
  by_cases h : b.val = nil
  · rw [h] at code ⊢
    rw [cat_nil]
    cases code
    exact p
  · exact .plain p h code

theorem Tape.many (p : Tape n a A P) (q : Tape n b (chunk i) Z)
    (hi : 1 ≤ i) (cap : i+1 ≤ n) (room : i ≤ root P) (k : Nat) :
    Tape n (cat a (copies 0 (cons i nil b) k)) A (rep (S ⊙ Z) k P) := by
  induction k generalizing a P with
  | zero => rw [copies,cat_nil]; exact p
  | succ k ih =>
    have t := ih (p.tag q hi cap room) (show i ≤ root (S ⊙ Z ⊙ P) from room)
    rw [cat_assoc] at t
    rw [Nat.add_comm k 1, rep_add, Nat.add_comm 1 k]
    exact t

def Change (n c x : Nat) (Z Q : T) : Prop :=
  ∀ V, Funds n c x V → Basic n c (Z ⊙ V) (S ⊙ (S ⊙ Q) ⊙ V)

theorem Change.lift (hn : 2 ≤ n) (hc : c = 2 ∨ c = 3) (hx : 2 ≤ x)
    (e : Change n c x Z Q) (low : Basic n c Q S) (A : T) {y : Nat} (h : y ≤ x+2) :
    Change n c x (S ⊙ Z ⊙ A) (rep (S ⊙ Q) y A) := by
  intro V p
  let W := rep Z (x+3) A
  have ww (k : Nat) : k ≤ width (rep Z k A) := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih => exact Nat.succ_le_succ ih
  have pw : Funds n c x W := funds_width hn hc hx
    (Nat.le_trans (show x ≤ x+3 by omega) (ww _))
  have drop : Basic n c W A := Basic.fewer Z A (Nat.zero_le _)
  exact (p.paid _ _).trans (((e _ pw).left V).trans
    (((drop.right _).left V).trans (finish p.paid ((Basic.erase _ _).trans low) _ h)))

def Edited (n c x : Nat) (a : Term) (A B : T) : Prop :=
  (a = nil ∧ B = A) ∨
  (∃ t Q, view a = .succ t ∧ Tape n t A Q ∧ Basic n c B (S ⊙ S ⊙ Q)) ∨
  (∃ f Q, view a = .lim f ∧ Tape n (f x) A Q ∧ Change n c x B Q)

theorem Tape.edit (hn : 2 ≤ n) (hc : c = 2 ∨ c = 3) (hx : 2 ≤ x) (t : Tape n a A P) :
    Edited n c x a A P := by
  induction t with
  | empty => exact .inl ⟨rfl,rfl⟩
  | @plain a b A X Q R p nz enc =>
    rcases view_countable b.property.1 b.property.2 nz with ⟨s,v,e⟩|⟨f,v,_⟩
    · have lt : s < b.val := e.symm ▸ plusOne_lt s
      let d : CountableOT :=
        ⟨s,plusOne_ot (e ▸ b.property.1), trans lt b.property.2⟩
      rw [e] at enc
      obtain ⟨U,code,h⟩ := enc.split n c
      exact .inr (.inl ⟨_,U,cat_succ v a,p.extend (b:=d) code,h⟩)
    · obtain ⟨U,code,h⟩ := Stairs.limit hn hc (Stairs.holes hn hc) hx enc v
      have g : Enc R (b.next x nz).val X U := by
        change Enc R (step b.val x) X U
        rwa [step,v]
      have r := p.extend (b:=b.next x nz) g
      change Tape n (cat a (step b.val x)) A U at r
      rw [step,v] at r
      exact .inr (.inr ⟨_,U,cat_lim v a,r,fun V pay => h V pay.paid⟩)
  | @tag a b A P Z i p q hi cap room _ ih =>
    right; right
    rcases ih with ⟨rfl,rfl⟩ | ⟨s,U,v,g,trim⟩ | ⟨f,U,v,g,edit⟩
    · obtain ⟨U,code,h⟩ := generate hn hc hx hi cap (Carry.toRoot P room)
      have v : view (box i nil) = .lim (collapse 0 (i-1) id) := by
        cases i with
        | zero => omega
        | succ k => rfl
      exact ⟨_,U,cat_lim v a,p.extend (b:=branch i x) code,h⟩
    · have v' : view (box i b) = .lim (copies 0 (cons i nil s)) := by
        unfold box D
        rw [view,view,view,v]
        rfl
      have ed : Change n c x Z U := fun V pay =>
        (trim.left V).trans (pay.paid.fan S U (show 2 ≤ x+4 by omega))
      have low : Basic n c U S := Carry.toRoot U (by rw [g.base]; exact Nat.succ_pos i)
      exact ⟨_,_,cat_lim v' a,p.many g hi cap room x,ed.lift hn hc hx low _ (by omega)⟩
    · have v' : view (box i b) = .lim (fun k => box i (f k)) := by
        unfold box D
        rw [view,view,view,v]
        rfl
      have low : Basic n c U S := Carry.toRoot U (by rw [g.base]; exact Nat.succ_pos i)
      exact ⟨_,_,cat_lim v' a,p.tag g hi cap room,
        edit.lift hn hc hx low _ (show 1 ≤ x+2 by omega)⟩

/-- The suffix recursion can contain new protected generators at every level. -/
theorem realizes {a : CountableOT} (hn : 2 ≤ n) (hc : c = 2 ∨ c = 3)
    (p : Tape n a.val A P) : Finite.Realizes n c (S ⊙ P) a.F := by
  induction a using countable_wf.induction generalizing P with
  | h a ih =>
    intro V x y k hx pay rv r
    have funds := funds_run hn hc hx rv pay
    rcases p.edit hn hc hx with ⟨eq,rfl⟩ | ⟨s,Q,v,g,trim⟩ | ⟨f,Q,v,g,move⟩
    · have h : a = CountableOT.zero := Subtype.ext eq
      rw [h, CountableOT.F_zero]
      obtain ⟨l,lt,rl⟩ := r.extra hn
      have := rv.unique rl
      omega
    · have eq : a.val = plusOne s := by
        have h := view_good a.val
        rw [v] at h
        exact (show ∀ {w}, Good w (.succ s) → w = plusOne s from
          fun r => by cases r; rfl) h
      have lt : s < a.val := eq.symm ▸ plusOne_lt s
      let d : CountableOT := ⟨s,plusOne_ot (eq ▸ a.property.1), trans lt a.property.2⟩
      rw [a.F_predecessor d v,Readout.iter_same]
      have cut : Basic n c (rep S (x+1) Q) (rep M x (S ⊙ Q)) := by
        rw [Nat.add_comm x 1, rep_add]
        exact (Basic.lower (by decide : 0 ≤ 1)).repBoth (.refl _) _
      have first : Basic n c (S ⊙ P ⊙ V) (rep M x (S ⊙ Q) ⊙ V) :=
        ((Basic.erase _ _).left V).trans ((trim.left V).trans
          ((funds.paid.fan _ _ (show x+1 ≤ x+4 by omega)).trans (cut.left V)))
      have count : x ≤ n^x := Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
        (Nat.pow_le_pow_left hn x)
      have clock := (Basic.clock n c x (S ⊙ Q) V).trans (Basic.fewer _ _ count)
      obtain ⟨l,le,rl⟩ := Finite.project hn r (first.trans clock)
      have adv : Readout.Advances d.F :=
        fun z hz => Nat.le_trans (Nat.le_succ z) (d.F_bounds z hz).1
      exact Nat.le_trans ((ih d lt g).iterate hn adv hx pay rv rl) le
    · have nz : a.val ≠ nil := by rintro h; rw [h] at v; contradiction
      have lim : ∀ s, a.val ≠ plusOne s := by
        intro s e
        rw [e,CountableOT.view_plusOne] at v
        contradiction
      rw [a.F_limit nz lim x]
      have act : Basic n c (S ⊙ P ⊙ V) (S ⊙ Q ⊙ V) :=
        .trans ((Basic.erase _ _).left V) ((move _ funds).trans ((Basic.erase _ _).left V))
      obtain ⟨l,le,rl⟩ := Finite.project hn r act
      have q : Tape n (a.next x nz).val A Q := by
        change Tape n (step a.val x) A Q
        rwa [step,v]
      exact Nat.le_trans (ih _ (a.next_lt x nz) q _ x y l hx pay rv rl) le

end Church.Waiting
