import Church.Split
import Church.Transport
import Church.OrdRead

/-! A direct finite-run interpretation of the staircase compiler.
All intermediate runs are extracted by projection from the supplied run.
The proof never chooses a total value function on raw trees. -/
namespace Church.Finite

open T Buchholz Buchholz.Term
local notation "S" => T.atom 1
local notation "M" => T.atom 0

def Realizes (n c : Nat) (P : T) (F : Nat → Nat) : Prop :=
  ∀ V x y k, 2 ≤ x → x ≤ y → Run n c (observe V) y →
    Run n c (observe (app P V)) k → F x ≤ k

variable {n c x y k R m : Nat} {a : CountableOT} {P Q V : T} {F : Nat → Nat}

theorem project (hn : 2 ≤ n) (r : Run n c (observe P) k) (p : Basic n c P Q) :
    ∃ l ≤ k, Run n c (observe Q) l :=
  r.basicProjection (by omega) (((p.left M).left M).left M)

/-- Peel off one operator to obtain the run funding the next request.
Increasing the request from one call to the next needs only advancement,
not monotonicity of the row in its input. -/
theorem Realizes.iterate (h : Realizes n c P F) (hn : 2 ≤ n) (hf : Readout.Advances F)
    (hx : 2 ≤ x) (pay : x ≤ y) (rv : Run n c (observe V) y)
    (r : Run n c (observe (rep P m V)) k) : Readout.iter F m x ≤ k := by
  induction m generalizing k with
  | zero =>
    have eq := rv.unique r
    exact Nat.le_trans pay (Nat.le_of_eq eq)
  | succ m ih =>
    rw [rep] at r
    obtain ⟨l,_,rl⟩ := r.extra hn
    exact h _ _ l k (Nat.le_trans hx (Readout.iter_ge hf hx m)) (ih rl) rl r

/-- At every countable notation, a code realizes the corresponding row
whenever the two observations terminate. This includes the matching
positive terminal in a limit branch, via the extracted frames and carry. -/
theorem realizes (hn : 2 ≤ n) (hc : c = 2 ∨ c = 3) (hp : Stairs.Code R a P) :
    Realizes n c P a.F := by
  induction a using countable_wf.induction generalizing P with
  | h a ih =>
    intro V x y k hx pay rv r
    by_cases hz : a.val = nil
    · have eq : a = CountableOT.zero := Subtype.ext hz
      rw [eq, CountableOT.F_zero]
      obtain ⟨l,lt,rl⟩ := r.extra hn
      have := rv.unique rl
      omega
    obtain ⟨Z,hZ,rfl⟩ := hp
    have budget := Stairs.paid_run hn hc rv pay
    rcases view_countable a.property.1 a.property.2 hz with ⟨s,v,e⟩|⟨f,v,_⟩
    · have lt : s < a.val := e.symm ▸ plusOne_lt s
      let pred : CountableOT :=
        ⟨s, plusOne_ot (e ▸ a.property.1), trans lt a.property.2⟩
      rw [a.F_predecessor pred v, Readout.iter_same]
      rw [e] at hZ
      obtain ⟨Q,hq,move⟩ := Stairs.successor hZ budget
      have count : x ≤ n^x := Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
        (Nat.pow_le_pow_left hn x)
      have clock := (Basic.clock n c x (app S Q) V).trans (Basic.fewer _ _ count)
      obtain ⟨l,le,rl⟩ := project hn r (move.trans clock)
      have inner := ih pred lt (P:=app S Q) ⟨Q,hq,rfl⟩
      have adv : Readout.Advances pred.F :=
        fun z hz => Nat.le_trans (Nat.le_succ z) (pred.F_bounds z hz).1
      exact Nat.le_trans (inner.iterate hn adv hx pay rv rl) le
    · have lim : ∀ s, a.val ≠ plusOne s := by
        intro s e
        rw [e, CountableOT.view_plusOne] at v
        contradiction
      rw [a.F_limit hz lim x]
      obtain ⟨Q,hq,edit⟩ := Stairs.limit hn hc (Stairs.holes hn hc) hx hZ v
      have move : Basic n c (app (app S Z) V) (app (app S Q) V) :=
        .trans ((Basic.erase _ _).left V) ((edit _ budget).trans ((Basic.erase _ _).left V))
      obtain ⟨l,le,rl⟩ := project hn r move
      have code : Stairs.Code R (a.next x hz) (app S Q) := by
        refine ⟨Q,?_,rfl⟩
        change Stairs.Enc R (step a.val x) S Q
        rwa [step, v]
      exact Nat.le_trans (ih _ (a.next_lt x hz) code _ x y l hx pay rv rl) le

end Church.Finite
