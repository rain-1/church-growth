import Church.Fitting
import Church.PairMove
import Church.Prices
import Church.Positive
import Church.Saturation

/-! Local two-copy reductions under an arbitrary sufficiently funded stack.
The two extra entries near the root stand for a dummy pair. -/
namespace Church.Reserve
open T Paint Game
local infixl:70 " ⊙ " => T.app
local notation "M" => T.atom 0
variable {h n : Nat} {s t a b A B : T} {f g : F}

def price (h : Nat) (w : F) := (h+1)*(w.a-3)

def Sim (h : Nat) (s t : T) : Prop :=
  ∀ ⦃w Y G⦄ (d e : T) (xs : List T), Fits h s w Y → root Y ≤ G →
    price h w ≤ root d → price h w ≤ root e → root (plug d (e :: xs)) = 0 →
    ∃ Z, Fits h t w Z ∧ root Z = root Y ∧ root t = root s ∧
      SomeSteps (plug (Y ⊙ atom G) (d :: e :: xs)) (plug (Z ⊙ atom G) (d :: e :: xs))

theorem Fits.pays (p : Fits h a f A) (q : Fits h b g B) (ed : Edge g f) :
    price h f ≤ root B := by
  have box := p.box
  unfold Edge at ed
  unfold Box at box
  exact Nat.le_trans (Nat.mul_le_mul_left _ (show f.a-3 ≤ g.a by omega)) q.fund

theorem Sim.op (m : Sim h s t) (b : T) : Sim h (s ⊙ b) (t ⊙ b) := by
  intro w Y G d e xs data yG _ _ low
  cases data with
  | @app _ _ U W f g J p q ed ou inh =>
    have pay := p.pays q ed
    obtain ⟨Z,hz,rz,rt,z⟩ :=
      m W (atom G) (d::e::xs) p ou pay (Nat.le_trans pay yG)
        ((root_plug (W ⊙ atom G ⊙ d ⊙ e) (d ⊙ e) xs rfl).trans low)
    refine ⟨_, .app hz q ed (by rwa [rz]) (by rwa [rt]), rfl, rfl, z⟩

theorem Sim.lift (m : Sim h s t) (xs : List T) : Sim h (plug s xs) (plug t xs) := by
  induction xs generalizing s t with
  | nil => exact m
  | cons a _ ih => exact ih (m.op a)

theorem save (h : Nat) (a : T) : Sim h (M ⊙ a) a := by
  intro w Y G d e xs data _ _ _ _
  cases data with
  | app _ q =>
    exact ⟨_,q,rfl,rfl,.single (at_depth (atom G :: d :: e :: xs) (.drop _ _))⟩

private theorem toZero (u : T) : Many u M := by
  induction u with
  | atom => exact .lower (Nat.zero_le _)
  | app _ _ _ ih => exact .trans (.drop _ _) ih

theorem Fits.replicate {g' : Nat} (p : Fits h a f A) (q : Fits h b g B) (e : Edge g f)
    (ou : root A ≤ g') (ch : charge h g (root a) ≤ g') (n : Nat) :
    Fits h (rep a n b) g (rep (A ⊙ atom g') n B) := by
  induction n with
  | zero => exact q
  | succ _ ih => exact .app p ih e ou ch

theorem zero (n h : Nat) (a b : T) : Sim h (M ⊙ a ⊙ b) (rep a n b) := by
  intro w Y G d e xs data _ _ _ _
  cases data with
  | @app _ _ U W f g J op q ed ou inh =>
    cases op with
    | @app _ _ R A _ _ H seed p =>
      cases seed with
      | @leaf _ r =>
        let L := A :: atom J :: W :: atom G :: d :: e :: xs
        refine ⟨_,p.replicate q ed ou inh n,root_rep _ _ _,root_rep _ _ _,?_⟩
        refine strict_post (.single (at_depth L (.drop (atom r) (atom H)))) ?_
        apply many_depth (atom G :: d :: e :: xs)
        refine .trans ((((toZero (atom H)).left A).left (atom J)).left W) ?_
        exact .trans (.single (.left W (.repeat A (atom J) 2)))
          (.trans (((toZero A).left (A ⊙ atom J)).left W) (.single (.repeat _ _ _)))

theorem positive (h i : Nat) (a b w : T) :
    Sim h (triple (atom (i+1)) a b w) (triple (grow w i 2) a b w) := by
  intro fw Y G d e xs data yG pd pe low
  cases data with
  | @app _ _ U W fb _ bg op pw wb ob ib =>
    cases op with
    | @app _ _ V B fa _ ag head pb ab oa ia =>
      cases head with
      | @app _ _ R A fl _ H leaf pa edge _ ch =>
        cases leaf with
        | @leaf _ r _ le box base =>
          have ah : 10*(i+1) ≤ fa.a+3 := by unfold Box at box; unfold Edge at edge; omega
          obtain ⟨L⟩ := prices pw.box pb.box pa.box wb ab ah le ch pb.fund pa.fund
          have hq : L.q ≤ L.j ∨ L.q ≤ root W ∧ L.q ≤ root d ∧ L.q ≤ root e := by
            rcases L.paid with hi | hi
            · exact Or.inl hi
            · have bound : price h fw ≤ rate h fw := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
              exact Or.inr ⟨Nat.le_trans hi (Nat.le_trans bound pw.fund),
                Nat.le_trans hi pd, Nat.le_trans hi pe⟩
          have mv := pair_move H r L.j (charge h fa i) L.q A B W d e ag bg G xs
            L.jH L.ja (Nat.lt_of_lt_of_le L.ja oa) L.jb (Nat.lt_of_lt_of_le L.jb ob)
            yG L.outer hq low
          have newLeaf := pw.links L (by omega)
          have a' := Fits.app newLeaf pa L.ex (G:=max (charge h fa i) L.j)
            (Nat.le_max_right _ _) (Nat.le_max_left _ _)
          exact ⟨_, .app (.app a' pb ab oa ia) pw wb ob ib, rfl, rfl, mv⟩

theorem simulate (h n : Nat) (step : Next n 2 t s) : Sim h s t := by
  have eq := unspine s []
  change _ = s at eq
  unfold Next at step
  cases hsp : spine s [] with
  | mk j xs =>
    rw [hsp] at eq step
    rw [← eq]
    match j,xs with
    | 0,[x] =>
      have e : x = t := Option.some.inj step
      subst t
      exact save h x
    | 0,x::z::rs =>
      have e : plug (rep x n z) rs = t := Option.some.inj step
      subst t
      exact (zero n h x z).lift rs
    | j+1,x::z::w::rs =>
      have e : plug (triple (grow w j 2) x z w) rs = t := Option.some.inj step
      subst t
      exact (positive h j x z w).lift rs
    | 0,[] | _+1,[] | _+1,[_] | _+1,[_,_] => contradiction

end Church.Reserve
