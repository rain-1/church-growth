import Church.Context
import Church.Three

/-! Termination of the two-copy game by local reserves.
No global recomputation of paths and no raising of earlier branches. -/
namespace Church.Two
open T Paint Buchholz Reserve Game
local infixl:70 " ⊙ " => T.app
variable {n : Nat}

/-- The outer guard, a dummy pair and a zero sentinel. -/
def enclose (Y : T) (G : Nat) : T := Y ⊙ atom G ⊙ atom G ⊙ atom G ⊙ atom 0

/-- Paint choices need not be unique. Induct on the particular painted
witness and pass the new witness to the induction hypothesis. -/
theorem ends (n : Nat) (t : T) : Acc (Next n 2) t := by
  obtain ⟨h,f,Y,code⟩ := initial t
  suffices aux : ∀ z t Y G, z = enclose Y G → Fits h t f Y → root Y ≤ G →
      price h f ≤ G → Acc (Next n 2) t by
    exact aux _ _ _ (max (root Y) (price h f)) rfl code
      (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  intro z
  induction z using Three.trans_wf.induction with
  | h z ih =>
    rintro u W G rfl fit wg pay
    refine Acc.intro _ ?_
    intro v move
    obtain ⟨Z,hz,eq,_,steps⟩ := Reserve.simulate h n move (atom G) (atom G) [atom 0]
      fit wg pay pay rfl
    exact ih _ steps v Z G rfl hz (by rwa [eq]) pay

theorem total (n : Nat) {t : T} (h : Sat 0 t) : ∃ k, Run n 2 t k :=
  run_of_acc (ends n t) h

theorem observed (n : Nat) (t : T) : ∃ k, Run n 2 (observe t) k :=
  total n (sat_observe t)

theorem bound87 : ∃ p, Results.ClosedBound (Beta.candidate 2) 87 p 11 := by
  obtain ⟨_,r⟩ := observed 2 (atom 16)
  exact ⟨_,Finite.bound87 r⟩

theorem bound61 (hn : 7 ≤ n) : ∃ p, Results.FunctionBound (Beta.linear 2) 61 n p (n-5) := by
  obtain ⟨_,r⟩ := observed n (atom n)
  exact ⟨_,Finite.bound61 hn r⟩

theorem bound65 (hn : 7 ≤ n) :
    ∃ p, Results.FunctionBound (Beta.extra (Beta.linear 2)) 65 n p (n-5) := by
  obtain ⟨_,r⟩ := observed n (atom n)
  exact ⟨_,Finite.bound65 hn r⟩

theorem bound69 (hn : 3 ≤ n) : ∃ p, Results.FunctionBound (Beta.square 2) 69 n p n := by
  obtain ⟨_,r⟩ := observed n (atom (n^2))
  exact ⟨_,Finite.bound69 hn r⟩

theorem linear (hn : 0 < n) :
    ∃ p, 0 < p ∧ Beta.HasAnswer (Beta.T.app (Beta.linear 2) (Beta.C n)) p := by
  obtain ⟨_,r⟩ := observed n (atom n)
  exact ⟨_,Nat.pow_pos hn,r.linear_answer hn⟩

theorem strict65 (n : Nat) :
    ∃ p, Beta.HasAnswer (Beta.T.app (Beta.extra (Beta.linear 2)) (Beta.C n)) p ∧
      (7 ≤ n → CountableOT.endpoint (n-5) < p) := by
  cases n with
  | zero => exact ⟨_, Beta.readout (Beta.extra_linear_zero 2), by omega⟩
  | succ k =>
    obtain ⟨_,r⟩ := observed (k+1) (atom (k+1))
    exact ⟨_,r.extra_answer (by omega),fun hn => (Finite.bound65 hn r).beats⟩

theorem strict69 (n : Nat) :
    ∃ p, Beta.HasAnswer (Beta.T.app (Beta.square 2) (Beta.C n)) p ∧
      (3 ≤ n → CountableOT.endpoint n < p) := by
  cases n with
  | zero => exact ⟨_, Beta.readout (Beta.square_zero 2), by omega⟩
  | succ k =>
    obtain ⟨_,r⟩ := observed (k+1) (atom ((k+1)^2))
    exact ⟨_,r.square_answer (by omega),fun hn => (Finite.bound69 hn r).beats⟩

theorem direct (a : CountableOT) :
    Beta.Closed (emit 2 (Stairs.program a)) ∧ ∀ n, ∃ p,
      Beta.HasAnswer (Beta.T.app (emit 2 (Stairs.program a)) (Beta.C n)) p ∧ (n+2) ^ a.F (n+2) ≤ p :=
  Stairs.direct (.inl rfl) (fun n => observed (n+2)) a

theorem fixed61 {i x : Nat} (hn : 7 ≤ n) (hi : 1 ≤ i) (fit : i+5 ≤ n) (hx : 2 ≤ x)
    (pay : x ≤ n^n) :
    ∃ p, Beta.HasAnswer (Beta.T.app (Beta.linear 2) (Beta.C n)) p ∧
       n ^ Readout.iter (Readout.tower i).F (n^n) x ≤ p ∧ (Readout.tower i).F x < p := by
  obtain ⟨k,r⟩ := observed n (atom n)
  have st : Steps n 2 (start n) (Church.observed n i) := by
    have h := launch_two (l:=n-4) (i:=i) (k:=n) (n:=n) (by omega)
      (by omega) (by have := nPlus (n:=n) (by omega); omega) (by omega)
    rwa [show n-4+4 = n by omega] at h
  exact ⟨_,r.linear_answer (by omega), Finite.lower (by omega) (.inl rfl) hi r st hx pay⟩

end Church.Two
