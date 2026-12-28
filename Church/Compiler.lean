import Church.Split
import Church.Results

/-! Discharge the two local obligations with the physical compiler.
The only use of global termination in this version is to supply a total
function ν of observations. See Church.Finite for a local alternative. -/
namespace Church.Stairs
open T Buchholz Buchholz.Term
local notation "S" => T.atom 1
variable {R n c : Nat} {ν : T → Nat}

theorem compiler (hn : 2 ≤ n) (hc : c = 2 ∨ c = 3)
    (runs : ∀ a, Run n c (observe a) (ν a)) : Readout.LocalEdits n c ν (Code R) := by
  constructor
  · rintro a s e _ ⟨B,h,rfl⟩ V x _ pay
    rw [e] at h
    obtain ⟨Q,hq,p⟩ := successor h (paid_run hn hc (runs V) pay)
    exact ⟨_,⟨_,hq,rfl⟩,p⟩
  · rintro a nz lim _ ⟨B,h,rfl⟩ V x hx pay
    rcases view_countable a.property.1 a.property.2 nz with ⟨s,_,e⟩|⟨f,v,_⟩
    · exact (lim s e).elim
    obtain ⟨Q,hq,p⟩ := limit hn hc (holes hn hc) hx h v
    have eq : (a.next x nz).val = f x := by
      change step a.val x = f x
      rw [step,v]
    refine ⟨app S Q,⟨Q,eq.symm ▸ hq,rfl⟩,?_⟩
    exact ((Basic.erase _ _).left V).trans ((p V (paid_run hn hc (runs V) pay)).trans
      ((Basic.erase _ _).left V))

theorem realizes (hn : 2 ≤ n) (hc : c = 2 ∨ c = 3)
    (runs : ∀ a, Run n c (observe a) (ν a)) {a : CountableOT} {P : T}
    (hp : Code R a P) : Readout.Realizes ν P a.F :=
  Readout.realizes_ordinal hn (Transport.localLaws hn runs) (compiler hn hc runs) hp

/-- Canonical source generation. Repeated branches are allowed to use
different, longer representations of the same term. -/
def top : Term → Nat
  | nil => 0
  | cons i b t => max i (max (top b) (top t))

def assemble (R : Nat) : Term → T → T
  | nil, A => A
  | cons i b t, A =>
    let L := stairs R i 0
    let B := assemble R b (atom (L.getLastD 1))
    assemble R t (app (wrap L.dropLast B) A)

theorem enc_assemble {t : Term} (h : top t ≤ R) (A : T) : Enc R t A (assemble R t A) := by
  induction t generalizing A with
  | nil => exact .empty _
  | cons i b t hb ht =>
    rw [top] at h
    obtain ⟨rest,j,e,_,_⟩ := stairs_top R i
    have sh : Shape R i b rest j := .long (by omega) 0 e.symm
    rw [assemble]
    have last (l : List Nat) :
        (l ++ [j]).dropLast = l ∧ (l ++ [j]).getLastD 1 = j := by
      induction l with
      | nil => exact ⟨rfl,rfl⟩
      | cons x l ih =>
        cases l with
        | nil => exact ⟨rfl,rfl⟩
        | cons z zs => exact ⟨congrArg (List.cons x) ih.1, ih.2⟩
    simp only [e, (last rest).1, (last rest).2]
    exact .cons sh (hb (by omega) _) (ht (by omega) _)

def program (a : CountableOT) : T := app S (assemble (top a.val) a.val S)

theorem program_code (a : CountableOT) : Code (top a.val) a (program a) :=
  ⟨_,enc_assemble (Nat.le_refl _) _,rfl⟩

theorem direct (hc : c = 2 ∨ c = 3)
    (runs : ∀ n t, ∃ k, Run (n+2) c (observe t) k) (a : CountableOT) :
    Beta.Closed (emit c (program a)) ∧ ∀ n, ∃ p,
      Beta.HasAnswer (Beta.T.app (emit c (program a)) (Beta.C n)) p ∧ (n+2) ^ a.F (n+2) ≤ p := by
  refine Results.emit_all ?_ (program_code a)
  intro n
  let ν t := Classical.choose (runs n t)
  have r : ∀ t, Run (n+2) c (observe t) (ν t) := fun t => Classical.choose_spec (runs n t)
  exact ⟨ν,r,compiler (by omega) hc r⟩

end Church.Stairs
