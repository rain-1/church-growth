import Church.Positive

/-! Local double-paint shaping for report 340. This construction copies
the earlier branches at w without changing any of their labels. All steps
are ordinary moves of Church.Game. -/
namespace Church.Paint
open T
local infixl:70 " ⊙ " => T.app

namespace PairMove
variable {i j : Nat} {s : T} {L : List T}

def High (j : Nat) (L : List T) : Prop := ∀ t ∈ L, j < root t

theorem High.append {R : List T} (h : High j L) (g : High j R) : High j (L ++ R) := by
  intro t ht
  exact (List.mem_append.mp ht).elim (h t) (g t)

/-- A replacement has been built in the nested context at the nearest
lower ancestor. Leave the copy count open until the last link is added. -/
def Built (j : Nat) (L : List T) (s : T) : Prop :=
  ∃ ys u rest k, L = ys ++ u :: rest ∧ High j ys ∧ root u ≤ j ∧
    Many (nest ys (changeRoot j u) k) s

theorem Built.extra (h : Built j L s) (le : i ≤ j) :
    Built j L (s ⊙ atom i) := by
  obtain ⟨ys,u,rest,k,e,hi,lo,p⟩ := h
  exact ⟨ys,u,rest,k+1,e,hi,lo,p.extra hi le⟩

theorem Built.move (h : Built j L s) :
    Many (plug (atom (j+1)) L) (plug s L) := by
  obtain ⟨ys,u,rest,k,e,hi,lo,p⟩ := h
  rw [e, depth_join, depth_join]
  have ord := at_depth rest (Hit.copy (Allow:=fun _ _ => False) j ys u k hi lo)
  exact .trans (.single ord) (many_depth rest ((many_depth ys p).left u))

/-- If the inherited charge exceeds j, use two copies at the old head
to prepare an extra outer node before the main move. -/
theorem prepare {A H : Nat} (hj : j < A) (ha : A < H)
    (ne : L ≠ []) (low : root (plug (atom H) L) = 0) :
    Many (plug (atom H) L) (plug (atom (j+1) ⊙ atom A) L) := by
  cases H with
  | zero => omega
  | succ h =>
    obtain ⟨ys,u,rest,e,hi,lo⟩ := firstLow h (atom (h+1)) L ne (by omega)
    have one : Built h L (atom (j+1)) := by
      refine ⟨ys,u,rest,1,e,hi,lo,?_⟩
      exact .trans (contract_path h ys hi (atom 0) u)
        (.trans (.drop _ _) (.lower (by omega)))
    exact (one.extra (show A ≤ h by omega)).move


/-- Cut immediately after a chosen high prefix. The nearest lower
ancestor may be arbitrarily far beyond this cut. -/
theorem cut {pre rest : List T} {v t : T}
    (hi : High j pre) (ne : rest ≠ []) (low : root (plug v rest) = 0)
    (keep : Many (plug (atom 0) pre) t) (le : i ≤ j) :
    Built j (pre ++ rest) (t ⊙ atom i) := by
  obtain ⟨ys,u,tail,e,high,lo⟩ := firstLow j v rest ne (by omega)
  refine ⟨pre ++ ys,u,tail,1,by rw [e, List.append_assoc],hi.append high,lo,?_⟩
  rw [nest, depth_join, nest]
  exact .trans (contract_path j ys high _ u) (keep.attach (t:=atom j) le)

/-- The four nodes above the copy of the trimmed w.
When q is small it is affordable to contract everything above the w pair.
When q exceeds j retain the two nodes d and e and lower both to q. -/
theorem inner (j q : Nat) (w d e : T) (wg : Nat) (pre xs : List T)
    (hi : High j pre) (wg' : root w ≤ wg)
    (hq : q ≤ j ∨ q ≤ root w ∧ q ≤ root d ∧ q ≤ root e)
    (low : root (plug d (e :: xs)) = 0) :
    let z := max j (root w)
    Built j (pre ++ w :: atom wg :: d :: e :: xs)
      (changeRoot z w ⊙ atom z ⊙ atom q ⊙ atom q ⊙ atom j) := by
  dsimp only
  by_cases hw : root w ≤ j
  · rw [Nat.max_eq_left hw]
    have lq : q ≤ j := by omega
    have one : Built j (pre ++ w :: atom wg :: d :: e :: xs) (changeRoot j w) :=
      ⟨pre,w,_,1,rfl,hi,hw,.drop _ _⟩
    exact (((one.extra (Nat.le_refl j)).extra lq).extra lq).extra (Nat.le_refl j)
  have hw' : j < root w := by omega
  rw [Nat.max_eq_right (Nat.le_of_lt hw'), change_self]
  have hig : j < wg := by omega
  let P := pre ++ [w,atom wg]
  have hp : High j P := hi.append (by simp [High,root,hw',hig])
  have base : Many (plug (atom 0) P) (w ⊙ atom (root w)) := by
    unfold P
    rw [depth_join]
    exact (Many.drop (plug (atom 0) pre) w).attach (t:=atom wg) wg'
  by_cases h : q ≤ j
  · have l : root (plug d (d :: e :: xs)) = 0 :=
      (root_plug (d ⊙ d ⊙ e) (d ⊙ e) xs rfl).trans low
    have first := cut hp (by simp) l base h
    have full := (first.extra h).extra (Nat.le_refl j)
    simpa [P] using full
  have hd : q ≤ root d := by omega
  have he : q ≤ root e := by omega
  have ne : xs ≠ [] := by rintro rfl; change root e = 0 at low; omega
  have hde : High j [d,e] := by
    simp [High]
    omega
  have keep : Many (plug (atom 0) (P ++ [d,e]))
      (w ⊙ atom (root w) ⊙ atom q ⊙ atom q) := by
    rw [depth_join]
    exact (base.attach hd).attach he
  have full := cut (hp.append hde) ne (v:=d ⊙ e) low keep (Nat.le_refl j)
  simpa [P] using full

end PairMove

/-- The nonempty game simulation at a positive head. The sentinel
provides a lower ancestor even if every supplied pair has a high paint.
No assumption relating the initial inner paint r to H is needed. -/
theorem pair_move (H r j A q : Nat) (a b w d e : T) (ag bg wg : Nat)
    (xs : List T) (hj : j < H) (ha : j < root a) (hag : j < ag)
    (hb : j < root b) (hbg : j < bg) (wg' : root w ≤ wg) (hA : A < H)
    (hq : q ≤ j ∨ q ≤ root w ∧ q ≤ root d ∧ q ≤ root e)
    (low : root (plug d (e :: xs)) = 0) :
    let z := max j (root w)
    let L := a :: atom ag :: b :: atom bg :: w :: atom wg :: d :: e :: xs
    SomeSteps (plug (atom r ⊙ atom H) L)
      (plug (changeRoot z w ⊙ atom z ⊙ atom q ⊙ atom q ⊙ atom j ⊙ atom (max A j)) L) := by
  intro z L
  let pre := [a,atom ag,b,atom bg]
  have hi : PairMove.High j pre := by simp [pre, PairMove.High, root,ha,hag,hb,hbg]
  refine strict_post (.single (at_depth L (.drop (atom r) (atom H)))) ?_
  by_cases h : A ≤ j
  · rw [Nat.max_eq_right h]
    have main := PairMove.inner j q w d e wg pre xs hi wg' hq low
    exact .trans (many_depth L (.lower hj)) (main.extra (Nat.le_refl j)).move
  have guard : j < A := by omega
  rw [Nat.max_eq_left (Nat.le_of_lt guard)]
  have l : root (plug (atom H) L) = 0 := by
    let bot := plug (atom H) (pre ++ [w,atom wg,d])
    have eq : plug (atom H) L = plug (bot ⊙ e) xs := rfl
    rw [eq]
    exact (root_plug (bot ⊙ e) (d ⊙ e) xs rfl).trans low
  have prep := PairMove.prepare guard hA (by simp [L]) l
  have hguard : PairMove.High j (atom A :: pre) := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl | mem
    · exact guard
    · exact hi t mem
  exact prep.trans (PairMove.inner j q w d e wg (atom A :: pre) xs hguard wg' hq low).move

end Church.Paint
