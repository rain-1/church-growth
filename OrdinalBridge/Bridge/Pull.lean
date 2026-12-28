import Bridge.Collapse
import Bridge.Occurrence

/-! Recovering canonical arguments from hull derivations despite the
plateaus of ψ. For y on the same plateau as an active x, rounding y up
in Cⱼ(x) must give exactly x. -/
namespace Bridge
open Ordinal Church.Buchholz Church.Buchholz.Term

private theorem widen {i j : Nat} {z x y : O} (ij : i ≤ j) (zx : z ≤ x)
    (hy : C (some i) z y) : C (some j) x y := by
  induction hy with
  | seed h => exact .seed (h.trans_le (Ω_mono.monotone ij))
  | add _ _ u v => exact .add u v
  | close h _ ih => exact .close (h.trans_le zx) ih

theorem concrete_pull {i : Nat} {z : O} {j : Nat} {x : O} (ij : i ≤ j)
    (c : concrete.C i z x) {y : O} (occ : Occurs (concrete.ψ j y) x) :
    ∃ r, r < z ∧ concrete.C i z r ∧ concrete.ψ j r = concrete.ψ j y :=
  concrete.systemPull principal (fun k a => (Ω_top k).le.trans (lo none a))
    (fun _ _ => rfl) (fun _ _ _ => Iff.rfl) ij c occ

theorem value_below_top (t : Term) : concrete.value t < base none := by
  induction t with
  | nil => exact base_pos none
  | cons i b t _ ih =>
    rw [System.value]
    exact base_principal none ((concrete.hi _ _).trans (Ω_top _)) ih

variable (round_hull : ∀ {i j : Nat} {z a y : O}, i ≤ j → 0 < a → z ≤ base none →
  C (some i) z y → y < base none →
  ∃ r, C (some j) a r ∧ y ≤ r ∧
    (∀ t, C (some j) a t → y ≤ t → r ≤ t) ∧ C (some i) z r)
include round_hull

theorem normalize_arg {z : O} (bound : z ≤ base none) {i j : Nat} {x y : O}
    (ij : i ≤ j) (can : C (some j) x x) (cy : C (some i) z y) (yz : y < z)
    (same : ψ (some j) y = ψ (some j) x) : x < z ∧ C (some i) z x := by
  have xz : x < z := by
    by_contra! zx
    exact (strict (yz.trans_le zx) (widen ij zx cy)).ne same
  refine ⟨xz, ?_⟩
  have yx : y ≤ x := by
    by_contra! xy
    exact (strict xy (include_hull xy.le can)).ne same.symm
  rcases yx.eq_or_lt with e|lt
  · exact e ▸ cy
  obtain ⟨r, hr, yr, low, cr⟩ :=
    round_hull ij (zero_le.trans_lt lt) bound cy (yz.trans_le bound)
  have rx : r = x := by
    refine (low _ can yx).eq_or_lt.resolve_right ?_
    intro h
    exact (strict h hr).not_ge (same.symm.trans_le (mono yr))
  exact rx ▸ cr

/-- All syntactically exposed arguments of an ordinal notation in a
finite-index hull lie below its cutoff, even if a generating derivation
used different arguments on the same ψ plateaus. -/
theorem seen_lt {i : Nat} {z : O} {a e : Term} (oa : OT a)
    (c : concrete.C i z (concrete.value a)) (s : Seen i a e) :
    concrete.value e < z := by
  rcases le_total z (base none) with bound|bound
  · exact concrete.seen_lt concrete_pull (normalize_arg round_hull bound) oa c s
  · exact (value_below_top _).trans_le bound

end Bridge
