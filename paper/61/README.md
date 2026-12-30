# The 61-bit hydra

*How two copies build a fast-growing hierarchy*

Church Growth project · Working paper 03 · December 2026

[Read the paper](https://github.com/rain-1/church-growth/blob/main/output/pdf/hydra-61.pdf) · [Source archive](https://github.com/rain-1/church-growth/raw/refs/heads/main/output/pdf/hydra-61-source.zip) · [Mathematical note](https://github.com/rain-1/church-growth/blob/main/reports/532-hydra.md) · [Proof revision](https://github.com/rain-1/church-growth/tree/710c2792db3fd38f295f2fa2a365dfc5f877da0a) · [Replay transcript](replay.txt)

The program is Patcail’s $E_2$ from the [last page of Lambda Calculus Hydra Proof](https://docs.google.com/document/d/1xlzaEQGarqnCocf4R2UWfqE3ck8YF_P32CmYxGXLhAI/export?format=pdf#page=26).

~~~text
P = λm.m (λg a b y.y g g a b y) m m m m
0001010101011000000000010101010110111101111011101101010101010
~~~

Supply $C_n=\lambda f x.f^{[n]}x$ separately. Full β-normalization without η returns the identity at zero and the numeral of index $p(n)$ on every positive input. This is a question about a function. The [closed 61-bit witness](https://github.com/rain-1/church-growth/blob/main/REVIEW-61-82.md) includes its seed in the budget.

## Read the proofs

Start with Sections 3–4 of the [manuscript](hydra.typ) for the application tree and its numerical interpretation. In the formalization the literal term is `Beta.linear 2`. In the [Python check](check.py) it is `D`. The parameter 2 counts copies.

| Question | Formal statement or argument |
|---|---|
| Why does copying terminate? | [Two](../../Church/Two.lean) proves termination for the saturated trees. [Evaluation](../../Church/Evaluation.lean) reads off the numeral. [Records](../../Church/Records.lean) checks the source. |
| Can we price the initial tree? | [HydraFloor](../../Church/HydraFloor.lean) gives `run_bound` for arbitrary multiplicity and `strict_all` at two copies for $n\ge2$. |
| Why does input two already exceed $F_{16}(239)$? | [HydraIteration](../../Church/HydraIteration.lean) proves `realizes`, `diagonal` and `input_two_finite`. The convention is $F_0(x)=x+1$, $F_{j+1}(x)=F_j^{[x]}(x)$. |
| What if we choose the redexes optimally? | [Hydra61](../../OrdinalBridge/Bridge/Hydra61.lean) proves `hydra`. For $n\ge7$ every full normalizing path uses more than $F_{B_{n-5}+1}(n^n)$ ordinary β-contractions. `index` and `calls` identify the ordinal successor and its iteration rule. |
| What does the row mean? | [Endpoint](../../OrdinalBridge/Bridge/Endpoint.lean) identifies $B_2$ with Bachmann–Howard. [Rows](../../OrdinalBridge/Bridge/Rows.lean) fixes the branch convention. [Beyond](../../OrdinalBridge/Bridge/Beyond.lean) gives thresholds for each fixed smaller row. |
| What is the verification boundary? | The [Peano arithmetic argument](https://github.com/rain-1/church-growth/blob/main/reports/360-pa.md) also uses Buchholz and Wainer. The [upper comparison](https://github.com/rain-1/church-growth/blob/main/reports/359b-linear.md) uses a handwritten simulation to supply a hypothesis of [Control](../../OrdinalBridge/Bridge/Control.lean). |

The tree price, the hierarchy at input two and the successor estimates are new here. For $E(t)=F_{B_t}(t)$ we have $p(t+5)>E(t)$ from $t=2$. Whether $p(t)$ eventually beats $E(t)$ remains open. None of the length bounds counts graph reductions or time to weak head form.

## Replay

All commands start at the repository root or the root of the extracted source archive. The archive includes the two Lean projects, manifests, paper, vector figures and checks. It omits build caches, compilers and third-party dependencies.

The finite checks use only Python 3 and the standard library. Run with assertions enabled.

~~~sh
python3 -B paper/61/check.py
~~~

This compares actual terms for a bounded prefix. Two intermediate sizes on input two are 42,802 and 537,142 unshared bits. The second uses an equation checked on free variables. Neither is an estimate obtained by extrapolating a runtime.

For Lean alone use the pinned toolchain Lean 4.37.1 and Mathlib v4.37.1. Lake needs network access or preinstalled dependencies. The cache command is optional.

~~~sh
(
  cd OrdinalBridge
  lake exe cache get Mathlib.SetTheory.Ordinal.Veblen Mathlib.SetTheory.Cardinal.Ordinal Mathlib.SetTheory.Ordinal.CantorNormalForm
  lake build Church.HydraFloor Church.HydraIteration Bridge.Hydra61
  lake env lean ../paper/61/Review.lean
)
~~~

For the focused second check, have `leanchecker`, `leanexport` and [Nanoda](https://github.com/ammkrn/nanoda_lib) (`nanoda_bin`, 0.4.31) available. Run

~~~sh
bash paper/61/replay.sh
~~~

[Review.lean](Review.lean) prints the statements and axiom lists. [replay.sh](replay.sh) also rechecks three modules and exports the selected theorems with their dependencies. [The transcript](replay.txt) ends with 11,007 declarations accepted. [The configuration](../../nanoda.json) rejects axioms outside `propext`, `Classical.choice` and `Quot.sound`. A second checker tests the proof objects. The meaning of the definitions still calls for mathematical review.

## Rebuild the PDF

The figures are already included. To regenerate them as well, run the first command. The rest builds the paper with Typst's bundled fonts.

~~~sh
uv run --with reportlab==5.2.0 python paper/61/figures.py
mkdir -p output/pdf
uv run --with typst==0.15.2 python - <<'PY'
import typst
typst.compile("paper/61/hydra.typ", output="output/pdf/hydra-61.pdf",
              ignore_system_fonts=True)
PY
~~~

To recreate the ZIP with fixed timestamps and permissions, run `python3 paper/61/package.py` from a clean source tree.

*Editorial status.* AI-assisted working paper. The PDF links to an immutable proof revision. That commit predates the typesetting files. Use the source archive or this directory for the manuscript.
