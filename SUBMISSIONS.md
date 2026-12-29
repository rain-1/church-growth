# Two BBλ lower bounds for independent review

**For John Tromp, Patcail and the Busy Beaver community**

**Further comparisons** · [Four shorter programs at 88, 89, 93 and 97 bits](reports/455-leap.md) beat Patcail's 94-, 95-, 96- and 100-bit entries, respectively. [Lean statements and independent replay](reports/455-replay.txt#L266-L335)

See also [the 61- and 82-bit proposals](REVIEW-61-82.md). The 83-bit witness also beats the newer 82-bit construction.

We propose closed witnesses of **83 and 87 bits** for the [BBλ table](https://wiki.bbchallenge.org/wiki/Lambda_Calculus#Champions). The 83-bit witness beats the listed 82-bit program. The 87-bit witness beats Patcail’s 90-bit program with three fewer source bits. Both comparisons use the programs’ actual full normal forms. We welcome independent checks and references to earlier or stronger constructions.

[83-bit note](REVIEW-83.md) · [87-bit note](REVIEW-87.md) · [Proof revision](https://github.com/rain-1/church-growth/tree/971496f2642b8072999293610067772ee1a36d14) · [All four outputs in one Lean theorem](OrdinalBridge/Bridge/Submissions.lean#L32-L41)

## Proposed entries

Use $C_n=\lambda f x.f^{[n]}x$ and $H=\lambda g a b y.y\,g\,g\,a\,b\,y$. Expand H in place. Each program includes its seed. The second line of each block uses one-based de Bruijn indices, with application associating left. The third is BLC.

**83 bits** · [Literal comparison](Church/Feedback.lean#L368-L382) · [Printed theorem](reports/audit379/core.txt#L120-L135)

~~~text
(λm.m m (λg a b y.y g g a b y) m m m m) (λf x.f(f x))
(\11(\\\\144321)1111)(\\2(21))
01000101010101011010000000000101010101101111011110111011010101010100000011100111010
~~~

**87 bits** · [Literal comparison](OrdinalBridge/Bridge/Ranking.lean#L92-L102) · [Printed theorem](reports/audit379/bridge.txt#L189-L203)

~~~text
(λm.m m m (λg a b y.y g g a b y) m m m m) (λf x.f(f x))
(\111(\\\\144321)1111)(\\2(21))
010001010101010101101010000000000101010101101111011110111011010101010100000011100111010
~~~

One extra application of m costs four bits. It changes the initial clock from $C_2 C_2=C_4$ to $(C_2 C_2) C_2=C_{16}$ up to β. The two residual programs are $(H^{[h]}C_2) C_2 C_2 C_2$ with heights 4 and 16.

## What the entries claim

Let $N_b$ be the length in unshared BLC bits of the full β-normal form of the specified b-bit program. No η steps or input allowances are used. All four outputs are literal Church numerals, so an output of index p occupies $5p+6$ bits.

| Source | Standalone lower bound | Comparison with a listed program |
|---|---|---|
| 83 | $\mathrm{BB}_\lambda(83)\ge N_{83}\ge5\cdot 2^{2^L}+6$ | $N_{83}>2^{2^{N_{82}}}$ |
| 87 | $\mathrm{BB}_\lambda(87)\ge N_{87}\ge5\cdot 2^{f^{[4]}(4)}+6$ | $N_{87}>2^{f(N_{90})}$, and $N_{87}>N_{90}$ |

* $L=U^{[16383]}(6)$. The [83-bit note](REVIEW-83.md) defines U by finite iteration. The bound and comparison use that recurrence directly.
* $f=F^B_{B_{11}}$, with $B_{11}=D_0 D_{11}0$. Use the [specified branches](reports/352-branches.md) and [Lean definition](Church/WellFounded.lean#L278-L294). The [87-bit note](REVIEW-87.md) explains the ordinal convention.
* [The joint result](reports/audit379/bridge.txt#L253-L264) also gives $N_{87}>N_{83}$. The comparison with 90 is independent of the growth description printed beside the program in the wiki.

We claim lower bounds at exact sizes. Optimality, priority, and comparison with the 94-bit program remain open here.

## Reference programs

These are our transcriptions of the [wiki programs](https://wiki.bbchallenge.org/w/index.php?title=Lambda_Calculus&oldid=13469#Champions). Please check the binder order and application grouping against the originals.

**82 bits** · The one-copy feedback program, with two applications of its inner function.

~~~text
(\1(\1(\\\\14321)1111)1)(\\2(21))
0100010110000101010101100000000001010101101111011101101010101010100000011100111010
~~~

**90 bits** · Patcail’s three-copy program, with initial height four.

~~~text
(\11(\\\\1444321)1111)(\\2(21))
010001010101010110100000000001010101010110111101111011110111011010101010100000011100111010
~~~

## Replay

The proof revision below contains the checker and proof sources. Python checks the four literals, their one-based forms and the finite initial reductions. Lean checks the rest. The first build uses the pinned Lean 4.37.1 toolchain without Mathlib.

~~~sh
git clone https://github.com/rain-1/church-growth.git
cd church-growth
git checkout --detach 971496f2642b8072999293610067772ee1a36d14
python3 -BO check_submissions.py
lake build
lake env lean Audit.lean
lake env leanchecker Church
~~~

For the 87-versus-90 comparison and the joint theorem, continue in the same checkout.

~~~sh
cd OrdinalBridge
lake exe cache get Mathlib.SetTheory.Ordinal.Veblen Mathlib.SetTheory.Cardinal.Ordinal Mathlib.SetTheory.Ordinal.CantorNormalForm
lake build
lake env lean Audit.lean
lake env leanchecker Bridge
~~~

With Nanoda installed, the corresponding scripts are **bash replay-lean.sh** in the root and **bash replay.sh** in OrdinalBridge. The [core transcript](reports/audit379/core.txt) and [bridge transcript](reports/audit379/bridge.txt) show 4,601 and 11,950 declarations checked respectively, with overlapping dependencies. The exports permit only propext, Classical.choice and Quot.sound. In a checkout containing this page, running **python3 -BO check_submissions.py SUBMISSIONS.md** also checks all four displayed pairs.

## Credit and review

The construction builds on [Patcail’s hydra discussion, page 26](https://docs.google.com/document/d/1xlzaEQGarqnCocf4R2UWfqE3ck8YF_P32CmYxGXLhAI/export?format=pdf#page=26), [Tromp’s example](https://codegolf.stackexchange.com/a/295110) and [BO.lam](https://github.com/tromp/AIT/blob/c134cf1a737b4711ea515e2500d9bcac54ea5d3e/fast_growing_and_conjectures/BO.lam). Our contribution is the two-copy termination argument, the quantitative bounds and the direct program comparisons. The proofs and internal checks used AI assistance. Independent human review is invited, especially of the encoding, choice of comparison terms and notation for the branch rule.
