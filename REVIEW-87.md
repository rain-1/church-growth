# An 87-bit lower bound for BBλ

**[Review both the 83-bit and 87-bit submissions](SUBMISSIONS.md)** · [Joint comparison](reports/audit379/bridge.txt#L253-L264) · [Pinned proof](https://github.com/rain-1/church-growth/tree/971496f2642b8072999293610067772ee1a36d14) · [Theorem and axiom output](reports/audit379/core.txt#L55-L66) · [Audit of the main results](reports/audit87/README.md)

The [Busy Beaver Wiki table](https://wiki.bbchallenge.org/w/index.php?title=Lambda_Calculus&oldid=13469#Champions) lists programs at 82 and 90 bits. We propose the following witness at **exactly 87 bits**. The claim is a lower bound. Priority and optimality are open.

~~~text
(λm.m m m (λg a b y.y g g a b y) m m m m) (λf x.f(f x))
(\111(\\\\144321)1111)(\\2(21))
010001010101010101101010000000000101010101101111011110111011010101010100000011100111010
~~~

The second line uses one-based de Bruijn indices. The program is closed and needs no input. Under full β-reduction, including under lambdas, without η, it reduces to a Church numeral $C_p=\lambda f x.f^{[p]}x$. Put $B_{11}=D_0D_{11}0$ and $f=F^B_{B_{11}}$. Then

$$
p\ge 2^{f(f(f(f(4))))},\qquad
\boxed{\mathrm{BB}_\lambda(87)\ \ge\ 5\cdot 2^{f(f(f(f(4))))}+6}.
$$

The first inequality concerns the numeral index. The second counts bits in the unshared normal form. Two lambdas and the final variable cost six bits. Each additional application of the outer variable costs five.

## Why removing a copy matters

[Patcail's hydra discussion, p. 26](https://docs.google.com/document/d/1xlzaEQGarqnCocf4R2UWfqE3ck8YF_P32CmYxGXLhAI/export?format=pdf#page=26) asks about the two-copy operator in the 61-bit function. [Tromp's example](https://codegolf.stackexchange.com/a/295110) and [BO.lam](https://github.com/tromp/AIT/blob/c134cf1a737b4711ea515e2500d9bcac54ea5d3e/fast_growing_and_conjectures/BO.lam#L1-L8) describe the related three-copy computation. We credit this starting point and the [earlier hydra arguments](reports/315-hydras.md).

In the wiki's 94-bit program, remove one application of de Bruijn index four. This saves seven bits. The clock $(C_2 C_2) C_2$ still gives height 16. With $H=\lambda g a b y.y\,g\,g\,a\,b\,y$, $X_0=C_2$ and $X_{j+1}=H X_j$, the residual term is $X_{16} C_2 C_2 C_2$.

That deletion breaks the simple three-layer termination argument. Copying can put a high label back within sight of a node whose label was supposed to decrease. The [replacement invariant](reports/356-reserves.md) stores three natural numbers per node and checks inequalities across each edge. It proves termination for every height at positive seed. Separately, [the launch](reports/354-launch.md#at-87-and-94-bits) shows that the finished calculation can pay for four successive calls to the same fast-growing row, starting at four.

## Which fast-growing function?

We use $F^B_0(x)=x+1$, $F^B_{a+1}(x)=(F^B_a)^{[x]}(x)$ and $F^B_a(x)=F^B_{a[x]}(x)$ at limits. The [branch rule](reports/352-branches.md) varies the number of substitutions in [Buchholz's 1986 construction](https://epub.ub.uni-muenchen.de/3841/1/3841.pdf) to obtain cofinal sequences. The [definition in Lean](Church/WellFounded.lean#L278-L294) fixes the integer without relying on an ordinal nickname.

The [ordinal extension](OrdinalBridge/Bridge/Endpoint.lean) proves

$$
\mathrm{BH}=B_2<B_{11}=\psi_0(\varepsilon_{\Omega_{10}+1})<B_{12}<\psi_0(\Omega_\omega).
$$

[Bridge.above87](OrdinalBridge/Bridge/Benchmarks.lean) proves the numerical lower bound separately at each row $B_j$ for $2\le j\le11$. This avoids inferring a finite inequality solely from a larger ordinal. Please retain the sequence convention when citing this result.

## Check the submission

A fresh checkout, Python 3 and the pinned Lean toolchain suffice for this part. The core has no Mathlib dependency.

~~~sh
git clone https://github.com/rain-1/church-growth.git
cd church-growth
git checkout --detach 971496f2642b8072999293610067772ee1a36d14
python3 -BO cg_independent87.py .
lake build
lake env lean Audit.lean
lake env leanchecker Church
~~~

1. The [standalone parser](cg_independent87.py) checks the source, binder order, height and residual arguments. It stops before the hydra computation.
2. Inspect [Beta.lean](Church/Beta.lean) for the meaning of encoding, substitution, reduction and normality. In [Church.Records.review87](Church/Records.lean#L45-L63) the literal, closure, exact size, reduction to a closed normal numeral and bound all concern **the same witness**. The theorem has no hypotheses. The nearby `bb87` packages it as a lower bound.
3. For an independent type checker run `bash replay-lean.sh` with Nanoda available. The [audit](reports/audit87/README.md) includes logs and the optional [Mathlib replay](OrdinalBridge/README.md). [Bridge.Review.all_answers87](OrdinalBridge/Bridge/Review.lean) also checks the bound for any reachable full normal form by confluence.

## A checked comparison with the 90-bit entry

[Report 374](reports/374-fourth.md) removes the remaining rank hypothesis from [the earlier comparison](reports/373-ninety.md). Write $N_{87},N_{90}$ for the two unshared normal-form lengths in bits. With the same f as above,

$$
 N_{87}>2^{f(N_{90})}.
$$

[One statement](OrdinalBridge/Bridge/Ranking.lean#L92-L102) includes both literals, exact sizes, existence of normal forms and the strict inequality. [The stronger gap](OrdinalBridge/Bridge/Gap.lean#L76-L91) uses the entire normal-form length of Patcail's 90-bit term as a request in the proof of the 87-bit bound. [The printed results](reports/audit379/bridge.txt#L189-L246) include the more general comparison through height 10. Run the [ordinal replay](OrdinalBridge/README.md#reproduce) to check these results.

[Report 350](reports/350-audit.md#comparing-the-actual-82-bit-entry) gives a separate handwritten comparison to the 82-bit entry. [The joint Lean theorem](OrdinalBridge/Bridge/Submissions.lean#L32-L41) now proves the 87-bit program beats the 83-bit one, which in turn beats the 82-bit reference. The 87-bit lower bound needs neither comparison.

We welcome independent decoding, a fresh proof replay, pointers to earlier uses of this exact witness, and advice on the best table notation for the branch rule. The submission makes no claim about beating the 94-bit program, TREE values or a world record. The work and this internal audit used AI assistance. External human review is invited.
