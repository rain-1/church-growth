# 357. The second row is Bachmann–Howard

The 61-bit program

$$
P=\lambda m.m\,H_2\,m\,m\,m\,m,\qquad
H_2=\lambda g a b y.y\,g\,g\,a\,b\,y
$$

has the following **Lean-checked** property. For every $n\ge7$, $P\,C_n$ has a full β-normal form $C_p$ with

$$
p>F_{\mathrm{BH}}(n).
$$

Here $C_n=\lambda f x.f^{[n]}x$, there is no η rule, and the functions $F$ use [our fundamental sequences](352-branches.md). See [`program61_BH`](../OrdinalBridge/Bridge/Endpoint.lean). A stronger theorem covers **every fixed row** below $\mathcal B=\psi_0(\Omega_\omega)$ with an explicit input threshold. [Report 358](358-uniform.md) explains why that is a numerical theorem.

The old [Lean development](355-lean.md) gave us an ordered syntax and proved the β-reductions. The new [Mathlib subproject](../OrdinalBridge/) constructs the collapsing functions on ordinals and proves exactly what the syntax denotes.

## What the row names mean

Use $\Omega_0=1$, and take $\Omega_i$ to be the initial ordinal of $\aleph_i$ for $0<i\le\omega$. Define $B_i$ for $i\ge1$ by evaluating the program's actual row notation $D_0D_i0$. Define Bachmann–Howard independently of those programs by its Buchholz address $\psi_0(\varepsilon_{\Omega_1+1})$.

[`level` and `level_iSup`](../OrdinalBridge/Bridge/Benchmarks.lean) prove, for every positive finite $m$,

$$
\boxed{B_{m+1}=\psi_0(\Omega_{m+1})=
\psi_0(\varepsilon_{\Omega_m+1})=
\sup_{r<\omega}\psi_0(\psi_m^{[r]}(0)).}
$$

The supremum is strictly approached. In particular [`comparison` and `record_rows`](../OrdinalBridge/Bridge/Endpoint.lean) give

$$
\mathrm{BH}=B_2<B_{11}<B_{12}<\sup_{i\ge1}B_i=\mathcal B.
$$

| Row | Buchholz address | Where it enters |
|---|---|---|
| $B_2$ | $\psi_0(\varepsilon_{\Omega_1+1})$ | The 61-bit launch at input 7 |
| $B_3$ | $\psi_0(\varepsilon_{\Omega_2+1})$ | First strictly higher row guaranteed by that launch at input 8 |
| $B_{11}$ | $\psi_0(\varepsilon_{\Omega_{10}+1})$ | The 87-bit closed witness |
| $B_{12}$ | $\psi_0(\varepsilon_{\Omega_{11}+1})$ | The 94-bit closed witness |

**Why the name Bachmann–Howard?** [Buchholz, Theorem 3.7 and equation (4), p. 206](https://epub.ub.uni-muenchen.de/3841/1/3841.pdf#page=13) identifies the address at level $m$ with the proof-theoretic ordinal of $\mathrm{ID}_m$. [Buchholtz, Jäger and Strahm, p. 1](https://home.inf.unibe.ch/gerhard.jaeger/16-Buchholtz-Jaeger-Strahm.pdf#page=1) identify the case $\mathrm{ID}_1$ as Bachmann–Howard. This is the literature convention used for the name. The formal comparison is between concrete ordinals. We have not formalized the ordinal analysis of those theories or the translation from the separate $\vartheta$ system of [351](351-collapse.md).

## Construct the collapse before interpreting the programs

We use [Buchholz, §1, p. 197, clauses C1–C3](https://epub.ub.uni-muenchen.de/3841/1/3841.pdf#page=4). His remark gives the least-closure formulation. At argument $a$, form $C_i(a)$ by finite derivations.

* All ordinals below $\Omega_i$ are seeds.
* Add two generated ordinals using ordinal addition.
* For any $j\le\omega$, if $x$ is generated and $x<a$, generate $\psi_j(x)$.

Let $\psi_i(a)$ be the least omitted ordinal. The [hull](../OrdinalBridge/Bridge/Hull.lean) uses `some i` for finite indices and `none` for $\omega$. The [simultaneous recursion](../OrdinalBridge/Bridge/Collapse.lean) is well founded on $a$. The extra index $\omega$ participates even when evaluating a finite index.

Why is anything omitted? [Small](../OrdinalBridge/Bridge/Small.lean) encodes each derivation by a finite list of tokens for a stack machine. A token contains a seed, an addition, or a collapse label. Omitting the cutoff test in the decoder only enlarges the range. There are fewer lists than ordinals below $\Omega_{i+1}$. In particular the least missing ordinal lies in $[\Omega_i,\Omega_{i+1})$. It is additively principal. Otherwise two smaller ordinals could generate it by addition, cutting the second summand down to the necessary suffix if required.

The delicate comparison is

$$
a<b,\quad a\in C_i(b)\quad\Longrightarrow\quad\psi_i(a)<\psi_i(b).
$$

The smaller collapse is generated in the larger hull, whose own collapse is missing. **The membership condition matters.** The formula for $B_2$ itself supplies a nontrivial plateau.

## The gap between an epsilon number and the next cardinal

Fix $m\ge1$. Write $U=\Omega_m$, $V=\Omega_{m+1}$ and $E=\varepsilon_{U+1}$. [Epsilon](../OrdinalBridge/Bridge/Epsilon.lean) proves $U=\varepsilon_U$ and identifies $E$ as the first fixed point of $\xi\mapsto\omega^\xi$ above $U$, with $E<V$. Set $q(t)=\omega^{U+t}$. For $t<E$,

$$
t<q(t)<E.
$$

[Principal](../OrdinalBridge/Bridge/Principal.lean) proves **$\psi_m(t)=q(t)$ for $t<E$**. Suppose the least omitted ordinal were smaller. It is an additive principal between $U$ and $E$, so has the form $q(s)$ with $s<t$ and $s<q(s)$. Thus $s$ belongs to the hull. The induction hypothesis and strict comparison give the contradiction $\psi_m(t)=q(s)\le\psi_m(s)<\psi_m(t)$. For the reverse inequality, every generated value below $V$ stays below $q(t)$. Smaller labels give values below $U$, larger labels start at $V$, and a same-label application uses an earlier argument. Addition preserves the bound.

Now generate $C_i(V)$ for $i\le m$. By induction on a derivation every generated value below $V$ is already below $E$. In the only delicate case the argument of a level-$m$ application is below $V$, so the induction hypothesis puts it below $E$ and the formula for $q$ applies. Consequently **no application uses an argument in $[E,V)$**. Lowering the cutoff to $E$ changes nothing, even for generated values above $V$. This proves $C_i(V)=C_i(E)$ and equality of their least omissions.

For the other formula, start with $a_0=0$ and $a_{r+1}=\psi_m(a_r)$. The sequence increases to $E$ by continuity of exponentiation. [Approach](../OrdinalBridge/Bridge/Approach.lean) proves each derivation in $C_0(E)$ fits into some $C_0(a_r)$. Take maxima at addition nodes and enlarge the stage when a collapse needs a larger cutoff. This yields the supremum of the outer collapses without assuming that $\psi_0$ is globally continuous.

## The programs use the entire initial segment

[Meaning](../OrdinalBridge/Bridge/Meaning.lean) interprets the empty list as zero, a principal $D_i a$ as $\psi_i(|a|)$ and a list by ordinal addition. It proves preservation and reflection of the source order on legal terms. For principals with equal labels the syntactic support condition provides exactly the hull membership needed for strict comparison. For different labels their cardinal intervals are disjoint.

There could still have been missing ordinals. [The rounding argument](357a-rounding.md) rules that out. [`notationIso`](../OrdinalBridge/Bridge/Exact.lean) is an order isomorphism from the exact domain of `CountableOT.F` onto $[0,\mathcal B)$. [Rows](../OrdinalBridge/Bridge/Rows.lean) transports the numerical recursion and proves the zero, successor and limit equations. At each limit the actual sequence used in the code is strictly increasing with supremum the ordinal being approximated.

## What the closed witnesses say

For $c=2,3$ set $H_c=\lambda g a b y.y\,g^{\langle c\rangle}\,a\,b\,y$, where the bracket means $c$ consecutive arguments equal to $g$. [Records](../Church/Records.lean) gives the six literal bit strings. For the 87- and 94-bit closed witnesses $(\lambda m.m\,m\,m\,H_c\,m\,m\,m\,m)\,C_2$ the reduct $C_p$ has bit length at least

$$
5\cdot 2^{F_{B_i}^{[4]}(4)}+6,\qquad i=11,\ 12\ \text{respectively}.
$$

In fact [`above87` and `above94`](../OrdinalBridge/Bridge/Benchmarks.lean) prove the same bound simultaneously for every row $2\le j\le i$ using the same output. [`records_BH`](../OrdinalBridge/Bridge/Endpoint.lean) specializes the BBλ lower bounds at Bachmann–Howard. This avoids inferring an inequality between iterates solely from an inequality between ordinal indices. The results leave open maximality, priority and the relative sizes of the two actual normal forms.

## Replay

From the repository root run `cd OrdinalBridge` and `./replay.sh`. The [build instructions](../OrdinalBridge/README.md) include the Mathlib cache command and the separate Lean-only checks. The script audits the public declarations and passes their dependencies to a second checker. The parent package remains usable with Lean's standard library alone.
