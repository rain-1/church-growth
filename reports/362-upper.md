# 362. The same-input Buchholz ceiling for every surplus of copies

Fix integers $c\ge d\ge2$. Let $M=C_t=\lambda f x.f^{[t]}x$ with $t\ge1$, and put

$$
H_{d,c}\,g\,a_{d-1}\cdots a_1\,y
   =y\,\underbrace{g\ldots g}_{c}\,a_{d-1}\cdots a_1\,y,
\qquad X_0=M,\qquad X_{h+1}=H_{d,c}\,X_h.
$$

Write $A_{d,c}(h,t)$ for the index of the literal numeral obtained by applying $X_h$ to d further copies of M, using full β-normalization without η. Existence follows from [315](315-hydras.md). Use the specific [Buchholz branches of 352](352-branches.md), $B_i=D_0D_i0$ and $E(i)=F_{B_i}(i)$.

**Upper theorem.** For $1\le h,t\le n$ and $n\ge\max(8,2(d+c+1))$,

$$
\boxed{A_{d,c}(h,t)<E(n).}
$$

The same bound covers the maximum over every such pair of inputs. In particular it bounds the positive running maximum of the linear program. The number of copies c can even depend on n within the displayed condition.

**Arity-three theorem.** Set $\delta(3)=4$ and $\delta(c)=3$ for $c\ge4$. For every $c\ge3$, $t\ge2$ and $\delta(c)+2\le h\le t^t$,

$$
E(h-\delta(c))< A_{3,c}(h,t).
$$

Thus for $n\ge 2(c+4)$,

$$
E(n-\delta(c))<A_{3,c}(n,n)
\le\max_{1\le t\le n} A_{3,c}(t,t)<E(n).
$$

This places [Patcail's three-copy program](315-hydras.md) between two calls just four arguments apart. A fourth copy narrows the gap to three. It does not order the different values of c at the same input. The [two-copy program](359b-linear.md) has its own wider bounds.

## Why use the largest paint twice?

The [simulation of 315](315-hydras.md#compiling-a-step) paints each raw tree node with the maximum label within its first d layers, counting itself. A raw positive head reads its d-th ancestor and makes c decrement links over a copy of that ancestor without its active child. One physical context copy with at most $c+1$ nestings, followed by shaping, suffices. Zero heads give repetitions of multiplicity t or a deletion at depth one. The root stays painted zero by saturation.

Two details save two entire indices in the upper bound.

1. **Play the first move before painting.** The start has d zeros and a single h. Expanding it leaves the d zeros, then c occurrences of $h-1$, then a zero. The first move earns no saved application. The starting size for the rank argument is now $S=d+c+1$, and every subsequent raw label is at most $h-1$.
2. **Reuse the highest paint as the auxiliary index.** Put $H=n-1$. The physical tree can have nodes painted H. This requires a stronger legality argument than [359](359-upper.md), where H was fresh.

The physical tree uses the same [spacers as 359](359-upper.md#1-hide-a-contraction-inside-a-unary-chain). Represent a logical node of paint i by a nonempty unary chain of paints at least i, with the original children on its last node. A logical lowering or contraction can leave the physical tree unchanged. At an active leaf expose its true paint by trimming the chain. For a positive copy the nearest eligible physical ancestor can lie farther up than the logical anchor. Prune the surplus side branches in the copied blocks, retaining the extra unary prefix as spacers. The root at zero guarantees an eligible ancestor. For a repetition, propagate a zero trigger through the parent chain using a duplicate trimmed to zero at each intermediate node. Every positive move still makes a physical copy and every zero move makes a repetition or a deletion. Thus every raw move entails a strict physical descent.

## Legality when the auxiliary index is occupied

For a physical node $v=i[F]$ define

$$
A(v)=M_i(F)+D_H R(F),\qquad V(v)=D_i A(v).
$$

Here R is the sorted decreasing list of the V values of the forest roots. $M_i$ is the maximum of zero and the A values visible on paths in F with all labels at least i. Addition in A is ordinary ordinal addition, so some smaller final summands in the prefix may disappear. Write $G_r$ for [the support test of 352](352-branches.md#the-notation). We need $G_r(b)<b$ whenever forming $D_r b$.

Induct from children to parent. Every argument A consists solely of H-index summands. For any child of paint H we already have $G_H(A)<A$ by legality of its V. Consequently $A<D_H A$. Indeed if A is nonempty its leading summand is $D_H b$ with $b\in G_H(A)$, so $b<A$. This handles **every** H-index summand of R. Its argument and the support of that argument are strictly below the summand itself and hence below R. Summands at lower indices expose nothing at H. It follows that

$$
G_H(R)<R,\qquad R<D_H R.
$$

For the second comparison, an H-index leading summand has argument in $G_H(R)$, and a lower index wins immediately for $D_H R$. Both assertions hold also for an empty R. So the auxiliary principal is legal and $R<D_H R\le A(v)$.

For clarity, the other induction invariant is that for every $r\le i$, each member of $G_r(A(v))$ is either below $A(v)$ or bounded by an A value visible in F at threshold r. A surviving piece of the prefix exposes only support members from a visible child's or descendant's A. All paths to that node have labels at least $i\ge r$, so the inductive bounds along them are visible at r. The final summand exposes R, already bounded strictly, and $G_r(R)$. The latter consists of visible child arguments and their supports, covered by the same invariant. At $r=i$ all the visible A values are at most $M_i(F)<A(v)$. This proves legality of $V(v)$ and closes the induction.

[The descent proof in §§2–3 of 359](359-upper.md#2-a-rank-with-a-visible-prefix) now applies unchanged. It uses strict comparison between legal H-index principals, their additive principality, and the visible maxima. It never needs a strict gap between H and the physical paints after legality has been established. In particular the sentinel rank a at every sampled state satisfies

$$
 B_1\le a<B_{H+1}=B_n
$$

because its argument is a nonempty sum of H-index principals.

## Paying for the initial chain and the output

After the first move, the initial painted path reads zero, $d+c-1$ copies of $h-1$, then zero. Its ordinal rank is a unary notation with exactly $2S$ constructors. To see this, the leaf has argument $D_H0$. One level up, the new H-index summand has a nonzero argument, so it absorbs any visible leaf argument. Along the constant-paint part, each child principal strictly exceeds the next one down, first by the paint or the argument and thereafter by the argument alone. Each successive H-index summand therefore absorbs the visible prefix. The same reasoning works at the sentinel. This includes $h=1$.

The [cost of 358](358-uniform.md) on a unary notation of depth $2S$ is $2S-1$ by the recurrence $c_0=1$, $c_{r+1}=\max(r,c_r,2)$. In particular $c(a)+1\le n$ initially. Subsequently the general bound $2S^2+2$ at current size S suffices. The physical size changes by a factor at most $u=\max(t,c+2)$ per raw step. Each nested copy contributes at most one copy of the old tree. Shaping never increases the size and repetition leaves at most t copies of its residual parent. The initial hypothesis gives $u\le n$.

The first call $y=F_a(n)$ pays for the tree. Since $a\ge B_1$ we have $y\ge 2^n\ge\max(256,n,2S^2+4)$ by $n\ge8$ and $2S\le n$. For the remaining chain use [the numerical argument of 359](359-upper.md#5-seven-calls-suffice) with control parameter u. In the notation of [Control](../OrdinalBridge/Bridge/Control.lean), the chain multiplier u is allowed because $u\le\max(2u,21)$. If m heads are saved in the remaining k raw steps, $m\le k$, so the seven-call estimate gives

$$
 t^{t^m}\le u^{u^m}<F_a^{[7]}(y)
   =F_a^{[8]}(n)\le F_{a+1}(n)\le F_{B_n}(n).
$$

The penultimate comparison uses $n\ge8$ and advancing iterations. The last uses $a+1\le B_n$ and $c(a+1)\le c(a)+1\le n$. The output is $t^{t^m}$, since restoring each saved $C_t$ sends an index z to $z^t$. The proof compares no two starting inputs by monotonicity.

## Why three arguments permit any surplus

For this section $d=3$, $c\ge3$ and $t\ge2$. Write $\nu(Y)$ for the number of saved applications on $Y M M M$. Normalization of all such observations follows from [315](315-hydras.md). Their indices are $t^{t^{\nu(Y)}}$. The [projection proof of 342](342-projection.md) and [strict pruning of 355a](355a-strict.md) work for every fixed c, since matched positive expansions insert the same number of links and retain the original ancestor. In particular $\nu(M)=t^t$ and each extra child supplies at least one unit of credit.

We check the dependencies on c in the [staircase proof of 353](353-stairs.md).

* **Fans.** Lower an active positive leaf to label one. With arguments A, B and Y, its expansion is Y applied to c copies of M and then to A, B, Y. The first three copies give a numeral of index $p=t^{t^{\nu(Y)}}$. Every further M sends p to $t^p\ge p$. Application to A and B therefore gives at least $t^{\nu(Y)}$ repetitions of A, with the final Y retained. Any smaller positive number can be kept by pruning. Thus the original requests for spares, waiting children, successors and repetitions are all affordable.
* **Moving a stored context.** The mark still reads the third ancestor, since d did not change. At the positive mark each of the c decrement links can be lowered to the anchor label l. The copied ancestor supplies the next l. Propagating the spare through those $c+1$ links repeats the same bounded fan operation once per link. The mark and the next stored tree are in the same relative positions at the next iteration. Over m transfers the enlarged first run has $m(c+2)$ labels, including the copied anchor. This is allowed because first runs may be any length at least five. All other staircase blocks retain their prescribed lengths.
* **Readout.** The [induction in 353](353-stairs.md#the-induction) only uses these operations, pruning and the numeral identity $(M^{[k]}P)V=_\beta P^{[t^k]}V$. Its conclusion $\nu(P V)\ge F_a(x)$ for a code P and $2\le x\le\nu(V)$ therefore holds unchanged.

## The fourth copy saves one level

For the [launch of 354](354-launch.md#a-long-path-with-a-high-minimum-label) let $i=h-\delta(c)$, $l=i+1$ and $k=i+3$. We need k siblings below depth three, each consisting of three high nodes. The first task is to place at least two high leaves at depth six.

* With $c=3$ use the original preparation. Expand at depth three and trim the copied subtree. Expand at depth five and make the same cut. The five labels from depths three through seven are $h-1,h-1,h-2,h-2,h-2$. Fan at depth seven to produce two leaves at depth six. Now the labels from three through six are at least $h-2=l+1$.
* With $c\ge4$ expand just once. The labels from depths three through six are all $h-1$. Trim the subtree at depth seven to a zero leaf. For $c=4$ the copied ancestor is already zero. Fire this leaf to give t leaves of label $h-1=l+1$ at depth six. Since $t\ge2$, two can be retained.

In either case fan at depth six to repeat the depth-five node with one remaining child. Keep the first copy and trim the second to a bare label one. Fan at depth five, repeating the depth-four subtree k times. The paying third ancestor is M, so $k\le h\le t^t\le t^{t^t}$ suffices. This gives the three-node branches of [354](354-launch.md), with their common root lowered to l and their nodes lowered to $l+1$.

Each branch then adds $c+3$ positions along the high path, retaining **all** the decrement links. There is room for the code of $B_i$, since $(c+3)k\ge 5(i+2)+2$. The return fans and final $t+2$ copies are affordable as before. Request $x=i\le t^t$ on the first call. The iterated bound of [354](354-launch.md#turning-the-path-into-a-program-for-a-row) gives

$$
 A_{3,c}(h,t)\ge t^{\,(F_{B_i})^{[t^t]}(i)}>F_{B_i}(i)=E(h-4+\mathbf{1}_{c\ge4}).
$$

## Scope and verification

Run `python3 -m unittest test_buchholz test_hydra_family` from the repository root. [The compiler](../hydra_buchholz.py) and [independent replay](../check_buchholz.py) accept every integer copy count of at least two at arity three. The tests include launches with 4, 5, 6, 9 and 15 copies, subsequent branches and wrong-copy rejection. [The rank tests](../test_hydra_family.py) check 1,291 small physical trees with three paints including the auxiliary index, 3,440 copies and 1,092 repetitions. [Report 363](363-dilation.md) transfers the lower bounds to other arities. [Report 364](364-family.md) assembles the results.

These are mathematical extensions of the existing proofs. The original Lean modules verify specific two-copy and three-copy results and general numerical lemmas. They do not certify the full parameterized argument above. In particular the legality check at an occupied auxiliary index and the all-c staircase extension are handwritten.

The upper argument needs $c\ge d$ for the window simulation. The lower argument here fixes $d=3$ so that a mark can read the stored context from the third ancestor. Neither argument covers the 76-bit operator $(d,c)=(4,2)$. The estimates concern positive inputs, and make no claim about the shape of the result at zero.
