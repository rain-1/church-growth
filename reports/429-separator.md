# 429. A separator on the other side

**Wrapper 13 normalizes below Melo.** The proof applies to an infinite class of composition words. Its main step turns potentially enormous repetition into a small set of unfinished segments.

~~~text
0100011010000110011000000001110011100111001111010
(λu.u u) (λx.x (x B))
B a b c = b (b (b (a c)))
~~~

Use full β-normalization without η and count the unshared BLC syntax tree. Row numbers are those of [426](426-wrapper.md). Like all seven programs of [427](427-composition.md), this term already had a weak-head proof.

## What must be read back

Use the composition convention of [425](425-wall.md). A singleton denotes itself, a longer list $u_1\ldots u_k$ means $\lambda z.u_1(\ldots(u_k z)\ldots)$ with fresh z. A letter is B, a box $D(U)=B\,U$ with its first contraction understood, or a rigid variable with already normalized arguments, written N. Distinct N occurrences can have different payloads.

A scan acts from right to left on an argument word T. For the word bbba the rules are

$$
 B:T\mapsto D(T),\qquad D(U):T\mapsto T^3 U .
$$

Powers mean concatenation. Both rules follow by β-reduction. At N, quote T, append its normal form as an argument to the rigid head, then continue with the resulting neutral. A quote of a singleton neutral is finished. To quote anything else, open the first lambda on a fresh variable, scan and quote the result under the binder.

Thus it suffices to solve segments between top-level N letters independently, taking a neutral as the starting argument in each segment and quoting its result. The rightmost segment is evaluated first. The proof must work for all normalized neutral payloads. An empty segment just returns the current neutral. At no point may an operand be discarded.

## Three rules for a solver

**Leading B's.** If the segment begins with $B^r$, the result is $D^r(Y)$, with Y the result for the rest. On a fresh variable a singleton $D(Y)$ gives $N^3Y$. Its subsequent scan has only the segments of Y and fresh rigid heads. Quoting the box therefore reduces to scanning Y on a fresh neutral and quoting the result, with a bounded amount of additional syntax. A singleton neutral Y causes one genuine application here. It must not be silently η-expanded in the output. Repeating strips the r boxes.

This removal works for all words w with no adjacent a in [427](427-composition.md). A box on a fresh variable produces copies of Y separated by actual neutral letters. Each copy is a separate demand.

**Repeated suffixes.** If all letters of the segment are boxes, keep a set of completed nonempty segments and one unfinished suffix L. Initially the scanned word is N, so L is empty. The step $T\mapsto T^3U$ preserves the leading N. The first two copies of T close the old L against the next leading N. The third copy can merge only L with U. Split $L U$ on N and keep its last, possibly empty, piece as the next L. At the end include the last L. Earlier completed pieces stay completed. This computes exactly the set of nonempty segment shapes. Multiplicities are irrelevant for existence because every step makes only finitely many copies.

For $ab^m$ use the reflected rule, keeping the initial unfinished piece instead. For $b^i a b^j$ with both exponents positive, both ends remain neutral and each payload is separate. With only one b there is no extra copy to close the old piece.

**Left protection.** Call a word protected if every run of B has a preceding N in the same list, recursively in all boxes. When it is split on N, each segment consists of a possible leading B run followed only by boxes with protected payloads. Strip the leading run as above. Scanning the remaining boxes gives a protected word. All surviving B runs retain their guards, even at a junction of payloads. Maximum box depth drops strictly because every surviving payload has lost a box. An empty list of boxes gives just a neutral. Induction proves full normalization.

The left-protection proof applies to any w starting with b and having no adjacent a. The [right-protection rule](425-wall.md) works in the other direction when w ends in b. Every exposed B run acts on a neutral. Thus no new box created there can enclose a B. The maximum depth above a surviving B decreases, and when none remain ordinary box depth decreases. The checker requires guards inside each actual payload. It uses a virtual right-end neutral only for the current segment, whose argument really is neutral.

## The exact calculation

Set $d=D(B)$. Launching as in 427 gives $(B^3d)^3 d$. Define

$$
 V_1=(N^3 B)^3B,\quad U_i=D^3(V_i),\quad V_{i+1}=U_i^3 B.
$$

One scan of the launch gives $U_3$. Indeed the trailing d first produces $N^3B$, then each block applies $T\mapsto D^3(T^3B)$. Strip the outer boxes. Scanning $V_3=U_2^3 B$ gives

$$
 F_{D^2(V_2)}^{[3]}(D(N)),\qquad F_A(T)=T^3 A.
$$

This has 717 units, counting a B, a box and a neutral as one each, counting box contents recursively. All top letters are boxes. Two applications of the repeated-suffix rule give just $V_2^s$ for $1\le s\le3$ as nonempty segments. Their scans give

$$
 Q_0=N,\qquad Q_{s+1}=F_{D^2(V_1)}^{[3]}(D(Q_s)).
$$

Every $Q_s$ is protected because $V_1$ is. The three sizes are 249, 6,945 and 187,737. The final one is more than two hundred times larger than the 717-unit intermediate word. The depth argument covers it without expanding the next scan.

## The family behind the calculation

Replace bbba by $b^m a$ for any positive m. Starting from **any** protected V, choose arbitrary positive $p,q,r,i,j,h,k$ with $q\ge2$ and form

$
 D^p\big((D^q(W))^j B^k\big),\qquad W=(D^r(V))^i B^h.
$

The same argument works. Strip p boxes. The scan starts with $D^k(N)$ and applies $T\mapsto T^m D^{q-1}(W)$ j times. Until the W's come out, every top letter is a box or a neutral. On each scan a surviving box loses one layer, and when W first appears, every nonempty segment consists of copies of W, possibly with residual boxes of the form $D^s(N)$ interspersed if $k>q-1$. Scanning any such segment yields a protected word. Each $B^h$ wraps a protected argument and each $D^r(V)$ contributes a protected payload. Thus full normalization follows for arbitrary values of the parameters. The numerical comparison below concerns just the actual 49-bit instance.

## A bound for the competition

Let $n=2^{18}$ and $L=2^{2^{20}}$. In a protected segment of size at most n, the scan after peeling the leading B's makes a word of size at most $(n+1)3^n<L$. Each nonempty child segment has size at most the sum of the payload sizes in the parent. Indeed the unfinished suffix only appends a payload and is never copied into itself. So all children have size strictly below the parent's size. This size refinement uses the single a of bbba.

In a shared readback, retain each already normalized neutral payload by pointer. Each segment node has fewer than $2L$ child occurrences, counting repetitions, and allocates fewer than $(2L)^2$ graph nodes for the local split, neutral applications, binders and peeling. Stripping one box introduces only a constant number of nodes because there is one copy of Y. Each split creates at most one application per N plus a fresh variable and binder. Empty segments require no recursive work. The same loose bounds cover the preliminary stages, including the two compressed scans on segments of at most 717 units. There are fewer than $n+20$ levels including these stages.

Consequently fewer than $(2L)^{n+24}<2^{2^{40}}$ graph nodes suffice. Binding links are ignored when unfolding the acyclic unary and binary syntax graph. With g graph nodes the tree has fewer than $2^{g+1}$ nodes, and at most $s(s+1)$ bits for s tree nodes. This is below the tower of twenty twos, hence below [Melo](413-bridge.md). No exact length is claimed.

## All seven together

[The joint driver](../permutations49.py) runs ordinary finite calls, the [earlier wall test](425-wall.md) and the segment proof independently on each of the [seven sources](../results/permutations49.tsv). It recovers five normalizers. Of these, aab needs the wall test in this portfolio, bbab needs finite calls and bbba needs segments. Both aba and babb have two proofs. The driver also checks the partial reductions for [14](430-suffixes.md) and [136](431-combs.md). Their full outcomes stay open. It compares with the ledger only after the method calls.

## Coverage and replay

[The prover](../segment49.py) starts from k and w. It reconstructs the source, expands the finite launch, peels leading B's when licensed, checks either protection condition, tries the compressed rule for one a and otherwise scans directly. Each recursive call must establish every distinct nonempty child. A resource limit yields no conclusion. The smaller [wrapper ledger](../results/segments-open49.tsv) retains all other open questions of 426. This round concerns that ledger alone.

The [pilot of 427](427-composition.md) has 331 instances through 61 bits. The two methods run independently. The table counts full-normalization proofs.

| | Segment proof | Segment cutoff |
|---|---:|---:|
| Finite calls at 20,000 operations | 157 | 13 |
| No finite table at that budget | 3 | 158 |

The three additional cases are $(2,bbba)$ at 49 bits, $(2,aaab)$ at 51 and $(2,aaaab)$ at 57. “Additional” is relative to that one baseline. The table measures coverage at the stated limits. The methods have different costs and neither subsumes the other in the experiment. Only wrapper 13 has a new comparison with Melo here.

Use Python 3.11 or later with [Lambweh at 02892ad](https://github.com/rain-1/lambweh/tree/02892adf2bd04c4620a14285cc6d58a410018ec7) alongside this checkout.

~~~sh
python3 -BO segment49.py > /tmp/segments-open49.tsv
diff -u results/segments-open49.tsv /tmp/segments-open49.tsv
python3 -BO segment49.py ../lambweh
python3 -BO permutations49.py ../lambweh > /tmp/permutations49.tsv
diff -u results/permutations49.tsv /tmp/permutations49.tsv
~~~

The first command checks the positive proof, the formulas and small compressed scans, then regenerates the ledger. The second Python command runs the larger comparison. The third reproduces the seven-source portfolio. The proof is handwritten with executable checks. No new Lean certification is claimed.
