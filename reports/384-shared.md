# 384. Four doublings in 82 bits

An 82-bit source exceeds the normal-form bit length of the [82-bit Busy Beaver wiki entry](https://wiki.bbchallenge.org/wiki/Lambda_Calculus#Champions), even after exponentiating the latter twice with base two. Moving just one pair of parentheses gives a source of the same length that **diverges before weak head normal form**.

Use full β-normalization without η and count the unshared BLC syntax tree. A literal Church numeral $C_p=\lambda f x.f^{[p]}x$ costs $5p+6$ bits. Application associates left, and $P^{[j]}V$ means j nested applications of P to V. In the following sources substitute the closed definitions once each.

~~~text
M = C₂ = λf x.f (f x)
H = λg a b y.y g g a b y

R = (λm.m (m (λx.x (x m))) H) M
D = (λm.m (m (λx.x x m))   H) M
~~~

In positive de Bruijn notation and literal BLC they are

~~~text
R = (λ1(1(λ1(12)))(λλλλ144321))(λλ2(21))
0100010110011000011001101100000000001010101011011110111101110110100000011100111010
D = (λ1(1(λ112))(λλλλ144321))(λλ2(21))
0100010110011000010110101100000000001010101011011110111101110110100000011100111010
~~~

The two closed constants cost 39 and 16. The inner abstraction costs 13, including the three-bit reference to the outer binder. The two other occurrences of m, four applications and the outer abstraction cost 14. Total $39+16+13+14=82$.

## Making four placements at once

The single marked occurrence of H in the search of [376](376-short.md) could have a Church iterator applied at any stage. We now pass H as an **argument to an extra abstraction**. That abstraction both duplicates its input and applies it to M. The Church clock repeats the entire instruction.

Put $F x=x(x M)$. Then $M(M F)H$ reduces to $F^{[4]}H$. The four stages are

$$
 X=H(H M),\qquad B=X(X M),\qquad Z=B(B M),\qquad R\to_\beta^*Z(Z M).
$$

This builds a tree with 16 occurrences of H and 15 of M before unfolding any H. The numerical result is much larger than this finite expansion suggests.

Write $X_0=M, X_{j+1}=H X_j$, so $X=X_2$. In the raw machine of [375](375-flat.md), an application raises the depth of its operator by one and leaves its operand at the original depth. Each X lies at depth at least one inside B, each B at depth at least one inside Z and each Z at depth at least one inside $Z(Z M)$. Thus **every positive label has depth at least three**. [Two.total](../Church/Two.lean) supplies a terminating run, whose k saved applications give the literal answer $C_{2^{2^k}}$.

Delete the operators from the two indicated operands in $Z(Z M)=B\,(B M)\,(Z M)$. This projects to $B M M=X(X M)M M$. The projection strictly decreases tree mass. By the strict pruning theorem of [355a](355a-strict.md), k strictly exceeds the save count for this projected computation. That is exactly the first interior placement in [375](375-flat.md), the 83-bit source with body `m (m H m) m m m`. In particular,

$$
 k>L=U^{[16383]}(6),
$$

where on numerical functions $s(x)=x+1$, $D_0 f(x)=f^{[x]}(x)$, $E_0(T)f(x)=(T^{[x]}f)(x)$, $E_{j+1}(T)f(x)=((E_j^{[x]}T)f)(x)$ and $U(x)=(E_x(D_0)s)(x)$.

The reference in [379](379-feedback.md) is $(\lambda m.m P m)M$ with $P=\lambda u.u K u u u u$ and $K=\lambda g a b y.y g a b y$. Its full normal-form length $N$ is less than L by the numerical upper bound there. Consequently

$$
 \boxed{|\operatorname{nf}(R)|=5\cdot2^{2^k}+6>2^{2^N}.}
$$

This is a comparison of actual outputs. No assumption about an ordinal estimate of the reference is needed. The same gap holds with N replaced by the bit length after **any** of zero through 16,382 consecutive calls to P, starting at $C_n$ for $2\le n\le5$. The bound on that whole family in [379](379-feedback.md) is again strictly below L.

## Where the four doublings stop

Here is a handwritten family bound. At base two let $h\ge1$, $2\le r\le12$, $A=X_h$, $B=A^{[r]}M$ and $Z=B^{[r]}M$. Then in increasing order of save counts we have

$$
  B M M\quad <\quad Z^{[r]}M\quad <\quad X_{h+1} M M M.
$$

All three are saturated by the same depth check. For the first inequality keep the outer Z and prune its operand to M. Keep the outer B inside this Z and prune its operand to M too. At least one subtree has gone.

For the other direction, use the projection rules of [375](375-flat.md). The first two head moves of the higher start give $A(A A)M M M$. Delete the inner operator to get $A A M M M$. The two-copy fan with final operand M supplies 16 repetitions, so this projects to $(A^{[16]}M) M M$. Keep $r+1$ copies to obtain $A B M M$. A second fan gives $(B^{[16]}M) M$. Keep the innermost r copies intact and prune each of the other $16-r$ copies to M. The Church clock gives

$$
 (M^{[16-r]} Z)M\ \succeq\ Z^{[2^{16-r}]}M.
$$

Since $2^{16-r}>r$, strictly delete the spare copies. This proves the claimed upper bound.

For $h=r=2$ this puts the new 82-bit term below height three at base two. It therefore falls below the height-four 83-bit twins and the 84-bit ternary term by [377](377-trade.md), while beating the three 83-bit interior placements by [375](375-flat.md). For $h=r=3$, replace the inner abstraction by $\lambda x.x(x(x m))$ at cost four extra bits. That 86-bit source exceeds height three at base two and falls below height four.

## The other parentheses

Set $G x=x x M$. Then D reduces to $G^{[4]}H$. The first two iterations already expose the obstruction. With $P=H H$ and $J=P P$, expanding $G^{[2]}H$ gives $P M (P M) M$. Count each complete substitution of a saturated M or H as one macro step, using $M f x\to f(f x)$ and $H g a b y\to y g g a b y$. These prefixes retain any trailing arguments.

~~~text
 0   P M (P M) M
 2   H P M (P M) M
 4   P J M (P M) M
 7   P H H M H H J M (P M) M
11   P J H H M H H J M (P M) M
14   J H H H H J H H M H H J M (P M) M
17   P H H H H P H H H H J H H M H H J M (P M) M
~~~

In particular the first five leaves are H. On any argument list the prefix $H H H H H$ contracts in four head β-steps to $H H H H H H$. The spine grows forever. All $G^{[j]}H$ for $j\ge2$ diverge at weak head since the next iteration places its argument in head position. The [finite checker](../cheap_search.py) also starts from the actual closed D and reaches this prefix after 72 individual weak-head β-steps without preprocessing any argument.

## How we found it

[The search](../cheap_search.cpp) enumerates closed application-rooted λ-terms with one designated occurrence each of H and M, permitting arbitrary intervening binders, variable references, sharing and self-application. There are 27 bits for everything besides the marks. At budget b under d lambdas, an ordinary variable of length b is available precisely for $2\le b\le d+1$. A lambda spends two bits and increases depth. An application spends two bits and partitions the remaining budget and the set of marks between its children. Each mark consumes zero overhead. This generates each marked context once. Multiple marked contexts could in principle encode the same unmarked term.

Two passes read out trees of applications over the marks, each with a 1,024-transition closure-machine budget per context. Both leave H opaque. The second additionally contracts M when it has at least two arguments. A remaining lambda anywhere in the readout ends that trial. Root lambdas are omitted since they would immediately fail that test.

| Pass | Contexts | Pure tree | Remaining lambda | Cutoff |
|---|---:|---:|---:|---:|
| Both marks opaque | 2,955,950 | 462,668 | 2,492,104 | 1,178 |
| Expand saturated M | 2,955,950 | 499,813 | 2,454,177 | 1,960 |

As a heuristic, retain trees with both marks and with at least four left turns on every root-to-H path. Pooling passes and deduplicating by the exact readout tree leaves **19 trees**, with shortest witnessed source lengths 75 (one), 79 (fourteen), 81 (one) and 82 (three). The two brackets above account for two of the three. The third is a single H supplied eight copies of M.

This filter alone cannot prove termination. D is the counterexample. R has the additional decomposition into saturated raw labels. Cutoffs, rejected trees and other source encodings remain unclassified by this search. We make no claim of optimality or historical priority.

## Replay

From the repository root, the Python check alone verifies the two literals, the finite launches and both divergence prefixes. The C++ replay also reproduces the search and checks that its witnesses include both brackets.

~~~sh
python3 cheap_search.py
g++ -std=c++17 -O3 -Wall -Wextra -pedantic cheap_search.cpp -o /tmp/cheap_search
/tmp/cheap_search | python3 cheap_search.py --search
~~~

The finite checks stop at the symbolic trees. The argument above and the Lean proof below establish the lower bound.

## Kernel checks

[Shared.lean](../Church/Shared.lean) checks both 82-bit literals for the size comparison, their budgets and full normal forms. In the formal source W names the term called Z above. The theorem `review82` puts R strictly between the first interior placement and the height-four clock. It also compares R with the 84-bit term. All five outputs in the theorem are genuine Church numerals. The more general h,r argument and the 86-bit example above remain handwritten.

[Brackets.lean](../Church/Brackets.lean) checks the literal D under deterministic weak-head evaluation. Its function `head` returns the next term or stops when the head has no redex. The theorem `opening` computes 72 steps directly. The lemma `grow` proves that every term with the five-H prefix takes four further steps and retains that prefix. Thus $72+4i$ steps succeed for every i. Stopping is permanent, which rules out stopping at intermediate steps too. This proves divergence before the first outer lambda. No inference from mere failure to find a normal form is needed.

From the repository root run `bash replay-lean.sh`. The [printed statements and independent replay](audit384/core.txt#L188-L221) include both the ordering and the divergence result. The search implementation is outside the proof. Only the two selected sources enter these certificates.
