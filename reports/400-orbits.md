# 400. A three-cycle hidden inside a power of two

**Result.** Four open representatives from [396](396-residual.md) normalize below [Melo](385-melo.md). The [prover](../orbit49.py) discovers the orbits automatically. Its decisive observation in row 86 is that a huge power of two is never divisible by three.

Use full β-normalization without η and count unshared BLC syntax bits. Write $M=C_2$, $C_n=\lambda f x.f^{[n]}x$, $\Delta x=x x$. Square brackets mean repeated application, and $f^k$ denotes the composition power $\lambda x.f^{[k]}x$ for $k>0$, with $f^1=f$ for a lambda. The following numbers count data rows of [the ledger](../results/residual49.tsv) from one.

| Row | Source | Definition | Paid operations |
|---:|---|---|---:|
| 71 | $(\lambda h.h h M)H$ | $H a b=a b a a$ | 94 |
| 72 | $(\lambda h.h h M)H$ | $H a b=a(a b)a$ | 242 |
| 86 | $\Delta T$ | $T x y=x M x y x$ | 1,948 |
| 98 | $\Delta U$ | $U x=x(\lambda g y.y(g M))x$ | 230 |

## Why a period of three appears

In row 86 the first steps give

$$
 T T\to^*\lambda z.T M T z T
 \to^*\lambda z.(T^{[16]}M)z T
$$

because $M M M$ gives $C_{16}$. Let $Z_0=M$ and $Z_{i+1}=T Z_i$. The first few levels already explain why remembering counts modulo four can fail. Write N for numerals of index at least two and use positive powers throughout.

* $Z_1 y=y^{[16]}M$. It sends N to N, and every power of $Z_1$ to N.
* $Z_2 y=(Z_1^{[p]}y) Z_1$, where $C_p=Z_1 M$ up to β. Thus $Z_2$ sends N and powers of $Z_1$ to powers of $Z_1$.
* In particular $Z_1 Z_2=Z_2^{[16]}M$ gives a power of $Z_1$. Applying $Z_1$ once more gives a numeral. It follows that $Z_2 Z_2$ gives a power of $Z_1$ since $p\ge2$.
* $Z_3 y=y^{[r]}Z_2$ for some $r\ge2$. Indeed $Z_2 M$ is a power of $Z_1$ of exponent at least two, so $(Z_2 M)Z_2$ gives $C_r$.

Now the action of $Z_3$ follows a cycle

$$
 N \longrightarrow \text{powers of }Z_2
   \longrightarrow \text{powers of }Z_1
   \longrightarrow N .
$$

For example, substituting $Z_2^k$ for y iterates $Z_2$ on itself $kr$ times. The first step gives a power of $Z_1$, and further steps keep it there. Substituting $Z_1^k$ gives a numeral after the second application. The numerical values may change on every visit.

## A finite count calculus

Keep the closure, rigid head R and iterator descriptions of [393](393-literal.md). Every tracked count here is a power of two. Use exact counts 2, 4, 8, 16, 32, then two classes according to the parity of the binary logarithm, represented by 64 and 128. For $k\ge6$,

$$
 2^k\equiv0\pmod{16},\qquad 2^k\equiv(-1)^k\pmod3 .
$$

Hence each representative agrees with every member of its class modulo 48. Products of counts multiply their representatives and reclassify, since logarithms add. For $C_a C_b$ reclassify $b^a$ instead. For $a\ge8$ this is large and its logarithm is even. For smaller a the same calculation with the least representative of b determines the class.

To apply a count to an orbit, derive successive states $s_i$ for at most 32 steps. Return an exact state when the exact count is reached. Otherwise, when $s_j=s_{j-d}$ for a tested divisor d of 48, return

$$
 s_{j-d+((n-j+d)\bmod d)}
$$

where n is the representative. Indeed the count is at least j and has the required residue. Every edge works for all concrete members of its input descriptions, so induction licenses replay around the cycle. Failure to close an orbit gives no conclusion.

## A lambda that cannot activate its argument

The second extension compresses certain closures into S. Its normal form is a lambda with neutral body in which the bound variable never occurs as an operator. Substitution of any normal form leaves a neutral normal form. To recognize S, inspect the body symbolically under its fresh binder. Its variable is A, and captured descriptions must be R or S wherever used. An application of R or S to a recognized operand yields R. Reject further binders in this test. Only a final R licenses S.

For soundness, treat A as a fresh variable. An old S cannot mention it, and can only place its argument in passive positions. A neutral head stays neutral when extended. Induction therefore gives the promised occurrence property. On use, demand normalization of the argument before returning R. This rule can discard information about the operator while still paying for every copied operand.

## Paying for the entire concrete result

Use the concrete size parameters of [393](393-literal.md), measuring S by its normal-form node count. At a current bound $m\ge400$, a single passive substitution costs at most $m(m+1)$ nodes. To construct S from syntax of at most 400 nodes, the size plus one at an application is bounded by the product of the two input sizes plus one each. This covers substitution and neutral extension. Including the enclosing lambda, $(m+1)^{401}$ suffices. All this fits in $G_1(m)=2^{2^m}$, for

$$
 G_0(x)=x^2,\qquad G_{i+1}(x)=G_i^{[x]}(2).
$$

A cached derivation is installed only after its children succeed. Ordering entries by completion gives an acyclic proof, of height at most the 4,096 charged operations. Reusing an entry reuses the uniform bound at the **new** input size. As in 393, if child derivations are bounded by $G_k$, the parent can pay for m successive applications using $G_{k+2}(m)$, including all concretely repeated trips around the orbit. Thus $G_{8194}(400)$ nodes suffice. A tree of size s costs at most $s(s+1)$ bits, so the scores are below $G_{8200}(2)$, already beaten by Melo's second paired call in [386](386-melo.md).

## Replay

Run `python3 -BO orbit49.py` and `python3 -BO upper49.py` from the repository root. The first searches all 58 representatives and checks that removing the periods divisible by three loses row 86. The second matches the exact source shapes. The proof of the abstraction and the numerical bound are handwritten. The operation counts measure this search with its cache. Minimum proof lengths remain unknown.
