# 492. One at half a million, then faster than every computable function

> [The updated universality survey](530-enumerators.md) compares this first construction with the exact 161-bit Jottary evaluator and both 90-bit enumerators. The early records below refer to the 157-bit program.

This **157-bit** closed program has a running record of one at input 500,000. It reaches two at 588,825. It is still at two at 2,097,150.

**Its running record eventually beats every total computable function.** Each fixed computable ordinal hierarchy row is included, however ambitious the ordinal. There are also infinitely many plateaus whose lengths are a fixed positive fraction of the current input. No choice of a computable recurrence using the entire previous record history can even upper-bound the next record eventually.

~~~text
0001010110000110000011001011000000101100111001011110000000000101100001011001111101111100000011111100111010010111000000001011110100111010000011010001010000010
~~~

Count only the program bits. Supply $C_n=\lambda f x.f^{[n]}x$, and use full normal-order β reduction without η. Only a literal $C_k$ scores k. $R(N)$ is the largest score through input N, initially $-1$. The program is partial. Its **individual** successful calculations are computable. The record takes a maximum while ignoring divergence, a very different operation.

## One input does three jobs

~~~text
I x       = x
K x y     = x
Z x y     = y
S x y z   = x z (y z)

F g t x c = c (λd.d (t g) (λa b.x (a b))) (x S K)
Aₙ u c    = c (u (n F c)) I
U n       = n (λs.s K) (n Aₙ n) Z
~~~

Here n is the Church input and the definitions are inlined. The three iterations build a stream, expand it in pairs and select a position. No fixed point is needed to generate the finite stream, though the selected program can diverge.

Start a binary tree at I. Its child operations on a term x are

$$
L(x)=x\,S\,K,\qquad H(x)=\lambda a b.x(a b).
$$

For a bit string w let $J_w(x)$ apply these operations, zero for L and one for H, from left to right. This is the Jot interpretation with an arbitrary starting term. Write $w(i)$ for the binary representation of $i+1$ without its leading one. The list $v_i=J_{w(i)}(I)$ begins with I. Then come the two children of I, the two children of its left child, and so on. In particular $v_{2j+1}=L(v_j)$ and $v_{2j+2}=H(v_j)$.

**Claim.** For $n\ge2$, $U C_n$ is β-convertible to $v_n$.

Represent a stream node by $\lambda c.c\,t\,x$, with tail t first and entry x second. Only finite prefixes matter. A term represents a nonempty prefix if for every selector c it reduces to $c\,t\,x$ with x representing its first entry and t representing the remaining prefix. The tail may depend on c. Every term represents the empty prefix.

If u represents j entries, $u(F^{[r]}c)$ represents the consecutive child pairs of its first $\min(j,r)$ entries, for any c. Indeed, when both j and r are positive, u supplies t and x to $F(F^{[r-1]}c)$. The definition of F gives a first node with entry $L(x)$, followed by one with entry $H(x)$ and tail $t(F^{[r-1]}c)$. This proves the claim on pairs by induction.

Thus one application of $A_n$ prepends I to the paired expansion of up to n entries. Starting with an unspecified empty prefix, a valid prefix length evolves as $j\mapsto1+2\min(j,n)$. From zero it reaches at least $n+1$ within n steps for $n\ge2$, since $2^n-1\ge n+1$. The root and child identities give the claimed breadth-first list. The outer n iterations select its nth tail with K. Z returns that entry.

At zero the result is I. At one the stream is one node short. The result reduces to $\lambda x c.c\,(\lambda d.d\,(Z K)\,(\lambda a b.x(a b)))\,(x S K)$, a miss. The missing tree value $v_1=C_0$ is already overtaken by $v_2=C_1$. Consequently for every $k\ge1$,

$$
\boxed{R(2^{k+1}-2)=\max\bigl(\{-1\}\cup\{z:\ |w|\le k,\ J_w(I)\to_\beta^* C_z\}\bigr).}
$$

This is exactly a Busy Beaver function for Jot with literal numeral outputs. The closed BLC normal-form size competition uses a different metric.

## Why this beats every computable bound

There is a direct compiler for SK expressions. To push K use `11100`, to push S use `11111000`, and to push $A B$ use a one followed by the codes of A and B. For any continuation x, the first two codes yield $x(S K S K)=x K$ and $x(S K S K S K)=x S$. The third gives $(H(x)) A B=x(A B)$. Induction therefore proves exact β semantics. Every closed λ-term admits an SK translation by ordinary bracket abstraction. Use $S K K$ for the bound variable, K for independent atoms and S to distribute over application. Each abstraction reduces to the requested abstraction under β alone.

Fix any total computable g. The standard representability theorem for the untyped λ-calculus gives a fixed program for the total function

$$
h(k)=1+\max_{i<2^{k+2}}g(i).
$$

Use a literal numeral output, wrapping the calculation as $\lambda f x.(\text{result})\,f\,x$ if needed. Compile the fixed program once. To supply k, start with zero and apply a fixed doubling or double-and-add-one program per binary digit. This takes $O(\log(k+2))$ word bits, so for every sufficiently large k the entire calculation fits in k bits. It follows that for **every** $N$ between $2^{k+1}-2$ and $2^{k+2}-3$,

$$
R(N)\ge h(k)>g(N).
$$

A similar argument shows that for each fixed competing program P there are constants c and d such that $R(c(N+1)^d)$ dominates P's record at N. Quote P once and give each of its inputs through N a logarithmic-size binary description. This comparison even allows partial P.

In fact R computes the halting problem. Given an ordinary machine instance, compile a simulation returning its halting time as a numeral if it halts. Evaluate R at that word's address using an oracle for R. If the machine halts, its time is at most that answer. Conversely a halting oracle suffices to decide the finitely many searches for literal numerals through any cutoff, so R has exactly this degree of uncomputability.

For a total computable proposed next-step bound on finite record histories, suppose it succeeds from some point on. Hardwire the actual finite prefix up to that point. Recursively bound the next value by the largest proposed bound over every history within the bounds already obtained, allowing the value $-1$. This is a finite effective calculation at each stage. The resulting computable upper bound contradicts the theorem. Thus **each such prediction fails infinitely often**.

The [unrestricted census through 34](302-census.md) gives a computable upper bound there. The minimum budget for beating every computable function with a running record is therefore between **35 and 157** inclusive under that census. This construction is an upper witness, with no claim of optimality or historical priority.

## A short prefix that destroys every extension

Take `000110011111110000`, an 18-bit prefix. The state before its last zero normalizes to

$$
\lambda a b.a\,V\,(b\,V),\qquad V=\lambda c d.a\,d\,(b\,d).
$$

After supplying S and K, V becomes $T=K M$ with $M=\lambda x y.x y x$. The result satisfies

$$
S\,T\,(K T)\to^* \lambda z.M T,\qquad
M T\to^*\lambda y.M T.
$$

It exposes arbitrarily many leading lambdas, so cannot have a finite normal form by confluence. Applying an arbitrary operand preserves this property, since any desired number of extra lambdas can be exposed in advance. Both L and H therefore preserve it too. Every extension is a miss. This is genuine divergence **under** lambdas.

Let b be the integer formed by prefixing a one to these 18 bits. For each d the entire interval $[b\,2^d-1,(b+1)2^d-2]$ consists of misses. Hence the record stays fixed during $2^d$ consecutive inputs, at least a $1/(b+1)$ fraction of the upper endpoint.

A second example `00011001111111110000111111100000` fails even at weak head. With $A=S M S$, the state reduces to $A(K A)K$. Since $A t\to^*t(S t)t$, six head contractions return exactly to the starting expression. A later one bit can wrap this head loop under lambdas.

## Reproducing the surprising early values

Run `python3 universal492.py`. [The checker](../universal492.py) verifies the 157 bits, the SK compiler on sample terms, the identities above and observations of the actual Church-input term through 254.

To extend the check through 2,097,150 it enumerates words through length 20 in length order, breaking ties lexicographically. Keep only the first word for each β-normal form. A duplicate cannot be the first to set a record, since every extension can be applied to its earlier representative and β-convertibility is a congruence. Use the theoretical tree at address one to build children, but suppress its score. The one exceptional subtree at the 18-bit prefix is discarded by the infinite-lambda proof. All other retained steps normalize within the test budget. A budget failure stops the check.

There are just 2,791 distinct normal forms in this calculation. The first score of two comes from `0001111110000011010`. The finite check and the unbounded theorem play complementary roles. Sampling even two million inputs would give very little reason to suspect what this program can do.
