# 439. From five iterates to 33,554,432

**The entire rigid base demand $p(N)$ of wrapper 136 has a full β-normal form.** The proof works at every even height $m\ge4$. At the actual height 24, [the previous proof](437-diagonal.md) reached five outer iterations. The new one reaches all $2^{25}$, each with a nested typing problem involving $2^{24}$ applications. [440](440-guard.md) uses it to prove the first nested case. The wrapper itself remains open.

~~~text
0100011010000110011001100000000111001111001111010
(λu.u u) (λx.x (x (x B)))
B a b c = b (a (a c))
~~~

We ask for existence of a full β-normal form without η. Weak-head termination is known by [427](427-composition.md). The names below correspond to [the entrance calculation](431-combs.md).

## The family

Write $m=2h+2$ with $h\ge1$, $K=2^m$, $d=2K$. Write $g^{[j]}x$ for j applications of g to x. Put $D(g)=B\,g$, and abbreviate composition on the right with m copies of B by $C(v)$, so $C(v)x=v(D^m x)$. In the word of 431 it is implemented by applying $D(B)$ to v exactly $m/2$ times. In particular this notation for $C(v)$ means $v\circ B^{[m]}$.

$$
\begin{aligned}
 f&=C(v), & X&=C(D(f)),\\
 T&=C(D^{m+1}(X)), & Y&=C(D(T)),\\
 x_0&=N, & x_{i+1}&=Y x_i,\qquad p(v)=D^{m+1}(Y).
\end{aligned}
$$

The hidden parameter v of X, T and Y stays fixed throughout the iteration. The seed N is any rigid head with normalizable arguments. We prove that $x_d$ and $p(v)$ normalize whenever v is rigid, independently of N. The proof uses a property of f that can also hold for nonrigid v.

## Where the freedom comes from

As in [432](432-semantic.md), work with open terms modulo β-conversion. R is the set of terms with rigid-headed normal form, meaning a free head variable with zero or more arguments and no leading lambda. H is the set of normalizers. A carrier is any set between R and H. Write $s\to t$ for the functions that send every argument in s into t. This is again a carrier. Appending a normalizable operand preserves rigidity. For the upper inclusion test on a fresh variable. If that application normalizes, the original function normalizes, since the argument either extends a rigid spine or opens a binder by renaming it.

Let $E(s)=s\to s$ and let $V=\bigcup_s E(s)$ over **all** carriers. It is itself a carrier. A member can have a private carrier that no other member has to preserve. Require

$$
 \operatorname{Good}(v)\qquad\Longleftrightarrow\qquad C(v)\in V\to R.
$$

Every rigid v qualifies. If g preserves s then $D(g)$ preserves $s\to t$ for every t, since $D(g)u z=u(g(gz))$. So all $D^j(g)$ belong to V, and $v(D^m g)$ is rigid.

Use the types of [436](436-ladder.md), with an explicit choice of fixed points. Let $F(s)=s\to R$, $P(s)=F^{m-2}(s)$, $Q(s)=s\to L$. Choose the least fixed point for each of the following equations, in order.

$$
 L=(L\to H)\to R,\quad A=L\to H,\qquad
 S_O=Q(P(S_O\to R)).
$$

Both maps are monotone by even domain reversal. Intersect all carriers s with $f(s)\subseteq s$. By monotonicity their intersection I satisfies $f(I)\subseteq I$, making $f(I)$ one of those carriers, hence equality. Also $L\subseteq F^2(L)$ since $F(L)\subseteq A$. It follows that $L\subseteq P(A\to R)$, so A is pre-fixed for the second equation and $S_O\subseteq A$.

Indices are finite lists of indices. O is empty. Define

$$
 U_O=P(S_O\to R),\qquad U_{v::a}=P(S_a\to S_v),\qquad S_s=Q(U_s).
$$

Here v in a list denotes an index. Every $S_s\subseteq S_O$ by induction, since $S_a\subseteq S_O$ implies $S_O\to R\subseteq S_a\to S_v$. Also $L\subseteq U_s\subseteq V$. The lower bound follows from $S_a\subseteq A$ and even lifting of L, and the upper bound holds because every $U_s$ has the form $J\to R$, hence preserves J. Compare indices by

$$
 s\preceq O,\qquad u::s\preceq v::t
 \quad\Longleftrightarrow\quad v\preceq u\ \text{and}\ s\preceq t.
$$

Thus the left list must be at least as long, and its matched entries must be **above** their partners. Two domain reversals on the tail and one on the entry give $s\preceq t\Rightarrow S_s\subseteq S_t$.

**Reset lemma.** For any a and b, X sends $S_a$ into $S_b$. More generally it sends $Q(s)$ to $Q(t)$ whenever $L\subseteq s$ and $t\subseteq V$.

Indeed $x\in Q(s)$ preserves L. So $D(x)$ preserves A, $D^2(x)$ preserves L, and $D^{m-1}(x)$ preserves A. Take $y\in t$ and $z\in A$. Then

$$
 X\,x\,y\,z = f(f y)\big((D^{m-1}x)^{[2]}z\big)\in R.
$$

Both applications of f give rigids by Good and $R\subseteq V$. The operand belongs to A. This proves $X x y\in L$ and the lemma. The crucial point is that the proof uses **different facts about the two indices**. Nothing requires them to agree.

## Transport with a free parameter

Write $(a,b)$ for the judgment $S_a\to S_b$. For positive j the equation

$$
 (D g)^{[j]}u\,z=u(g^{[2j]}z)
$$

holds by induction. Precomposition reverses an arrow domain. Pair the reversals to see that if $g^{[4^h j]}$ sends s to t, then $(D^{2h}g)^{[j]}$ sends $P(s)$ to $P(t)$. With one more box, if $g^{[2\cdot4^h j]}$ sends s to t, then $(D^{2h+1}g)^{[j]}$ sends $P(t\to u)$ to $P(s\to u)$ for any u.

Suppose y has judgment $(a,b)$ with $b\preceq a$. Suppose $x^{[K]}$ sends every member of $(O,r)$ into $(e,w)$. Then

$$
 \boxed{Y\,x\,y\ \in\ (w::e,\ r::O::b).}
$$

The input r to the previous level is free of a and b. To see the effect of this, first expand

$$
 T\,y\,u\,z=u\big((D^{m-1}X)^{[4]}((D^{m-1}y)^{[2]}z)\big).
$$

Both y and X preserve $S_b$, so the argument to u stays in $P(S_b\to S_O)=U_{O::b}$ if z starts there. Hence $T y$ preserves $S_{O::b}$. Next expand

$$
 Y\,x\,y\,z\,q =
 z\big((D^{m-2}x)^{[4]}((D^{m-1}X)^{[4]}((D^{m-1}(T y))^{[2]}q))\big).
$$

Follow q from the inside out.

| Operation | Carrier after the operation | Why |
|---|---|---|
| Start | $P(S_{O::b}\to S_r)$ | This is $U_{r::O::b}$ |
| Two lifted copies of $T y$ | Same | Precompose by $(T y)^{[K]}$ |
| Four lifted copies of X | $P(S_O\to S_r)$ | Reset $X^{[2K]}$ sends $S_O$ into $S_{O::b}$ |
| Four lifted copies of x | $P(S_e\to S_w)$ | Even lift of the given K-fold run |

Now $z\in S_{w::e}$ returns L. At the very first level, x is rigid. Its K-fold run can instead target $S_O\to R$, giving $Y\,x_0\,y\in(O,O::O::b)$ with $r=O$. This is where the padding in the definition of $S_O$ is used.

## A schedule made of finite trees

Let $P_n(t)$ denote a list of length n alternating $t,O,t,O,\ldots$ starting with t. Subtraction on natural numbers stops at zero. Define

$$
 F(0,b)=O,\qquad F(a,b)=P_a(F(b,a-4))\quad(a>0).
$$

Here F with two arguments constructs indices. The sum of the two arguments strictly decreases. By induction on that sum for the two trees together,

$$
 c\le a,\ b\le e\quad\Longrightarrow\quad F(a,b)\preceq F(c,e).
$$

Swapping arguments exactly compensates for reversing the entry comparison. Now put

$$
\begin{aligned}
 r_i&=F(i-3,d),& w_i&=P_d(r_{i-1}),\\
 e_i&=[w_{i-1},w_{i-2},\ldots,w_1],&
 b_{i,j}&=[r_{i-1},O]^j\mathbin{+\!\!+}r_i .
\end{aligned}
$$

Here $e_1=O$, powers of a list concatenate copies, and $+\!\!+$ is concatenation. The claim is

$$
 x_i^{[K]}\colon (O,r_i)\longrightarrow(e_i,w_i)
 \qquad(1\le i\le d+3).
$$

At each of the K applications, the preceding level supplies the inner K-fold run. The first step changes the domain from O to $e_i$. Every step prefixes $r_{i-1},O$ to the result index. This gives $(e_i,b_{i,j})$ after j positive steps. At the end, dropping the tail $r_i$ gives $b_{i,K}\preceq w_i$. All that remains is to license reuse by proving $b_{i,j}\preceq e_i$ for positive j.

1. For $q\le d+3$ and $p\le d+4$, $w_p\preceq r_q$. There is enough length. The alternating entry $F(d,q-7)$ of a nonempty $r_q$ is below $r_{p-1}=F(p-4,d)$ by the tree comparison.
2. The first pair in $b_{i,j}$ therefore dominates the first two matched entries of $e_i$. Later pairs work the same way.
3. When we reach the tail $r_i$, at most $i-3$ entries remain to match. For every remaining $w_p$ we have $p\le i-3$. Hence $w_p\preceq F(d,i-7)$, since the required entry comparison is $F(i-7,d-4)\preceq F(p-4,d)$. The inequality $p-4\le i-7$ explains the four in the recursion. The O entries of $r_i$ dominate every partner.

This completes the induction. In particular a fresh rigid can be used as the input to one last application of $x_d$, using the batch for $x_{d-1}$. The result belongs to an arrow carrier and normalizes. The fresh-variable test proves $x_d$ normalizes. Thus $Y^{[2K]}$ sends R to H. Lifting through $m+1$ boxes shows $p(v)$ sends $F^{m+1}(H)$ to $F^{m+1}(R)$, so it too normalizes.

## Discovery and checks

[The search](../reset49.py) tries offsets 0 through 7 in $r_i$ and decreases 1 through 8 in the recursion. It checks every intermediate inclusion directly with shared finite trees. On abstract batch sizes 2, 4 and 8, eight of 64 templates survived, precisely offsets 2 and 3 paired with decreases 1 through 4. We took 3 and 4. At K equal to 16 and 64 the checker visits 560 and 8,384 positive intermediate judgments. A negative control asks this schedule for two extra levels. At K equal to 2, 4, 8 and 16 the first failure is $i=2K+5,j=1$. These are bounded observations about a search template.

[ForestReset](../Church/ForestReset.lean) checks the general combinatorics and derives the iteration theorem from transport. [ForestSem](../Church/ForestSem.lean) proves transport. [ForestAlgebra](../Church/ForestAlgebra.lean) builds the carriers and derives the identities from the term laws. See [440](440-guard.md) for the exact formal boundary and the next proof.

~~~sh
python3 -BO reset49.py
python3 -BO -m unittest test_reset49 test_ladder49 test_semantic
lake build Church.ForestAlgebra
~~~

The large instance uses the theorem with natural-number parameters. No test creates a list of 33,554,432 entries or evaluates that many beta steps. This establishes existence, with no numerical estimate for the normal form.
