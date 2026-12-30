# 527. Exactly three failures, then termination forever

38-bit rank **24669293** has a finite gap in its normalization domain that is easy to underestimate by sampling.

~~~text
00010001101001100001010111010000011010
λm.(λa.a a) (m (λa.m a (λb c.b) a))
~~~

**The program diverges at weak head exactly at inputs 4, 12 and 28. It has a full normal form everywhere else.** None of the normal forms is a Church numeral. This is a question about normalization as distinct from the numerical scoring domain, which is empty.

Use full normal-order β reduction without η. Write $M=C_n=\lambda f x.f^{[n]}x$, $K a b=a$, $I a=a$ and $D a=a a$. The input M is free. Only a literal $C_j$ scores j. Square brackets count iterations. Set $[G]_i=\lambda z.G^{[i]}z$.

## How an unused argument makes a finite set of holes

Use two parameters $k,s\ge1$. With $p=n^s$ and $r=n^k$ put

$$
 F x=x^{[p]} K\,x,\qquad Q=[F]_r,\qquad \text{answer}=Q Q .
$$

Here the last x is a separate operand. In BLC we construct $x^{[p]}$ by applying M to x, then applying M to the result, s times in total. Apply M similarly k times to F to build Q. The given source has $s=k=1$. At zero the result is I. At one the result is $K Q$.

For positive inputs let $B_d=K^{[d]}K$. Since a positive power of a constant function fixes it, one F step acts on the subscript by

$$
 0\mapsto p-1,\qquad 1\mapsto2,\qquad d\mapsto d-2\quad(d\ge2).
$$

For instance $F B_1=K B_1=B_2$. Starting at 0 we have a cycle, of length

$$
 L(p)=\begin{cases}
 (p+1)/2 & p\text{ odd},\\
 p/2+2 & p\text{ even}.
 \end{cases}
$$

In the odd case descend from $p-1$ by twos to zero. In the even case descend to one and pass through two on the way back. Now

$$
 F Q=(F^{[rp]}K)Q=B_d Q .
$$

If $d>0$, the final Q is discarded. The result is $B_{d-1}$, and the remaining $r-1$ steps never leave the cycle's alphabet. If $d=0$, the result is $K Q$. With at least one step remaining this is fatal, because

$$
 F(K Q)\longrightarrow^* Q(K Q)\longrightarrow^* F^{[r]}(K Q).
$$

The first contraction is at the head. All subsequent reductions cannot increase a finite remaining weak-head cost by [115](115-spine.md). Every outer F forces its operand, since $p>0$. Hence a finite cost would strictly exceed itself. For $n>1$ the divergence criterion is therefore **exactly** $L(p)\mid rp$. All escaping outputs are normalizing misses. At one Q normalizes since F acts neutrally on a fresh variable.

For the original program the odd period is coprime to n and exceeds one for odd $n>1$. At even n we need

$$
 (n+4)\mid 2n^2\quad\Longleftrightarrow\quad(n+4)\mid32 .
$$

This gives 4, 12 and 28 and proves there is no fourth failure.

## Two extra failures for four extra bits

For the general program the positive odd case is still impossible, since $(p+1)/2$ is coprime to n. For even n the criterion is $n^s+4\mid 2n^{k+s}$. Any odd prime divisor of the left side would divide n and therefore also 4. Hence $n^s+4$ must be a power of two.

| Inner repetitions s | Exact divergence inputs |
|---:|---|
| 1 | $2^h-4$ for $3\le h\le2k+3$ |
| 2 | 2 only |
| 3 or more | none |

For $s=1$, every positive candidate $n=2^h-4$ has exactly two factors of two. Thus $2n^{k+1}$ contains exactly $2k+3$ factors of two. For $s\ge3$, $n^s+4$ is 4 modulo 8 and bigger than 4. This also covers $s=2$ if four divides n. In the remaining case $n=2u$ for odd u. Then $4(u^2+1)$ has exactly three factors of two, forcing $u=1$, and the divisibility holds.

Each new outer M application costs four BLC bits, two for application and two for the nearest variable. So the first row gives **$2k+1$ isolated failures in $38+4(k-1)$ bits**, with last failure $2^{2k+3}-4$. At 42 bits this family already fails at 4, 12, 28, 60 and 124. This is a constructed example, independent of any exhaustive 42-bit enumeration. The [exact recognizer](../slot527.py) distinguishes no failures from an unknown source.

## A general decision rule for the copied argument

The [broader automatic proof](../square526.py) allows the copy of x to occur at an arbitrary slot. Use the [pure trees L of 511](511-clearing.md), comprising positive numerals, constant wrappers and forwarding frames $\lambda z.z\,u_1\ldots u_j$ with pure children, including I. These are normalizable and closed under application and composition powers. In a word of such trees, consuming a frame exposes smaller children. Consuming a numeral repeats a frame list without increasing its height. The vector counting entries by decreasing height decreases lexicographically.

Take steps

$$
 F x=(x^{[p]}t_1)t_2\ldots t_m,\qquad p,m\ge1 .
$$

All slots contain closed L terms independent of x, except possibly **one** slot j containing x or $[x]_v$ for a positive v. The counters may depend on the input. H consists of L and arbitrary $K^{[d]}[F]_i$ for these steps with $i>0$ and $d\ge0$. Every H representative normalizes. In particular F sends a neutral normal form to a normalizable neutral term with the same head. H is closed under positive composition powers. Steps preserve L by construction.

**Theorem.** Application of two H representatives can be evaluated effectively back into H with permission to replace closed weak-head divergers by I. The [discarded computation argument](526-square.md) proves that such replacements preserve any existing normal form in any context. Thus this weaker evaluation suffices for a computable bound on all numerical hits.

An H operator acting on L stays in H. A bare step power preserves L and a wrapper peels. An L operator acting on H also stays in H. In particular a frame supplies a list of pure arguments to the H member. These facts cover everything except a bare step power acting on $x=K^{[d]}[G]_i$. It suffices to do one step F on x.

* Without a special slot, all arguments are pure. With $d>0$ the p copies in the first block act like a single constant. With $d=0$ and a pure first operand, the whole block acts on L and stays in L.
* If $d\ge j$, the wrappers discard the copy. If $d<j-1$, a pure argument reaches $[G]_i$ first. The prefix is then in L. The copy is in H, and all later operands are pure, so evaluation stays in H.
* Exactly when $d=j-1$, the copy reaches the exposed operator. For $d>0$ the copy reduces to x even if powered, yielding $G^{[i]}x$ before the pure suffix. For $d=0$ the copy comes first and the result before the suffix is $G^{[pi]}[G]_{iv}$, taking $v=1$ for an unpowered copy.

The last case has reduced the problem to G acting on a wrapped power of **itself**, at the same depth d. If G has no matching slot, the first two cases compute one step. Subsequent iterations may revisit the same question at another depth, but there are finitely many pending iterations. If G does match, the very next demanded call has the same depth and step G again, with positive exponent possibly changed. Every such call spends a head contraction and needs the inner call before any suffix can rescue it. The least-cost argument above proves weak-head divergence for all matching exponents. This gives a terminating algorithm for one G step on its own powers. It also covers mixed steps by reducing a collision once to that algorithm.

The solver uses the same invariant search, probes and cutoffs as [526](526-square.md), with this grammar selected separately. It never assumes arbitrary products between the two different enlarged classes. Multiple copied slots are outside this rule. The only general conclusion is a computable record bound. The exact finite-failure recognizer is a further refinement.

## Three permutations at 38 bits

Consider three more instances of $Q Q$ with $Q=[F]_n$. The answers at zero are I. In the following rows $h=n^{n^n}$.

| Rank | BLC | F applied to x | Positive tail answer |
|---:|---|---|---|
| 24668424 | `00010001101001100001010110110100000110` | $x M x K$ | $K^{[h-6n+5]} M$ for $n\ge2$ |
| 24669290 | `00010001101001100001010110110000011010` | $x M K x$ | $K^{[n^n-6n+4]} M$ for $n\ge3$ |
| 24669349 | `00010001101001100001010110000011011010` | $x K M x$ | $K^{[2]}M$, $K M$, $[F]_{n^{n+1}}$ at residues $0,1,2$ modulo three for $n\ge5$ |

All three normalize everywhere and never score. In the first row $F M=P_h$ with $P_t z=K^{[t]}z$, and $F P_h=K^{[h-2]}M$. In the second $F M=K^{[n^n]}M$. Each further F strips three wrappers while at least three remain. The first call $F Q$ begins by computing $Q M$ and then strips two wrappers. The other $n-1$ calls strip three apiece. The displayed heights are positive in the indicated ranges. At one both rows give F. At two the second gives $K^{[2]}[F]_4$ since $Q M=K M$, $F Q=[F]_4$ and $[F]_4 M=M$.

For the last row, $F K=K K$, $F(K K)=M$. On $K^{[d]}M$ a zero height becomes $n-1$, heights one and two are fixed, and larger heights decrease by three. To evaluate $F [F]_i$ begin with $[F]_i K$, then append M and $[F]_i$. For $n\equiv0,2\bmod3$ and $n\ge5$, the initial i of n already suffices to reach fixed height two or one respectively. Height two gives M, followed by enough steps to reach height two again. Height one gives $[F]_{ni}$, so n calls starting at $i=n$ yield $[F]_{n^{n+1}}$.

When $n=3u+1$, heights from M cycle with period $u+1$. The first $[F]_n K$ takes $n-2=3(u+1)-4$ steps from M. For $u\ge4$ this gives height twelve, reduced to ten by the two operands and then to one by the remaining calls. At seven the initial height is three. At ten it is zero, producing $[F]_{10\cdot10^{10}}$ whose index is divisible by four. This time the height is six, giving four and then one. At inputs one through four the answers are $K F,[F]_{16},K^{[2]}M,[F]_{4^{17}}$. At four every index encountered is even and the height stays zero at each lookup, so each call multiplies the index by $4^4$. All these step powers have a single binder with neutral body.

## Reproduction

Run `python3 -B slot527.py` for the finite-failure recognizer, `python3 -B -m unittest test_square526` for the [checks](../test_square526.py), and `python3 -B round521.py -j 4` for the generic search. The latter accepts **18, 12, 31 and 107** sources at sizes 38–41, including 37 missed by every other method in [521](521-erasure.md). The tests compare exact reductions on small inputs, compute the wrapper cycle independently through 500 and check divisibility for twenty pairs of parameters through 4,096. The all-input proofs are mathematical and have no Lean certificates here.
