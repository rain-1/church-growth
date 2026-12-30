# 522. An eraser that switches between towers and divergence

The first [38-bit survivor](../results/round514/after520-38.csv), rank **24667191**, has an exact answer.

~~~text
00010001101001100001100001011101110110
λm.(λa.a a) (m (λa.a (λb.a m a)))
~~~

Supply $M=C_n=\lambda f x.f^{[n]}x$ at no cost. Brackets mean iteration. Use full normal-order β reduction without η. Only a literal $C_k$ in normal form scores k. Let $I x=x$, $K x y=x$ and $H_n(t)=t^{n^t}$.

* At zero the result is I, a miss.
* On every positive even input the computation diverges at **weak head**.
* On every odd input it scores exactly $H_n^{[(3n-1)/2]}(n)$.

In particular, at odd $n\ge3$ the answer lies **strictly between towers of $3n$ and $3n+1$ copies of n**. The first nontrivial score, at three, lies between towers of nine and ten threes. Each odd input sets a new record. The even inputs never finish.

The [automatic prover](../capture522.py) finds both the divergent and numerical branches from syntax. It uses a conservative cutoff. The following calculations sharpen the cutoff, derive the numerical recurrence and compare a whole family of running records.

## The part of the call that survives

Fix positive n. Write

$$
 T x=x M x,\qquad F x=x(K(T x)),\qquad Q_i=\lambda z.F^{[i]}z .
$$

Our answer is $Q_n Q_n$. A positive numeral acting on a constant function gives back that constant. A constant function itself discards the next argument. Thus

$$
 F C_t=K C_{H_n(t)}\quad(t>0),\qquad F(K u)=u .
$$

Indeed $C_t M=C_{n^t}$ and $C_{n^t}C_t=C_{t^{n^t}}$. The second identity holds **without evaluating** $T(K u)$. When $Q_i$ itself becomes the argument to F the constant is opened by the innermost step of the iteration, giving

$$
 F Q_i=F^{[i]}(K(T Q_i))=F^{[i-1]}(Q_i M Q_i).
$$

For odd i, $Q_i M$ is a constant returning $C_{H_n^{[(i+1)/2]}(n)}$. The second $Q_i$ in $Q_i M Q_i$ disappears. At $i=n$ there are $n-1$ remaining steps inside $F Q_n$ and **another** $n-1$ from the outer iteration $Q_n Q_n$. These add $n-1$ applications of $H_n$, proving the score formula.

For even $i\ge2$ put $q=H_n^{[i/2]}(n)$. Now $Q_i M=C_q$. This time the second $Q_i$ survives and its exponent is multiplied by q.

$$
 F Q_i\longrightarrow_\beta^* F^{[i-1]}Q_{i q}.
$$

There is another demanded $F Q_{i q}$ on the right, with a positive even index again. At $n=i=2$ the first return has index 32, since $q=16$. Looking for a repeated concrete state would miss this loop.

**Why erasure cannot rescue the call.** The displayed calculation begins with a genuine head contraction. Subsequent reductions cannot increase a finite remaining weak-head cost by the [head-step lemma](115-spine.md). In addition, $F x$ needs x at the head. Thus if some $F Q_i$ with positive even i reached a weak head, a least such cost would give a still smaller one at $i q$. This proves weak-head divergence for all these calls, hence also for $Q_n Q_n$ at positive even n.

### Bounding the tower

Let $U_1=n$, $U_{j+1}=n^{U_j}$. For $n\ge2$ and $r\ge0$,

$$
 U_{2r+1}\le H_n^{[r]}(n)\le U_{2r+2}/2 .
$$

The base uses $n^n\ge2n$. For the lower bound, $H_n(t)\ge n^{n^t}$ at $t\ge n$, strictly once $t>n$. For the upper bound, given $u\ge2t$ and $t\ge n$,

$$
 n^{n^u}\ge n^{n^{2t}}=(n^{n^t})^{n^t}\ge(2t)^{n^t}\ge2H_n(t).
$$

Apply these to the two adjacent towers. At $r=(3n-1)/2$ this gives the claimed strict bracket.

## One more unused binder can remove every hit

For $d\ge1$ replace the step by $F x=x(K^{[d]}(T x))$. Each extra unused binder costs two bits in BLC. Keep $Q_i=\lambda z.F^{[i]}z$ with this new F. Put $D=d+1$.

**Family theorem.** Zero returns I. Precisely the positive multiples of D diverge at weak head. All other inputs normalize. The numerical hits occur exactly when

$$
 j=\frac{3n-d}{d+1}
$$

is a positive integer. The score then is $H_n^{[j]}(n)$. In particular, when D is divisible by three, the numerical domain is empty.

To prove this, the first identity above now produces d wrappers. Each further application of F peels one wrapper. On multiples $i>0$ of D we have $Q_i M=C_q$ for $q=H_n^{[i/D]}(n)$, and

$$
 F Q_i\longrightarrow_\beta^*F^{[i-d]}Q_{i q}.
$$

There is at least one remaining F and $i q$ is another positive multiple of D, so the same weak-head argument works.

Otherwise write $n=kD+r$ with $1\le r\le d$ and put $u=H_n^{[k+1]}(n)$. Then $Q_n M=K^{[d+1-r]} C_u$, so $T Q_n=K^{[d-r]} C_u$. Expanding both iterations gives

$$
 Q_n Q_n=F^{[2n-1]}\big(K^{[2d-r]} C_u\big).
$$

If $e=2n-1-2d+r$ is negative, at least one wrapper remains, a normalizing miss. Otherwise we get $F^{[e]}C_u$, a hit exactly when D divides e. Its index is $H_n$ iterated $k+1+e/D=(3n-d)/D$ times from n. Conversely, if that last fraction is a positive integer, then $r\ne0$ and $e\ge0$. Indeed $k\ge1$ suffices for the inequality, and at $k=0$ we have $e=3n-2d-1\ge0$. This includes small inputs that stop before d wrappers can be peeled.

### Strict order of the nonempty records

Let $R_d(N)$ be the highest score so far, starting at $-1$. Suppose $d<e$ with $D=d+1$ and $E=e+1$ both coprime to three. Then

$$
 R_d(N)\ge2R_e(N)\qquad(N\ge2DE).
$$

Each program scores on a single residue modulo its period, after the positivity cutoff. The score increases along successive hits. At the stated N the latest hits a and b therefore satisfy $a\ge N-d$, $b\ge N-e$, $a\ge2$ and $b\le2a$. The iteration count at a exceeds that at b by at least

$$
 \frac{3N(E-D)}{DE}-\frac{4d}{D}+\frac eE>1.
$$

Spend one extra iteration to get $H_a(a)\ge 2b$. If $y\ge2x$ with $x\ge1$, then $a^y\ge b^x$ because $a^2\ge b$. Thus $H_a(y)\ge2H_b(x)$, preserving the advantage through every remaining iteration. This proves the running-record inequality even when the most recent hit of the shallower program is older.

## Three nearby programs with a three-step clock

The prover also accepts three more 38-bit programs of the form $Q_n Q_n$. Each row has its own F. At zero all give I. The table gives the complete positive-input results, with $\bot$ denoting divergence at weak head. Write $V_k=C_{n^{n^{2k+1}}}$.

| Rank | F applied to x | $3k$ | $3k+1$ | $3k+2$ |
|---:|---|---|---|---|
| 24668049 | $x M(K(M x))$ | $\bot$ | $V_k$ | $K^{[2]} V_k$ |
| 24668598 | $x(K^{[2]}M)(K x)$ | M | $K F$ at one, otherwise $\bot$ | $K M$ |
| 24668623 | $M x I(K x)$ | $\bot$ | I | $C_0$ |

~~~text
24668049  00010001101001100001011011000011110110
24668598  00010001101001100001011000001111000110
24668623  00010001101001100001010111010001000110
~~~

For all three, $F(K^{[2]}u)=u$ and $F(K Q_i)=Q_i(K^{[2]}Q_i)=F^{[i-1]}Q_i$. Each F needs its argument at the head. In the last row, this uses positivity of M, since $M x I$ exposes $x^{[n]} I$.

Consequently, suppose an index set $J\subseteq\{3,4,\ldots\}$ has $F Q_i\to^* K Q_j$ with $j\in J$ whenever $i\in J$. Then $F^{[2]}Q_i$ reaches $F^{[j-1]}Q_j$ by contracting the outer F first and reducing all copies of the inner call. This contains at least two demanded F calls, so the least weak-head cost argument gives divergence for all these indices.

**24668049.** Write $E(t)=t^n$. The rotation is $C_t\to K C_{E(t)}\to K^{[2]} C_{E(t)}\to C_{E(t)}$. Also $F Q_i=(Q_i M)(K Q_{ni})$. If i is a positive multiple of three the prefix $Q_i M$ is numerical, returning $K Q_{ni}$ on that operand. Use the preceding argument with J the positive multiples of three. At $n=3k+1$ or $3k+2$, the prefix $Q_n M$ is respectively one or two wrappers around $C_{E^{[k+1]}(n)}$. The supplied operand discards one wrapper. Rotate through the remaining $n-1$ steps to get the first row.

**24668598.** The rotation is $M\to K M\to K^{[2]}M\to M$. Now $F Q_i=(Q_i(K^{[2]}M))(K Q_i)$. At residues $0,1,2$ modulo three this gives $K M,K Q_i,M$ respectively. Use $J=\{4,7,10,\ldots\}$ for the returning case. At one the answer stops at $K Q_1=K F$. In the two escaping cases the remaining $n-1$ steps give the displayed results.

**24668623.** The rotation is $I\to K I\to K^{[2]}I\to I$. Now $F Q_i=(Q_{ni} I)(K Q_i)$. At positive multiples of three this returns $K Q_i$, giving divergence as before. Otherwise, taking $i=n$ gives $ni\equiv1\bmod3$, and $F Q_n=I$. Rotate another $n-1$ times. Here $K I=C_0$ really does score zero.

## Automatic discovery

The proof task is to put a **computable upper bound** on the running record. It is enough to partition the tail into decidable residue classes and prove a different bound on each. Earlier scores are absorbed in one constant. We do not have to decide which exceptional inputs normalize.

### Numerical arithmetic inside a grammar

Fix a modulus m and a remainder for the input n. The [search](../capture522.py) uses the following abstract values. A class contains terms with a forward β reduction to a representative.

* $N_r$ is a numeral of index at least 12 congruent to r modulo m.
* $P_r(V)$ is a power $\lambda z.v^{[p]}z$ with $v\in V$ and exponent p obeying the same lower bound and residue condition.
* $K(V)$ is a constant abstraction with body in V independent of its own argument. I is a separate class. An ordinary closure records literal lambda code and classes for its captured variables. Only unused variables may be forgotten. U allows any term.

An abstraction with an unused argument can be analyzed **under** its binder. Read its body in the old environment with a dummy argument. This produces the class V to store in $K(V)$, including any calculations that the constant captures. A divergent body still gives a lambda. This distinction matters when such a closure flows through a numerical iteration.

A numeral applied to a numeral uses $C_p C_q=C_{q^p}$. For every possible base b modulo m check

$$
 b^{12}\equiv b^{12+m}\pmod m.
$$

Multiplying both sides by b repeatedly proves periodicity at every exponent from 12 on. We can now compute the output residue from the two input residues, including on bases sharing factors with m. This explains the choice of six rather than three to track a three-step loop. Modulo three the powers of two still depend on parity. Applying a numeral to a power multiplies their counts. Acting on I or a constant gives the same function. Other arguments produce powers.

To apply $P_r(V)$ to a seed, simulate V on successive argument classes. If the class at j repeats after p steps with $j+p\le12$ and $p\mid m$, choose the class at $j+((r-j)\bmod p)$. Every edge in this orbit holds on its entire class. The unbounded iteration is justified by ordinary induction even if new values are manufactured every time. When the orbit test fails, take U as the result before the last three updates and try those updates explicitly.

### Which recursive calls survive?

Use the [demand argument of 517](517-demand.md) at delay zero. When an active application of a lambda or power repeats, propose its pair of operator and argument classes as a target. Both classes must be free of hypotheses and rigid observation symbols, including inside captured environments. During replay interpret B relative to the proposed set as **having a forward reduct to some target with an arbitrary suffix of arguments**. U is permitted in a target, so the proof must work even when that operand is completely unknown.

A direct target gives B. Further application of B gives B. But $K(B)$ is still a constant function. In particular $K(M)\,B$ returns M, while $K(B)\,M$ returns B. This is how a repeated call under an unused argument avoids being mistaken for a forced loop.

For each proposed pair, expand the operator once at the root, disabling the direct target rule for that call. Require the result to be B. Discard failed pairs, clear prior results and repeat until the set is closed. An unvalidated repeated call during replay gives U. With the final set, clear results again and reanalyze the source. When discovery introduced no targets we can use its ordinary finite computation directly.

All noncyclic rules preserve the indicated classes by substitution and forward reduction. In particular $K(V)$ can be built by reducing under the abstraction before exposing any application. For fixed targets the B rules are also valid by definition. Every verified pair therefore reduces to a new target at the head, spending a genuine head contraction after exposing its operator. The same holds with extra operands. A least finite weak-head cost among these spines is impossible. This justifies B as a weak-head divergence proof in the final evaluation, even with erasers present.

### Reading a certificate

One branch runs on each parity. Within a branch try moduli 2, 6, 4, 12, 8, 20 and 42 in order, requiring a proof for **every** residue of the given parity. The two sides can succeed with different moduli. A label such as `6DKN-6NDK` lists the outcomes in residue order $0,2,4$ then $1,3,5$. Original and β-simplified terms are both eligible. The default budget is 1,200 read or application calls per trial.

* **N** gives a numeral. Compute its index by full normalization. **D** gives weak-head divergence. **K** means I or a constant, allowing at most a zero score.
* **S** rules out all numerals by supplying fresh f and x. A literal score k would imply the normal form $f^{[k]}x$. Keep the tail of every unary f application and reject a rigid head with wrong arity. After stripping any unary chain, a known lambda, bare f, a wrong arity or B suffices to rule out a hit. An unknown tail or x gives no proof by this test.
* **P** uses up to three further copies of M. Every positive numeral of index k would become one of index $n^k\ge k$ at each probe. A numerical result thus bounds k. A constant, I or divergence rules out positive scores.
* **A** and **B0** through **B2** record fallback to [516](516-alternate.md) or [517](517-demand.md) on that parity only. The former uses its ordinary single-parity search without the optional replacement clock, so 16 is enough. Thus every label gives a bound from 16, and labels using only the new search work from 12. Exhaustion supplies no proof.

Rank 24667191 gets `2D-2N`. A useful control is `baseline=True`, combining the two old single-parity searches without the new rules. The same program gets `B0-A` there. Each method supplied the missing half of the other's proof. Neither alone could accept the source under its two-parity policy.

## Reproduction and reach

Run `python3 -B capture522.py 38 39 40 41` and `python3 -B -m unittest test_capture522`. The columns count how many of the full method's successes remain with one restriction at a time. These are standalone results on the 5,089 survivors of report 520. They can overlap other methods.

| Bits | Full | Old methods combined by parity | Restrict new rules to parity | No early constant analysis | Without old fallbacks |
|---:|---:|---:|---:|---:|---:|
| 38 | 16 | 1 | 1 | 15 | 16 |
| 39 | 52 | 4 | 17 | 49 | 52 |
| 40 | 189 | 16 | 59 | 180 | 185 |
| 41 | 418 | 30 | 136 | 391 | 404 |
| Total | **675** | 51 | 213 | 635 | 657 |

**275 programs have infinitely many positive hits and infinitely many weak-head divergences.** The certificate contains both N and D, each on at least one infinite arithmetic progression. For 110 of these the letters N and D alone cover every residue. Thus at every input from 12 on we know exactly whether a literal numeral appears or weak-head reduction runs forever. Other mixtures may leave the precise outcome of some residues open.

| Bits | Both N and D | Both and no other outcomes | Only N | Only D |
|---:|---:|---:|---:|---:|
| 38 | 7 | 1 | 0 | 0 |
| 39 | 20 | 8 | 4 | 0 |
| 40 | 85 | 36 | 7 | 7 |
| 41 | 163 | 65 | 30 | 8 |
| Total | **275** | **110** | **41** | **15** |

The largest difference came from letting each clock carry its own residue. Restricting the new solver to parity loses **462** successes. Disabling early analysis of captured constants loses 40. The [tests](../test_capture522.py) check finite β identities, the first exponent jump from 2 to 32, residue arithmetic, discarded and demanded loops, exceptions among the four sources, abstention on the 93-bit universal witness and bounded observations on programs through 19 bits. The mathematical arguments go beyond the finite checks. No Lean certificate is claimed.
