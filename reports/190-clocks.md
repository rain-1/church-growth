# Two clocks and a three-cycle at seven

The [39-bit frontier](../results/ordinal40.csv) contains two programs for which [the height calculation](170-blocks.md) supplies a growth ceiling conditional on numericality. Here is a positive proof for 364 and a finite refutation for 212. Use full β-normalization without η and require a literal $C_k=\lambda f x.f^k x$ at every input $M=C_n$, starting at zero. Write $D x=x x$ and use square brackets for composition powers.

## Case 364 always returns a numeral

Put $F a b=a b(b(a b a))$, $X_0=M,\ X_{i+1}=F X_i$. The program is $D F$.

$$
\begin{aligned}
X_1 b &= b^{[2n+1]}M,\\
D F M &= X_1(M X_{2n+1})=X_{2n+1}^{[n(2n+1)]}M.
\end{aligned}
$$

The first line uses $M b=b^{[n]}$ and the second uses $X_1 F=X_{2n+1}$. These identities hold at zero as well, returning $C_0$. At one, $M=C_1$ acts as the identity on the abstractions here by β reduction. Then $X_1 M=M,\ X_1 X_1=M$, and direct substitution gives $X_2 M=X_1,\ X_2 X_1=M$. Thus

$$ X_3 M=X_1(M(X_1 X_2))=X_1(X_2^{[3]}M)=M. $$

For $n\ge2$ write N for any numeral of index at least two. A block is a numeral at height zero or $X_i^{[p]}$ at height $i\ge1$ with $p\ge1$. Call an odd-height power with **at least two** copies P, and put $S=N\cup P$, now reading N as a class. A single odd operator need not have the same behavior as its second iterate.

We prove simultaneously that application stays within the maximum height and these four rules hold.

1. A numeral on the left preserves numericality or multiplies a positive-height exponent.
2. A positive-height operator on any block gives a strictly lower block in S, where lower means below the maximum of the two heights.
3. $X_i N$ is in N at odd i and in P at positive even i.
4. Any P on any block gives N. Any positive-height operator on P also gives N.

Rule 1 is arithmetic. Induct on the maximum height H. First handle $X_H$ on lower operands. At $H=1$ the first clock identity proves the claims. Otherwise put $a=X_{H-1}$, $d=a b$. Then

$$ X_H b=d(b(d a)). $$

All operations here are among lower blocks and $d\in S$. For numerical b and odd $H-1$, d is numerical, so the result is a power of a with at least two copies, hence P. For numerical b and positive even $H-1$, d is P and $d a$ is numerical, so the result is numerical. For positive-height b, $b(d a)$ belongs to S and d preserves S. If b is P, then d is numerical and $b(d a)$ is numerical as required.

This proves the claims for one copy on lower inputs, hence also for the positive powers on lower inputs. In particular at odd H two copies always reach N. The first gives either N or P and the second sends both to N. Later copies preserve N.

It remains to act on a height-H operand b. Work in increasing order of the left height $i=1,\ldots,H$. At one use $X_1 b=b^{[2n+1]}M$. Each copy of b is acting on a lower operand by the preceding paragraph. In particular the result is numerical if b is P. At $i>1$ take $a=X_{i-1}$ and $d=a b$ again. By the preceding column d is lower and belongs to S. Thus $d a$ is lower and b on this lower input gives a lower member of S. Applying d preserves S. When b is P both d and $b(d a)$ are numerical. This gives one copy, and further copies on the lower result again follow from the known rules. The two inductions are complete.

The outer clock selected odd height $2n+1$. Any number of applications of this operator to M preserves N by rule 3. There is no need to evaluate the exponents hidden inside the blocks.

## Case 212 fails on input seven

Set $Y_0=M,\ Y_{i+1}b=b(b M Y_i)$. The answer is $Y_n^{[n]}M$. As in [note 170](170-blocks.md), each operator body passes the height descent test. At positive height any power has a single leading binder followed by the bound variable with a nonempty argument list. Indeed one copy applied to a fresh letter has that head, and another copy merely appends arguments to it. Confluence excludes equality to a literal numeral even if some arguments have not been normalized.

For the counterexample set $n=7$. Represent a numerical block by $(0,k)$ where k is its index. Represent $Y_i^{[k]}$ by $(i,k)$ for positive i. Keep $k<60$ exact. For $k\ge60$ retain $60+(k\bmod60)$. The [replay](../strict39.py) gives the following successive states under $Y_7$.

| Copies | Height | Encoded index or power |
|---:|---:|---:|
| 0 | 0 | 7 |
| 1 | 6 | 61 |
| 2 | 5 | 61 |
| 3 | 0 | 67 |
| 4 | 6 | 61 |
| 5 | 5 | 61 |
| 6 | 0 | 67 |
| 7 | 6 | 61 |

Here 61 denotes a potentially enormous exponent congruent to one. The final **height six** is the refutation. Equal encoded states need not be equal lambda terms.

### Why the replay works

The same algorithm applies to any marked descending body in the predecessor, argument and numerical parameter, built by application, with the argument at the head and a nonempty list of operands. The initial and final numerical seeds may also be application trees of the parameter. For this test both clocks are the input, fixed to seven.

* A left numeral of index k on a numeral of index p gives $p^k$. On a positive power it multiplies the exponent by k. Multiplication respects the threshold and residue. For exponentiation modulo 60 use factors 4, 3 and 5. Unit periods divide 2, 2 and 4 respectively, while a nonunit on these prime powers gives zero after at most two copies. The threshold is detected exactly since all numerical indices are at least two. This justifies computing with the encoded representatives.
* A positive-height power is executed by evaluating the single-step body on the current block, previous block and M. On a small exact count the evaluator can finish directly. Otherwise when a state repeats at positions a and $a+p$, it may skip a large number of copies only if $a\le60$ and p divides 60. Then every represented count k selects the same stored state at $a+((k-a)\bmod p)$. Every body invocation has transferred an entire abstract class into its successor, so no equality of concrete exponents is needed.
* If the calculation cannot justify a cycle within the implementation budget, it declines. No judgment is obtained from failure of this search. Only a **positive** final height licenses the negative verdict, under the rigid-head syntax requirement.

The two-clock proof is mathematical. The second proof combines the general simulation argument with the finite check below. The tests verify the trace, a numerical control and rejections of unsupported body shapes.

```sh
python3 -m unittest test_strict39
```
