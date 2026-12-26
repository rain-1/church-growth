# A finite test for an unbounded square of applications

At [41-bit rank 157839678](../results/race41.csv), swapping two arguments inside a self-application produces a family of application tables. Even inputs require a table on two unbounded heights. Odd inputs follow a three-cycle.

```text
00010001101000010110110000101110100110110
T a b = a b (b a)
F b   = b M (T b)
answer on M = F F
```

**Claim.** With $M=C_m=\lambda f x.f^m x$ for every $m\ge0$, the full β-normal form is a literal Church numeral, without η. Only m at least two enters the proof below. Zero and one return zero and one by the direct [replay](../mutual41.py).

Write brackets for composition powers. We have

$$
F F=(T M)^{[m^m]}(T F),\qquad (T C_u)b=b^{[u+1]} C_u.
$$

Put $Y=T F$. We will prove that Y sends every numeral $N=C_u$ of the input parity with $u\ge2$ to another such numeral. Thus $(T M)Y=Y^{[m+1]}M$ is numerical, and all later applications preserve this. Expanding one more time gives

$$
 Y N=(T N)^{[m^u]}(F^{[u]}).
$$

The first step of this iteration gives $F^{[u(u+1)]}N$. We need to understand F iterated on a variable starting numeral.

## Odd inputs

Here all numerals used below are odd, with index at least three. Write A for any positive odd power of $T N$, and B for any positive odd power of $T A$. Every A sends numerals to numerals. It also sends any A to a numeral, since the argument acts a positive number of times on N.

The single operator $T A$ sends a numeral to an A. Indeed $A C_p$ is numerical and $C_p A$ a power of A. On an A, both cross applications in T are numerical. So B exchanges numerals and A's. In particular any $T N$ sends B to a numeral by using **evenly many** B calls.

Now F sends N to A, A to B, and B back to a numeral. For the last step, $F B=(B M)(T B)$ where $B M$ is an A. The operator $T B$ sends each numeral $C_p$ to a numeral, since $B C_p$ is an A acting on a B in $(B C_p)(C_p B)$. Consequently the first $T N$ in A acting on $T B$ produces a numeral, and the rest preserve it. This proves the cycle. Regardless of where it ends, the next $T N$ in the calculation of $Y N$ converts the result to a numeral. There is at least one such step.

## Even inputs

Fix u and put $H=u(u+1)$. Build the following blocks modulo β equivalence, keeping their construction heights.

* At height zero use arbitrary even numerals of index at least two.
* At height one use any positive even power of $T N$, with **this fixed** $N=C_u$.
* At height i from two through H use any even power of $T a$, with a of height $i-1$, requiring at least H copies.

Write $E(i,j)$ for the height on applying such a block of height i to one of height j. Write $W(i,j)$ for a **single** copy on the left at positive i. The following table specifies E by first applicable rule. The answer depends only on heights.

| Condition | Result |
|---|---|
| $i=0$ | j |
| $i=1$ or $j=0$ | 0 |
| $i=2,4$ | $(i-1)(j\bmod2)$ |
| $i=3$ | 0 at even $j\ge6$, otherwise 2 |
| $i=5$ | 4 at $j=1,2,4$ or odd $j\ge7$, otherwise 0 |
| $j\ge i$ | $(i-1)(j\bmod2)$ |
| i odd, or $j=1$ or $j=i-1$ | $i-1$ |
| remaining | $i-3$ at odd j, 2 at even j |

The test for this proposed table has very little dependence on the particular answer. Set

$$ W(1,j)=0,\qquad
W(i,j)=E(E(i-1,j),E(j,i-1))\quad(i\ge2). $$

Write $W_i$ for row i as a map on j. Check these equations for positive i.

1. $E(i,0)=0$ and $E(i,j),W(i,j)<\max(i,j)$.
2. $W_2(0)=1$ and $W_2(j)=j-1$ at positive j.
3. For $i\ne2$, $W_i^{[2]}(j)=E(i,j)=W_i^{[4]}(j)$.

The [checker](../mutual41.py) verifies the equations on $1\le i\le96$, $0\le j\le96$. **Why does that suffice?** A call to E tests parity and compares its arguments to constants at most seven or to each other with offset at most one. On each branch it yields a small constant or an input minus at most three. A W call nests two E calls and one subtraction, so four W calls cost at most 28 subtractions along any path. Thus each compared value is constant or an input with an offset of magnitude at most 29, all offsets nonpositive for variable leaves. Compress the two successive gaps between zero and the sorted inputs independently, replacing a gap above 46 by 46 or 47 of the same parity. The larger input is now at most 94. Every parity, comparison and equality is preserved, including comparisons with constants and the final equality tests. Small gaps stay exact. A gap crossing the cutoff stays larger than any relevant offset difference. This proves the equations for the entire quadrant.

## Why the equations suffice

Induct on the sorted height pair, larger coordinate first. A numeral on the left gives exponentiation or multiplies a power. A single $T N$ acts by iterating the argument on N. For a positive-height argument its action on numbers is already proved by the smaller pair $(j,0)$, so the result is numerical. For $i\ge2$, a single step uses the two cross applications at smaller pairs, then their product. Both resulting heights are strictly below the original maximum by equation 1, so that last pair is smaller too. This verifies W.

Further copies act on the resulting blocks. When the left height is largest, one can first verify the single-step rule on all strictly lower arguments, then iterate that rule on lower arguments. Equivalently, if an iteration revisits the very pair being proved, use the just-proved **single** step for it. No calculation requires the result of the entire repetition as its own premise. For height two, at most H steps reach the alternating pair 0 and 1, and H or more even steps give exactly $j\bmod2$. For the other rows equation 3 suffices. This proves E.

Whenever an application with a positive-height block returns a numeral, its index is at least H. The same induction proves this strengthening. At height one with numerical argument $C_v$, the first two iterations on N reach at least $u^4\ge H$. With positive-height argument the first application gives a large numeral by induction. At higher heights both cross applications include a positive block, so any numerical result from either is large. Exponentiation of even indices retains either lower bound. Further single steps preserve the claim.

Finally $F N$ is a height-one block of exponent $m^u$. If B has height $1\le i<H$, then $F B=(B M)(T B)$ has height $i+1$ because $B M$ has even index at least H. We can therefore build all H layers. The next $T N$ applies the last block repeatedly to N and gets a numeral. This completes the proof.

## Replay and scope

```sh
python3 -c 'import mutual41 as m; print(m.check(), m.prove(m.SOURCE))'
```

The replay checks a finite system of arithmetic identities and the two boundary reductions. The inference from these identities and the size bound on the table remain mathematical arguments. The proof gives no sharp ordinal growth rate. The condition on copy counts matters, especially at height two.
