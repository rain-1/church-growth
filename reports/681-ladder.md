# 681. Exactly 33 bits for a full round of Ackermann calls

[The old feedback ladder](277-feedback.md) · [The lower bound on program length](677-podium.md) · [The 33-bit search](678-census.md) · [Tests](../test_size678.py)

The witness is **H₁ from report 277**, row 361 in the [new table](../results/size678/comparison.csv). Its previously known lower bound now answers two minimum-length questions. We can also pin down its size to **one input interval**, including the cost of the final exponentiation and of printing every bit.

~~~text
010001100110100000010101101101010
(λb.b (b b)) (λt a.a t a a)
~~~

Supply $C_n=\lambda f z.f^{[n]}z$ for free. Count the bits of the full unshared normal-order β-normal form, without η or a numeral test. Demand full normalization at every sufficiently large input. Use $F_0(x)=x+1$, $F_{\alpha+1}(x)=F_\alpha^{[x]}(x)$, $A(x)=F_\omega(x)=F_x(x)$, $L(x)=F_{\omega\cdot2}(x)=F_{\omega+x}(x)$. All comparisons below are eventual, at the same n unless a shift is written explicitly.

| Target to beat strictly | Minimum bits | Reason |
|---|---:|---|
| $A^{[3]}(n)$ | **33** | No shorter program wins on both parities |
| $F_{\omega+1}(n)=A^{[n]}(n)$ | **33** | The same witness and obstruction |
| $L(n)$ | 33 or 34 | H₁ falls short. [B at 34 bits](655-witnesses.md) suffices |

In fact the first two minima are unchanged if we demand normalization at **every** input, or literal numerals at **every positive** input in addition. Requiring a numeral at zero would reject this witness.

## What is actually computed?

Set $V\,t\,a=a\,t\,a\,a$, $H_0=V V$, $H_{k+1}=V H_k$. Thus the source is $H_1$. Write $u_k(n)$ for its level-k numeral index on $n\ge1$. Zero returns $C_0 C_0=I$. The zero discards the entire feedback operand. More explicitly $V\,t\,C_0=C_0\,t\,C_0\,C_0=I$. At one, $H_0 C_1=V C_1 C_1=C_1$ by β, and the same result propagates to every level.

For $x\ge2$ start **a new table for each x**. Put
$$
h^x_0(y)=y^x,\qquad
h^x_{i+1}(y)=y^{(h^x_i)^{[y]}(y)},\qquad
g(x)=h^x_x(x).
$$
Then the answer on input n is exactly
$$
\boxed{C_{\,n^{\,g^{[n]}(n)}}}.
$$

Indeed $C_x C_y=C_{y^x}$. If T acts on positive numerals of index at least two by t, then $V T C_y=C_y T C_y C_y$ applies T y times to $C_y$ and uses the resulting index as an exponent on y. Accordingly $H_0 C_x=C_x V C_x C_x$ builds x successive maps from the seed $C_x$, then applies the last map to $C_x$. This proves $u_0=g$ by induction on the map level. Applying V once more gives the displayed answer. Every iteration is finite and stays in the indicated domain. In round two of the outer iteration the table has **$g(n)$ levels**, even though the number of rounds is still n.

## A one-input bound for every positive feedback level

More generally use any fixed nonempty application tree Q on a, as in [277](277-feedback.md), and $V_Q\,t\,a=a\,t\,Q(a)\,a$. Denote the tree index by q. For each such Q, **simultaneously for all $k\ge1$** on a sufficiently large tail,
$$
 F_{\omega+k}(n)< u_k(n)<5u_k(n)+6 < F_{\omega+k}(n+1).
$$
Here $u_k$ refers to this Q. The zero behavior need not agree across trees. The argument below concerns positive inputs.

Use the recurrences of 277 with $h^x_0(y)=y^{q(x)}$, seed $q(y)$ inside the map update, and $u_{k+1}(x)=x^{u_k^{[x]}(q(x))}$. The tree uses a fixed number of exponentiations, hence $x\le q(x)\le F_4(x)$ eventually. For the base put $p_i=F_{i+5}$. Uniformly for $y\ge x$ sufficiently large,
$$
 F_i(y)<h^x_i(y)<p_i^{[2]}(y).
$$
At zero the seed and exponentiation fit in two calls. For the step, one call of $p_i$ pays for q, at most $2y$ for the iterations, and one for the final power. Two calls of $p_{i+1}$ allow $y+p_{i+1}(y)>2y+2$ calls. The lower bound follows by iterating the strict lower inequality from at least y. Consequently $A(x)<u_0(x)<F_{x+5}^{[2]}(x)$.

Here is the extra margin that matters. Write $G_k=F_{\omega+k}$ and take $c=6$. Prove together for all k, on one common tail,
$$
 G_k(x)<u_k(x),\qquad 5x^{u_k(x)}+6+c<G_k(x+c).
$$
At level zero one more $F_{x+5}$ call pays for the enlarged expression, since $5z^z+6+c<F_4(z)$ eventually. Three calls fit inside $F_{x+6}(x+c)$. The lower inequality propagates by x iterations and exponentiation. For the upper step put $y=u_k^{[x-1]}(q(x))$. One preliminary $G_k$ call on $x+1$ reaches at least $q(x)+c$. Every following call preserves the margin c over the corresponding iterate. In particular
$$
 5u_{k+1}(x)+6+c\le 5y^{u_k(y)}+6+c
 <G_k(y+c)\le G_k^{[x+1]}(x+1)=G_{k+1}(x+1).
$$
This already gives the promised interval. One further $G_k$ call covers $5x^{u_{k+1}(x)}+6+c$, and $G_{k+1}(x+c)$ has room for it. No step raises the starting threshold. This proves the simultaneous assertion.

## What the census contributes

[677](677-podium.md) proved that through 32 bits the even winner P uses at most $n/2+2$ calls of A on large even inputs. The odd winner J has size at most $5A(A(n+1))+6$ on large odd inputs. Thus H₁ beats **every** eligible shorter program on a common tail. For the stronger length obstruction against three calls, J already loses on odd inputs since $A(n)>n+1$ with ample slack. H₁ itself loses to L since $G_1(n+1)<G_2(n)<L(n)$ eventually.

These conclusions use no assumption about unresolved programs at exactly 33 bits. They establish minimality for the thresholds, leaving open which source wins at that length. The earlier running-record calculations and this comparison use different scoring rules.

Run `python3 -B -m unittest test_size678 test_race677 test_partial29.Partial.test_feedback`. The tests check the source, small boundary outputs, the feedback skeleton with a free operand and the census links. The growth inequalities are handwritten, without a Lean proof.
