# 627. A period that depends on the input

~~~text
37.13772261  0001011000011010000001100101101110110
             λm.m (λx.x x) (λa b.b (b m a))
~~~

Supply $M=C_n=\lambda f x.f^{[n]}x$ at no cost. Brackets mean iteration and $[f]_r=\lambda x.f^{[r]}x$. Use full normal-order β reduction including under binders without η. Only a literal Church numeral up to renaming earns an index. A failure to normalize or a normal form of the wrong shape leaves the running maximum unchanged.

[The previous proof](621-strip.md) found an infinite reduction at every odd multiple of three. It also found that a table based on residues modulo twelve missed a period of five on other inputs. Could we let the table discover the necessary periods?

**Theorem.** Take any positive $n\equiv385\pmod{420}$ and put $w=n^{n+1}$. A reduct of the second square in this program contains the iteration $A_{12}^{[w]}M$ defined below. Every $A_{12}^{[j]}M$ normalizes. Its result is a numeral **exactly** when

$$ \left(3w/5-6\right)\mid j . $$

So even the yes-or-no sequence of numerical shapes has least period $3w/5-6$. The particular call with $j=w$ returns a composition power of $Y_{(w-34)/3}$. Its normal form has a single leading binder.

Here is what the [period search](../periods627.py) found, starting the orbit at any numeral in the class defined below.

| Operator | First numerical return |
|---|---:|
| $A_1,A_2,A_3,A_4$ | 2, 6, 4, 6 |
| $A_5,A_6,A_7,A_8$ | 4, 3, 7, 2 |
| $A_9,A_{10},A_{11}$ | 2, 7, 2 |
| $A_{12}$ | $3w/5-6$ |

No single finite modulus of j suffices to decide the shape for arbitrary j across these n, even eventually. An input-dependent modulus or a counter can still work. This statement concerns an internal family of calls. It does **not** determine the ultimate answer of 13772261, nor does it say that normal order has to execute this particular subreduction.

## Where the counter comes from

Put $G a b=b(b M a)$, $Y_i=G^{[i]}M$, $W_i=G^{[i]}G$ and $U=W_1$. Write $x\leadsto y$ if a forward reduct of x contains y. We use

$$ G a C_t=[a]_{t n^t},\qquad (G a)^{[2]} M=a^{[w]}((a^{[w]} M)a). $$

The second square is $U U$. By [the descent in 621](621-strip.md#how-to-get-trapped),

$$ U U=U W_w\leadsto W_{w-3}^{[w]}M\leadsto U^{[w]}M\leadsto U^{[3]}M .$$

At each descent the two innermost copies already expose the w-fold iteration one level lower. Now

$$ U M=[G]_w,\qquad U^{[2]}M=G^{[w+1]}(Y_1 Y_{w-1}). $$

A superscript $+$ means a composition power with count at least ten, congruent to 385 modulo 420. The product certificate below gives $Y_1 Y_{w-1}=Y_{w-4}^+$. Call the actual power $[Y_K]_p$, where $K=w-4$, and put $A_i=G^{[i]}([Y_K]_p)$. Thus $U^{[2]}M=A_{w+1}$. One more step exposes a second descent.

$$
\begin{aligned}
U^{[3]}M &= A_{w+1}(A_w^{[w]}G) \leadsto A_w G \\
 &=G(Y_1 A_{w-1})\leadsto A_{w-1} M M
 =A_{w-2}^{[w]}M\leadsto A_{12}^{[w]}M .
\end{aligned}
$$

## Why the period is exact

N stands for any numeral with index at least ten congruent to 385 modulo 420. Each arrow here applies $A_{12}$ once. The certified transitions are

$$
\begin{aligned}
N &\to A_{11}^+\to A_{10}^+\to Y_{K-1}^+,\\
Y_h^+&\to Y_{h-3}^+\to Y_{h-4}^+\to Y_{h-5}^+
   &&(5\mid h,\ h\ge20),\\
Y_{15}^+&\to Y_{12}^+\to Y_1^+\to N .
\end{aligned}
$$

Each positive block and each of its powers has a normal form with one leading binder. Indeed applying $G a$ to a fresh variable gives a neutral term with that variable at its head and normalizing children. Further copies preserve this property. Thus none of the intermediate states can be a numeral.

Put $\ell=(K-1)/5=w/5-1$. There are three initial steps, $\ell-3$ triples down to height 15, and three final steps. The first return is $3\ell-3=3w/5-6$. The argument restarts from **any** N. The positions of all the hits, including zero, give the least period without asserting equality of the indices at successive returns.

Since $385^2\equiv385\pmod{420}$ we have $w\equiv385$ and $\ell\equiv1\pmod3$. After one return and three startup steps the original budget w leaves $2\ell+5$ calls. This pays for $(2\ell+4)/3$ triples and one step, still above the exceptional bottom. The resulting height is $5\ell-5(2\ell+4)/3-3=(w-34)/3$.

## A real split at row seven

The program [scans from row one](../periods627.py) and stops at the first verified descending orbit. It rebuilds the product table with precisely the preceding rows available. The first seven checks work already for **all positive $n\equiv25\pmod{60}$**, interpreting N and $+$ with this residue and minimum count six. Here $25^2\equiv25$ modulo 60. The same derivation produces $K=w-4$, and continuing the two-copy descent inside $A_{12}^{[w]}M$ exposes $A_7^{[w]}M$.

Now the first numerical return at seven matters. For the next table the verifier needs a multiple of seven in the modulus. There are exactly two idempotent extensions of 25 modulo 60 to residues modulo 420. The tests in the two columns use the corresponding classes of numerals and powers.

| | $85\bmod420$ | $385\bmod420$ |
|---|---|---|
| w modulo seven | 1 | 0 |
| $A_7^{[w]}M$ | $A_6^+$ | N |
| First returns for $A_8,\ldots,A_{11}$ | 3, 2, 6, 4 | 2, 2, 7, 2 |

This time even the **actual iteration count of the source** gives different shapes. For 85 the check uses 8,515 equations and stops with the eleventh return. For 385 the scan checks 88,858 equations over twelve tables, including repeated lower rows. The choice of an idempotent count class restricts this experiment. We have no conclusion for the other five lifts about the later rows.

## How to find and check the transitions

1. **Keep the count information cheap.** For a proposed modulus d let $r=385\bmod d$. Require $r^2\equiv r$. Products and positive powers of numbers in the class stay in it. Numeral on numeral uses $C_a C_b=C_{b^a}$, a waiting composition power of $C_t$ is $C_{t^p}$ for p copies, and nested powers multiply their counts. Bare positive blocks and long powers remain separate.
2. **Ask for periods as needed.** Start with modulus one and minimum count two. To apply a power to a state, iterate its bare operator until the exact abstract state repeats, including every height offset and variable. If the cycle begins at a and has length e, demand a minimum of at least a and a modulus divisible by e. Raise the minimum or take the least common multiple and rebuild the table when either test fails. The answer is at position $a+((r-a)\bmod e)$. A nonidempotent residue or exhausted search gives no proof. For this class the periods used are 1 through 7 and the procedure ends at modulus 420 and minimum ten.
3. **Propose a height rule.** Try strides one through five. Use every positive $Y_i$ and $A_1,\ldots,A_{11}$, with common base height $K=61+5c$ for the successful stride. All $c\ge0$ are allowed, including $(w-65)/5$. Above height 23 try a representative of each residue. Shift each ordinary argument separately by one stride, then shift the common base independently. Guess an output height that is constant or follows one of the three with a fixed offset. These samples propose equations only.
4. **Verify the equations.** Use literal heights 1 through 50, then $51+5i,\ldots,55+5i$ on the left and independent j on the right, and the eleven upper letters. Each bare row faces N and both modes of every positive letter. There are $66(1+2\cdot66)=8778$ equations. Require exact agreement with a single unfolding $(G a)y=y((y M)a)$ or the numeral formula. A lookup can see only a small literal height or a large residue. It fails on any variable that might cross into the small region. The verifier retains tags for i, j and c even when their constant parts agree.
5. **Replace a cycle by descent.** For the next row, unfold $A_{12}$ once using only the verified lower table. Starting from N, look for a repeated phase in the ordinary heights with a loss of one stride. Recheck the proposed triple on $60+5i$ with i independent of c. Continue on literal heights 55, 50 and so on until the first exception. At 15 the last step lands exactly in N. No extrapolation across this boundary is needed.

Termination of all the products used here follows from [the marked block lemma](170-blocks.md#first-handle-the-top-operator-then-the-top-argument). The body $b(b M a)$ passes its test. Powers retain height and $A_i$ has actual height $K+i$. For correctness induct on the finite evaluation tree as in [621](621-strip.md#how-to-prove-the-table-without-guessing-a-cutoff). The smaller evaluations for a bare call are $y M$, its application to a, and y on the result. For a power, every actual step follows the proposed transition by induction. Repetition in the abstract table therefore gives the correct class even when the concrete counts keep changing. The infinite height induction and the link to the original source are handwritten.

~~~sh
python3 -B periods627.py
python3 -B -m unittest test_periods627
~~~

[The tests](../test_periods627.py) check refusal of a missing factor seven, a bad count class and an insufficient stride window. They also instantiate the common parameter at three different heights and compare the return dates and terminal heights with the formulas.
