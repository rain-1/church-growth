# 642. A large numerical square pays for every subsequent descent

~~~text
37.18672415   0100011010000001011100110110000110110
              (λx.x x) (λx a.x (a x) (λz.z a))
~~~

Supply $M=C_n=\lambda f u.f^{[n]}u$ at no cost. Brackets mean iteration and $[f]_r=\lambda u.f^{[r]}u$. Use full normal-order β reduction including under binders without η, scoring only a literal Church numeral up to renaming. The running maximum starts at $-1$ and skips misses and divergence.

**At every even $n\ge8$ the program normalizes to a nonnumerical answer.** Indeed we can give its exact height. Put

$$ R a b=b a,\quad H x a=x(a x)(R a),\quad Y_i=H^{[i]} M,\quad T_j=R^{[j]}M. $$

The square $Y_2 Y_2$ reduces to a Church numeral $C_z$ with $z\ge n^n$. The height of the final answer is

$$ \boxed{z-(12n^2-41n+41)}. $$

Here height counts nested blocks of repeated right operands, defined precisely below. The huge intermediate numeral is what keeps the rest of the computation simple. The entire result stays far above height zero.

Combining this with the [odd failures](633-fixed.md#the-other-source-18672415) and [odd successes](638-fixed.md#the-other-permutation-on-odd-inputs) gives the whole tail.

| Input $n\ge240$ | Result |
|---|---|
| Even | Full normal form, misses |
| Odd multiple of three | No full normal form |
| Odd, coprime to three | Literal Church numeral |

The odd record has the bound in 638, so **the unrestricted record eventually lies below $L=F_{\omega\cdot2}$**. It loses to [Cascade](631-frontier.md). We need no upper bound on the sizes of the even normal forms to make this comparison.

## Height, weight and the product of two blocks

Fix even $n\ge8$. A datum of height zero is an even numeral of index at least n, written N or $A_0$. A datum of height $i>0$ has the form

$$ A_i=[R A_{i-1}]_p=\lambda b.b\,\underbrace{A_{i-1}\cdots A_{i-1}}_{p\ \mathrm{operands}}, $$

where p is even and at least n. All class equations allow independent representatives. Every datum normalizes. At positive height it has a single leading binder followed by the bound variable at the head, so it misses. Its **weight** is its outer count p, or the index if numerical.

Products are data. A numeral on a numeral exponentiates, $C_s C_t=C_{t^s}$, and on a block multiplies its outer count. Left height $i>0$ appends its child p times to the right datum of height j. The result has height strictly below $\max(i,j)$. Prove this by induction on the sorted pair of heights, larger first. At the first append the pair is $j,i-1$, smaller in this order. A positive left operand at that append gives the strict height drop by induction, while a numeral returns height $i-1$. All further appends have both heights below the original maximum.

Three facts about this calculation matter.

1. **Weight grows.** $w(x y)\ge w(x)+w(y)$. The numeral rules satisfy this directly, and p appends of a child a gain at least $p\,w(a)$ by the preceding induction. Call a tower strong when each node of positive height i has count at least $8i$. Products preserve strength, since numerical scaling can only increase the count and every appended child is strong.
2. **The diagonal is numerical.** $A_i A_i=N$ and $A_i N=N$. At positive i, appending $A_{i-1}$ alternates N and $A_{i-1}$ by induction. Hence $A_i A_{i-1}=A_{i-1}$ and $A_i N=N$. For the diagonal the first append therefore gives $A_{i-1}$, the next N, and the even remainder leaves N.
3. **An odd right height flips parity and an even one gives even height.** This includes zero. Use the same sorted induction. A numerical operator preserves the right height. An odd positive left height appends a child of even height, so the result is even. An even positive left height appends an odd child an even number of times, preserving the initial parity.

### Why a long left block controls arbitrary gaps

Let $h=\max(i,j)$ with $i>0$. When the outer count of $A_i$ is at least $2h$, we have

$$
 A_i A_j\in
 \begin{cases}
 N & i,j\ \text{even},\\
 A_{i-1} & i\ \text{even},\ j\ \text{odd},\\
 N\ \text{or}\ A_{i-1} & i\ \text{odd}.
 \end{cases}
$$

Induct on h. Height one follows from the numerical rules and the diagonal. After $b=\lceil h/2\rceil$ appends of $A_{i-1}$ the current datum has height less than h and weight at least $8+8b\ge2h$. So does every later state, because the appended child also has height below h. Each subsequent application with positive left height therefore has a smaller maximum $h'<h$ and a left count exceeding $2h'$, even if the child has a small count. The induction hypothesis applies. At least $2h-b\ge h$ appends remain.

* For even i, the right height $i-1$ in each such application is odd. From any positive height the rule gives either N or a drop by one, so N is reached within $h-1$ steps. Subsequent steps alternate N and $A_{i-1}$. Parity determines the answer.
* For odd i the appended child has even height. The current height is already even. If positive, the next application yields N. Again the rest alternate.

This is why we can use ordinary arithmetic on heights even when the actual counts differ enormously. Without a count premise $A_2$ with count eight on $A_{12}$ has height four, despite both inputs having even height. Indeed $A_k A_1=A_{k-1}$ for $k\ge1$ by the first append giving N and the remaining odd number alternating.

### Two comparable heights

For strong towers with $i,j\ge2$ and $\max(i,j)\le2\min(i,j)$ we have the exact rule

$$ A_i A_j=\begin{cases}N&i\equiv j\pmod2,\\ A_{i-1}&i\not\equiv j\pmod2.\end{cases} $$

Even i follows above. For odd i and even j, the first append $A_j A_{i-1}$ is numerical by the long left rule, giving $A_{i-1}$ at the end. For both odd, that first product is $A_{j-1}$ because its own first append $A_{i-1} A_{j-1}$ is numerical. The second product $A_{j-1} A_{i-1}$ is numerical too, leaving an even remainder. Every use of the long left rule is licensed by $8(\min(i,j)-1)\ge2\max(i,j)$.

## The small square

Use strong towers from here on. We have

$$ Y_i y=Y_{i-1}(y Y_{i-1})(R y),\qquad Y_1 A_j=M(A_j M)(R A_j)=A_{j+1}. $$

The new count exceeds the old weight by at least n, so the new node is strong. The second level also takes all ordinary data to ordinary data.

For positive j the term $A_j Y_1$ starts with $Y_1 A_{j-1}$ and appends further ordinary children. Applying $Y_1$ again produces positive height. Such a block acting on $R A_j$ starts with its child acting on $A_j$, hence is ordinary too.

On any $C_t$ with t even and $t\ge n$ the much sharper answer is

$$ Y_2 C_t=Y_1 P(R C_t)=A_{t-2},\qquad P=[Y_1]_t. $$

Indeed $Y_1 P=M(P M)(R P)=A_t(R P)$. Its first append gives $A_{t-1} P$, which starts with $P A_{t-2}=A_{2t-2}$. The second append in that inner call gives $A_{2t-2} A_{t-2}=N$ by the long left rule. Both heights are even and the left count is at least $8(2t-2)$ by strength, even for arbitrarily large t. The inner count minus two is even, leaving N. The outer count minus one is odd, giving $A_{t-1}$. On $R C_t$ this starts with $A_{t-2} C_t=N$ and the remaining odd count gives $A_{t-2}$.

For $i=1,2$ we have $A_1(R Y_i)=N$. The first two numerical appends give a power of $Y_i$ and then its iteration on a numeral. That is ordinary by the two preceding results. The third append returns N and all later appends exponentiate numerals. Consequently

$$ Y_1 Y_1=N,\qquad Y_2 Y_1=Y_1(Y_1Y_1)(R Y_1)=N,\qquad Y_2 Y_2=Y_1(Y_2Y_1)(R Y_2)=C_z. $$

The first equality uses $M(Y_1 M)=A_1$. The last numerical application gives $z\ge n^n$. This is an actual index fixed by the input. Substituting n for z would lose the entire argument.

## Away from the bottom each action translates the height

Write $d_i=2i-3$. For $i\ge1,\ j\ge8i$ we have

$$ A_j Y_i=A_{j-1},\qquad Y_i A_j=A_{j-d_i}. $$

We prove the second formula for $j\ge4i+3$ by induction on i. At one we already have the unrestricted version.

Suppose the second formula holds at level b on height $j-1$. The first three appends to $Y_b$ in $A_j Y_b$ give

$$ A_h,\quad A_{h-1},\quad N,\qquad h=j-1-d_b. $$

Indeed h has the parity of j, and we use the comparable-height rule twice. The remaining odd count gives $A_{j-1}$. Thus

$$ Y_{b+1} A_j=Y_b(A_j Y_b)(R A_j)=A_h(R A_j). $$

The first three appends in this last call give $A_{h-2},A_{h-3},N$ because the first is $A_{h-1} A_j$. The remaining odd count gives $A_{h-1}$ as claimed. This proves the induction step when $j\ge4(b+1)+3$, since $j-1\ge4b+3$ and all compared heights lie between $j/2$ and j. Finally the first calculation with $b=i$ proves the first formula for $j\ge8i$, since then $j-1\ge4i+3$.

The following final-operand rules will be used at heights h far above all the relevant indices.

* $A_h(R Y_i)=A_{h-1}$ for $h\ge8i+2$. The first append gives $A_{h-1}Y_i=A_{h-2}$, then the next two give $A_{h-3},N$. An odd number remains.
* $A_h T_b=A_{h-1}$ for $1\le b\le3$ and $h\ge8+b$. At one the first append is $A_{h-1} M=N$. For the step the first append is $A_{h-1} T_{b-1}=A_{h-2}$, and the same two steps as above suffice.
* Put $P=[Y_i]_n$, $i\ge2$. Then $A_h(R P)=A_{h-1}$ when $u=h-2-n d_i\ge\max(8i,(h-2)/2)$. The first append gives $A_{h-1}P$. This inner call begins with $P A_{h-2}=A_u$. Next $A_u A_{h-2}=N$ by comparability and even n, leaving an even remainder. The outer call therefore has N after one append and ends at $A_{h-1}$.

## The exact bill for the source

Write $a_i,s_i$ for the heights of $Y_i Y_{i-1}$ and $Y_i Y_i$ from level three. At three, $Y_3 Y_2=Y_2 C_z(R Y_2)$ gives $a_3=z-3$. Applying $Y_2$ to this result followed by $R Y_3$ gives $s_3=z-5$. Thereafter

$$ a_i=s_{i-1}-d_{i-1}-1,\qquad s_i=a_i-d_{i-1}-1, $$

by the two applications of the definition of $Y_i$. In particular

$$ a_i=z-1-2(i-2)^2,\qquad s_i=z-1-2(i-2)(i-1). $$

The [reduction in 633](633-fixed.md#the-other-source-18672415) gives $Y_{2n} T_2$. Put $r=2n-3$, $P=[Y_r]_n$. The only numerical query needed above the small square is at the **original** count n.

$$
\begin{aligned}
Y_{r+1} M&=Y_r P\,T_1=Y_{r-1}(P Y_{r-1})(R P)\,T_1,\\
Y_{r+2} T_1&=Y_{r+1}(Y_{r+1} M)\,T_2,\\
Y_{r+3} T_2&=Y_{r+2}(Y_{r+2} T_1)\,T_3 .
\end{aligned}
$$

The first call inside $P Y_{r-1}$ yields height $a_r$ and the remaining $n-1$ calls each subtract $d_r$. Thus the height before applying $R P$ is $h=a_r-(n-1)d_r-d_{r-1}$. Subtract one each for $R P,T_1,T_2,T_3$ and the two further translations. The answer is

$$ h-4-d_{r+1}-d_{r+2}=z-(12n^2-41n+41). $$

To check margins, the squares through r cost at most $8n^2+1$ in height, each translation costs at most $4n$, and even including the n extra translations inside the $R P$ rule all heights on these paths exceed $z-32n^2$. For $n\ge8$, $z\ge n^n>100n^2$, so all translation thresholds are met and even the extra path stays above half the starting height. Thus the formulas apply throughout.

## Scope and checks

The same comparison holds for a single probe given by any fixed nonempty application tree of the input. Its index is primitive recursive in n, preserves parity and divisibility by three, and is at least n on the tail. The odd proof uses a polynomial number of table stages in that index, so [the table budget](609-arguments.md#the-cost-of-a-finite-table-of-product-rules) still applies. Additional trailing operands could consume the even answer and are excluded.

~~~sh
python3 -B even642.py
python3 -B -m unittest test_even642
~~~

[The checker](../even642.py) reconstructs the source, recognizes the family and checks height accounting at the smallest allowed lower bound $z=n^n$ on a finite sample. [The tests](../test_even642.py) also replay products directly. The finite evaluator stores even counts exactly below 80, using 80 as a lower bound thereafter. For each such large count it requires an orbit repeat by step 80 with period dividing two. Every concrete count in the class then gives the same abstract result by induction on the terminating products. The tests include an example where ignoring the count changes the answer. The unbounded arguments are handwritten. No minimal threshold or bound on the time needed to print the full even output is claimed.
