# 628b. How much bigger than Clock?

~~~text
37.17237920   0001011000011000000101100110110111010
Cascade       λm.m (λx.x (λb c.c (c b) x)) m
~~~

Give the program the Church numeral $C_n=\lambda f x.f^{[n]}x$ at no cost. Brackets mean iteration. Use full normal-order β reduction including under binders without η. Only a literal numeral up to renaming earns an index. Take the maximum of the indices earned through cutoff N, starting at $-1$. Use [our specified fundamental sequences](167-landmarks.md#which-fast-growing-hierarchy).

**Theorem.** Put $T=F_{\omega^2+\omega}$ and $G(x)=T^{[x]}(x)=F_{\omega^2+\omega+1}(x)$. At every sufficiently large cutoff,

$$
\boxed{G^{[\lfloor N/4\rfloor]}(N)<R_{\rm Cascade}(N)<G^{[\lfloor N/4\rfloor+1]}(N).}
$$

[Clock](306-reset.md) lies between the first and second G iterates. Cascade gains an entire G iterate every four inputs. In particular **37 bits are necessary and sufficient for one unrestricted record to beat every fixed iterate of G**. The impossibility through 36 follows from the [exhaustive bound below G](606-census.md#minimum-lengths). Cascade itself loses to the next diagonal $G^{[N]}(N)$. These statements concern the record with failures allowed. Cascade diverges on every sufficiently large odd input.

## What must an upper bound control?

[The reduction proof](628-updates.md) gives, on even seeds s at least eight, an exact four-update return to an even numeral of index $b(s)$. Every intermediate result normalizes. We prove that for some fixed positive integer C and all large even s,

$$ T^{[\lfloor s^2/4\rfloor]}(s)\ \le\ b(s)\ \le\ T^{[Cs^2]}(s). \tag{1}$$

The left side is [628](628-updates.md#multiplying-the-t-budget-inside-one-round). The right side needs care. The last update really does run a number of iterations larger than the left side of (1). Charging one T per such iteration would ruin the comparison. The saving comes from knowing **which operator stays fixed** throughout that loop.

### Two counting rules

Carry an integer cap x for all the numerical data currently in use, including the seed, indices, tower heights and lengths of powers. In a calculation by classes as in 628 the data are a finite control tag and these integers. We only bound their sizes. The cost of writing out the normal form is irrelevant. Parameters and intermediate arguments can be retained by increasing the cap. Work on a common tail where $x\ge s$, and with increasing bounds $g\ge F_3$ there. Write $Jg(x)=g^{[x]}(x)$ and $Dg(x)=(J^{[x]}g)(x)$.

* A **fixed** calculation using g-bounded calls, elementary arithmetic on the cap (including $a^b$ for $a,b\le x$), branches and nested counted loops is bounded by $J^{[k]}g$ for a fixed k depending only on the calculation. Arithmetic fits under $F_3$ already. Two consecutive calls bounded by the same f fit under Jf. Branches take the larger bound. A loop of at most the current cap many f-bounded steps fits under Jf too. Compute its count first and include it in that cap. These rules prove the claim by structural induction. The loop bound is set on entry.
* A **variable ladder** constructs the next operation by one such fixed calculation using the preceding operation. If the base costs g and the height h is fixed, it costs at most $J^{[c h+c]}g$ for a uniform c. This works also for a fixed finite set of operations at each level, by taking a common c. For $h\le p(x)$ with p a fixed polynomial, the cost is at most $(Dg)^{[2]}(x)$. In fact $y=Dg(x)$ eventually exceeds $c p(x)+c$, so $Dg(y)=(J^{[y]}g)(y)$ suffices. The threshold is uniform in g because $g\ge F_3$. A larger height computed in advance can simply be included in the entry cap.

All comparisons between different rows below use pointwise monotonicity of J and D and the fact that increasing either finite iteration count increases the bound. In particular $(Dg)^{[2]}\le J(Dg)\le D(Dg)$ on this tail.

### Four levels of bookkeeping

Here are the details of the upper bound. Keep the notation of [628](628-updates.md). In particular $M=C_s$, $A=D_M$, $U=[A]_s$, $B=D_U$ with $D_x b c=c(c b)x$. Use $S_i(a)=A^{[i]}a$ and $P_p=[A]_p$. Put

$$ L_j=F_{\omega\cdot j},\qquad Q=F_{\omega^2}.$$

Then $D L_j=L_{j+1}$, $Q(x)=L_x(x)$, and $D Q=T$. We can begin with $L_1\ge F_3$. The constants below are independent of s and of all indices.

**1. The Y and V products cost a fixed $L_k$.** For $Y_i=S_i(M)$ acting on numerals the starting operation is $t\mapsto t^s$. The next level runs $t^2$ preceding calls from s. The variable ladder rule handles any height up to the cap, or up to $2p+i-1$ on a power. With $V_i=S_i(U)$, level one on a numeral produces height $s t^2$ of Y. Acting on that Y uses $V_1 Y_h=Y_h(Y_h U)M$, which has just been bounded. Level two performs a counted loop using these two cases. The remaining V levels use the same ladder rule, including the raised height for an argument $P_p$. A fixed number of such ladders and ordinary loops costs $L_k$ for a fixed k, since any fixed number of J steps above $L_a$ lies below $L_{a+1}$ on a common tail.

**2. The W and Z products at level j cost $L_{cj+c}$, hence at most $Q^{[2]}$ when $j\le x$.** Here $W_j=B^{[j]}M$ and $Z_j=B^{[j]}U$. The first W level uses arithmetic and Y. At the first Z level the three-cycle uses arithmetic and V. For level two of Z, the numeral column iterates the three-cycle. The power column needs $S_i(Z_1)$. Its first level on a numeral iterates that cycle too. Its extra V column uses $V_i(V_i Z_1)M$ with $V_i Z_1=Z_1(Z_1 V_{i-1})M$. These operations have already been bounded. Level two on numerals therefore costs a fixed counted loop, and the rest of this ladder repeats the previous numeral map. This handles the exceptional base cases with a fixed $L_k$.

For either tower write z for the current level. The next level on $C_t$ runs z for $t^2$ steps from U. On $P_p$ it evaluates $S_{2p+2s-1}(z)M$. The first positive height on a numeral is a counted loop of z calls from M. Higher levels just repeat the preceding numerical operation. Thus a step in j uses one variable ladder and a fixed amount of the first counting rule. It takes $L_a$ to at most $L_{a+c}$ for a fixed c. This proves the claimed bound by induction. If j varies, $Q(x)>cx+c$ eventually and $Q(Q(x))$ absorbs the variable subscript. A call at $j+1$ is covered by enlarging c.

**3. The E ladder costs $J^{[ci+c]}Q$ at fixed height i on numerals.** Here $E_i=S_i(B)$. For $E_1$ the three-cycle uses arithmetic, W and Y. In the Y column, $Y_h B=(B Y_{h-1})^{[s^2]}U$. Each call on U uses a raised Y height and on a numeral uses a counted loop of Y calls from U. Thus fixed nested loops suffice. For $E_2$ use the counted loop of $E_1$ calls and the extra W column $W_j(W_j E_1)M$, where $W_j E_1=E_1(E_1 W_{j-1})U$. This uses only the preceding cases. Level three iterates level two, and every higher level repeats the numerical operation from the previous height. Since $Q^{[2]}\le JQ$, the first counting rule gives the claimed linear number of J steps. In particular variable i within the cap and the raised heights $2p+i-1$ or $2p+2s-1$ cost at most $T^{[2]}$ by the second rule.

**4. Count the T calls before and after the return.** The product $E_1 B=(B B)^{[s^2]}U$ takes exactly $s^2$ steps of $B B$. Each costs a constant number of T applications to the current cap. On P use the raised E height. On a numeral form a Z height by squaring. On Z use two Z calls and the conversion on U. On V use the $V_i B$ loop of [628](628-updates.md#multiplying-the-t-budget-inside-one-round), which is the same fixed nesting as for $Y_h B$ in step 3. Next, fewer than $2s$ products $E_j x M$ produce the index v of $E_s E_{s-1}$. These also cost a constant number of T applications each by steps 2 and 3. Here x is numerical or a power of A. The final M can require a W call.

**Store v.** Put $E=E_s$ and let $e_s$ be its numerical action. A power $[E]_l$ on $E_{s-1}$ now takes $l-1$ calls of $e_s$ from v. On a numeral it takes l such calls. In the two loops of $H_x z=z(z E_{s-1})x$, the variable z is E or a power of E, and the final argument x is E or a fixed power of E. Each step therefore takes two counted loops of $e_s$ and a multiplication of counts. The first call of E on the resulting power in update four has the same two loops followed by a numerical application on M. The rest are just a counted loop of $e_s$.

This entire final calculation has **fixed loop nesting over one numerical map**. Throughout it, $e_s$ costs at most $J^{[cs+c]}Q$. All loops together add only a fixed number of J steps above this bound, even though their counts depend on the numbers just produced. Since s is within the cap, two T calls cover the result. Including initial arithmetic and the preceding $s^2+O(s)$ bounded stages gives (1).

## Why a quadratic uncertainty costs less than one G step

Let $u=4\lfloor N/4\rfloor$. On this input the program returns $b^{[u/4]}(u)$. The first T application from u already passes N, and $u^2/4\ge N+1$ eventually. Thus (1) gives $b(u)>G(N)$. Every later round from t gives $b(t)>G(t)$. This proves the strict lower endpoint.

For the other direction start from any sufficiently large scoring seed $t_0\le N$, and write $t_{i+1}=b(t_i)$. Carry the margin

$$ y_i=G^{[i+1]}(N)>C t_i^2+1 . $$

It holds initially since G beats polynomials. Of the $y_i$ calls of T in $G(y_i)$, the first $Ct_i^2$ reach at least $t_{i+1}$ by (1). The next reaches more than $Ct_{i+1}^2+1$, preserving the margin. Every hit has at most $u/4$ rounds. Earlier exceptional inputs contribute only a fixed constant. This proves the strict upper endpoint without requiring that b increase as a function of its seed.

## Three 41-bit tests of the formula

Let $S x=x(\lambda b c.c(c b)x)$. In the [transferred programs](../results/round631/transfer.csv) the same S occurs three more times. The table gives the **exact eventual depth** d in the window $G^{[d]}(N)<R(N)<G^{[d+1]}(N)$.

| Bits and rank | Source | Last hit u | Depth d |
|---|---|---|---|
| 37 · 17237920 | $\lambda m.m\,S\,m$ | $4\lfloor N/4\rfloor$ | $u/4$ |
| 41 · 185216912 | $\lambda m.m\,S\,(m\,m)$ | $4\lfloor N/4\rfloor$ | $u/4$ |
| 41 · 205985477 | $\lambda m.m\,(m\,S)\,m$ | $2\lfloor N/2\rfloor$ | $u^2/4$ |
| 41 · 207465901 | $\lambda m.m\,m\,S\,m$ | $2\lfloor N/2\rfloor$ | $u^u/4$ |

In general [the recognizer](../depth628.py) takes an initial seed tree and a nonempty list of nested clock trees, all formed from m by application. At input n the seed index is a fixed primitive recursive function at least n on the tail, and the update count h is a product of such functions. They preserve parity. A composite tree on even input has index divisible by four. Thus even n scores precisely when $4\mid h(n)$, which requires $4\mid n$ for a single bare clock and holds for every even n otherwise. Odd inputs fail on the tail. The lower comparison at the last hit still works since its seed is at least $N-3$. The initial margin also works since G dominates the square of the seed function. The count is increasing on the tail, so the exact depth is $h(u)/4$.

Consequently the last two programs beat $F_{\omega^2+\omega+2}$, and the last eventually beats the third. The third beats the second by the depth windows as well.

**Breaking the tie in the first two rows.** Choose an integer $a>2\sqrt C$. If two even seeds t and r are sufficiently large and $t\ge ar$, then $\lfloor t^2/4\rfloor\ge Cr^2+1$. The spare T application in (1) gives $b(t)\ge T(b(r))>a b(r)$. The second program at its last hit starts at $u^u>aN$ with at least as many rounds as any earlier Cascade hit. This factor therefore survives every paired round. Any remaining rounds only increase the lead, and the finite prefix is eventually immaterial. The four programs are in strictly increasing order down the table. The argument does not claim optimality at either size.

Run **python3 -B depth628.py** and **python3 -B -m unittest test_depth628**. These check the sources and arithmetic behind the last-hit and depth formulas. The bounds on infinite families, including (1), are handwritten.
