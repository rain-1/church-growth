# 456. A two-bit saving that grows into a much larger lead

A **53-bit** term beats one of the 55-bit programs from [388](388-spines.md). The same change saves two bits at every subsequent depth. By 61 bits the shorter term can beat the comparison recipe even if we allow that recipe one level for **every bit of its original answer**.

Here is where the smaller searches led. Each comparison concerns specific sources and uses full β-normalization without η, with the length of the unshared BLC syntax tree as score.

| Source | Result | Evidence |
|---|---|---|
| [43](461-shorter.md) | The existing mxdys entry beats the wiki's 44 and 46, loses to 48 | Lean arithmetic, handwritten reductions |
| [47](462-third.md) | Both ways to give the 43-bit construction another copy diverge under full normalization | Handwritten family proof |
| [53](458-ascent.md) | Beats $W(1,3)$ at 55 and Right4 at 57. Loses to $W(2,3)$ at 55 and Double at 57 | Lean for the first comparison, handwritten for the others |
| [65 and 69](457-nesting.md) | Both beat [the previous 69](454-feedback.md). Both lose to 70 | Handwritten |
| [68](460-descent.md) | Makes an enormous numeral on the way to an unavoidable recursive call | Handwritten |
| [75](459-stack.md) | Beats the 74-bit recipe even with a much longer clock. Loses to 76 and 77 | Handwritten |

The published comparators are from the [Busy Beaver Wiki](https://wiki.bbchallenge.org/w/index.php?title=Lambda_Calculus&oldid=13469#Champions). The 53- and 65-bit savings are against our own previous constructions. There is no claim of an improved exact-size wiki record.

## Two ways of using one seed

Use left association, bracketed superscripts for iteration and $C_x=\lambda f z.f^{[x]}z$. Define

$$
 M=C_2,\qquad T=\lambda g y.y\,g\,M,\qquad X_r=\lambda x.x^{[r]}T,
$$
$$
 A_r=(\lambda u.u\,u)X_r,\qquad
 B_r=(\lambda u.(u^{[r]}(u\,u))u)T .
$$

Here $B_r=W(1,r)$ in [388](388-spines.md). Since T costs 29 bits, the two closed sources cost $41+4r$ and $43+4r$. For r equal to three the literal sources are

~~~text
53  01000110100001100110011000000101101100000011100111010
55  0100010110011001100110101000000101101100000011100111010
~~~

**Theorem.** For every $r\ge3$ both sources normalize and $N(A_r)>N(B_r)$. At $r=2$ the scores tie, with $A_2$ equal to Melo's program.

## The numerical part

Write $W_j=T^{[j]}T$ locally. For $j\ge0$, $W_{j+2}$ maps every even numeral $C_x$ with $x\ge2$ to $C_{L_j(x)}$. The functions are

$$
 f_0(x)=x^2,\quad f_{i+1}(x)=f_i^{[x]}(2),\quad D(x)=2^{f_x(2)},
$$
$$
 L_0(x)=D^{[x/2]}(2),\qquad L_{j+1}(x)=L_j^{[x]}(2).
$$

To see this, $Y_i=T^{[i]} M$ acts as $f_i$ by induction from $M C_x\to^* C_{x^2}$. The first $T T$ applied to $C_x$ gives $Y_x$. A second gives $Y_x T M\to^* Y_x M M$ since $(T v)T\to^*(T v)M$. Thus a pair computes D. Each further T iterates its argument x times from M. Group the bottom calls in pairs. D returns even values, so the construction continues at every level.

Each $L_j$ advances its input strictly. At level zero [Melo.exp_bound](../Church/Melo.lean) gives $D(x)\ge2^{x+4}$, so each step adds at least three. This even works for integer division on odd inputs at least two. Higher levels use x advancing steps. Also $L_j(2)\ge j+2$ since $L_{j+1}(2)=L_j(L_j(2))>L_j(2)$.

Set $r=j+2$. Then $B_r$ reduces to $W_{r+1}T\to^*W_{r+1}M$, giving index $q=L_j^{[2]}(2)$. In contrast $A_r\to^* X_r^{[r]} T$. Its first call gives $W_r$ and its second gives $W_r^{[r]}T\to^* W_r^{[r]}M$. That is the numeral of index

$$
 t=L_j^{[r]}(2).
$$

Already $t>q$ for $r\ge3$. What happens during the remaining $r-2$ calls matters because a last operation could shrink or even destroy a perfectly good numeral.

## A cycle with no losing exit

Beginning at $C_n$ for $n\ge2$, successive applications of $X_r$ give these terms, up to directed β-reduction.

| Calls | Result | Full length or lower bound |
|---|---|---|
| 0 | $C_n$ | $5n+6$ |
| 1 | $\lambda u.T^{[n^r]}u$ | $4+25n^r$ |
| 2 | $W_{r n^r}$ | $29+24r n^r$ |
| 3 | $C_{L_{r n^r-2}^{[r]}(2)}$ | at least $5r n^r+6$ |

The first call composes the power operation r times, multiplying the count by n each time. The second chains r copies of the resulting operation starting at T. The third is the numerical calculation again. For the length formulas, wrapping v as $\lambda y.y\,v\,M$ adds 24 bits plus the cost of shifting free indices. There is one extra bit per layer when the base is the free u, none when it is the closed T. The last bound follows from $L_i(2)\ge i+2$.

Thus a triple returns to a numeral with no smaller index. Neither possible leftover phase falls below $5n+6$. Induction by triples proves the theorem, including cases with a nonnumerical answer. At 53 the exact answer length is $4+25(L_1^{[3]}(2))^3$.

**The larger saving.** For $r\ge5$ at least one triple is available after the opening. The first triple reaches level $k=r t^r-2$. For any $2\le s\le r t^r$, the index of $B_s$ is $L_{s-1}(2)\le L_{k+1}(2)=L_k^{[2]}(2)$. The triple uses r calls of $L_k$, so $A_r$ strictly beats **all** these $B_s$. In particular $r t^r\ge5(q+2)>5q+6=N(B_r)$ since $t\ge q+1$. The result concerns this specific sequence of competitors.

## Search and replay

[Church/Ascent.lean](../Church/Ascent.lean) proves closedness, source lengths, existence of full normal forms and the comparisons `cheaper`, `review53` and `range_win`. [Replay](461-replay.txt#L237-L265) includes the exact literals and the general bounds. The census comparison in [458](458-ascent.md) also uses the earlier computer-assisted result [389](389-census.md).

The [search](../ascent_scan.py) extends the literal-subtree class of 389 by one bit. It enumerates contexts with one hole for $R_a=\lambda g y.(y^{[a]}g)M$ of cost $25+4a$, $1\le a\le7$. The subterms cannot nest or occur twice within the budget. The pass checks distinctness, closedness and parsing. Of **88,393** sources of exactly 53 bits, 88,079 gave ordinary normal forms, 107 matched existing symbolic normalizers and 53 matched divergence rules. The longest direct readout was 6,404 bits. The [154 misses](../results/ascent53.tsv) of the old pass include $A_3$, marked in the last column. A miss means the evaluator and matcher did not decide the source in this run. Some have separate proofs. This pass does not establish a maximum at 53.

~~~sh
python3 -BO ascent53.py
python3 -BO ascent_scan.py > /tmp/ascent53.tsv
diff -u results/ascent53.tsv /tmp/ascent53.tsv
python3 -BO -m unittest test_feedback69 test_feedback65 test_descent68
python3 -BO stack75.py
python3 -BO small43.py
bash replay-lean.sh
~~~
