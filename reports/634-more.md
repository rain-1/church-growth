# 634. Two more copies of H and the input disappears

~~~text
37.18890751   0100011001101000000101110100001101110
              (λx.x (x x)) (λa b.a b (λc.c a))
~~~

Supply the Church input $M=C_n=\lambda f x.f^{[n]}x$ at no cost. Brackets mean iteration. Use full normal-order β reduction including under binders without η. Only a literal Church numeral up to renaming earns an index. The record through cutoff N is the maximum index earned starting at $-1$.

**Theorem.** From input 40 onward this source has no full normal form. Its record is eventually constant. We do not decide weak-head behavior or claim 40 is minimal.

Put $R a=\lambda z.z a$, $H a b=a b(R a)$ and $J=H H$. The program on M is $H J M=J M(R J)$. The proof will expose a loop inside $J M$. All binders in these terms occur for positive input. Thus one infinite subreduction suffices by [nonerasure](224-relay.md#why-an-eager-execution-can-refute-full-normalization).

## How to lose the input

Write $Y_0=R M$, $Y_i=H^{[i]}Y_0$ and $V_i=R Y_i$. We first compute

$$ J M= H M(R H)=M(R H)(R M). $$

So we start at $Y_0$ and append n copies of H as successive right operands. The first two give

$$ Y_0 H H=H M H=M H(R M)=Y_n. $$

The entire dependence on the next step reduces to the following **one-or-two law**. Starting from any $Y_i$ at height $i\ge24$, this many further right operands H suffice to produce a numeral of index at least 40.

| Parity of n | i | Copies |
|---|---|---:|
| Odd | Even | 2 |
| Odd | Odd | 1 |
| Even | $0,2\bmod3$ | 2 |
| Even | $1\bmod3$ | 1 |

If that index is t, three more right operands give $C_t H H H=(H^{[t]}H)H$. Expanding $(H a)H=a H(R a)$ repeatedly exposes $H H H$. The particular value of t has disappeared. There are at least seven operands available.

## A four-state return with no numerals

Let $(a,b)$ stand for $H(R^{[a]} H)(R^{[b]} H)$. For $a=0$ the next pair is $(b,1)$. For positive a we get

$$ (R^{[a]} H)(R^{[b]} H)(R^{[a+1]} H). $$

Reduce the first two factors by replacing $(u,v)$ initially $(a,b)$ with $(v,u-1)$ while $u>0$. Each replacement decreases the sum. Upon reaching $(0,v)$ the new pair is $(v,a+1)$. Starting from $H H H$ gives the path

~~~text
(0,0) (0,1) (1,1) (0,2) (2,1) (0,3) (3,1) (1,4) (3,2)
(0,4) (4,1) (2,5) (3,3) (0,4) ...
~~~

Every transition spends a contraction. This proves failure once the one-or-two law holds.

## The infinite product table

The [checker](../more634.py) verifies the law by induction using two alphabets, Y and V. Write $[x]_p=\lambda z.x^{[p]}z$. Ordinary data are bare $Y_i,V_i$, their composition powers of count at least 40, and numerals of index at least 40. Only the captured M occurs inside the letters. Counts and indices are positive powers of n. Numeral application raises a numeral index to a power, or multiplies a composition length. The remaining single calls use

$$
\begin{aligned}
Y_0 b &= b M, &
V_i b &= b Y_i, &
Y_{i+1}b &= (Y_i b)V_i.
\end{aligned}
$$

Ordinary products terminate and return ordinary data. To see it assign heights 0 to numerals, $2i+1$ to $Y_i$ and $2i+2$ to $V_i$. Powers keep height. Up to maximum height d, a positive operator returns a result strictly below d. First handle the top operator on any lower operand. The right sides involve only lower products. Next handle a top operand in increasing positive left height. For the first two formulas use top on lower. In the third formula the first call uses a smaller left height and the final argument is lower. Further copies have lower operands. This proves the claim by induction from ordinary numeral arithmetic. All representative blocks also normalize in isolation, by expanding on a fresh variable. Each Y or V body on that variable leaves it at the head with ordinary operands.

We also admit H on the right, with two initial rules

$$ V_i H=Y_{i+1},\qquad Y_1 H=M V_0 Y_0. $$

For higher Y use the same recurrence. These rules terminate by descent in i followed by ordinary products. The bare call $Y_0 H$ has no table entry. A proposed proof requiring that entry fails.

### What the machine checks

1. On odd inputs retain count residues modulo four and try height stride two. On even inputs use modulus sixty and stride three. For these moduli $q^p$ is determined by the two residues when $p\ge40$. On the factors 4, 3 and 5 nonunits vanish and unit periods divide 4. For each of the 32 input classes the checker starts from residues of $n^1,\ldots,n^8$ and checks closure under multiplication and exponentiation. Bare letters have count code one and long counts have code modulus plus residue.
2. To guess a product, reduce each height at least 16 to its representative from 16 onward modulo the stride. Evaluate this finite pair and then try increasing either height separately by one stride. Propose a constant answer or a height following one of the inputs with a constant offset. This finite sampling supplies no theorem.
3. For each proposed bare product verify equality with its unfolded right side. Test 0 through 23 literally, and every height $24+r+d i$ with $0\le r<d$ and d the stride. Keep independent symbolic variables i and j for the two inputs. A lookup can inspect a small constant or a large residue. Any symbolic index which might need a lookup below 16 fails. Both modes of every right letter, all numerical residues and the special right operand H are included, with the single exclusion above.
4. To apply a long power, demand a repeated state in at most 40 bare steps. Require exact agreement of the tags, including the symbolic variable and offset. If the cycle begins at u and has period e dividing the modulus, select the state at $u+((p-u)\bmod e)$. This is valid for each actual count p in its residue class, since the first 40 steps are mandatory. The periods used range from one to six.

Soundness follows by induction on the terminating product evaluations. Each use of a smaller product in an unfolding gets the class returned by the candidate table. Each actual step in a power therefore follows its proposed transition. A repeated abstract state permits skipping whole cycles even though the concrete counts may change. The verifier establishes **373,118** bare-product equations and then appends H to each symbolic high Y row until it reaches a numeral, yielding the law in the first table.

## Scope and replay

The proof also covers $H^{[k]}J$ for each fixed $k\ge0$, since each new wrapper on input M retains the previous call on M. We can replace the input by an application tree of the input numeral, and append further such trees. Each such tree has index at least n on this tail. Every argument is retained. The [recognizer](../more634.py) also accepts the source spellings of $H J$ and $J$ with the duplicators left unreduced.

~~~sh
python3 -B more634.py
python3 -B -m unittest test_more634
~~~

[The tests](../test_more634.py) check the original rank, open reductions, the pure loop and every residue certificate. The induction principles and reduction to the right-operand list are handwritten.

## 18675781. A second family needs only six finite products

~~~text
37.18675781   0100011010000001011001110000110110110
              (λx.x x) (λa b.b (a (λz.z b)) a)
~~~

**Partiality theorem.** Every positive multiple of sixty gives no full normal form. This removes the source from the total race. Its unrestricted record remains open. The evaluation and scoring conventions above apply.

Change the constructor to $K a b=b(a(R b))a$, still using $R a b=b a$. Write $T_j=R^{[j]}M$, $F_i=K^{[i]}T_2$. The first call of $K T_1$ inside the source suffices. Put $X=K T_1$, so $X b=b(M b)T_1$. Then

$$K K M=X^{[n]}K\leadsto X K=K(M K)T_1=(M K)T_2(M K)=F_n M(M K).$$

Here an arrow with a wave means occurrence inside a forward reduct. From $F_n M$ one can reach $F_6 T_{n-6}$ by repeatedly retaining the subcall $F_{i-1}(R b)$ of $F_i b$. In the rest of the proof we show that even this subcall cannot normalize.

N denotes numerals of index a positive multiple of sixty at least n. Use $P_i=[T_i]_p$ and $B_i=[F_i]_p$ for any count p of the same kind. The index and count classes are preserved by multiplication and exponentiation. The needed formulas are

$$ T_i T_j=T_{i-1} T_{j-1}\quad (i,j>0),\qquad
 F_i T_j=(F_{i-1} T_{j+1})T_{j-1} F_{i-1}\quad (i,j>0).$$

For the first identity expand both reversals. In the second one expand K followed by the outside reversal.

### What repeated reversals can do

Products of letters T and their powers stay in this alphabet, counting N at height zero. A positive left operator gives height strictly less than the maximum of the two heights. Prove this by height induction. A highest operator on lower data appends a lower operand. When the operand is highest, the first reversal gives a highest operator on lower data. Further copies have lower data. The numerical row is ordinary multiplication of counts or exponentiation.

Thus $P_1 T_j=N$ for $j\le n$, since appending p copies of M lowers the height to zero and preserves it there. Also $P_2 T_j$ gives N or $P_1$ for $j\le n$, by appending p copies of $T_1$. This lowers height down to at most one. A positive product here always gives a long power or a numeral, by induction on the same applications.

For $2\le i\le n$, we have $P_i T_i=P_1$. In fact the first $T_i$ gives N by cancellation, the second $P_{i-1}$. At $i=2$ these two outcomes alternate. At higher i the third gives $P_{i-1} T_{i-1}=P_1$ by induction, then $P_1 T_{i-1}=N$ restarts the cycle. The count is divisible by both two and three.

### The six checks and the descent

The six special products in **finite** in [more634.py](../more634.py) are

$$
\begin{aligned}
F_2 P_1 &= B_1, & F_2 B_1 &= P_1, & B_1 F_3 &= P_2,\\
F_4 P_2 &= B_3, & F_4 M &\uparrow, & F_4 B_3 &\uparrow .
\end{aligned}
$$

The arrows mean no full normal form. The checker uses exact trees with constructors R, K applied to one argument, N and long powers. A numeral on a tree forms a long power, flattening nested powers. A reversal appends its parameter. A K node uses the three applications in its definition. A long power needs an orbit repeat within sixty mandatory calls with period dividing sixty. A repeated pending product proves failure by [the active product argument](630-more.md#18677956-let-the-orbit-choose-the-modulus). Completed calls are valid for every representative of the tags. Each pending edge reaches its child under at least one contraction. Under the assumption of strong normalization this would give a strictly decreasing maximal reduction length forever.

Now follow the single diagonal $i+j=n$.

1. For $i=1$, the first factor $F_0 T_{j+1}=P_{j-1}$, so $F_1 T_j=P_1 T_2=N$.
2. For $i=2$ we obtain $P_{j-1} F_1$. This appends p copies of $T_{j-2}$. The first gives N by the level-one formula, which holds also at this shorter height. From N the next three give $P_{j-2},P_1,N$. Thus the result is $P_1$.
3. For $i=3$ we obtain $P_1 T_{j-1} F_2=B_2$.
4. For $i=4$ we obtain $B_2 T_{j-1} F_3$. The first $F_2$ on $T_{j-1}$ gives $P_1$ by step 2. Subsequent copies alternate $B_1,P_1$, finishing at $B_1$. The last factor gives $B_1 F_3=P_2$.
5. For $i=5$ we obtain $P_2 T_{j-1} F_4$. If the prefix yields $P_1$, this exposes $F_4 M$, impossible. Otherwise N gives $B_4$.
6. For $i=6$ we are forced to compute $B_4 T_{j-1}$. The first copy yields $P_2$ by step 4, the second $B_3$, the third exposes $F_4 B_3$. This is the other impossible product.

Steps 1 through 4 use only inequalities on j. They hold whenever $j\ge 10$ and $i+j\le n$ by the same induction, since step 2 also uses step 1 at $j-2$ and step 4 uses step 2 at $j-1$. More explicitly the lower cutoffs for those four steps may be taken as 3, 5, 5 and 6 respectively. All needed heights meet the cutoffs. The same proof works with M replaced by a pure input tree and further numerical operands appended, since such a tree still has index a positive multiple of sixty on this progression. The identities and the unbounded induction are handwritten.
