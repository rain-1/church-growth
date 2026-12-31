# 638. A moving boundary in a table of reversals

~~~text
37.18675781  0100011010000001011001110000110110110
             (λx.x x) (λa b.b (a (λz.z b)) a)

37.18672415  0100011010000001011100110110000110110
             (λx.x x) (λa b.a (b a) (λz.z b))
~~~

Supply $M=C_n=\lambda f u.f^{[n]}u$ at no cost. Brackets mean iteration and $[f]_r=\lambda u.f^{[r]}u$. Use full normal-order β reduction including under binders without η, scoring only a literal Church numeral up to renaming. Take the largest index earned through the cutoff, starting at $-1$.

**18675781 has no full normal form for every $n\ge240$.** Hence its record is eventually constant. [634](634-more.md#18675781-a-second-family-needs-only-six-finite-products) established this failure on multiples of sixty. Extending to even inputs requires a new automatic induction on reversal heights. On odd inputs the crucial subcalculation can first fail at a level growing linearly with n.

For **18672415** we [resolve the rest of the odd inputs](#the-other-permutation-on-odd-inputs). It returns a numeral on every odd input coprime to three from 240 onward. Together with [633](633-fixed.md#the-other-source-18672415) this decides the whole odd tail. The even branch and unrestricted record remain open.

## A forced diagonal

For the first program write $R a b=b a$, $K a b=b(a(R b))a$, $T_j=R^{[j]}M$, $F_i=K^{[i]}T_2$. Positive inputs use every binder. Thus a subcalculation with an infinite reduction excludes a full normal form by [nonerasure](224-relay.md#why-an-eager-execution-can-refute-full-normalization). We write $u\leadsto v$ when a forward reduct contains v.

Put $X=K T_1$. As $X b=b(M b)T_1$ we have

$$ K K M = X^{[n]} K\leadsto X K=K(M K)T_1=F_n M(M K). $$

In $F_i y=y(F_{i-1}(R y))F_{i-1}$ we can keep the inner subcall. Hence $F_n M$ exposes every $F_i T_j$ with $i+j=n$. For $i,j>0$ the full identity is

$$ F_i T_j=(F_{i-1}T_{j+1})T_{j-1} F_{i-1}. \tag{1}$$

Use N for a large numeral, $P_j=[T_j]_p$ at positive height j and $B_i=[F_i]_p$, where all indices of numerals and all power counts are positive powers of n, at least n. This invariant follows from $C_a C_b=C_{b^a}$ and multiplication of waiting counts. Occurrences of a class need not have the same indices or counts.

Reversal application satisfies $T_i T_j=T_{i-1}T_{j-1}$ at positive heights. Thus equal heights give N, a smaller left height gives $P_{j-i}$, and a larger one gives $P_{i-j-1}$, writing $P_0$ for N. Acting by $P_i$ appends p copies of $T_{i-1}$ to the right of its argument. As in [634](634-more.md#what-repeated-reversals-can-do), a product of reversals and their powers with positive left height has height strictly below the maximum. Indeed, first handle the top operator on lower arguments by appending lower data, then handle a top argument using that first result. Thus $P_1 T_j=N$ for $j\le n$. Similarly $P_2 T_j$ has height at most one for $j\le n$ and is N or $P_1$. Bare positive outputs cannot arise, by induction on the same applications.

## Odd inputs

Here **all power counts are odd**. Unless specified, reversal heights used below are at most n.

### A six-step recurrence

First $P_k T_k=N$ for positive k. At one use the preceding height bound. At higher k, appending $T_{k-1}$ starts at N after the first step, and alternates between N and $P_{k-1}$ by the result one level lower.

Three consequences will be useful.

1. For $k\ge2$, $P_k T_{k+1}=P_{k-1}$. The first two steps give $P_1,N$. An odd number of further appends remains.
2. If $P_2 T_{k-1}=P_1$ then $P_k T_{k+2}=N$ for $k\ge2$. The first three steps give $P_2,P_1,N$ and an even number of appends remains.
3. For $20\le j\le n$, $P_2 T_j=P_1$. The [finite check](../fixed638.py) supplies $20,\ldots,25$. For the step from $j-6$ to j put $l=j-2$. In $P_l T_1$ the first three steps give $P_{l-2},P_{l-3},N$ by parts 1 and 2, the latter using $P_2 T_{l-4}=P_1$. The remaining even count leaves N. In $P_2 T_j$ the first step gives $P_l$, hence the second N. The remaining odd count gives $P_1$.

### Why the coordinate is j minus twice i

Let $D(i,c)=F_i T_{2i+c}$, considering only cells $j=2i+c\ge1$ with $i+j\le n$. If the first factor of (1), namely $D(i-1,c+3)$, is N, then (1) becomes $P_{j-1} F_{i-1}$. For $j\ge3$ its first append gives **$D(i-1,c)$**. Thus a failure at this same offset propagates. A numerical answer propagates too, because an even number of appends of $T_{j-2}$ remains.

For $c\ge17$ and $i\ge2$ every such cell is N. At the first level $F_1 T_j=P_{j-1} T_{j-1} T_2=P_2$ for $j\ge2$. Thus $F_2 T_j=P_2 T_{j-1} F_1=P_1 F_1=N$ for $j\ge21$, using part 3 and the finite check. The preceding propagation proves the rest by induction on i.

The following smaller offsets now suffice. The entries are theorems for all $i\ge6$ where the cell exists. The [checker](../fixed638.py) establishes the bases at six. A dash in the numerical column means that the $c\ge17$ band suffices.

| n mod 3 | Numerical offsets below 17 needed | Further cells | Failure offset |
|---:|---|---|---:|
| 0 | $-6,-3,0,3,6,9,12,15$ | | $-9$ |
| 2 | $8,11,14$ | | 5 |
| 1 | — | $D(i,16)=P_{j-2}$ and $D(i,13)=B_{i-1}$ | 10 |

The first two lines follow by numerical and failure propagation. For the third line, at 16 the first append gives $P_{j-4}$ by induction. The second gives N by part 2 with $k=j-4$ and the six-step recurrence. The remaining odd count gives $P_{j-2}$. At 13, equation (1) begins with $P_{j-1} T_{j-1}=N$, giving $B_{i-1}$.

At offset 10, (1) starts with $B_{i-2} T_{j-1}$, demanding repeated action of $F_{i-2}$. The first gives $D(i-2,13)=B_{i-3}$. Thus the second forces $F_{i-2} B_{i-3}$. This argument for $i\ge8$ needs offset 13 at level six. The level-seven case is also checked directly in the tests.

For $a,b\ge3$ the product $F_a B_b$ has no full normal form. It exposes $F_1(R^{[a-1]}B_b)$. Put $Z=R^{[a-2]} B_b$. Since $T_2(R^{[a]}B_b)=M Z$, this last product exposes

$$ (R Z)(M Z)=(M Z)Z\leadsto Z Z\leadsto B_b B_b\leadsto F_b B_b. $$

The second-to-last descent cancels equal reversals. The final one keeps the innermost of the repeated calls. This gives an infinite reduction.

Finally choose the failure offset c from the row for n and $i=(n-c)/3$. This is an integer at least eight, $j=2i+c>0$ and $i+j=n$. The bad product lies on the forced diagonal of the actual program.

## Even inputs

All six residues modulo twelve now fail at **bounded** levels. Here is the full computation requested from the verifier.

| n mod 12 | Level i where $F_i T_{n-i}$ fails | Number of symbolic reversal equations |
|---:|---:|---:|
| 0 | 6 | 6 |
| 2 | 6 | 35 |
| 4 | 5 | 61 |
| 6 | 6 | 8 |
| 8 | 7 | 92 |
| 10 | 5 | 27 |

### What the checker is allowed to conclude

The [product engine](../fixed638.py) works with exact constructor trees, modulo the following information. It keeps numeral indices and long power counts modulo twelve, with bare operators separate. This suffices for multiplication and for the exponentiation rule, since modulo four and three the periods divide twelve after exponent two. Every numeral produced by a numerical application has the residue of $n^n$ here. For even n the exponent is even and at least two, so this is zero modulo four and either zero or one modulo three. For odd n in the preceding section, raising the numerical index to an odd exponent preserves its residue, while waiting counts still need explicit residues. A bare $T_i$ can therefore abbreviate i reversals over any bottom numeral of the input class.

A bare reversal appends its parameter. A bare K node uses the three applications in its body. The engine first evaluates both children, including subproducts that would otherwise be deferred. For a long power it iterates the bare call until an exact tag repeats. The number of tested calls cannot exceed 240 and the period must divide twelve. With first repeat at positions a and $a+d$ use the result at $a+((p-a)\bmod d)$.

Every completed product is sound by induction in completion order. This includes further iterations on different representatives of the same tag. Failure is detected by a repeated **pending** product. Every traversed edge exposes a demanded subproduct after at least one contraction, and every tested iteration is present at the minimum count. Completed siblings work uniformly, so the pending path can be repeated indefinitely. This is the [active product criterion](630-more.md#18677956-let-the-orbit-choose-the-modulus) in the nonerasing calculus. Arbitrary large heights still need a separate justification.

### A finite proof of products on variable heights

The main calculation uses $n=12m+r$ with unbounded m. To express a height n plus an offset, encode $12m$ by the sentinel 1200. All large indices are in a checked small interval around it, disjoint from literal heights. No comparison depends on the value of m. In particular cancellation of two positive reversal heights takes differences, which are literal if both are marked and marked if only one is. The sentinel exceeds any literal in the computation. A bare T and its parameter use exactly one fewer reversal, preserving the offset. Every marked height used is at most n, which licenses the $P_1$ shortcut.

When computing $[T_i]_p T_j$ with a variable maximum height h, the verifier uses a proposed table. Its keys record each height as a small literal or as $h+d$ with $-10\le d\le0$, the exponent residue, and $h\bmod6$. These equations use their **own** variable h, independent of n except for $h\le n$. They concern all $36\le h\le n$.

1. For a key with residue r sample $h=48+r$. Propose either a small constant answer or a height with a fixed offset from h. Test every admissible literal h from 36 to 95. This finite bridge uses the ordinary engine without the table.
2. At $h\ge96$ use the sentinel for $h-r$. Iterate $T_i$ on $T_j$ one step at a time to verify the proposed equation. Every use of another proposed equation must have strictly smaller maximum $h'$ with $h-18\le h'<h$. Add every such key to the work list. Other products use only the ordinary rules. The labels of repeated states must agree exactly, even in their offsets.
3. Sometimes the same exponent and reversal tag return **six levels lower**. The first such descending segment in each of the three exceptional equations takes four calls. The left operator then has fixed small height. All steps of the segment can be translated down by six, using the same residues and lower equations. At the final translation the effective maximum is at least $54+r$, so every dependency is at height at least 36. Every state in the segment has a marked height. The left height is at most ten. A bare right operand cancels this fixed height, and a powered one invokes a lower equation with the small predecessor. Thus the marked heights, all at least $54-30=24$ during these translations, stay separate from the literals at most ten. Stop after executing the segment at effective maximum $54+r$ and run the rest literally.

For step 3 let s be the length of the path including the first descending segment, and $\delta\le6$ its length alone. The extra segments cost $\delta(h-54-r)/6$ calls. The power count is at least $n\ge h$, so **at least $54+r-s$ calls remain**. The literal orbit must repeat by then. Its period divides twelve and is also required to divide $\delta$. Hence the remaining exponent can be read modulo that period as $p-s$. This justifies skipping all extra segments without assuming a fixed period of the descending part.

After exhausting the work list, induction on h validates every call, regardless of the order in which the verifier visited the 229 keys. All arithmetic shortcuts and cycle checks are exact on the output classes. Neither the finite sample nor an unverified period can close a case.

### A split for multiples of six

For these two residues, $P_2 T_{n-6}$ only needs the alternatives N or $P_1$. The checker proves $F_4 T_{n-4}=F_4 T_{n-7}=P_2$, $F_4 P_2=B_3$, and failure of $F_4 M$ and $F_4 B_3$. All the displayed power counts here have residue zero modulo twelve. Now $F_5 T_{n-5}=P_2 T_{n-6} F_4$. If the prefix returns $P_1$, its first append exposes $F_4 M$. If it returns N we get $B_4$, so the next level demands $B_4 T_{n-7}$. Its first two products give $P_2,B_3$ and the third fails. This proof allows a fresh choice of representative on each use of a class.

The remaining four residues close directly by the pending-product test. The theorem extends to an initial argument built from a nonempty application tree of the input, with any further such operands. The initial index is at least n on the tail, and the extra operands preserve the nonerasing obstruction.

## The other permutation on odd inputs

For 18672415 put $H x y=x(y x)(R y)$ and $Y_i=H^{[i]} M$. [The previous reduction](633-fixed.md#the-other-source-18672415) gives $Y_{2n} T_2$ as the answer. We show that this is numerical whenever n is odd, at least 240 and coprime to three.

Use four classes in addition to N. Here M remains the specific input and each displayed power has a count at least n, odd and coprime to three. Multiplication and exponentiation preserve these conditions.

$$
 A=[R N]_p,\qquad B=[R A]_p,\qquad C=[T_2]_p,\qquad D=[R C]_p .
$$

Any numeral on A, B, C or D preserves that class by multiplying counts. Products simplify by appending an odd number of operands.

* $A N=A A=N$. For the second, the first appended numeral already gives N. Thus appending A to a numeral alternates A and N.
* $B N=A$ by this alternation. Further appends of numerals reach N. In particular $A(R A)=A(R B)=N$, since the first append yields A or B and there are at least two more.
* $Y_1 y=M(y M)(R y)$. This gives the three-cycle $N\to A\to B\to N$ by the preceding rules.

### The two columns and the square

Every $Y_i$ at positive height sends N to A. From height two it sends A to N. Also $Y_i Y_j=N$ at positive heights and $Y_i[Y_i]_p=N$ for each allowed p.

Build this table by increasing maximum height d. At the first height we already have the three-cycle. For $d>1$ compute

$$ Y_d N=Y_{d-1}(N Y_{d-1})(R N)=A $$

by the preceding powered diagonal. Also $A Y_{d-1}=N$ since the first numeral gives A and the next N. Hence $Y_d A=A(R A)=N$.

Within the positive square of heights through d use increasing sum. For $i=1$, $Y_1 Y_j=A(R Y_j)=N$. Indeed the first two appended numerals give a power of $Y_j$ then its iteration on a numeral. At $j=1$ the three-cycle gives N, A or B. At larger j the result is A by odd alternation. Further numerical operands therefore suffice. For $i>1$ use

$$ Y_i Y_j=Y_{i-1}(Y_j Y_{i-1})(R Y_j)=Y_{i-1} N(R Y_j)=N. $$

At the powered diagonal for $d>1$, $[Y_d]_p Y_{d-1}$ first gives N and then performs an even number of alternating steps, returning N. Hence $Y_d[Y_d]_p=A(R[Y_d]_p)=N$ by the same append argument. At one, $[Y_1]_p M$ is either A or B since the count is coprime to three. The A prefix works as before. In the B case, $B(R[Y_1]_p)$ starts with $A[Y_1]_p=N$ by appending numerals. The remaining even count appends A, yielding N. This closes the induction.

### The last two reversals

For $i\ge3$,

$$ Y_i T_1=Y_{i-1}(Y_{i-1} M)T_2=N T_2=C .$$

We have $C T_1=C T_2=C C=N$. Indeed $T_1 T_1$ and $T_2 T_1$ both give N, as does $A T_1$, so appending $T_1$ alternates from N through A. In the third case the first append gives $C T_1=N$ as well.

For $i\ge4$, $C Y_{i-1}$ starts by producing C on the first $T_1$, then N, followed by an odd number of further appends producing A. Thus $Y_i C=Y_{i-1} A (R C)=D$. Finally for $i\ge5$,

$$ Y_i T_2=Y_{i-1}(Y_{i-1} T_1)T_3=D T_3=N . $$

Indeed the first C appended to $T_3$ gives $C T_2=N$, and the remaining even count alternates C and N. This proves the claimed numerical answer. The induction computes actual counts by elementary operations and counted scans of earlier cells. There are polynomially many stages in n, hence the odd-input scores lie eventually below $F_{\omega\cdot2}$ by [the table budget](609-arguments.md#the-cost-of-a-finite-table-of-product-rules). This bound says nothing about possible even scores.

## Reproduction and limits

~~~sh
python3 -B fixed638.py
python3 -B -m unittest test_fixed638
~~~

[The checker](../fixed638.py) and [tests](../test_fixed638.py) address 18675781. They verify the source, odd induction bases, even symbolic obligations and active cycles. The proofs of uniformity, the moving boundary argument, and the separate analysis of 18672415 are handwritten. None of the failure results assert divergence before weak head. The starting cutoff 240 leaves room for finite checks and has no minimality claim.
