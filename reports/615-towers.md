# 615. Two towers that grow back at the bottom

The first and fourth [remaining 37-bit contenders](../results/round614/open37.csv) both lose to Clock. One never reaches a weak head on the tail. For the other, odd inputs force a related loop. Even inputs admit a ceiling by an application calculus with a very short list of exceptional cases.

~~~text
37.13762644  0001000101101010011000000101101110110
             λm.(λx.x x x) (m (λa b.b m a))

37.13774143  0001011000011010011000000101101110110
             λm.m (λx.x x) (m (λa b.b m a))
~~~

Supply $M=C_n=\lambda f x.f^{[n]}x$ at no cost. Brackets mean iteration. Use full normal-order β reduction including under binders, without η. Only a literal $C_j$ earns j. Keep the highest j achieved through cutoff N starting at $-1$. Failure at weak head means that call by name cannot reach even a first lambda.

**Theorem.** Take $n\ge5$, $q=n^n$, $n\le a\le q^2$, with a of n's parity. Define

$$ T x y=y\,M\,x,\qquad U=T^{[a]},\qquad \Delta x=x x,\qquad w=aq. $$

Write $T^{[a]}$ alone for the abstraction waiting for its argument. Then

1. $\Delta^{[k]} U$ diverges at weak head for every $k\ge2$.
2. $U U U$ diverges at weak head for odd n when $a\le2q-1$. On even inputs its possible scores have a uniform upper bound eventually below $L^{[2]}(n)$, where $L=F_{\omega\cdot2}$ in [our convention](167-landmarks.md).

The original programs use $a=n$ and the second uses $k=n$. Thus both records eventually lose even to [the total program B](297-fixed.md). The notation B below is local. The even estimate leaves the exact hit set of the first program open.

## A pair of descending heights

Put $Y_i=T^{[i]}M$, $V_i=T^{[i]}U$, $B=V_1$, $C=V_2$. For either tower X and either tower Z,

$$X_i z=z\,M\,X_{i-1},\qquad X_i Z_j=Z_{j-1}^{[q]}X_{i-1}\qquad (i,j>0).$$

This uses $M M=C_q$. For $j\ge2$ the inner pair is demanded. The other $q-1$ copies are strict appenders. In tracking a call we can swap the heights and subtract one from each, carrying the tower names with them. A second swap restores their order. At the boundary

$$V_i B=U^{[q]} V_{i-1}=V_{w+i-1},\qquad V_i U=Y_a V_{i-1}.$$

Here the chain grows back. In particular $U U=V_a$, the second square is $V_a V_a$, and the triple is $Y_a V_{a-1}$.

Each demanded transition includes a head contraction. Subsequent forward β reductions cannot increase a putative finite weak-head cost by the [head-step lemma](115-spine.md). When a pair returns a value to a waiting copy, group the preceding swap and the contraction of that pair *inside* the waiting copies. This avoids inferring failure from the bare pair that just returned successfully.

## Odd inputs. A formula outside the old strips

Keep odd n. Call M and numerals whose indices are positive powers of q numerical data. For $i>0$ allow bare $Y_i$ and its composition powers with exponent a positive power of q. Call i their level, numerals having level zero. By [303, sections 1–2](303-odd.md#1-the-numerical-towers) a single $Y_i$ on level j gives a powered block or numeral. In the following argument use $F(i,j)$ for its output level, with the right operand bare or powered as specified.

For $j\ge2$, start from the bare level $i-1$ and apply row $j-1$ exactly q times for bare input or an odd number at least $q+2$ for powered input. This follows by reducing the right operand on M first. The first call sees a bare block and all later calls see powered blocks or numerals. Rows one and two lower positive levels at least two by two. Starting on zero or one, a row $r\ge3$ goes to $r-1$, then the parity of $r-1$, alternating thereafter.

The old theorem controls gaps up to $2q-3$ and several particular distances. We need distances **arbitrarily far beyond** those.

**Far strip.** For $i\ge3$, $j\ge4$, $|i-j|\ge2q+5$, both right modes give

$$ F(i,j)=j\bmod2. $$

First let $i=3$ or 4 and j large. The first call in row $j-1$ starts on the bare level two or three. This means q decrements by two from $j-2$, giving $b=j-2-2q\ge6$. The second call therefore sees distance $2q+1$ and gives $b-2$. The third sees distance $2q+3$ and gives the parity of $b-2$. These are exactly the [exceptional distances of 303](303-odd.md#2-two-exceptional-distances). An even number of calls remains, ending at the parity of j. For $i\ge5$ the first call uses $(j-1,i-1)$, still in the claimed region with smaller sum. It gives a low level. The remaining even count ends at the parity of j by alternation. This proves the formula.

### Returning from the bottom

For a numerical datum $N=C_t$,

$$ B N=T^{[v]},\qquad v=a n^t,\qquad B(T^{[v]})=Y_v U=Y_a Y_{v-1}.$$

The gap $v-1-a$ is at least $2q+5$, and $v-1$ is even. By the far strip, the second B returns a numerical datum. Consequently $B^{[q]}M$ is $T^{[v]}$ for some odd $v\ge w$. We get

$$ C M=B^{[q]},\qquad C^{[2]}M=(B^{[q]}M)B=V_{v+1}.$$

Now $C V_{v+1}=V_v^{[q]}B$. The first copy yields $V_{w+v-1}$. The second requires the pair $(v,w+v-1)$, which swaps down to $(1,w)$ since v is odd. The resulting $B V_w$ forces

$$ V_{w-1} U=Y_a V_{w-2}.$$

After $a-1$ swaps we need $Y_1 V_{w-a-1}=V_{w-a-2}^{[q]}M$. For every $i\ge1$,

$$ V_{i+1}^{[2]} M=(V_i^{[q]}M)V_i.$$

Since $w-a-2\ge4$, this descends to the original $C^{[3]}M$. Thus **three calls of C on M diverge**, as does $B V_w$. The diagonal $V_a V_a$ descends to $B B=V_w$ with at least one further B waiting. This proves the squaring claim for odd inputs.

### How the triple gets caught

Here restrict $a\le2q-1$. The pair $Y_a V_{a-1}$ descends by an even number of swaps to $Y_5 V_4$. The needed inner calculation is short.

* $B Y_2=Y_1^{[q]} U$. The first $Y_1$ gives $Y_a M=Y_{a-1}^{[q]}$. The remaining $q-1$ decrements suffice because $a\le2q-1$. Further calls on level zero preserve it.
* Thus for $a\le2q-1$, $B Y_2$ is numerical, and so is $Y_3 C=B^{[q]}Y_2$ by the two-step B law. Next $V_3 Y_4=Y_3^{[q]} C$ is numerical since even numbers of $Y_3$ calls preserve numericality.
* Finally $Y_5 V_4=V_3^{[q]}Y_4$. After the first numerical result the second call gives $C^{[n^t]}$ for some $t\ge n$. The third calls this power on M and hence forces $C^{[3]}M$.

## Even inputs. A small algebra of pending operations

Keep even n. Write $\ell=n^q$. Use even numerals of index at least n. Call a composition count long if even and at least q. A **datum** is one of these numerals, a bare positive $Y_i$, or a power of one with even count at least n. A product of two data is a datum by the two-pass product induction of [303](303-odd.md#1-the-numerical-towers), whose closure proof works for arbitrary positive counts. The additional count invariant follows in that induction since numerical application multiplies counts or exponentiates indices, and $Y_i C_t$ uses $n^t\ge q$. We allow counts down to n because a numeral on a bare operator can give just n copies.

### Three exceptional levels and a collision

We need the even coupled theorem of [305](305-coupled.md#a-coupled-pair-that-forces-itself). Here are its consequences with the adjustment for a.

1. For even p at least n, $B^{[p]}M$ is a long power of $Y_h$, $h=v-3$ with v even and at least w. Indeed $B N=T^{[a n^t]}$ as before. On $T^{[v]}$ we get $Y_a Y_{v-1}=Y_{v-2}^{[q]}Y_{a-1}$, a long power of $Y_{v-3}$. An even positive level acting on a bare odd level gives a power of an odd level by the pair descent in 305. Each subsequent copy sees a powered odd level, whose even number of actions on M returns a numeral by [176](176-parity.md), so the new level is exactly $v-3$. Applying B again gives $N U=T^{[a t']}$ with $t'\ge\ell$ since the numerical return ends with $Y_1$ on numerical data or an equivalent product as in [140](140-coupled.md).
2. $C^{[2]}N$ is numerical. Indeed it gives $(B^{[n^t]}M)B$. The first $Y_h$ on B gives $Y_{h+w-1}$. The second gives a numeral by the [even table](305-coupled.md#the-even-table) at half-height coordinates $((h-1)/2,(h+w-1)/2)$. Their difference $w/2$ is even and at most $q^3/2<\ell-3$. This is where the upper bound on a enters. The remaining even count on a numeral is numerical by parity.
3. $V_3^{[p]}M$ is a long power of C for every positive p. The first call gives $C^{[q]}$. Each further call on such a power returns $N C$ with the new index again at least q, by the previous calculation.
4. **$C V_j$ diverges for odd $j\ge3$.** Its first two inner copies give the pair $(j-1,w+j-2)$ by the boundary rule. After $j-3$ swaps this is $(2,w+1)$, a return of the same kind. Thus $V_4^{[2]}M=(V_3^{[q]}M)V_3$ diverges by the third fact. By descent, $V_i^{[p]}M$ diverges at every $i\ge4,p\ge2$.

The diagonal $V_a V_a$ again forces $B V_w$ and hence $Y_a V_{w-2}$. Now $a-1$ swaps take us to $V_{w-a-1}Y_1$ with another copy of $V_{w-a-1}$ waiting. This last pair gives $M^{[q]} V_{w-a-2}=V_{w-a-2}^{[\ell]}$. The waiting copy applies it to M, forcing failure by fact 4. Every subsequent square demands its predecessor. This proves part 1.

### A termination test that avoids computing the large gaps

We could try to predict the exact output level of every mixed product $Y_i V_j$. There is a shortcut. Keep one more kind of value alongside the ordinary data. A **suspension** is $V_j^{[p]}$ at odd $j\ge1$ with p even and at least n. All suspensions normalize to a single binder with variable head, hence miss. The suspension count, too, may start at n.

The following rules compute either a value or a proof of failure before weak head. All operators used to force a failing operand are strict appenders, except that a numeral in operator position could hide failure under its first lambda. We use numerical application only on the indicated known values.

* **Read a value on M.** Data give data. A suspension gives data at index one, a long power of C at three, and failure above three, by facts 1, 3 and 4.
* **Apply C to a value x.** Compute $(x M)B$. Failure propagates. A power of C forces $C B=U^{[q]} B=V_{w+1}$ and then the divergent $C V_{w+1}$. A numeral gives a suspension at one. A powered or bare $Y_h$ gives data because $Y_h B=Y_{h+w-1}$ and the rest are ordinary products.
* **Apply data to a value x.** Numerals simply multiply counts or exponentiate numerical indices. For one $Y_h$ use $(x M)Y_{h-1}$. The only extra case from the first rule is a power of C applied to data, covered by the preceding rule. Repeat as needed.
* **Apply $V_i$ at even $i\ge4$ to a value x.** Compute $(x M)V_{i-1}$. Failure propagates. A power of C forces $C V_{i-1}$ and fails. A numeral gives an odd suspension. For a bare or powered $Y_h$ the first copy gives
  $$ Y_h V_{i-1}=V_{i-2}^{[q]}Y_{h-1}.$$
  This uses only the preceding even level, starting at C. Any other copies of $Y_h$ use the data rule.

The order of these rules matters. The C rule uses just ordinary products and the four facts. The data rule may call C. Each new positive even index needs only the earlier rules and a counted scan. We never invoke the current even level recursively on a new height. Finally the triple application at even n is

$$Y_a V_{a-1}=V_{a-2}^{[q]}Y_{a-1},$$

exactly an even row on a datum. This completes the evaluation argument.

### Paying for the scans

Use unary codes for sizes, levels and counts. All ordinary data products have a common eventual bound $F_{\omega+1}(x)$ from total size x. Indeed at maximum height d first compute positive operators on lower operands, then on top operands. Each stage is a bounded scan of earlier products, with a fixed number of elementary copying operations. Thus $F_{c(d+1)^2}(x)$ suffices for fixed c, absorbed by two $F_\omega$ calls since $x\ge d$. See [the height budget](609-arguments.md#the-cost-of-a-finite-table-of-product-rules).

The first three exceptional facts are effective. Alternate the displayed B actions, evaluating the ordinary products to get the actual numerical indices and powers. A C pair calls this B scan and then ordinary products. The $V_3$ scan invokes only the C pairs. Failure at a proved collision costs a single decision. Hence the first three value rules use a fixed nesting of counted scans over the data evaluator. Each additional even level adds a fixed number of scans over earlier procedures. If g bounds the cost and expanded output of one such call, x repetitions cost at most $g^{[x]}(x)$ after storing the count in x. A fixed number of successors covers overhead. Thus an index i through a costs at most $F_{\omega+c(i+1)}(x)$ for a fixed enlarged c.

All starting parameters including q, w and a are bounded by primitive recursive functions of n. Both the starting size and the finite offset $c(a+1)$ are eventually less than $L(n)$. This gives the stated $L^{[2]}(n)$ ceiling. A finite initial segment is absorbed when taking running maxima. Any fixed iterate of L is eventually beaten by the [three-step total reset](297-fixed.md).

## Scope of the automatic rule and replay

[The recognizer](../towers615.py) accepts a captured M given by any nonempty application tree of the free input. Such a tree has the input parity, on the positive tail has index at least the input, and is primitive recursive by $C_s C_t=C_{t^s}$. The a clock can be M, $M M$, or a product of two such indices via nested clocks. For the triple application the test restricts the product case to two copies of M, so $a\le q$ there. Replacing the captured n by a primitive recursive index in the cost argument leaves both initial size and offset eventually below L of the original input.

The square count can independently be a product of pure input trees. The test also accepts an explicit double square and any trailing operands in the divergent cases. The theorem does not decide the small exceptional inputs or compare individual even outputs of the triple. Its conclusion about the numerical record needs neither.

Run **python3 -B towers615.py** and **python3 -B -m unittest test_towers615 test_odd37**. The first command checks source identities, the swap arithmetic and 1,870 cells outside the old odd strips by unfolding the product recurrence, including the alternating tails. The tests check β identities, syntax and boundary choices. The proof for all heights and all large inputs is handwritten.
