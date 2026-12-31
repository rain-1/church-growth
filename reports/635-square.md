# 635. A countdown that jumps at two

~~~text
37.13772261  0001011000011010000001100101101110110
             λm.m (λx.x x) (λa b.b (b m a))
~~~

Supply $M=C_n=\lambda f x.f^{[n]}x$ at no cost and use full normal-order β reduction including under binders without η. Only a literal numeral up to renaming earns an index. Brackets mean iteration and $[a]_q=\lambda z.a^{[q]}z$. Fix **even** $n\ge4$. Write $G a b=b(b M a)$, $U=G G$, $Y_i=G^{[i]} L$ where L is any even numeral of index at least four. The base L may change on each occurrence, while M inside G stays fixed. These are the first square and its ordinary data from [621](621-strip.md).

**Theorem.** Iterate U from any waiting power $[Y_i]_q$ with $i\ge2$ and even $q\ge4$. All these iterates normalize, and none is numerical. Each step from height $i\ge3$ returns a power of $Y_{i-1}$ with the same base. At two there is a jump. Write $[Y_2]_q M=C_r$. Then

$$U [Y_2]_q=[Y_{r-q-1}]_{q'}$$

with a possibly changed base and some even $q'\ge4$. In fact $r-q-1\ge4$. In this subsystem even large powers of the same parity cannot simply be replaced by a single count. If the count r here were replaced by q, a spurious return to the bottom would become possible.

**Scope.** The source squares U in its second step. It does not merely iterate U from this restricted family of data. The theorem solves an internal application problem and leaves the record of 13772261 open.

## A pair lemma for arbitrary towers

Use any even numeral of index at least four as a base at height zero. At each higher height allow $X=G a$ and $[X]_p$ with a of the preceding height and p even and at least four. These are ordinary data of [170](170-blocks.md). Their products terminate, and every product returns a numeral or a waiting power. Indeed the numeral rule is arithmetic, a bare call expands to three smaller products, and a power repeats applications. Powers on positive data multiply counts. A power of a numeral $C_k$ gives $C_{k^p}$. Every positive datum has one initial binder with variable head after normalization.

Write N for a numeral and $P_i$ for a waiting power of height i, putting $P_0=N$. Subscripts identify heights only. For a bare $X_i=G a$, write its parent power as $[a]_p$, flattening any existing powers by multiplication.

For any datum a of height h and even $q\ge2$, both

$$a^{[q]}C_t,\qquad a^{[q]}[a]_v$$

are numerals with indices at least $t+q+h$ and $v+q+h$ respectively, for even $t,v\ge4$. In the second assertion when a itself is powered, write $a=[b]_k$ and use the assertion for b with counts $kq,kv$. The same flattening works for the first. For a numeral of index k the answers are $t^{k^q}$ and $(k^v)^{k^q}$.

For the height step let $X=G a$. The identities

$$ X C_t=[a]_{t n^t},\qquad X [a]_v=a^{[v]}([a]_v M a) $$

give the first assertion for two copies of X. Indeed $[a]_v M$ is numerical of index $u\ge n+v+h$ and the remaining product is $a^{[v]}[a]_u$. Thus $X [a]_v$ returns a numeral of index at least $u+v+h$. Repeat pairs for the first assertion at X. Finally

$$X^{[2]}[X]_v=X^{[v+1]}([X]_v M a).$$

Here $[X]_v M=C_z$ with $z\ge n+v+h+1$. The first X on $[a]_z$ gives the numerical estimate above and the remaining v calls are pairs. This proves the second assertion too. In particular X sends numerals to its own parent powers and back, and every pair on a numeral increases the index.

## The power table

For $i,j\ge1$ a single step has the form

$$ X_i [X_j]_p = X_j^{[p]} [a]_{u},\qquad C_u=[X_j]_p M,\qquad X_i=G a.$$

The new count $u\ge n+p+j$ matters at height two. The following rules hold for all choices of bases.

* $X_1 P_j=N$ by the pair lemma, and $X_i P_1=N$ by the first rule and iteration.
* $X_2 P_j=P_{j-1}$ for $j\ge2$. The right side in the formula iterates $X_j$ on $P_1$. Its first call gives N. There remain $p-2$ paired calls and a final call on a numeral. The final count on $P_{j-1}$ is at least $p+3$ by the numeral formula.
* $X_i P_2$ for $i\ge3$ starts from $P_{i-1}$ and applies the preceding countdown p times. At zero, $X_2 N=P_1$. Thus if $p\ge i-1$ the result is N for odd i and $P_1$ for even i. Otherwise the result has height $i-1-p$.
* For $i,j\ge3$ the answer is N on opposite parities and $P_{j-1}$ on equal parities.

For the last rule induct on $i+j$. The first call of $X_j$ on $P_{i-1}$ uses the smaller sum. At $i=3$ its power count is at least j, so the preceding height-two rule agrees with the same parity test. If the first call gives N the remaining odd number of calls gives $P_{j-1}$. Otherwise the first output has height $i-2$ opposite in parity to j. At height one the next call gives N, and at height two the count must be sufficient. Here $i=4$ and the first call is $X_j P_3=X_3^{[u]}[b]_v$ for $X_j=G b$, with $u\ge n+p+j$. The last of these u steps follows an N after the preceding paired steps. More explicitly $X_3 P_{j-1}=N$ since j is odd, using the smaller sum and the sufficient count $v\ge n+u+3$ if needed. Then $u-2$ calls are paired, so the final count exceeds j. At heights above two use the induction hypothesis. After the second call has returned N all remaining calls are pairs. This proves the rule.

Consequently $X_i$ at $i\ge3$ reaches N in one or two steps from **any** power. For a starting height two with small p, the first answer has height $i-1-p$ opposite in parity to i. If this is two, the count has increased by at least three in each of p countdown steps, hence exceeds i, and the next call gives N. For a starting height three on equal parities the first output has height two and sufficiently large count by the same calculation with $X_3^{[u]}$ as above. For this last calculation i is odd, so $X_3 P_{i-1}=N$ on opposite parities, including the sufficient-count case $i=3$. This completes the exceptional checks.

## The jump

In fact the rule works on **every** powered ordinary tower $[X_i]_q$, including powers buried in its base. For $X_i=G a$ and $[X_i]_q M=C_r$ we need

$$U [X_i]_q=X_i^{[q]}[G]_r,\qquad
X_i [G]_r=G^{[r]}(Y_r a),\qquad Y_r=G^{[r]}M.$$

For $i\ge2$ the inner product $Y_r a$ has height of the same parity as i. When a is powered this follows from the power table, including the small-count exception for $Y_r P_2$, which still gives odd height. Here are the details for bare a.

For any bare right operand $X_j=G b$ with $j\ge4$ and bare left operand $X=G d$ expand

$$ X X_j=X_j(b^{[w]}d),\qquad w=n^{n+1}.$$

The inner iterate yields N or $P_{j-2}$. Flatten b if powered. Its first step produces a power or N, two more steps suffice to reach N by the power table, and it then alternates. Thus the product has height $j-1$ or $j-3$, with sufficient count at $j=4$. At $j=1$ the answer is N, and at $j=2$ it is $P_1$ since $b^{[w]}d=N$. For the remaining case $Y_r X_3=X_3(b^{[w]}Y_{r-1})$, b has height two. The first bare copy of b on $Y_{r-1}$ gives even height by the calculation at $j\ge4$, since $r\ge n+q+i$. The remaining odd number of countdown steps gives an odd power. Applying $X_3$ yields even height. This proves the parity observation.

For $i\ge3$, the first call on $[G]_r$ therefore produces a tall bare tower of parity i. The second gives a power of opposite parity, of height at least $r-3$. Here $r\ge n+q+i$, so it is above two. The third gives N. The remaining odd number of steps gives the parent power $P_{i-1}$ on the original tower. For $i=2$ the first call gives $Y_r$ based on the numeral $(G^{[r]}M)a$. The second gives $P_{r-3}$ since $Y_{r-1}^{[w]}a=P_{r-2}$ by the first call returning N. The remaining $q-2$ steps give height $r-q-1$. The last power has a pure base since every countdown product $X_2 P_j$ returns a power of the parent of the right tower.

## Where the source uses the jump

Write $W_j=G^{[j]}G$. By [the descent in 621](621-strip.md#how-to-get-trapped) the second square $U U$ exposes $W_2^{[2]} M$ in a reduct. That term equals

$$U^{[w]}((U^{[w]}M)U).$$

We need two more rules.

* If the top three levels of a bare tower $X_i=G X_k$, $k=i-1$, are bare and $i\ge10$, then $U X_i=P_{i-1}$ on its parent. Indeed $U X_i=X_i(X_k^{[w]}G)$. Write $X_k=G b$ with b bare. Then $X_k G=G(Y_1 b)$ with $Y_1=G M$. Since $Y_1 b=b(b M M)=b N$ by the pair lemma, this has height $k-1$. The second call gives a power of height $k-2$ or $k-4$. The third drops one level by the same-parity rule and the fourth returns N by opposite parity. The even remainder preserves N.
* For $h\ge10$ and $X_h=G d$, $[X_h]_p U$ is a power of its parent. In fact $X_h U=U(G^{[w]}d)$ has powered height $w+h-2$ by the preceding rule. The second call drops one level, the third gives N and the remaining odd number returns a parent power.

Now $U M=[G]_w$ and $U^{[2]}M=G^{[w+1]}(Y_1 Y_{w-1})$ has height $2w-1$, since $Y_1 Y_{w-1}=Y_{w-1} N$ as above. The next $w-2$ calls each descend one, giving powered height $w+1$. Supplying U descends to w. Of the outer w calls, the first $w-2$ reach powered height two. Write the actual operand there as $[X_2]_q$ and $[X_2]_q M=C_r$. The last two calls jump and then descend. **The exposed call $W_2^{[2]} M$ normalizes to a power of a pure tower at height $r-q-2\ge4$.** This is a result about an internal reduct. The behavior of higher towers, and of the source as a whole, is still open.

## Every finite iteration of the second tower on M

The same calculation proves **$W_2^{[d]} M$ normalizes for every d**. First observe that $U^{[p]} N$ is a powered ordinary tower of height at least two for every $p\ge3$. Indeed on $C_t$ the first call gives $[G]_v$ with $v=t n^t$, and the second gives a bare tower of height $2v-1$ by the same calculation as for M. The third gives a power and the countdown can never go below two. Also $U P_1=N$ since $X_1 [G]_r$ is a tall ordinary tower, its next $X_1$ call gives a power or N, and the next gives N permanently. Thus $U^{[p]}$ on any numeral or ordinary power gives a power of height at least two for $p\ge4$.

Take as states N, ordinary powers and $[U]_p$ with p even and at least four. The second tower $W_2=G U$ acts as follows.

* On N it gives $[U]_p$ by the numeral formula.
* On an ordinary power x it gives $x([U]_r)$ since $x M=C_r$. To see this is ordinary, write $x=[X_i]_p$ and $X_i=G a$. The first call gives $X_i[U]_r=U^{[r]}(([U]_r M)a)$. Its inner product has ordinary operands by the preceding observation, so it returns N or an ordinary power. All remaining calls are now on ordinary data.
* On $[U]_p$ it gives $U^{[p]}(([U]_p M)U)$. The inner operator is an ordinary power of height at least two. Such a power applied to U is ordinary, because its first bare call has the form $X_h U=U(G^{[w]}d)$ considered above. In this application only $w+h-1\ge10$ is needed for the bare rule. The remaining copies act on ordinary data.

This closes the induction. In particular every time the original descent passes through $W_2^{[w]} M$ on even inputs this internal subterm admits full normalization.

## Replay

Run **python3 -B square635.py** and **python3 -B -m unittest test_square635**. The [calculator](../square635.py) checks the source, then compares 6,336 finite product-height predictions against one unfolding, using a large representative count after the first step. [The tests](../test_square635.py) also check the arithmetic of the jump and refusal of a collapsed count. These are consistency checks. The unbounded inductions and the sufficient-count argument are handwritten.
