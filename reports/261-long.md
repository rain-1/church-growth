# How two different towers erase a whole argument

[Rows 127 and 130](../results/strict42-round5.csv) return literal numerals on every Church input under full β-normalization without η. Write $M=C_n=\lambda f x.f^{[n]}x$, $R a b=b a$. Brackets denote composition powers. Zero and one are checked directly. For $n\ge2$ let N range over numerals with indices of the same parity as n, at least two.

The two programs start at M and perform n updates. Their inner towers repeat on **opposite sides** of an application.

| Row | Update at a | Auxiliary function |
|---:|---|---|
| 127 | $a H_a a M$ | $H_a b c=a c b$ |
| 130 | $(J_a^{[n]}a)a$ | $J_a b=R(a b)$ |

## 127. Repeat the argument

Suppose an update starts at $a=C_p$. Put $X_0=a$ and $X_i b=b^{[p]}X_{i-1}$ for $i>0$. Then $H_a X_{i-1}=X_i$. The answer is $X_p M$, a power of $X_{p-1}$ with count $n^p$. It has height $p-1$.

Here is the arithmetic needed to continue. Denote by $L(i,j)$ the resulting height when a long power of $X_i$ acts on a block of height j. A long power has count at least p and the parity of p. Positive right blocks have count k, any positive integer when p is even and any positive odd integer when p is odd. This makes pk long in either regime. Height zero is N. The claim is for $1\le i<p$ and $0\le j<p$.

| Parity of p | When $L(i,j)=i-1$ | Otherwise |
|---|---|---|
| Odd | $j=0$ | 0 |
| Even | $j=1$ or $j>0$ with parity different from i | 0 |

For a single copy write $S(i,j)$. Numeral arithmetic gives $S(i,0)=i-1$. At positive j and multiplicity k,

$$X_i(X_j^{[k]})=X_j^{[pk]}X_{i-1},\qquad S(i,j)=L(j,i-1).$$

This is a smaller sorted pair. To prove the table, substitute its proposed values on these smaller calls.

* For odd p, $S(1,j)=j-1$ for positive j, so a long count reaches zero and stays there. At $i\ge2$ every positive j goes to zero and zero goes to $i-1$. An odd count gives the stated result.
* For even p, level one always gives zero. At level two, positive j decreases by one until zero, then zero and one alternate. The even count is at least p, hence exceeds j. At $i\ge3$ a positive j of the same parity as i goes to $j-1$, which goes to zero. A positive j of opposite parity goes straight to zero. Zero and $i-1$ alternate. These are precisely the even entries.

Formally, at each maximum height i first establish all single calls on lower arguments, then their powers. For right height $j\ge i$ the smaller pair in the displayed equation is available, and one action drops below j. The rest use smaller maxima or the lower arguments already settled at i. This proves closure and the table simultaneously. Whenever a *long* action ends at positive height the resulting count is again long. For a single action on a numeral $C_s$ the count is $s^p$, and on a positive block use the smaller long call. In particular these statements hold even after a restart with $p>n$.

### Applying the table

Take $a=X_i^{[q]}$ with q long and $T=X_{i-1}$. Then $a H_a$ starts with $H_a^{[p]}T$ followed by $q-1$ applications of $X_i$. The first such application gives

$$X_i(H_a^{[p]}T)=(H_a^{[p]}T)^{[p]}T,\qquad
(H_a^{[p]}T)T=(a T)^{[p]}T.$$

Write $D=H_a^{[p]}T$. For every b we have $D b=(a b)^{[p]}T$. Let B be any such allowed power of T, allowing T itself. When $i>1$ there are two cases.

* At odd p, $a B$ is numerical. Thus $D B$ is another power of T. In particular $D^{[p]}T$ stays in that class. The remaining $q-2$ applications of $X_i$ alternate between powers of T and numerals by S. There are an odd number left, so $a H_a$ is numerical.
* At even p, $a B$ is a long power of T, so $D B$ is numerical by the long diagonal. Conversely $a N$ is numerical, hence $D N$ is a power of T. The p applications of D end at a power of T. The remaining $q-2$ applications of $X_i$ alternate as above. Their even number leaves $a H_a$ a long power of T. The count is long because on N the map D raises the numerical index by composition p times before acting on T. The same lower bound follows for $X_i N$ from $s^p$.

At $i=1$ all of this takes place at height zero. Now apply the last two operands a and M. At odd p we get $N a M$ of height $i-1$, by the odd column of L. Thus each subsequent update descends one level and the first n updates end at zero.

At even p we need only $i=p-1$, which is odd. If $i>1$, a long power of T on a gives height $i-2$ by L. On M this long block gives a numeral. At $i=1$ we have $N a M$, also numerical. Thus every **pair** of updates returns to a numeral, which may have a completely different index p. The proof restarts there. This is why the table is parameterized by the current p.

## 130. Repeat the payload

In this part all numerical leaves have index at least n, a lower bound preserved by arithmetic. Use levels $A=(R Y)^{[q]}$ with q at least n and of the input parity. The child Y is another level or N. On the first update, $J_M b=R(M b)$ builds n levels starting from M. The last application to M opens the outermost reversal and gives $M(M(J_M^{[n-1]}M))$, a composition power of the preceding level of count $n^2$. The remaining height is $n-1$.

At odd inputs we have a useful strengthening of [the pairing rule](260-restarts.md). **Any positive level on any other positive level gives a numeral**, provided both heights are below n and all counts are at least n. At left height one, append the numerical child at least n times. Each numerical operand removes one level until zero. Otherwise the first append applies the right block to the positive child, a smaller sum of heights. This gives a numeral. The remaining even number of appends pair off. The argument works with different numerical leaves and counts.

At a positive current state $a=(R Y)^{[q]}$, write

$$w_1=a a,\qquad w_{j+1}=a(R w_j).$$

We need $a w_n$. The initial diagonal is numerical by pairing. Each transition starts at $Y w_j$ then appends Y another $q-1$ times.

* When Y is numerical every w and the result are numerical.
* At even inputs with positive Y, $Y w_1$ is numerical. The remaining odd number of appends gives a long power of Y. From such a power w, $Y w$ is numerical too. Indeed if $Y=(R Z)^{[s]}$, the first append to w opens an even number of appends to Z, starting on Z itself. After the other $s-1$ appends there have been an odd number in all, so the diagonal and pairing give a numeral. Thus $w_n$ is a long power of Y. In $a w_n$ the first append gives $w_n Y$, numerical by the same diagonal calculation, and the remaining odd number gives a long power of Y.
* At odd inputs with positive Y of height one, $Y N$ is numerical, and the remaining even appends preserve this. At larger heights $Y N$ is positive, so the next append gives a numeral by the strengthened rule. The remaining odd number gives a long power of Y. Conversely, from a power of Y the first $Y w_j$ is numerical and the remaining even appends preserve it. Hence $w_n$ is numerical in either case since n is odd. The final $a w_n$ loses one level.

In each case the output has the child's height and every surviving power still has count at least n. After the first update the remaining $n-1$ updates therefore reach zero exactly.

[The checker](../restart42.py) recognizes both schemas with matching homogeneous clocks and seeds. In row 127 the last M can be any homogeneous numeral of the same parity. In row 130 the common clock and seed may be replaced together by another homogeneous numeral, with the height bound scaled accordingly. Run `python3 -m unittest test_round5_42.RoundFive.test_argument_powers test_round5_42.RoundFive.test_restarts`. The first test checks the height table by direct recursive composition for $2\le p\le17$. The all-input result uses the inductions above.
