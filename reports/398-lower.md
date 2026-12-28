# 398. Doubling a hidden index forever

**All 18 open representatives among rows 2–24 of the [49-bit ledger](../results/residual49.tsv) lose to Melo.** Thirteen fail to normalize fully. Five have smaller normal forms. Row 22 also fails by its checked equivalence to row 20 in [396](396-residual.md). These are row numbers among the data, with the first source numbered one.

Use full β-normalization without η and count unshared BLC syntax bits. Write $M=C_2$, $\Delta=\lambda x.x x$, $C_n=\lambda f x.f^{[n]}x$, $K u=\lambda z.u$ with $z$ fresh. Application associates left. Powers in brackets denote iteration. Positive numeral application gives $C_m C_n\to^* C_{n^m}$. Put $A_1=2$ and $A_{i+1}=2^{A_i}$, so a left spine of $i$ copies of M yields $C_{A_i}$.

| Rows | Verdict |
|---|---|
| 2, 3, 6, 7, 13, 15, 16, 17, 18, 19, 20, 21, 23 | No full normal form |
| 9 | $35+28A_4$ bits |
| 10 | $6+29\cdot 2^{A_4^{A_6}}$ bits |
| 11 | $6+4A_{2A_9+1}$ bits |
| 12 | $13+22A_5$ bits |
| 24 | 43 bits |

The remarkable contrast is between rows 15 and 24. A repeated operation alternates between numerals and functions on all even numeral inputs. Its self-application produces a much harder input. One unused binder makes the resulting computation collapse to 43 bits.

## When an infinite β-path suffices

Call a term **relevant** if every binder has an occurrence in its body, the usual $\lambda I$ condition. For such a term, even open, existence of a full β-normal form implies strong normalization. Here is the short argument we use. Take a normal-order path to a normal form, which exists by standardization. Induct lexicographically on its length and the starting term size. In a lambda body or in any operand of a variable-headed application the induced normalization path has at most that length and the term is smaller. At a head redex $(\lambda x.u)v\,\vec w$, the head reduct $u[x:=v]\,\vec w$ is relevant and strongly normalizing by induction. So are $v$ and every $w_i$ because they occur in this reduct. The term $u$ is also strongly normalizing since substitution preserves each β-step. Thus an infinite reduction must eventually contract the head redex. The resulting term is a reduct of the original head reduct, by performing the intervening reductions in the substituted body, in every surviving copy of the operand, and in the suffix. This contradicts strong normalization.

Consequently, if a relevant core can reduce to a term **containing** a new instance of that core family, with a nonempty path repeatable indefinitely, no full normal form exists. The new instance need not be at the head. We use this only in the relevant part. An isolated unused outer lambda preserves failure of full normalization in its body. If we first reduce to a divergent term by any β-path, confluence rules out a normal form of the source. We do not infer weak-head divergence from this criterion.

## Row 13. A descent that secretly doubles its starting parameter

Rows 9–13 have an unused outer lambda and body $(\lambda t.t\,t\,t)T$. Here $T a b=b\,M\,(a b)$. Put $U=T T$ and $g_j=U^{[j]}M$, so $g_0=M$. Let $L_d=\lambda z.U^{[d]}z$ for positive $d$. Opening the source gives

$$
T T T \to^* M M (T M)(M U)
\to^* (T M)^{[4]} L_2.
$$

Although this fails to normalize, every $g_j$ acts numerically on numerals of index at least two. This follows by induction. If $g_j C_x$ gives $C_y$, then $(T g_j) C_x$ gives $C_{y^{2^x}}$. In particular, writing $g_j M\to^* C_{k_j}$,

$$
g_{j+1}=U g_j\to^* g_j M (T g_j)
\to^* C_{k_j}(T g_j).
$$

This is a positive finite power of an operation preserving numerals. Both the numerical property and the positive count follow.

Now consider $g_{j+1} L_d$. Reduce it to $(T g_j)^{[k_j]}L_d$ and work on the innermost application. There we get

$$
T g_j L_d \to^* L_d M (g_j L_d)\to^* g_d (g_j L_d).
$$

For $j>0$ this exposes the smaller request $g_j L_d$ as a subterm. At $j=0$ it exposes $g_d(M L_d)\to^* g_d L_{2d}$. The equality $M L_d\to^*L_{2d}$ is composition of unary maps. Thus a positive row index decreases to one, then the new row index is $d$ and the new argument index is **twice** $d$. This continues forever. The opening already contains $T M L_2\to^* g_2 L_4$. Relevance now excludes a full normal form.

## Rows 15, 23 and 24. Productive on every even input

Put

$$
E_x=\lambda z.z M x,\qquad Y x=x E_x,\qquad Z x=K(Y x).
$$

These expressions specify the syntax with $E_x$ inserted directly. Strip the unused outer binder. Rows 15, 23 and 24 reduce respectively to $Y Y Y$, $Y(Y Y)$ and $Z Z$.

For $n\ge2$ write $O_n=E_{C_n}$ and $h_n(a)=n^{2^a}$. Then $O_n C_a\to^* C_{h_n(a)}$ and $Y C_n\to^*C_n O_n$. More generally, if $Q=C_k O_n$ with $k\ge1$ then

$$
Y Q\to^* O_n^{[k]} E_Q,\qquad
O_n E_Q\to^* M M Q C_n\to^* O_n^{[4k]} C_n .
$$

There are $k-1$ remaining calls. Thus $Y^{[2]} C_n$ reduces to the numeral of index $h_n^{[5n-1]}(n)$. In particular for every even $j\ge2$, writing $P_j=\lambda z.Y^{[j]}z$, we have $P_j M\to^* C_{a_j}$ with $a_j$ even and positive.

The finite openings are $Y Y\to^* E_Y^{[4]}Y$ and $Y E_x\to^* E_x^{[4]}x$, both by way of $M M E_x x$ with $x=Y$ in the first. Since $Y M=M O_2$ up to β,

$$
E_Y Y \to^* Y M M M M \to^* C_{A_7},\qquad
E_Y C_{A_7}\to^* P_{2^{A_7}},\qquad
E_Y P_j\to^* P_{a_j}.
$$

Indeed $Y M M$ has index $h_2^{[2]}(2)=A_5$. These identities give $Y Y\to^*P_m$ for some even $m\ge2$.

For any even $j,r\ge2$,

$$
E_{P_r}P_j\to^* C_{a_j} P_r\to^* P_{r a_j}.
$$

It follows that $Y E_{P_r}\to^*E_{P_r}^{[4]}P_r\to^*P_d$ for another even $d\ge2$. Hence

$$
 Y P_r\to^*Y^{[r]}E_{P_r}\to^*Y^{[r-1]}P_d.
$$

Because $r\ge2$, this exposes another $Y P_d$. Row 23 reaches $Y P_m$ directly. Row 15 reaches $P_m Y\to^* Y^{[m-1]}P_m$ by reducing its innermost $Y Y$. Both relevant cores therefore fail to normalize.

**The spare binder in row 24.** For every $i\ge1$ and every argument $v$, $Z^{[i]}v\to^* K(Y v)$ since $Y(K u)\to^*u$. Now $Z Z\to^*K(K(E_Z^{[4]} Z))$. The successive four results under these lambdas are

$$
 Y M,\qquad C_{A_5} Z,\qquad Y M,\qquad C_{A_5} Z.
$$

The return at the third step uses $Z^{[A_5]} M Z\to^*Y M$. Thus the full normal form including the original unused binder is $\lambda a b c v w.v(\lambda z.z M v)$, of size 43.

## The other divergence certificates

**Rows 2 and 3.** Under two outer binders, with $z$ the inner variable, the bodies reduce to $B B$. The two choices are $B x=x z(x(M x))$ and $B x=z x(x(M x))$. Write $P_i=M^{[i]}B$. The term $B P_i$ produces a subterm $P_i P_{i+1}\to^*B^{[2^i]}P_{i+1}$, containing $B P_{i+1}$. These open cores are relevant.

**Rows 6 and 7.** Write $H x=x M x$ and $P_j=\lambda z.H^{[j]}z$. The inputs are $H H H(K H)$ and $H(H H)(K H)$. We have $H H\to^*C_{16}H\to^*P_{16}$. The map H sends numerals to numerals by $x\mapsto x^{2^x}$, so $H P_j\to^*C_a P_j\to^*P_{ja}$ where $a$ is the index of $P_j M$. Thus both prefixes before $K H$ reduce to positive powers. In the first one use $P_{16}H\to^*H^{[15]}(H H)$. Every outer H demands its input as head, and $H(K H)\to (K H) M(K H)\to H(K H)$ is a forced loop. This argument works despite the erasing binder.

**Rows 16, 17 and 19.** Each reduces to $B B$, with the following choices of B. The cores are relevant. The operator $\Delta$ sends $C_n$ to $C_{n^n}$.

* In 16 take $B y=y M\Delta y$. Thus $B M\to^*C_4\Delta M$ is a numeral $C_t$. Now $B B\to^*C_t\Delta B\to^*\Delta^{[t]}B$ contains $\Delta B\to B B$.
* In 17 take $B y=y(y M)\Delta$. Here $B M\to^*C_{16}\Delta=P$. Therefore $B B\to^*P(P M)\Delta\Delta$. The prefix $P(P M)$ reduces to a numeral $C_t$, so the result reaches $\Delta^{[t]}\Delta$ containing the usual loop $\Delta\Delta$.
* In 19 take $B y=\Delta(y M y)$. This preserves numerals since $C_n M C_n$ has index $n^{2^n}$. Put $P_j=\lambda z.B^{[j]}z$. Then $B B\to^*\Delta P_t\to P_t P_t$, with $t$ the index of $B M$. The term $P_j P_j$ exposes $B P_j\to^*\Delta P_{ja}$ where $a$ is the index of $P_j M$. This gives the next pair $P_{ja}P_{ja}$.

**Row 18.** Set $X x=x(x M)x$ and $R=\lambda y.y X$. The opening is $X R\to^*X(X X)R$. The action of X on numerals is $\chi(n)=n^{2^{n^2}}$. Thus $X X\to^*X(X M)X\to^*P_b$ for $P_j=\lambda z.X^{[j]}z$ and $b=\chi(\chi(2))$. Now $X P_b\to^*P_b(P_b M)P_b\to^*P_c$ with $c=b\chi^{[2b]}(2)$. Consequently $X R$ reaches $X^{[c]}R$, containing another $X R$. This core is relevant.

**Rows 20 and 21.** Row 20 reduces to $J(\lambda y.J y)$ with $J x=x(x M x)$. The operand β-reduces under the lambda to J itself. The pair $J J$ fails by [393](393-literal.md). Row 21 uses $W x=x(x M)(x x)$. Its erasing prefix reduces to $W(K W)\to^* W W$. Now the relevant pair $W W$ produces a copy of itself as an operand in one step. Row 22 is in the group of 20.

## Four exact readouts and the strict comparison

For each of 9–12 remove the unused outer binder, leaving $T T T$ after one contraction. The sizes in the table include that binder.

* **9.** $T x y=y M x y$. The core reaches $M M M M T T$, hence $T^{[A_4]}T$. The closed seed T costs 33. Each application adds 28 bits for the lambda, three applications, two copies of the nearest variable and M.
* **10.** $T x y=y x M y$. The core reaches $T M(T M M)M T$ with $T M M\to^* C_{A_4}$. It follows that the result reduces to $C_{A_4} M M C_{A_4} M T=C_b T$ up to β, where $b=2^{A_4^{A_6}}$. The body of $\lambda z.T^{[b]}z$ starts at two bits and grows by 29 per step. The extra bit comes from moving the single occurrence of z one binder farther away.
* **11.** $T x y=x M y y$. Write $Y_i=T^{[i]}T$, $B_i=Y_i M$. The core reaches $M M T T T\to^*Y_4 T$. We have $Y_{i+1}y\to^*B_i y y$. Thus $B_1\to^*C_{A_5}$ and $B_{i+1}\to^*B_i M M$, giving $B_i\to^*C_{A_{2i+3}}$ for $i\ge1$. Consequently $Y_4 T\to^*B_3 T T\to^*Y_{A_9}$. This yields $\lambda y.y^{[A_{2A_9+1}]}y$ before padding.
* **12.** $T x y=x y M y$. The core reaches $M M M M M T\to^*C_{A_5} T$. With $n=A_5$ the result is $\lambda z y.z\,y\,M\,y\cdots M\,y$ with n pairs of successive operands $M,y$. Each pair costs 22 bits.

All indicated readouts are normal by their rigid heads and normal operands. For a common bound take the increasing rows $f_0(x)=x^2$, $f_{i+1}(x)=f_i^{[x]}(2)$ from [386](386-melo.md). Thus $f_2(x)=A_{2x+1}$. The largest parameter above is $A_{2A_9+1}=f_2(A_9)$, since $A_4^{A_6}=2^{16A_6}<A_8$. In turn $f_2^{[2]}(2)=A_{2A_5+1}>A_9$, so $f_2(A_9)<f_3(3)<f_4(2)$. A squaring more than covers every linear readout factor, giving lengths below $f_5(2)$. Melo uses $F^{[A_6/2]}(2)$ with $F(x)=2^{f_x(2)}$ and $F(2)=A_6$. Already $F(F(2))>f_5(2)$, proving strict defeat in all five cases.

## Replay

~~~sh
python3 -BO lower49.py
~~~

The [checker](../lower49.py) reconstructs the exact source formulas, checks the representative set against the original ledger, verifies finite β-prefixes and checks small instances of the size recurrences. The inductions and unbounded comparisons are handwritten. This note covers only the indicated rows and makes no claim about terms outside the literal-two class.
