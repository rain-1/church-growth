# 613. Moving the duplicator moves the last hit to fourteen

Take three programs starting at the Church numeral M and repeatedly applying their state to three operands. Each uses the state itself, a duplicator and an eraser. Merely **permuting those operands** changes the largest score from zero to eight to fourteen. One program diverges at infinitely many inputs. Its two companions normalize everywhere.

Use full normal-order β reduction including under lambdas, without η. Supply $M=C_n=\lambda f x.f^{[n]}x$ for free, starting at zero. Only a literal $C_j$ earns j. Keep the highest j through cutoff N, initially $-1$. Brackets denote iteration. Write $I x=x$, $K x y=x$, $D x=x x$. The first five sources have the form $\lambda m.m\,S\,m$ with the indicated suffix, so x in the table denotes the current state. Ranks are zero-based at 37 bits. The [archive](../results/round606/open37.csv) contains the BLC strings.

| Rank | Update $S x$ | Suffix | All numerical input → output pairs | All divergent inputs |
|---:|---|---|---|---|
| 17264516 | $x\,K\,x\,D$ | None | 0 → 0, 1 → 1, 2 → 2, 4 → 4, 8 → 8 | $n\equiv3\bmod6$ from nine |
| 17265768 | $x\,D\,x\,K$ | None | 0 → 0 | None |
| 17280981 | $x\,D\,K\,x$ | None | 0 → 0, 14 → 14 | None |
| 17787566 | $x\,K\,D$ | m | 2 → 4 | Odd n from three |
| 15245527 | $x\,K$ | m then D | 1 → 1 | None |

All listed divergences occur before weak head. All other inputs give a normal form. Three more [projection clocks](526-square.md) in the same archive, 18681012, 18891586 and 18904801, diverge before weak head at **every** input. The table covers the eight successful matches of the [new checker](../power613.py) on the open unrestricted queue. None of the 43 additional wide bounds on the [total shortlist](../results/round606/total37.csv) matched.

## Counting down through the current state

Write $K^d u$ for d successive constant wrappers around u. A state $K^d u$ receiving k operands, $k\le d$, drops k wrappers in a single update. The discarded operands can contain whole copies of the old state. Put $P_d=\lambda z.K^d z$ and $Q_i=\lambda z.D^{[i]} z$. Each $Q_i$ with $i>0$ normalizes to one binder with a variable-headed body. Indeed D merely duplicates such a body. Also $D K=K K$ and $D(K K)=K$, so $Q_i K$ alternates between $K K$ at odd i and K at even i.

At zero the first three sources return M. The other two give I and D respectively. At one the five answers in order are M, K, K, D and M, by direct reduction. Henceforth $n\ge2$.

### 17264516

The first step gives $M K M D=K^{n-1}M$. A state with at least three wrappers loses three. At the two exceptional depths,

$$S(K M)=M(K M)D=M,\qquad S(K^2 M)=M D=Q_n.$$

The first identity uses the fact that a positive composition power of a constant function fixes it.

* At $n=3k+1$ the first return to M is after $k+1$ updates. It recurs with that period. For a numerical hit we need $k+1$ to divide $n=3(k+1)-2$, giving four in this range.
* At $n=3k+2$ one wrapper survives after k subtractions, so the period is $k+2$. Divisibility into $3(k+2)-4$ gives two and eight.
* At $n=3k$, the state reaches $Q_n$ at step $k+1$. For even n this state is fixed by S since $K Q_n D=Q_n$. For odd n, the next state is $K D$ and the following one gives $D D$, diverging before weak head. At three there are only enough steps to reach $K D$. At every later odd multiple of three the divergence occurs, and every subsequent S demands its previous state.

Every positive-depth wrapper around M has an unused first binder and is distinct from $C_0$. Thus the listed hits are exhaustive.

### 17265768

Now the first update gives $M D M K=P_p$, where $p=d^{[n]}(n)$ for $d(t)=t^t$. Each squaring sends $C_t$ to $C_{t^t}$. The second update is $P_p D P_p K=K^{p-2}D$. Each remaining update removes three wrappers. Since $p\ge2^n n$ for $n\ge2$, at least one wrapper always remains, giving an explicit normalizing miss. This is the largest intermediate integer in the three calculations, and the final record is just zero.

### 17280981

Here $M D K M$ gives K for odd n and $K M$ for even n. On odd inputs K and $K K$ alternate under S, both misses. On even inputs

$$S(K M)=M K(K M)=K^{n+1} M,\qquad S(K^2 M)=M(K^2 M)=K^2 M.$$

Again a step drops three wrappers whenever possible. The only possible return to M requires $3\mid n+1$. In the other two residues the state either sticks at depth two or returns to depth one and starts over. Write $n=3k+2$. From M it takes two steps to depth $n+1$, then $k+1$ steps to remove all wrappers. The period is $k+3$. For a hit this must divide $3(k+3)-7$, so $k+3=7$. **The only positive hit is fourteen.**

### Two shorter updates

For 17787566, the first update gives $K^n D$. Subsequent moves drop two wrappers at a time. At $n=2$ we reach D exactly and the suffix gives $M M=C_4$. For larger even n at least one update remains after reaching D. It gives $D K D=K$ and then K is fixed. The suffix gives $K M$. For odd n from three, a step on $K D$ gives $D D$ and all subsequent updates and the suffix demand its head.

For 15245527, the first two moves give $P_n$ then $K^n K$. Removing $n-2$ wrappers leaves $K^2 K$. The two operands in the suffix give K.

## Three immediate head loops

Put $H_p x=x^{[p]}(\lambda a.x(x(K a)))$. The remaining sources are

| Rank | Source |
|---:|---|
| 18681012 | $D H_2$ |
| 18891586 | $(\lambda m.m(m m)) H_1$ |
| 18904801 | $(\lambda m.m m m) H_1$ |

For $p\ge1$ put $H=H_p$. We have $H(K a)=a$, hence

$$H H=H^{[p]}(\lambda a.H(H(K a)))\longrightarrow^*H^{[p]}H.$$

The last expansion uses only β reduction because H is an abstraction. Every H demands its operand to expose a weak head. The first head contraction thus returns to $H H$ either directly or after surrounding strict calls. By [the head-cost argument](115-spine.md) there is no weak head. In fact **any nontrivial application tree of H alone** fails, since its operator either already fails or is H demanding another failing tree.

## Why this entire application grammar has a primitive recursive ceiling

The [earlier application theorem](526-square.md) gives a computable representative, sometimes by replacing a proved divergent subterm with I. We can bound the work of constructing that representative by **primitive recursion**. This changes what can be inferred about the growth rate even when the exact laws above are unavailable.

Use the following fragment. Pure values are positive Church numerals, $P_d$ including $P_0=I$, and those values beneath any finite number of K wrappers. To these add positive powers $[G]_i=\lambda z.G^{[i]}z$ and their wrappers, where a step G has one of the forms

$$G x=x^{[p]}c,\qquad G x=x^{[p]}(\lambda b.x^{[q]}(K^s b)),\qquad G x=x^{[p]}x.$$

Here $p,q\ge1$, $s\ge0$ and c is pure. The last case obeys the second rule with $q=1,s=0$ on closed representatives, which are abstractions. Call the enlarged class H. Its values normalize. In particular a step on a fresh variable yields a variable head with normalizing children. The same property holds for repeated steps on that variable. Thus a bare positive power cannot be a numeral.

**One application.** Store all integers and the step parameters explicitly. Application and iteration on pure values use addition, multiplication, exponentiation, peeling a wrapper and bounded iteration. For example $C_i C_j=C_{j^i}$ and $C_i P_d=P_{id}$. A step on a pure input stays pure by [526](526-square.md). Evaluating an arbitrary finite number of steps on pure inputs is a primitive recursive operation, since the next update uses only the current coded state and the given parameters. A numeral on a power just multiplies counts. A projection adds wrappers. Any wrapped operator drops one wrapper.

It remains to apply $[F]_r$ to $[G]_i$, including the possibility of wrappers around the argument. Each step on a wrapper drops one. The first unwrapped F call with constant payload c gives $G^{[pi]}c$ and returns to pure values. For the other form,

$$F [G]_i=G^{[pi]} W,\qquad W=
\begin{cases}
 P_{s-iq}&iq\le s,\\
 [G]_{iq-s}&iq>s.
\end{cases}$$

The formula follows by spending $iq$ calls on $K^s b$ under the fresh binder. In the positive case we now need only G acting on **its own** powers.

Write $a,b,d$ for G's own parameters in place of $p,q,s$. At a self-call on positive index j with e pending G steps including the current one, the new index is $bj-d$ and the new count is $e-1+aj$. A nonpositive index returns to a projection. A constant payload goes straight to pure values. If the index fails to decrease, every later index also fails to decrease by monotonicity. There is always at least one pending strict call. The same head-cost argument proves divergence, so we may use the replacement from 526. In the remaining case the index drops by at least one.

This last observation supplies a quantitative bound. Starting at $j_0=iq-s>0$, there are at most $j_0$ self-updates before one of the exits. At most $pi+a j_0^2$ pending G steps can remain. Finish those on pure data and then the remaining F calls, or discard the entire divergent F call using I as representative. All these operations are bounded iterations of primitive recursive functions. The bound is uniform in the input codes, including the integer parameters. No test needs an unbounded search.

**Building whole programs.** [The checker](../power613.py) recognizes pure literals, the displayed steps, wrappers, applications, and explicit local bindings with arbitrary H data. An application of a lambda to a known datum can use that datum to evaluate the lambda body. A separate rule admits $Q_1(\ldots(Q_k(\lambda x.E))\ldots)\,V$ where each Q is a tree of numerical variables or positive numeral literals, V gives H data and E builds H data given any H value x. The number of iterations is the product of the Q indices. This permits nested loops and new instructions inside an update. The finite syntax fixes the depth of nested recurrences. The count of each loop is itself computed by an earlier primitive recursive prescription, so the result follows by induction on the accepted syntax.

The same numerical trees may supply the multipliers of p and q. A block $Q_1(\ldots(Q_k x)\ldots)$ standing in operator position contributes their product, while a chain of successive blocks adds counts. A final block in place of the payload is equivalent to the inner abstraction at $s=0$, since we use closed representatives that are themselves abstractions. The count expressions may not mention x or the binder b. A variable known only to be in H cannot be used as a numerical multiplier. The syntactic depth of constant wrappers s stays literal. Before matching, the checker strips identity redexes and also tries a bounded sequence of forward β reductions. This is safe because each variant retains any existing normal form.

Any actual literal answer survives the construction unchanged. Indeed a closed weak-head diverger cannot be forced in a terminating normal-order computation. All of its copies must disappear, so a substitution of I preserves any existing normal form in any larger context. The constructed representative may have spurious hits. For an upper bound use its numerical index or zero on a miss, including the case $K I=C_0$. The finite maximum of these bounds through N is primitive recursive, with the input zero covered by a constant. It falls eventually below $F_\omega$ and hence below $L=F_{\omega\cdot2}$ in [our convention](167-landmarks.md).

## Replay and limits

Run **python3 -B power613.py** and **python3 -B -m unittest test_square526** from the project root. The first command checks source identities, both queues and positive and negative syntax examples. It compares numerical predictions with the [independent graph reader](../negative42.py) through twenty on four updates and through two on 17265768. A shape mismatch by itself gives no termination verdict. The exact classifications and primitive recursive upper bound use the handwritten arguments above. No budget exhaustion counts as evidence.

The transfer test **python3 -B power613.py --transfer** reapplies the grammar to all 239 positive square-column rows in the [four earlier matrices](../results/round521/). All 15 at 38 bits, 24 at 39, 53 at 40 and 147 at 41 receive primitive recursive bounds. Some also have other proofs. These are quantitative checks of existing exclusions from universal growth. They do not settle the championship at those sizes.
