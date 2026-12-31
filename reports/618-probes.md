# 618. What a second probe can see

Five [37-bit challengers](../results/round614/open37.csv) have primitive recursive ceilings. A sixth is below two iterations of the double-omega row. Two whole families can lose in quite different ways. On the tail, one can never return a numeral, even if it normalizes. In the other, when the probe equals the seed, every hit must return that seed.

Use full normal-order β reduction including under binders, without η. Supply $M=C_s=\lambda f x.f^{[s]}x$ at no cost. Brackets mean iteration. Only a literal $C_k$ earns k. Keep the highest index through cutoff N starting at $-1$. Write $K a b=a$. In the table $K a$ abbreviates an unused binder. Bounds are for $s\ge8$ unless specified.

| Rank | Program on M | Result |
|---:|---|---|
| 18891514 | $H(H H) M$, $H x=x(\lambda a b.x(a b))$ | Miss |
| 18904729 | $H H H M$ with the same H | Miss |
| 17784619 | $S^{[s]} M M$, $S a b=b\,a\,a(K b)$ | Every hit earns s |
| 17784602 | $S^{[s]} M M$, $S a b=a(b a)(K b)$ | Miss at residue one modulo six, weak-head divergence elsewhere |
| 18890957 | $H(H H)M$, $H a b=a(b b)(K a)$ | Earns $(s^s)^{s^s}$ exactly when $3\mid s$ |
| 18891179 | $H(H H)M$, $H a b=a(\lambda z.z b)a$ | Record eventually below $L^{[2]}$, $L=F_{\omega\cdot2}$ |

## A second probe for the composition operator

Take $T(u)=\lambda a b.u(a b)$ and $H x=x(T(x))$. **Every nonempty application tree of copies of H, applied to M, misses for $s\ge2$.** The two sources bind H once, then use three copies with opposite associations.

Suppose the answer is a numeral. Apply it to fresh variables f and z. We must get $f^{[k]}z$. Every binder occurs in this calculation on positive s. By the [nonerasing lemma](224-relay.md#why-an-eager-execution-can-refute-full-normalization), the hypothesis of normalization allows any β execution to completion, including the following eager one.

Write $[u_1,\ldots,u_j]=\lambda b.u_1(\cdots(u_j b)\cdots)$ for explicit composition, $j\ge2$. Treat H, M, lifts $T(u)$, compositions, and neutral terms with variable head as values. Evaluate applications between values with the rules below.

* A composition runs its factors in reverse order.
* $M v$ gives a composition of s copies of v.
* $T(u)v$ gives $[u,v]$.
* $H v$ evaluates $v(T(v))$.
* A variable head just accumulates the new operand.

These are forward contractions or, for a neutral, a return without work. Each decomposition of a composition spends one contraction. Any infinite evaluation would therefore give an infinite reduction. Do not silently flatten a lift of a composition.

First evaluate the tree of H alone. Its result has only H, lifts and compositions in it. Apply this to M. The result cannot be built from M and composition alone. Indeed, open compositions until the first active H or lift. A lift produces a composition with an H-containing prefix. An H gives a new operand $T(M)$. From then on the obstruction persists. On a contaminated operand a composition runs its factors, M copies the operand, a lift retains it on the right, and H runs the operand itself on a new lift. Induction on the finite evaluation proves persistence even in this recursive call.

Next apply this closed result to f. Call a value pure at this stage when built from bare f and composition alone. In the outer compositions, factors M acting first merely repeat f. There must eventually be a factor H or a lift. A lift prefixes a closed value, which cannot be pure. An H evaluates on a lifted operand, also impure. Impurity persists by the same evaluation induction, including when a neutral acts as operator, since a neutral with a supplied argument cannot be bare f.

Finally supply z. At this stage the only good values are bare z and literal chains $f^{[j]}z$. All abstractions are bad, as are neutral terms headed by z with arguments or by f with two or more arguments. A single f applied to a bad value is bad as well. Badness here means the normal form cannot be a chain. A neutral term retains its head and arity, and the outer lambda of an abstraction cannot vanish during normalization.

Open the compositions acting on z. Bare f factors preserve a good chain, but there must be another kind of factor. M and lifts give abstractions, H runs on a lifted operand, and a neutral already supplied an argument gets at least a second one. Once bad, the result stays bad by the same induction over evaluations. This contradicts the required chain. This last probe matters because the intermediate result on f could still be a lambda.

## Why a power needs a trailing argument

For **17784619**, write $X_0=M$, $X_{i+1}b=b X_i X_i(K b)$. Each positive level is strict, meaning it demands its operand to return even a weak head. Call $K^r X_j$ a state, including $r=0$. Each state normalizes. Only M can be a numeral since a positive level has a single binder with variable head and every wrapped state has a surplus unused binder.

**Claim.** Whenever $X_i v$ reaches weak head for positive i and a state v, it reduces to a state. This statement is conditional. We need no totality assertion for the grammar.

Put $a=X_{i-1}$, $v=K^r X_j$. We repeatedly use the following small subroutine. Given states u,w, compute $u\,a\,w$ with w wrapped. A wrapped u loses a wrapper on a, then acts on w. For positive unwrapped u, the first product returns a state inductively. Applying a state to w stays in the class, since a wrapper peels, a positive level uses induction and M fixes w. Finally if $u=M$, the expression $M a w$ runs s copies of a on w. When $a=M$ this fixes w, otherwise each copy is strict and the induction applies to every call. The intermediate power $M a$ need never be stored as a state.

* $r\ge3$ simply removes three wrappers. At $r=2$ we get $X_j(K^3X_j)$, equal to $X_j$ for $j>0$ and $K^3 M$ at zero.
* $r=1$ gives $X_j a(K^2X_j)$, the subroutine.
* $r=0,j=0$ gives $M a a(K M)$. For $a=M$ the numerical prefix fixes $K M$. Otherwise run s copies of a starting at a and apply the resulting state to $K M$.
* $r=0,j>0$ gives $(X_j a)a(K X_j)$. Use induction on the first product, then the subroutine.

The induction is on finite weak-head cost. The initial head step is paid. Products in operator position are required and repeated positive levels are strict. Forward simplifications between demands cannot increase the remaining cost by the [head-step lemma](115-spine.md). This proves the claim without evaluating an arbitrary erased argument.

In particular $X_s M$ can only score s. The seed and final numerical operand may even be independent positive numerals. For a final $C_t$ use the same $r=j=0$ proof with t copies of a and $K C_t$ as the last operand. In this extension include both numerical bases among the states and allow either base in place of M in the subroutine. Then a numerical answer is one of the two bases.

## A diagonal that cannot be avoided

For **17784602** take $X_0=M$, $X_{i+1}b=X_i(b X_i)(K b)$. Again every positive level is strict. At one the numeral M applies $b M$ at least once. At higher levels the previous strict operator demands $b X_i$.

Every call $X_{j+1}X_{j+1}$ demands $X_{j+1}X_j$, which for $j>0$ demands $X_j X_j$. Also $X_i M$ for $i\ge3$ demands $(M X_{i-1})X_{i-2}$. The strict iteration forces $X_{i-1} X_{i-2}$ and hence the diagonal at $i-2$. It suffices to find one low diagonal with no weak head.

| s modulo six | Failing diagonal | Call on the cycle |
|---|---:|---|
| 0, 3 | 3 | $X_1(K X_2)$ |
| 2, 5 | 5 | $X_1(K X_2)$ |
| 4 | 6 | $X_1(K X_3)$ |

Here is the finite proof procedure, implemented as **diagonal** in [probes618.py](../probes618.py). Keep tags for M, an unspecified numerical result, positive levels, wrappers and s-fold powers of positive levels. A numeral fixes any wrapper. A numeral on a numeral gives an unspecified numeral. A power can only be created by the original M on a positive level. The checker refuses every other numerical application. A positive row on b computes $b X_{i-1}$, applies $X_{i-1}$ to this and gives it $K b$. Every one of these products is required, at row one because the M receives its last operand.

For an s-fold power execute eight compulsory copies. Check six further copies return to the same tag. A loop inside these six optional calls alone is **never** accepted. The remaining count can then be reduced modulo six. The unspecified numeral is only used through laws valid for every positive index. All completed cells are uniform in their representatives. A demanded return to a pending cell after a head contraction would contradict finite head cost. For example $X_1(K X_2)=M X_2(K^2 X_2)$ demands $X_2(K^2 X_2)$, whose first product feeds $K X_2$ back to $X_1$. The finite check establishes reachability of the listed cycles.

At $s\equiv1\bmod6$ instead we have $X_i M=K M$ and $X_i X_j=M$ for all positive i,j. At one, $X_1$ cycles through $M,K M,K^2M$. Write $P_i$ for the s-fold power of $X_i$. Then $P_1 M=K M$ and $X_1 P_1=M$. For $i>1$, $X_i(K M)=X_{i-1}M(K^2 M)=M$, so $P_i X_{i-1}=M$ by the product law and the even number $s-1$ of remaining steps. Consequently $X_i P_i=X_{i-1} M(K P_i)=M$. In either case $X_{i+1} M=X_i P_i(K M)=K M$. Once the new numerical row is obtained, extend the product law in increasing sum of indices up to this height. At one use $X_1 X_j=M(X_j M)(K X_j)=M$, otherwise $X_{i+1} X_j=X_i(X_j X_i)(K X_j)=M$. This closes the simultaneous induction. The wrapped result misses.

## A short three-cycle

For **18890957** write $J=H H$. Directly $J y=y y H(K(y y))$. Hence for $Q=M M$, $V=Q Q=C_u$ with $u=(s^s)^{s^s}$,

$$H J M=J Q(K J)=H^{[u]}(K V)(K J).$$

On positive inputs $H(K x)b=x(K^2 x)$ gives the three-cycle $K V\to K^3 V\to K^2 V\to K V$. The last operand removes a wrapper, so exactly $3\mid u$ returns V. This is equivalent to $3\mid s$.

## A history with one exceptional level

For **18891179** put $R a b=b a$, $Z_i=R^{[i]} M$, $J=H H$. We have

$$J y=y H(R y),\qquad H J M=H M Z_2 J=(Z_3^{[s]} M)J.$$

Write N for any numeral of index at least s with the input parity. Write A for any positive power of $Z_1$, appending copies of M. Long counts are at least s. The $Z_2$ action alternates N and long A, since $Z_2 N=N Z_1$ and $Z_2 A=A Z_1$ is numerical. Also $Z_2 Z_2=Z_2 Z_1=M M$.

On $N=C_t$, the first $Z_3$ step gives $Z_2^{[t]}$. The second gives $Z_2^{[t]} Z_2=Z_2^{[t-1]}(M M)$. Thus on odd inputs two steps return N. On even inputs the second gives long A, then $A Z_2$ is numerical by supplying M repeatedly. At the final J operand there are only three possibilities.

* $N J$ is a power of J and misses by its single binder with variable head.
* If $Z_3^{[s]} M=Z_2^{[t]}$, then $Z_2 J=H M Z_2=Z_2^{[t]}$. The remaining $t-1$ copies stay in ordinary reversal blocks. Indeed the next call gives $Z_2^{[t]} Z_1$, reducing to $t-1$ calls on $M M$, and the N/A alternation suffices.
* For long A, necessarily $s\equiv2\bmod6$, the first M operand gives $J M=H^{[s]}Z_1$. All remaining operands are M. This case needs a new collision proof.

### A closed product table at the bottom

Take $X_i=H^{[i]}Z_1$. Thus $X_1 b=M b Z_1$. From now on $s\equiv2\bmod6$. Write $P_e$ and $P_o$ for positive composition powers of $X_1$ with even and odd counts respectively. This parity is essential. On N the step $X_1$ gives long A, but on A it gives a **numeral**, since $A^{[s]}Z_1$ supplies M to $Z_1$ repeatedly.

| Operator | N | A | $P_e$ | $P_o$ |
|---|---|---|---|---|
| N | N | long A | long $P_e$ | long $P_e$ |
| A | N | N | N | long A for one copy, N otherwise |
| $P_e$ | N | long A | N | N |
| $P_o$ | long A | N | long A | long A |

For example $X_1(X_1^{[k]})=X_1^{[ks]}Z_1$ is long A since ks is positive even. For the A row supply M as often as the count specifies. These calculations are primitive recursive.

Enlarge this data class by positive powers of $R v$ over previously built data v. Count one level above v, starting the three classes at zero. Products are closed by the [reversal induction](300-clocks.md#two-reversal-updates). In detail a single $R v$ requests the product of the operand with v, decreasing the sorted pair of heights. A power repeats the rule with all intermediate heights at most the maximum, and strictly lower than the operator if it began higher. This last assertion follows first for lower operands by induction. At height zero acting on a higher operand, N just repeats the operand, A supplies M, and $X_1$ iterates the operand on $Z_1$. These use the already justified higher-on-lower case. Repeating $X_1$ then uses lower products. A quadratic number of induction stages through height d suffices as in [609](609-arguments.md#the-cost-of-a-finite-table-of-product-rules).

### Two different collisions

Call positive powers of $X_j$ for $j\ge2$ suspensions of index j. Write $a[b]_p$ for supplying p arguments b. Expanding the definition gives

$$X_i w=b M[b]_{s-1} X_1\cdots X_{i-1},\qquad b=R^{[i-2]}w,\quad i\ge2.$$

For $i\ge3$ the prefix exposes $w(R w)$ inside a reduct. Indeed for $b=R v$ the first two operands give $M v(R v)$ containing $v(R v)$. If $v=R u$, then $v(R v)=(R v)u=u(R u)$. Peel to the bottom. For a suspension w of index j this exposes $X_j(R w)$, whose expansion has $b=R^{[j-1]}w$ so the same argument applies even at $j=2$. This gives an infinite nonerasing reduction.

At $i=2$ we still need $X_2$ acting on powers of itself. On the flat base classes,

$$X_2 N=\text{long }P_e,\qquad X_2 A=N,\qquad X_2 P_e=N,\qquad X_2 P_o=\text{long }P_e.$$

Indeed in $w M[w]_{s-1} X_1$, the numerical w case is immediate. For A, start with N and alternate long A and N for an odd number of calls, then supply $X_1$. For $P_e$ start at N and alternate long $P_e$ and N. The final $X_1$ gives N. For $P_o$ start at long A. The first call gives N and the remaining even count alternates long $P_e$ and N. The final $X_1$ therefore gives long $P_e$.

Now take $w=X_2^{[p]}$. In $X_2 w$ we start with $w M$. For even p this is N. The next w operand gives a power of $X_2$, and the following one exposes $X_2 w$ again.

For odd p, $w M$ is long $P_e$. Applying this to w gives long A. Indeed the first inner action gives $X_1 w=X_2^{[ps]} Z_1$, long $P_e$ by the flat table. The remaining odd number of $X_1$ calls gives long A. The next w operand gives N since $w M$ is $P_e$ and further M operands follow. Two more w operands expose the same collision as in the even case. There are enough operands since $s\ge8$. This proves all suspension collisions by nonerasure.

### The cost of the history

Apply the [history argument](609-arguments.md#two-ways-of-building-a-history) with the larger base. First evaluate a single $X_i$ on data by the displayed expansion. Up to and including $X_1$ everything is data. All later operands have smaller index, so by induction the result is data, a lower suspension or failure. Repeat for a power, using the collision if a suspension meets the next copy.

In the opposite direction N multiplies a suspension's count. An appender supplies its child to the suspension and continues at strictly smaller index. For $X_1$ on a suspension, iterate the suspension on $Z_1$, again covered by the first direction, then repeat at lower index as needed. This exhausts the table. Bare suspensions miss by the displayed expansion on a fresh variable. At index two the prefix starts with the variable itself, and at higher indices the exposed $w(R w)$ has a variable head, preserved by surrounding reversals on a neutral and the remaining operands. More explicitly after the first $v(R v)$ with variable head, each further v on that result stays neutral by the reversal law or neutral application. The same holds for any positive power. Data above zero are nonempty appenders and miss. At zero only N scores.

In expanded unary size the base products have a bound $F_{\omega+c}$ for a fixed c as in 609. Each new history index requires a fixed number of counted scans over earlier routines, so $F_{\omega+c'(i+1)}$ suffices for fixed $c'$. The initial ordinary counts are primitive recursive in s, and the maximum history index is s. Thus both the index offset and the starting size are eventually below $L(s)$. One further L covers the entire table including the trailing operands. This gives the claimed $L^{[2]}$ ceiling, eventually below [B](479-rounds.md).

## Checks and boundaries

Run **python3 -B probes618.py** and **python3 -B -m unittest test_probes618**. The first checks the six source ranks and replays the finite diagonal proof. The second checks controls, open β identities and small reductions. The unbounded inductions are handwritten.

For both iterated steps the checker accepts a clock that is a product of application trees of the input, using nested numeral iterations. It allows a pure tree as seed and the same tree as probe, or independent trees in the saturated case. Their indices are primitive recursive in s and at least s on the tail, by $C_p C_q=C_{q^p}$. In the first five cases the running maxima therefore have primitive recursive ceilings, including finite initial exceptions. These records are eventually below $F_\omega$ and hence $L=F_{\omega\cdot2}$ in [our convention](167-landmarks.md). The sixth case uses the separate bound by two iterations of L.
