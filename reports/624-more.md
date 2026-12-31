# 624. A power-of-two domain and two kinds of self-application

Three [37-bit challengers](../results/round620/open37.csv) never score on the tail. One normalizes precisely on powers of two there. Another turns the parity of the depth of a stack of discarded arguments into a two-step return. The third needs a single strict diagonal.

~~~text
37.17784984  0001010110000001010111000110101101010
             λm.m (λa b.a (λc.b) b a) m m
37.18891023  0100011001101000000101011101011000110
             (λx.x (x x)) (λa b.a b a (λc.b))
37.18890742  0100011001101000000101101100111000110
             (λx.x (x x)) (λa b.b a (a (λc.b)))
~~~

Supply $M=C_s=\lambda f x.f^{[s]}x$ at no cost. Brackets mean iteration. Use full normal-order β reduction including under binders, without η. Only a literal $C_j$ earns j. Keep the highest j through cutoff N starting at $-1$. Write $K a b=a$ and use $K^r a$ for r unused binders around a.

**Theorem.** For $s\ge9$ the first program returns a nonnumerical normal form if s is a power of two, otherwise it diverges before weak head. The second diverges before weak head for $s\equiv1,2\bmod6$ and returns $K M$ in the other four classes. The third diverges before weak head at every input from three onwards. Thus all three records are eventually constant.

## The first program writes an argument list backwards

Set $X_0=M,\ X_{i+1}b=X_i(K b)b X_i$. The answer is $X_s M$. Since $M(K b)b=b$, we have $X_1 b=b M$. The next rows are

$$
\begin{aligned}
X_2 b &= b\,b\,X_1,\\
X_3 b &= b\,X_1\,b\,X_2,\\
X_4 b &= b\,(K b)\,X_2\,b\,X_3,\\
X_5 b &= b\,X_2\,(K b)\,X_3\,b\,X_4.
\end{aligned}
$$

In general $X_i b$ is b with i operands. Counting **from the right**, operand $2j+1$ is $X_{i-1-j}$ and operand $2j+2$ is $K^j b$. This follows by induction from the recursion. All positive levels are strict at weak head. They and their positive composition powers normalize to one binder with variable head, by expanding the list on a fresh variable. Each additional copy retains a variable head.

We use the following stronger setup. Fix $d\ge9$. The index of M may be any integer at least d, levels run from 1 through d, and a long count is any integer at least d. Write N for any numeral with long index and $P_i$ for a waiting long composition power of $X_i$. Counts can differ at different occurrences of the same symbol.

### How many unused binders can survive?

Call N, $X_i$ and $P_i$ unwrapped values. Include also values $K^r u$ for unwrapped u and $r>0$. We prove closure of products **if they reach weak head**. More precisely, for $i>0$,

$$X_i(K^r u)\quad\text{returns a value with at most }\max(0,r-1)\text{ wrappers whenever it returns.}$$

A long power has the same bound by repetition. A numeral fixes a wrapped operand and maps an unwrapped one to a numeral or long power. A wrapped operator simply loses one wrapper.

To see the bound, return $K^{r-i}u$ if $r\ge i$ and otherwise discard the initial r operands. In the latter case the remaining list starts from u. Each full pair of operands from the left has the form $K^{r+j}u,X_{i-1-j}$, and j decreases by one per pair. There may be a single level operand before the pairs, which preserves zero wrappers. A pair starting with at most $r+j$ wrappers leaves at most $\max(0,r+j-1)$. Indeed a wrapped operator loses one while an unwrapped one can acquire at most the $r+j$ supplied, and the level operand then removes one if present. The last pair gives the claim. If no pair remains the result is unwrapped.

This and the product arguments below use induction on the cost of a **finite** weak-head evaluation. A head contraction pays for the initial step. Subsequent forward reductions never increase the remaining cost by the [head-step lemma](115-spine.md). Every product in operator position must return. When a long power is used, every copy acts strictly, so we may also reason about its inner calls. Thus the product closure assumptions above apply at smaller cost. In particular any product of two unwrapped values returns unwrapped if it returns at all.

### A finite table at the bottom

Use 0 for N, positive numbers for bare levels and negative numbers for long powers. A dot means weak-head divergence.

~~~text
           0  1 -1  2 -2  3 -3  4 -4
       1   0  0  0 -1 -1 -2 -2 -3  .
      -1   0  0  0  0  0  0  0  0  .
       2  -1 -1 -1  .  . -1  .  .  .
      -2  -1 -1 -1  .  . -1  .  .  .
       3  -2  0  0 -2 -2 -2  .  .  .
      -3  -2 -2 -2 -2 -2 -2  .  .  .
       4  -3 -3  0 -1 -1  .  .  .  .
      -4   .  .  .  .  .  .  .  .  .
       5  -4  . -4  .  .  .  .  .  .
~~~

Here is an exhaustive finite derivation, implemented by **low** in [more624.py](../more624.py). Apply the three wrapper, numeral and power rules above. At one compute $b M$. At every higher level compute $X_{i-1}(K b)$ and supply b and $X_{i-1}$. On a power repeat single calls until the tag stays fixed, checking that this takes at most eight compulsory steps. It then stays fixed for any remaining count. The only other exit is a demanded return to a pending cell. Such a return rules out finite weak-head cost by the preceding induction, taking the least cost across *all* representatives of the cell. This uses only uniform tag identities. For example $X_2 X_2=X_2 X_2 X_1$ forces itself outright. The checker has no fallback for exhausted search.

### Every sufficiently high power fails

We prove the following rules simultaneously on the same weak-head cost. Let $t\ge5$ and u be unwrapped.

1. If $X_t u$ returns, it gives $P_{t-1}$.
2. $P_i u$ fails for $i\ge4$. For a wrapped argument $K^r u$ it also fails if the count is at least $r+4$ as well as long.
3. $P_j X_t$ and $P_j P_t$ fail for every j. So do $X_4 X_t$ and $X_4 P_t$.

For rule 2 the wrapped extension follows by the wrapper bound. At most r steps suffice to reach an unwrapped argument, leaving at least four copies. Formally prove failure of **four** successive copies on an unwrapped argument. At level four the finite table certifies the low arguments within four copies (read row 4 repeatedly). Rule 3 excludes the high ones. For $i\ge5$ the first copy, if successful, gives $P_{i-1}$. The next copy applies this power to the first operand in the list for $X_i$. This operand is a level or has $\lfloor i/2\rfloor-1$ wrappers. Its count is at least $d\ge i$, enough for the wrapped extension at smaller cost.

For rule 3 it remains to consider powers at levels one through three. On $X_t$ the first $X_1$ gives $P_{t-1}$ if successful, then the second uses this power on M. The first $X_2$ needs $X_t X_t X_1$, and the first $X_3$ needs $X_t X_1 X_t$. In each case rule 1 gives a power of index at least four in operator position, impossible by rule 2. On $P_t$ even the first copy at any of these three levels needs $P_t$ on an unwrapped argument.

Now for $b=X_t$ or $P_t$, consider $X_4 b=b(K b)X_2 b X_3$. The prefix through $X_2$ is unwrapped if successful, by the wrapper bound. It is a numeral or long power. To justify this last restriction in general, a product of two unwrapped values cannot return a bare level. For a numeral this is immediate. A positive row on an unwrapped operand has an unwrapped operator before the **last pair** by the pair estimate at $j=1$, and hence also before the final level. At one use $b M$. The assertion follows by the same cost induction on these final products, including repetitions. Thus in $X_4 b$ a power before b fails by the lower-cost cases of rule 3. A numeral before b gives $P_t$, failing on $X_3$. This completes rule 3.

For rule 1 at $t\ge6$ the last level is $X_{t-1}$ and again the preceding operator is a numeral or a long power. The power case fails by rule 3, and a numeral gives $P_{t-1}$. At five the low operands are in the table. On $b=X_h$ or $P_h$ with $h\ge5$, the initial segment is $b X_2(K b)$. A successful $X_h X_2$ gives $P_{h-1}$ and the next operand has only one wrapper, impossible by rule 2. A long power $P_h$ fails already on $X_2$. This proves all three assertions.

### The halving test

Take $X_d N$ with a possibly independent long numeral N. Keep track of m remaining operands, initially d, with a numeral in operator position. For even $m=2j+2\ge4$ the first operand is $K^j N$. The numeral fixes it, j further operands disappear and N is back in operator position with exactly $m/2$ operands left. At two we obtain $(N N)X_{d-1}$, a long power and a miss.

For odd $m=2j+1\ge3$, the numeral calls $X_{d-1-j}$ a long number of times starting at $K^{j-1}N$. We have $d-1-j\ge4$ and $d\ge j-1+4$. Rule 2 gives divergence. Thus **the hit-free tail normalizes exactly when d is a power of two**. This applies to the source with $d=s$ and both numerals M. The [recognizer](../more624.py) also admits independently enlarged seeds and probes supplied by pure application trees on the input. On the positive tail these are numerals of index at least the input by $C_a C_b=C_{b^a}$.

## A second program with two layers of wrapping

For 18891023 start fresh. Put $H a b=a b a(K b)$, $J=H H$, $X_0=M$ and $X_{i+1}=H X_i$. Direct expansion gives

$$J y=y H y(K H)(K y),\qquad H J M=X_s(K H)(K M)J(K M).$$

Each positive level is strict. Indeed $X_1 b=M b M(K b)$ requires b when $s>0$ and $X_{i+1}b=X_i b X_i(K b)$ inherits strictness. Write $D_i(r)=X_i(K^r H)$.

### The first ring

The exceptional cells with one wrapper have this finite derivation. A dot ends the row with failure before weak head. Write k for $K^2 H$ and $a=H(K^4 H)$.

| s mod 6 | $D_4(1)$ | $D_5(1)$ | $D_6(1)$ | $D_7(1)$ | $D_8(1)$ | $D_9(1)$ |
|---:|---|---|---|---|---|---|
| 0 | a | H | k | H | k | H |
| 1 | $X_3$ | . | | | | |
| 2 | . | | | | | |
| 3 | $K^2 X_3$ | $X_3$ | $X_5$ | k | H | H |
| 4 | $X_3$ | H | k | H | k | H |
| 5 | $K X_3$ | H | k | H | k | H |

To reproduce this table run **ring** in [more624.py](../more624.py). Use tags for M, any positive numeral, the positive levels, H, partially applied H, wrappers and s-fold powers of positive levels. A numeral fixes a wrapper or sends a numeral to some positive numeral. Only M is allowed to create the tagged powers. A level uses the recurrence above, and a saturated H uses its defining equation. To evaluate an s-fold power execute nine compulsory steps, check six more give the same tag and reduce the remaining count modulo six. A cycle among the optional steps would invalidate the proof and is explicitly rejected. The demanded-call argument from the first table applies because the iterated levels are strict. No argument of a wrapper is evaluated. A failure at i propagates to all later rows at the same r.

### Why the odd levels return H forever

For $r\ge2i$ and $i\ge1$ we have $D_i(r)=K^{r-2i}H$ since M fixes the initial wrapper and each step supplies two operands. For $r=2j$ or $2j+1$, $j\ge1$, direct application gives

$$D_{j+1}(r)=H(K^{2j+2}H),\qquad D_{j+2}(r)=K^{2j-2}H.$$

For the first equality at even r use $H X_j(K^{r+1}H)=D_j(r+1)X_j(K^{r+2}H)$ and at odd r simply remove the wrapper. The second follows by supplying $X_{j+1}$ and $K^{r+1}H$. Each further step removes two wrappers until $D_{2j+1}(r)=H$.

Now induct over odd $i\ge3$. At i the values for $2\le r\le i$ are H, initially by the last formula. Also $D_i(i+1)=K^4 H$ for odd $i\ge5$, by the same two-step descent. At $i=3$ we check separately that $D_4(2)=D_4(3)=K^2H$, using $D_3(4)=H(K^6 H)$.

For $i\ge5$ and $2\le r\le i$, compute $D_{i+1}(r)=H X_i(K^{r+1}H)$. Every time we expand H the result is $D_i(r+1) X_i(K^{r+2}H)$, increasing r by one while the leading term stays H. On reaching $K^4H$ the two operands leave $K^2H$. Then $D_{i+2}(r)=H$. For the new positions $i+1,i+2$ at level $i+2$ the direct formula already gives H. This completes the induction. Starting at $D_9(1)=H$ in the successful rows, the very same step works from r equal to one, so even levels give k and odd levels H thereafter.

Finally $H(K M)$ reduces to $K M$ since $H(K M)b=M(K M)(K b)=M$. In the odd case $H(K M)J(K M)=K M$. In the even case $k(K M)J(K M)=H(K M)=K M$. Both are nonnumerical.

## A diagonal behind two layers of self-application

For 18890742 put $H a b=b a(a(K b))$, $J=H H$, $R_z=H(K z)$. Thus $R_z b=b(K z)z$ and $J b=b H R_b$. In particular $R_H H=H(K H)H=R_H H$ makes a head loop. This traps $J J$ because

$$J J=(J H)R_J,\quad J H=J R_H,\quad J R_H=(R_H H)R_{R_H}.$$

We need to show this loop is actually demanded. Write $X=H(K^2M)$, so $X b=b(K^2M)(K M)$. The source returns

$$H J M= M J(J(K M))=J^{[s]}([X]_s).$$

Here $[X]_s$ is a composition power, since $J(K M)=M R_{K M}=M X$. Both $X H$ and $X(K M)$ reduce to $K M$, so $J [X]_s=([X]_s H)R_{[X]_s}=M$. There are now $s-1$ copies of J left.

Put $Y_0=K M$ and $Y_i=H^{[i]}Y_0$. Then $J M=M H R_M=Y_{s+1}$, with at least one further J waiting. Direct expansion gives $Y_1 b=b(K M)M$ and $Y_2 b=b Y_1(b M)$. At every $i\ge3$,

$$Y_i b=b Y_{i-1}(b b)$$

because $Y_{i-1}(K b)=b b$, first by the second row and then by induction. Hence $J Y_i=Y_i H R_{Y_i}=(J Y_{i-1})(J J)R_{Y_i}$.

With $Z=H M$ we have $Z b=b M(K b)$ and $Z Y_1=K Y_1$, since $Y_1$ sends every positive numeral to M. Thus

$$J Y_2=Y_2 Z R_{Y_2}=Z Y_1(Z M)R_{Y_2}=Y_1 R_{Y_2}=M Y_2 M=M.$$

For the last equality $Y_2 M=Y_1^{[s]}(M M)=M$. Now $J Y_3=M(J J)R_{Y_3}$ demands the divergent $J J$ because M has two operands and its index is positive. The recurrence propagates failure to every higher level. Further copies of J are strict and cannot hide this. The same proof allows any trailing operands and a pure tree of the input in place of M.

## Checks and boundaries

Run **python3 -B more624.py** and **python3 -B -m unittest test_more624**. The first checks all three source ranks, the abstract tables and the halving arithmetic through height 4,999. The tests exercise open β identities, the wrapper recurrence and the syntax guards. The arguments for all heights are handwritten. The first two theorems make no claim at inputs below nine.
