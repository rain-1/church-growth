# 300. Why a clock as large as $n^n$ can be cheap

A program can rebuild its own iteration step once for every tick of an enormous clock. If the **clock** has a primitive recursive bound and the **new step** only loops on data, we can still give a fairly low ordinal bound. For numerical records the important question is where that clock came from.

Write $M=C_n=\lambda f x.f^{[n]}x$, $I x=x$, $K x y=x$. Use full β-normalization without η and score only literal Church numerals. [clocks34.py](../clocks34.py) proves the following conditional upper bound for any accepted closed program P. For some finite constant c and all sufficiently large n,

$$
P M\ \longrightarrow_\beta^*\ C_k\quad\Longrightarrow\quad k<F_{\omega+c}(n).
$$

Thus the maximum of the successful indices through N, initially $-1$, eventually falls below $F_{\omega+c}(N)$ and therefore below $F_{\omega\cdot2}(N)=F_{\omega+N}(N)$. A finite prefix adds at most a constant. We use [the hierarchy of note 167](167-landmarks.md).

The [earlier application budget](285-word-budget.md) allowed a loop over maps to obtain its iteration count from a word application which might already need $F_\omega$. Here we restrict the source of the count and change the permitted data. Our motivation was the 59 cases at 32–34 bits where a replay without map loops still needed help.

## Two types and three applications

Define E by

$$E=\{K^{[j]} A : j\ge0,\quad A=I\ \text{or}\ A=C_p\ \text{with}\ p\ge2\}.$$

An E value is stored as two integers. Define F to consist of maps taking E to E, with a routine witnessing that action. The interpretation may use βη equivalence. There are three application rules.

| Left | Right | Result |
|---|---|---|
| E | E | E |
| F | E | E |
| E | F | F |

The first rule is arithmetic. A positive wrapper count on the left discards one wrapper. Otherwise I is the identity, and $C_p$ fixes wrapped values and I while exponentiating numerical indices. All E values therefore act as F. The second rule is the definition of F.

The last rule is useful even though the argument can have arbitrary complexity on E. A wrapped operator discards its argument, leaving an E value and thus a map. Identity returns the supplied map. A numeral returns a **counted composition of the map on E**. All three possibilities preserve F. We deliberately omit a general rule for F applied to F.

The ordinary checker `kind` types an abstraction by checking its body on a generic E argument. If that gives E, the abstraction realizes F. With an unused argument the abstraction itself realizes E by adding a wrapper. The syntax of I realizes E directly. These judgments apply to open terms with E and F entries in the environment. Every ordinary judgment follows from these rules by structural induction.

## A separate rule for the loop that builds maps

After binding m to M, recognize an iteration

$$
Q_1(Q_2(\cdots(Q_s T)\cdots))\,V,\qquad T=\lambda a.U .
$$

Each $Q_i$ is an application tree with every leaf m. At $n\ge2$ its index $q_i(n)$ is given by a fixed arithmetic expression, using $C_u C_v=C_{v^u}$. The iteration count is $h(n)=q_1(n)\cdots q_s(n)$, primitive recursive. Check the seed V by the ordinary rules, accepting E or F. Check U by the same rules in the environment $a:F,m:E$, again accepting E or F. Thus every iterate realizes F.

This extra rule is available at the top level and in application trees outside any additional binder. It is unavailable while checking V or U. Multiple proved iterations can still be combined by the three application rules. The checker also exposes the expression $(\lambda x.x x)T$ for a literal abstraction T by two forward β contractions before looking for the input binder.

For example, consider

$$\lambda m.(m\,m)(\lambda a b.b\,a\,(b b))\,m\,m.$$

The new body on $a:F,b:E$ contains $b a:F$ and $b b:E$. Their application has type E. The seed m has type E, hence F, and the count is $n^n$. It is immaterial whether a is a numeral. The same derivation works with arbitrary count trees or an independently supplied numerical seed.

If the final result only has type F, supply one more M. If the β answer had been $C_k$ with $k\ge2$, that probe gives $C_{n^k}$, whose index bounds k. Since all numerals of index at least two are already βη normal, confluence forces the final E representation to have zero wrappers and to contain the corresponding index. Identity and every value with unused leading binders are impossible in that case. Small indices are trivial to bound.

## The clock estimate

Use unary data size. Charge a routine for its action at each argument bound $y\ge x$, with x bounding all its captures. Suppose a common increasing function p above $F_5$ bounds all F routines in an ordinary judgment, and write $Dp(x)=p^{[x]}(x)$. For a fixed derivation there is a fixed b such that $D^{[b]}p$ bounds its result, including the cost in size of any returned routine. The bound is uniform for all sufficiently large x independently of the routines.

* The E arithmetic is elementary. Calling a supplied map uses p. A fixed composition of previously bounded calculations fits by increasing b, since $Dg$ dominates $g^{[2]}$ on a tail.
* In E acting on F, only a numeral needs a loop. If g bounds the subcalculations and the action of the supplied map, the count and starting size are at most $g(y)$. The final size is at most $(Dg)(g(y))$, bounded by $D^{[2]}g(y)$ on the tail. Each lap carries just E data. The routine applied on successive laps is unchanged.
* For a lambda, check the body on an arbitrary E input of size at most y. The same induction gives the estimate uniformly in y, including construction of its captures. A constant function uses only a wrapper around its payload.

Apply this estimate to the seed and step. Enlarge a fixed finite index j so that $F_j$ pays for preparing the input, the count and the seed, including its action on future data of size at least n. Each update adds at most b successor steps to the **whole** previous bound, still valid on every later argument of size at least n. One may keep the intermediate routines as expressions in the original input and a single pointer to the previous routine. Their scalar parameters are m and the remaining clock count. No materialized output of an update has to be captured as a new independent parameter. An update returning E can also be evaluated afresh when used as a routine.

Thus $F_{j+b h(n)}(y)$ suffices for the resulting action on sizes $y\ge n$. For $z=F_\omega(y)$ we have $z>j+b h(n)$ eventually, uniformly on $y\ge n$, because $F_\omega(n)$ eventually exceeds the fixed primitive recursive function $j+b h(n)$. Monotonicity at finite indices gives

$$
F_{j+b h(n)}(y)<F_z(z)=F_\omega^{[2]}(y).
$$

A fixed number of further applications, including counted loops on E, adds only finitely many successor steps above $F_{\omega+1}$. This proves the claimed bound. It explains why replacing n by $n^n$ at the designated clock is affordable, whereas a count obtained by running an arbitrary earlier F routine would not be covered by this argument.

## Two reversal updates

Let $R x y=y x$. Three of the remaining programs iterate a map using a reversal. We need an upper bound on successful indices, so a change of state can be much cheaper than determining the exact numerical domain.

For `reversal-probe` start at $U_0=M$ and iterate

$$U_{i+1}\,b=U_i\,M\,(R\,b).$$

Probe every state once at M. Then $Y_i=U_i\,M$ satisfies

$$Y_0=M\,M,\qquad Y_{i+1}=Y_i\,(R\,M).$$

The quantity $R\,M$ is an appender of height one in [note 294](294-words.md). The recurrence now acts solely on word data. Counted iteration and word readout fit under some $F_{\omega+c}$ by that note. Whenever the final U was numerical of index k at least two the probed index is $n^k$, as before.

For `reversal-data` take $U_0=M$ or I and update $U_{i+1}=U_i\,M\,R$. Put $X_0=M$ and $X_{j+1}=R\,X_j$. Use the blocks of [note 51](51-depth.md), with one extra case.

* A block at depth zero is $C_p$ for $p\ge2$.
* A block at positive depth j is $X_j^{[w]}$ for $w\ge1$.
* Also allow a suspended power $R^{[w]}$ for $w\ge1$.

Two blocks always give a block. A numeral on the left preserves the depth on the right, raising a numerical index to a power or multiplying the iteration count. A positive-depth operator gives depth **strictly below** the maximum d. First handle $X_d$ acting on a lower block v by the equation $X_d\,v=v\,X_{d-1}$, involving only lower depths. Any number of repetitions stays lower. Now take a positive operator of depth $i\le d$ acting on an operand v of depth d. Its first action $v\,X_{i-1}$ is the case just proved. Subsequent copies act on lower operands. This completes the induction.

Quantitatively these are two stages per d. At the first stage there are at most w calls to the bound for smaller depths plus elementary operations. At the second there is one call to the first stage, then at most w calls to that stage or the lower-depth bound. With w in unary each stage costs only a fixed number of successor steps, uniformly in d, by the scan estimate of [note 294](294-words.md). Hence $F_{a(d+1)}$ for fixed a bounds block application. For unary size x with $d\le x$, this is eventually covered by $F_\omega^{[2]}(x)$.

In the actual update $U_i\,M$ is a block, including $I\,M=M$ and $R^{[w]}M=X_w$. Applying a numerical block to R yields a suspension. For a positive block use $X_j R=R X_{j-1}=X_j$, leaving $w-1$ ordinary actions on $X_j$. Thus each update takes a bounded number of block applications. A positive block has one initial lambda followed by a variable head with w arguments and cannot be a numeral. A suspension supplied M gives a positive block, so the suspension itself cannot be numerical of index at least two. This leaves only the explicit numerical indices to read. Repeating the update for the independently specified count h therefore fits under some $F_{\omega+c}$.

The last case is `feedback`. [Note 277](277-feedback.md) proves the stronger bound $F_{\omega+j}^{[2]}$ for every fixed feedback level j and nonempty application tree of seed leaves. The example here is its single-leaf $H_1$.

## Replay and limits

Of the archived word proofs at 30–34 bits, first try [note 285](285-word-budget.md) with its map loops disabled and [note 294](294-words.md). For each source t try the simplified source g, its η contraction, t, its η contraction and a reduction pass on t. These variants serve only for upper bounds. On the remainder run `clocks34.prove(t)` on the original source.

| Bits | Prior data proofs | Clock | Reversal data | Reversal probe | Feedback |
|---|---:|---:|---:|---:|---:|
| 30 | 17 | 0 | 0 | 0 | 0 |
| 31 | 46 | 0 | 0 | 0 | 0 |
| 32 | 100 | 3 | 1 | 0 | 0 |
| 33 | 222 | 31 | 0 | 0 | 1 |
| 34 | 505 | 21 | 1 | 1 | 0 |

All 59 remaining cases have a certificate under the new bound. The checker verifies the syntactic hypotheses of the mathematical inductions above. It does not infer a minimal ordinal or assert numericality on every input.

Run this example in the repository root.

```python
from blc import parse
from blocks_bound import named
from clocks34 import prove

for program, expected in [
    (r"\m.m m (\a\b.b a (b b)) m m", "clock"),
    (r"\m.m (\a.a m (\b\c.c b)) m", "reversal-data"),
    (r"\m.m (\a\b.a m (\c.c b)) m", "reversal-probe"),
    (r"(\m.m (m m)) (\m\a.a m a a)", "feedback"),
    (r"\m.m (\a.a (\b\c.c b a)) m", None),
]:
    assert prove(named(program)) == expected
assert prove(parse("00010101011000000001010110111011010101010")) is None
```
