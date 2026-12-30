# 609. The argument can be higher than the operator

A cluster of [37-bit programs](../results/round606/open37.csv) builds a sequence of operators and then supplies a final argument. Knowing that the argument is a numeral helps on the very first call. On the next call it can already be the newest operator, or a long composition power of it.

The [checker](../arguments609.py) resolves **15 of the programs with no previous computable ceiling** and sharpens one earlier computable bound. Three have an eventual bound by two iterations of $L=F_{\omega\cdot2}$, so they eventually lose to [B](479-rounds.md). The other thirteen are eventually below L itself. This suffices against [Clock](306-reset.md) even when a program fails on infinitely many inputs.

Use full normal-order β reduction including under binders, without η. Only a literal $C_t=\lambda f x.f^{[t]}x$ scores t. Brackets mean iteration. Supply $M=C_n$ for free. Keep the highest score so far starting at $-1$. Use $K u v=u$, $R u v=v u$, $I u=u$, $Z=K M$. The code inlines the wrappers, for example $K u$ means $\lambda z.u$ with z fresh. Use $u[v]_p$ for u with p more operands v. Write $[u]_p$ for the composition power waiting for its argument, allowing a bare operator when $p=1$ and the operator is already an abstraction.

For the table take $X_{i+1}b=S X_i b$ and write $a=X_i$. Except where indicated we return $X_n M$. Numerical means that the expression reduces to a literal numeral. Conclusions in the table require only $n\ge8$.

| Rank | Seed | Step body $S a b$ | Tail result |
|---:|---|---|---|
| 17236898 | M | $a(R a)b b$ | Return $X_n$ without a final M. Miss |
| 17334539 | M | $b(K(b a))$ | Return $X_n^{[n]}M$. Below L |
| 17652536 | Z | $b(a b)a$ | Below L |
| 17652539 | Z | $a(b b)a$ | Alternating M and Z |
| 17652549 | Z | $b a b a$ | Odd inputs miss, even inputs diverge |
| 17652550 | Z | $a b b a$ | On odd inputs score iff $3\mid n$. Even inputs diverge |
| 17783623 | M | $b(a(K a)b)$ | Numerical |
| 17784524 | M | $b(a b)(K a)$ | Any hit scores n |
| 17784563 | M | $b a b(K a)$ | Diverges before weak head |
| 17784894 | M | $b(a(K b))a$ | Below L |
| 17784905 | M | $a(R b)a$ | At most $L^{[2]}$ eventually |
| 17784907 | M | $a(b(K b))a$ | Diverges before weak head |
| 17785139 | M | $a(b(K a))b$ | Odd inputs miss, even inputs diverge |
| 17785373 | M | $S a=a(\lambda c d.d I c)$ | Any hit scores n |

The two remaining programs are given in the history section. Each template permits independent numerical seeds, clocks and probes as specified at the end. Exact score and residue statements in the table are for the original sources.

## The cost of a finite table of product rules

Throughout, keep counts and indices in unary. Numerical application uses $C_p C_q=C_{q^p}$. Applying a numeral to an operator gives a power. A power of a power multiplies the counts. Positive powers of a constant function fix that function.

Several proofs build a table of products with heights through d, adding a fixed number of stages per cell. Each stage uses elementary operations and a fixed recipe of counted loops over **earlier** stages. A loop with at most x calls to a routine bounded by g from starting size x costs at most $g^{[x]}(x)$. A computed count can first be included in the size. Thus a fixed number of successor rows covers each stage, charging for expanded sizes as well. A polynomial number of stages in d gives a bound $F_{p(d)}(x)$ for some fixed polynomial p. With $x\ge d$ this is eventually below $F_\omega^{[2]}(x)$ by increasing both the argument and row index. This is the [height budget](294-words.md). A primitive recursive number of calls to this complete table, including construction of parameters and readout, is bounded eventually by $F_{\omega+c}$ for a fixed finite c. One $F_\omega$ covers the count on a tail and fixed successor steps pay for iteration. This is below L, also after taking the running maximum and allowing a finite prefix.

## Right bases with a computed number of copies

At **17236898** the first step yields $X_1 b=b[M]_n b$. In fact

$$X_{i+1} b=b[X_i]_{p_i} b$$

for computable positive $p_i$ that need not be small. The reason is that $X_i(R X_i)$ always builds an appender of copies of $X_i$.

Assume the formulas through i have been constructed. Give the numerals height zero and the powers of $X_j$ height j for $1\le j\le i$. **Every product has the height of its right operand.** This is the [right-base calculation](116-right.md) with an arbitrary positive repetition count. Induct on the sorted height pair, larger first. For one step of height j acting on b, the first operand $X_{j-1}$ gives height $j-1$ and all additional copies preserve that height. The last application to b returns its height. Every required pair is strictly smaller. Repeating the whole step is a counted scan of these single calls. Height zero follows directly from exponentiation and powers.

Now let $A=\lambda z.z[X_i]_q$ for any positive q. Every $X_j$ through i sends A to another such appender. For $j=0$ a numeral repeats the list. At positive j, evaluate

$$X_j A=A[X_{j-1}]_{p_{j-1}} A.$$

If $p_{j-1}\ge2$, the prefix before the final A has height $j-1$ by the right-base law. It therefore acts by a numeral or a power of $X_{j-1}$, covered by the induction on j. The initial $p_0=n$ is at least two. To maintain this requirement, the power count or numeral index in that prefix must itself be at least two. In the right-base proof a numeral gives a long power or a large numeral. Every positive single call ends with an application at a smaller pair, so by the same induction it too gives a long power or a large numeral. Thus the appender length finally obtained from $q=1$ is at least two. This constructs $p_i$ and closes the induction.

The appender calculation adds one scan stage per j to the existing right-base table. Building n heights by this procedure has the cost estimated above. For the unprobed source even the quantitative estimate is unnecessary. Every positive $X_j$ has a single leading binder before a variable head, with normalizing children. It cannot be a numeral.

## A stronger mark on the previous map

In **17652536** the seed is Z, the update $X_{i+1}b=b(X_i b)X_i$. Use the following refinement of [the marked body test](170-blocks.md). The ordinary rules treat a static function on a top-level operand as potentially returning a top-level result. When that function is exactly the **previous map**, ask inductively that it always lowers the top level, even on an operand of that level.

At zero allow positive numerals and Z. At positive i use $X_i$ and its positive powers. Application is closed through d, and a positive operator on any argument through d returns a value strictly below d. For each d first prove this for $X_d$ on lower operands. All ingredients and applications are already below d. Repetitions stay there. Then handle a top argument in order of increasing positive operator height. In $b(X_i b)X_i$ the inner call is lower by the preceding operator row, or by Z when $i=0$. Thus the top b acts on a lower operand, already proved. The last argument is lower too.

The automatic test admits bodies made by application from b, a and M. Mark b as 2, the statics a and M as 0. For a right argument of mark 2 require a static left side. Return 1 for the literal preceding map a and 2 otherwise. Any other application returns 1. Require final mark 1. Mark 0 is below the builder height, 1 below d, 2 at most d. The same proof works by syntax induction. Numerical results can be read by supplying additional M probes. Each probe lowers the height of a positive operator, and any hypothetical positive index k becomes $n^k\ge k$. At zero Z cannot be a numeral. This argument needs no claim about normal forms of arbitrary unused operators.

For **17784894**, $X_{i+1}b=b(X_i(K b))X_i$, starting at M. For $i\ge1$ it simplifies to $b(b X_{i-1})X_i$ and the ordinary marked proof applies after handling the first level. Indeed $X_1 b=b(K b) M$. It sends numerals back to numerals. For a top argument $b=[X_d]_p$, the first call in $b(K b)$ gives $X_d(K b)=b X_{d-1}$, strictly lower by the top-on-lower stage. The remaining copies and the final M stay lower. The same two-stage induction and cost bound therefore work here.

For **17334539**, $X_i b=b(K(b X_{i-1}))$ for positive i. Allow positive numerals and powers of positive levels together with arbitrary K wrappers. Give wrappers no extra height. There are three products for one call.

$$
X_i C_t=K(C_t X_{i-1}),\qquad X_i(K u)=u,\qquad
X_i [X_j]_p=X_j^{[2p-1]}X_{i-1}.
$$

The last formula follows from stripping the first K. To compute the square through d on unwrapped inputs first handle $i=d,j<d$, then $j=d,i\le d$. The last formula uses only lower products in the first case and the top row on lower operands in the second. Results are unwrapped or wrapped at heights below d. A wrapper on the incoming value takes just one pop. Repeated calls therefore need only counted scans. In particular $X_n^{[n]}M$ is bounded as above. For readout any positive level has a single leading binder and head b. A positive power has the same property. A K wrapper can only be a numeral at index zero.

## Two permutations of four letters

Take $X_0=Z$ and put

$$
\text{right (17652549)}\quad X_{i+1}b=b X_i b X_i,\qquad
\text{left (17652550)}\quad X_{i+1}b=X_i b b X_i .
$$

Write N for a large numeral and $P_j$ for a long power of $X_j$ at $j>0$. All numerical indices and long counts have n's parity and are at least n. All positive levels send Z to M. They strictly demand their operands. In the left case the first level is $X_1 b=M b Z$, strict since $n>0$. Both systems have one leading binder at positive heights and yield a variable head on a fresh variable. All children normalize by induction, including when a positive level is repeated.

### Odd inputs

For both systems every $X_i X_j$ and $X_i P_j$ at positive i,j is numerical. Each $X_i$ returns a numeral after **two** successive actions on a numeral. Its single action is given by the table.

| Operator | Right on N | Left on N |
|---|---|---|
| $X_1$ | Z | Z |
| $X_i$, $i>1$ | N at even i, $P_{i-1}$ at odd i | N if $3\mid i$, $P_{i-1}$ otherwise |

Build the next diagonal d by computing $X_d N$ first. On the right $X_{i+1}N=X_i^{[t]}N\,X_i$ for $N=C_t$. Since t is odd the term before the last operand has the same class as $X_i N$. On the left $X_{i+1}N=(X_i N)N X_i$. Here a $P_{i-1}$ on N has the class of $X_{i-1}N$. Using the old square gives exactly the displayed patterns, with $X_1 N=Z$ checked separately. For $X_d^{[2]}N$ it remains to know $X_d P_{d-1}$ when that power occurs.

On the right use $X_i X_j=(X_j X_{i-1}) X_j X_{i-1}$. If $X_j X_{i-1}$ is numerical, the result is an odd power of $X_j$ acting on $X_{i-1}$, numerical by the pair property for j. Replacing the operand by $P_j$ works too. Its first action on $X_{i-1}$ gives a numeral and all further actions pair off. First handle $i=d,j<d$, which proves the missing pair property at d, then $j=d$ in increasing i. At $i=1$ use $X_j Z=M$.

On the left use $X_i X_j=(X_{i-1} X_j) X_j X_{i-1}$. The first factor is numerical by the preceding operator row, starting with Z, so again use odd iteration on $X_{i-1}$. Likewise for $P_j$. The same order of proof suffices. At each new height only a fixed number of scans per cell is needed, proving the bound below L.

### Even inputs

The finite [product checker](../arguments609.py) discovers two different returns. The column of calls $X_i N$, starting at one, begins

| System | Prefix before the loop | First divergent call | Cycle |
|---|---|---|---|
| Right | $Z,P_1,P_2$ | $X_4 N$ | $P_1 P_2$ demands $X_1 P_2$ which demands $P_1 P_2$ |
| Left | $Z,P_1,P_2,N,P_4,P_5$ | $X_7 N$ | $X_2 X_3$ demands $P_2 X_3$ which demands $X_2 X_3$ |

Use tags N, Z, single $X_i$ and long $P_i$. The Z row returns N. The N row fixes N and Z as classes, takes a single level to a long power and preserves a long power. For a positive single row expand the defining formula, computing the three products from left to right. In a long row compute eight required single steps then check that two more would return the same class. This suffices by induction over every even exponent at least eight. Failure in the two optional calls is inconclusive. The checker refuses to use it as a loop witness.

All required subproducts are demanded. Left-associated products always need the head of the prefix. All remaining copies of a positive operator are strict. Thus return to an active pair after a positive contraction rules out a finite head cost by [the spine lemma](115-spine.md). The loop can change numerical representatives. Reuse of completed cells is justified by their finite derivations for all representatives. Subsequent levels at N demand the previous level at N, directly on the left and by positive iteration on the right. This proves even divergence on the tail.

The third permutation **17652539** is especially short. From Z, $a(b b)a$ gives $K Z$ as the next operator and then Z again.

## Constants and strict demands

**17783623.** $X_{i+1}b=b(X_i(K X_i)b)$. The first level gives $b M$. Thereafter $X_i(K X_i)=X_i$, hence $X_i b=b^{[i]} M$. At a numerical probe the final index is primitive recursive.

**17784524.** $X_{i+1}b=b(X_i b)(K X_i)$. A wrapped call $X_{i+1}(K X_j)=X_j(K X_i)$ always returns a wrapped level by decreasing the sum of indices, with $M(K X_j)=K X_j$. Thus $X_i N$ always gives a single or wrapped level. From a wrapped level the next result is its payload. From a single level it is that level iterated on $K X_i$, hence wrapped. The only possible positive numeral at positive level is the seed, since all positive levels have a single binder with variable head.

**17784563.** $X_{i+1}b=b X_i b(K X_i)$. Every positive level strictly demands b. For $j>0$, $X_j(K X_j)$ calls itself with a further operand. Also $X_{j+1}(K X_j)$ demands this same call. The first level swaps N and $K M$, and $X_{i+1}N=X_i^{[t]}N(K X_i)$. At even t the second level returns $K X_1$, so the third demands $X_2(K X_1)$. At odd t the second always returns M and the third returns $K X_2$, so the fourth demands $X_3(K X_2)$. Every higher call on N requires the preceding one on N.

**17784907.** $X_{i+1}b=X_i(b(K b)) X_i$ strictly demands b at every positive level. $X_1 X_2=M(X_2(K X_2))M$ forces itself since $X_2(K X_2)=X_1 X_2 X_1$. For any numeral N, $X_{i+2}N=X_i N X_i X_{i+1}$. Here $X_1 N$ is numerical, $X_2 N$ a power of $X_1$. Thus both $X_3 N$ and $X_4 N$ require $X_1 X_2$, and the two-step law propagates divergence.

**17785139.** $X_{i+1}b=X_i(b(K X_i))b$ is again strict. For positive i,j the product $X_i X_j$ demands $X_{j-1}X_{i-1}$ by expanding both definitions. Every even positive left level against an odd positive right level diverges. While both indices exceed one this demand decreases the sum by two and preserves those parities. At $(i,1)$ the call demands $X_1(K X_{i-1})=M X_{i-1}(K X_{i-1})$, hence $X_{i-1}(K X_{i-1})$. At two this regenerates itself. Otherwise it demands the pair $(i-2,i-1)$, which decreases by swaps to $(2,1)$. In particular $X_i N$ on even positive i also diverges, since it demands $X_{i-1}(K X_{i-1})$.

For odd i and even j including zero, $X_i X_j=X_{i-1}$. Induct by maximum index. Indeed $X_j(K X_{i-1})=K X_{i-1}$ by descending the even index two at a time, using $X_{j-1} X_{i-1}=X_{j-2}$ and finally the numeral rule. Similarly $X_{i-1}(K X_{i-1})=K X_{i-1}$. All uses of odd-even products in these reductions have smaller maximum. Substitute in the definition of $X_i X_j$. The same proof replaces $X_j$ by any numeral. Positive levels reduce on a fresh variable to a variable head, so the resulting even level at $i\ge3$ cannot be a numeral.

**17785373.** Take $T b c=c I b$ and repeatedly apply the state to T. After two steps from $C_s$ the result is $Y_s$ with $Y_i=T^{[i]}T$. For $i\ge3$, $Y_i T=Y_{i-3}$. At indices zero, one and two the results are $Y_1,I,T I$ respectively. Both $T I$ and I on T return to the finite set. Finally $Y_i N=Y_{i-1}$ for $i>0$, $T N=\lambda c.c I N$, and $T I N=I$. Only I on N scores.

## Two ways of building a history

**13869695 and 17507306.** Use $T a b=a b a$. The first source $(\lambda a.a a M)(M T)$ reduces to the [history program](605-history.md). The second $(\lambda a.M a a)T M$ gives $T^{[n]} T M$. This is precisely the same construction at inner clock one and outer history index n. In note 605 the history length i and the inner clock h are independent in all four product rules. The general cost is $F_{\omega+c(i+1)}(x)$ from initial size x including both clocks. Thus both programs satisfy the $L^{[2]}$ estimate.

**17784905.** Let $X_{i+1}b=X_i(R b) X_i$, $X_0=C_s=M$. This time

$$X_i w=M[R^{[i-1]}w]_s X_1\cdots X_{i-1}\qquad(i>0).$$

Here is a new history collision. For $w=[X_j]_p$ with $j,p>0$, the first two identical operands in the prefix expose their own diagonal by expanding the numeral. The identity $(R v)(R v)=v v$ peels off every reversal. Thus the computation contains $w w$, which in turn contains $X_j w$ and regenerates $w w$. All syntax used here is nonerasing. Consequently $X_i w$ cannot normalize by [the nonerasing lemma](224-relay.md#why-an-eager-execution-can-refute-full-normalization).

Use ordinary data consisting of positive numerals and nonempty appenders with previously built data as children. They are closed under application with the [sorted-height estimate](600-wide.md#saturating-a-recursive-call). A suspension is a positive power of $X_i$ at index i.

* A single $X_i$ on data starts with the displayed prefix, entirely ordinary until $X_1$ arrives. Each subsequent operand has index strictly below i. If another suspension is pending there is a collision. Thus a single action gives data, a lower suspension or failure. Iterating works by the same rule, since an intermediate suspension collides on the next step.
* A numeral acting on a suspension multiplies its count. A nonempty appender supplies its first child to the suspension by the preceding rule. All remaining products are ordinary or involve strictly lower indices.

Each positive $X_i$ on a variable z gives a variable head. The diagonal of the reversed operand reduces to $z z$, and remaining reversals acting on a neutral term leave it neutral. All further children normalize by induction. Hence suspensions themselves miss. As in 605, each additional index needs only a fixed number of counted loops over lower routines, so $F_{\omega+c(i+1)}(x)$ suffices. Initial sizes and indices have primitive recursive bounds, eventually below $L(n)$ even after multiplication by any fixed c. This gives the eventual bound $L(L(n))$.

## Generality and checks

In the [syntax test](../arguments609.py), replace each numerical seed, final probe and iteration count independently by a nonempty application tree of M. Replace a clock on a step S also by $Q_1(\cdots(Q_d S)\cdots)$ with such trees as the Qs. Their counts multiply. All numerical parameters are at least n with n's parity, and are primitive recursive in n. In the constant seed use K around the new seed. For the wrapped case 17334539 the extra iteration and its seed can be changed independently too. For the two history constructions keep the indicated duplication, with the clocks as recognized. The same upper bounds apply. Here the count need not preserve the exact input residues of a worked example.

Run **python3 -B arguments609.py** to reconstruct the sources, check their ranks and replay the even cycles. Run **python3 -B -m unittest test_arguments609** for positive and negative syntax checks and finite reductions. The cycle replay checks the mandatory calls and periods. The all-height inductions, recurrence estimates and demand arguments are mathematical proofs without Lean formalization.
