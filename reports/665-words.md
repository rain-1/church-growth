# 665. One extra level costs one extra row

[Height checker](../words665.py) · [Tests](../test_words665.py) · [Ledger, queue words](../results/size666/ledger.csv) · [Application to the crossing](664-knots.md)

Give a closed term the free input $M=C_n=\lambda f z.f^{[n]}z$. Count the unshared BLC bits of its full β-normal form with no η. All 40 exact 30-bit sources with the old [double diagonal ceiling](654-positive.md) normalize on a tail and lose to [I](653-exchange.md) there. In fact their sizes are eventually below $A(n+c)$ for a fixed c, where $F_0(x)=x+1$, $F_{r+1}(x)=F_r^{[x]}(x)$ and $A(x)=F_x(x)$. The coefficient of n matters since I exceeds $A(2n+1)$.

## The cost lemma

Use the [hereditary words](654-positive.md#words-with-exact-readout) with identity the empty list. A composition has its own binder. It may contain positive numeral instructions, already normal neutral heads with their arguments, $K v=\lambda z.v$, and $R v=\lambda z.z v$. A bare neutral is distinguished from the composition with the same action. All letters have height zero except K and R which add one to their word payload. Take the maximum along the list. Count every copy and use unary parameters. We may use variable names until closing the answer, then pay the quadratic cost of de Bruijn encoding. Copying, shifting, renaming and concatenation are covered by fixed elementary bounds.

**Uniform estimate.** At height at most d, readout and application on operands of size at most x have results of size at most $F_{d+c}^{[k]}(x)$ for absolute constants c and k and all sufficiently large x, uniformly in d. Here we may bound each retained operand separately. Application of height i to j has height at most $\max(0,i-1,j)$.

At zero the procedures of 654 are primitive recursive. On a fresh variable only neutral compositions arise, read by direct nesting. General application scans a fixed list, using zero readout where needed. Choose c large enough to fund these procedures and all fixed elementary operations. At d positive put $p=F_{d-1+c}$ and $q=F_{d+c}$.

* **An argument below d.** Spend at most x original instructions. Numerals repeat the current list, constants reset it, a neutral letter attaches its normalized argument, and R applies the current value to a lower payload. Everything stays below d. Each step costs at most $k+c_0$ calls of p for a fixed overhead $c_0$ by induction. Two calls of q pay for the scan since $x+q(x)>(k+c_0)x$ on a common tail.
* **Readout.** For a composition run the preceding scan on a fresh variable. Read its lower result by induction and restore the binder. Bare neutrals are already normal. This costs a fixed number of q calls independent of d.
* **An arbitrary argument.** Before the first nonnumeral letter, the only effect is repetition by a product at most $x^x$. This can be done in one elementary operation. If the run ends here we are done. Otherwise a constant resets to a lower word, a neutral uses the new readout and gives a bare neutral, or R asks for **one** application of the current word to its lower payload. In each case the rest of the list is a single lower-argument scan.

In the last two bullets a block of k calls of p costs at most one q for $x\ge k$. Thus the number of q calls required is bounded independently of k. Choose k above this bound and then the uniform threshold for x. This closes the induction. In particular **only one scan is charged per level in the row index**, however many times that scan is invoked in the last two bullets.

A primitive recursive number of word operations with PR initial data and heights at most $n+c_1$ therefore gives size below $A(n+c_2)$ eventually. To see the absorption explicitly, enlarge the starting budget n by one call of $F_{n+c_1+c}$ to cover all PR initial sizes and k times the operation count. One call of the successor row on this budget pays the whole computation, including readout and encoding if counted as operations. One more row absorbs both calls. The same argument applies when a static recipe uses intermediate heights a fixed amount above the loop boundary.

## Finding a slope in the source

The checker types a variable by a bound $a+\epsilon n$ with $\epsilon=0,1$. M and positive literal numerals start at zero. Composition takes maxima, K and R add one, and application uses the inequality above. For a linear abstraction follow its parameter outwards. A left operator composes directly, a right operand contributes an R, and a missing parameter contributes a K. Retain the composition binder. A syntactic lambda call can instead be evaluated by binding the actual argument's height. These rules bound every intermediate by $n+O(1)$ in a fixed expression.

For a loop $M\,S\,v$ whose S is a lambda, require fixed initial and captured heights. Test its body once on a fixed height $h\ge h(v)$ and accept an output height at most $h+1$. The static rules are monotone and raising a parameter by j increases each bound by at most j, even with multiple occurrences. Thus after i updates the height is at most $h+i$. Intermediates also rise at most one per update from their static bounds. The checker uses $h=\max(4,h(v))$. For $M S$ without a seed, start with a fresh neutral and restore the outer binder. A failed test gives no information. In particular the checker does not use this loop rule inside a static body.

## The other fourteen

Numbers here use the **words** queue in [the ledger](../results/size666/ledger.csv), independent of the 62 rows in the race queue. Write E for identity. These short additional rules match exact expressions. Work at $n\ge3$.

* **1 and 6.** Under fresh binders start from the map $X_0 b=q b$ with q fresh. The updates are $X_{i+1}b=M(X_i(K b))$ and $X_{i+1}b=X_i(R b) M$. Unfolding on a fresh b raises the input height by one per level and does not increase that bound on the way back. Read the resulting body and restore all binders.
* **7.** Start at fresh q. Set $v=X(K X)$ and replace X by the composition of n copies of $R v$. At the first step v has neutral head. At each subsequent step write $X=(R u)^{[n]}$ as a composition. Then $X(K X)$ is X applied to $n-1$ copies of u, since the first copy consumes K. Its height is at most that of X. The update adds only one.
* **9, 14, 19, 32, 39.** The loop builds $K^{[2n]}$ around M or E. Peel one binder per remaining operand. In 9 and 14 the outer M simply repeats a constant, preserving it. These sizes are PR.
* **17.** From E the update $X\mapsto X(K(R X))$ gives $K(R E)$, then $R E$, then $R X$ whenever $X=R u$, by erasing u. Linear syntax suffices.
* **18, 31.** From M or E build $X_{i+1}=R(K X_i)$. A final E or M returns $K X_{n-1}$ since every positive numeral fixes a constant. These are explicit linear nests.
* **20.** From M build $X_{i+1}=R(K(X_i E))$. Thus $X_i E=K^{[i]}(M E)$ and $M E$ reduces to E.
* **21, 22.** From M update by $X_{i+1} b=X_i(K(X_i b))$ or $M(X_i(K b))$. In the first case $X_i b=K^{[2^i-1]}(M b)$, in the second $X_i b=K^{[i]}b$ for positive i. Both follow by preservation of constants. Take b fresh.

The last eleven have PR bounds directly. This proves upper bounds only. In particular a successful slope test need not even imply super-polynomial growth.

Run `python3 -B -m unittest test_words665` and `python3 -B race666.py`. The mathematical estimates are handwritten. The tests exercise the recognizer and the driver checks every covered source.
