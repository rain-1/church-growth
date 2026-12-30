# 518. Growing a grammar from the calls a program makes

[Search and checker](../flow518.py) · [Tests](../test_flow518.py) · [Proof matrix at 38 bits](../results/round514/matrix38.csv)

An update may build a lambda that closes over the previous update. Even if its code stays fixed, the number of different captured arguments can grow without bound. We can let the program itself propose the grammar. Each time it builds a lambda, record its code and the classes of its captured variables. Each time it uses the lambda, add a new obligation to the grammar. A separate pass checks closure under **all** the recorded alternatives.

Supply $C_n=\lambda f x.f^{[n]}x$ to P, where brackets denote iteration. Score only the literal $C_k$ in full normal-order β-normal form, without η. The returned label gives a policy index followed by a conclusion. For that policy's cutoff u, on **all** $n\ge u$, `miss` precludes a numerical hit, `capj` bounds any hit by j, and `guard` excludes positive hits. Thus each success bounds the running record by a constant, allowing for the finite initial segment. The proof does not require the program to normalize.

## A stack of length twice a square

Consider rank **32117783** at 38 bits.

~~~text
00010110000110011000000101110100011010
λm.m (λa.a (a (λb c.b c (λd.c)))) m
~~~

Write $K a b=a$, $B b c=b\,c\,(K c)$ and $F a=a(a B)$. Let $M=C_n$, $X_0=M$, $X_{i+1}=F X_i$. The answer is $X_n$. The first search policy gives `0-cap1`. Its grammar has 22 abstraction and environment entries, 119 application entries and four induction obligations for powers. It allows a score of one.

**Sharper result by hand.** The program normalizes everywhere and scores only at zero, with score zero. For positive n,

$$
 X_1=M(M B)=\lambda z.B^{[n^2]}z,\qquad
 X_2=B^{[2n^2]}B.
$$

Put $Y_r=B^{[r]}B$. By [the repeated block identity](513-repeat.md), $Y_r c$ is $B c$ followed by r copies of $K c$. For $r\ge1$ this gives a normal form with a single leading lambda and a variable at the head of its body. Let $J=B(K B)=\lambda c d.c(K d)$. To compute $Y_r B$, start with $B B$ and append $K B$ repeatedly. Direct substitution gives

$$
 B B\to K^{[2]}B\to K B\to B\to J\to K B\to\cdots.
$$

For $r=2n^2$ the residue modulo three is 0 or 2. Thus $Y_r B$ is B when $3\mid n$ and $K B$ otherwise. To compute $Y_r(K B)$, start instead with J and append $K^{[2]}B$ repeatedly. The states are $J,K^{[2]}B,K B,B,K B,B,\ldots$, giving $K B$ at every positive even r. Hence $X_3$ is B when $3\mid n$ and $K B$ otherwise. From here the update F follows a cycle

$$
 B\longmapsto Y_2\longmapsto K B\longmapsto B.
$$

At $n=0,1,2$ the answers are $C_0,B,Y_8$. For $n\ge3$ the answer is $Y_2$ at $n\equiv2\bmod3$ and B otherwise. B has two binders but its head variable has two operands, so it too misses. A quadratic stack and a congruence calculation explain the exact answer. A much coarser finite grammar suffices to exclude a universal record.

## What gets synthesized

An address a is a name for a class of terms. Different occurrences of a can denote different terms. Store the following data.

* A set $H(a)$ of possible observable heads. Tags are a numeral of index at least u, a lambda with its actual code and a tuple of captured addresses, a power of an operator of address g with count at least u, the rigid variables f and x, or a chain node $f\,b$ with tail of address b. An application of x, or of f to two or more arguments, can be omitted. This wrong arity cannot be repaired by further application.
* A dictionary from each abstraction and environment to its address. Project out unused variables only. The tag at that address must contain the full projected environment.
* A partial application table $A(a,b)$. Reading source code in an environment uses variable lookup, the abstraction dictionary and this table. Reading a lambda creates a closure. Its body can be read later with a new variable supplied.
* A table $W(g,b)$ of induction hypotheses for powers.

There are two special sorts of address. N represents actual numerals of index at least u. Each direct power address represents actual terms $\lambda z.T^{[q]}z$ with $q\ge u$, with a corresponding power tag for the address of T. We may choose β-equivalent representatives. Only N itself and applications **headed by the special N** can create these special results. An ordinary address can have the same head tags without this privilege.

The search names new closures, calls, powers and induction hypotheses by truncating their *input addresses* to a finite depth. It adds full tags to these potentially shared addresses and propagates inclusions until no new obligation arises. The truncation decides where to try a union. It never drops a production. State, propagation and call limits make this a partial procedure. The nine policies in `POLICIES` try depths one to five and cutoffs one to five. The last two try a β simplification. Some policies request just a guard. Exhaustion gives no conclusion.

## Checking a finite candidate

The checker reads $P\,N$ and, for the chain test, also $P\,N\,f\,x$. It requires entries for all lookups, including those encountered in the following check of every application entry $A(a,b)=z$.

1. For the special N applied to N return N, since $C_i C_j=C_{j^i}$. For N applied to a direct power keep the direct power address, multiplying the counts. Otherwise N creates a direct power with tag for b at the result.
2. All other calls return ordinary addresses. For every closure tag of a, read its body in its environment extended by b. Require that every resulting tag belongs to $H(z)$. A numeral tag of a requires a power tag for b at z. A bare f tag requires a chain node pointing to b. Already wrong arities stay wrong.
3. For each power tag with operator g, start at b and follow the table u times with g on the left, ending at y. Require an ordinary $w=W(g,b)$ satisfying

$$
 H(y)\subseteq H(w)\subseteq H(z),\qquad H(A(g,w))\subseteq H(w).
$$

This is ordinary induction on the excess count $q-u$. It admits an unbounded sequence of closures manufactured along the way.

**Why cyclic grammars are safe.** Use finite typing derivations. Type variables by their supplied values, closures by the dictionary, and applications by the table. Allow weakening from a to an **ordinary** b when $H(a)\subseteq H(b)$. Direct numeral and power entries can be represented eagerly by their displayed β identities. No weakening into a special address is possible. A power tag at an ordinary address can also represent the explicit power with its typed operator. The analogous convention applies to the other head tags. Reading a body gives a derivation after substitution because all its live variables have supplied derivations.

For any finite weak-head evaluation of a typed representative, its exposed head has a listed tag, or an irreparably wrong rigid arity. Treat numerals and powers as the displayed lambda macros. Induct on the finite evaluation, breaking ties by derivation size for weakening and structural rules. In an ordinary application the operator evaluation gives a tag. Contracting a closure gives the typed body from rule 2 and a numeral gives a power. A power applied to an argument contracts to a finite iterate typed by rule 3. In each case a head contraction has been consumed before invoking the assertion again on the resulting computation. A rigid head simply updates its arity. Special applications can be put in the indicated canonical representation as soon as they are formed, including in substitutions. These contractions preserve β equivalence and never increase finite head cost by [the head-step lemma](115-spine.md). Equivalently one can induct on head cost and derivation size, treating direct values as constructors. Cyclic inclusions alone therefore cannot witness a fictitious finite observation. An empty tag set is permissible even for an operand that is later erased.

## Two ways of reading the answer

For a literal hit, confluence forces $P\,C_n\,f\,x$ to normalize to $f^{[k]}x$. Repeated use of the observation lemma on the head and then its typed tail gives a path of exactly k chain edges ending at an x tag. Mark all vertices that can reach x by reverse traversal. If the result is unmarked, return `miss`. Otherwise restrict to marked vertices reachable from it. A directed cycle there makes this test abstain. In a DAG its longest path to x gives the cap. Cycles with no exit to x have no bearing on the score.

The second test works on the unprobed result. Follow every power tag to its operator. At each visited address require that every other tag is a closure satisfying the [syntactic obstruction of 503](503-guarded-tables.md). Here the older environment variables are closed. No source variable gets the special syntactic status of a numeral. The stronger occurrence tests require the entire source to be nonerasing.

For detail, if a closed result D gave a positive numeral, then $D z$ for fresh z would reduce to $\lambda y.z^{[k]}y$. More generally whenever $D z$ reaches weak head, it has an obstructed reduct under this guard. Induct on its finite head cost. Exposing a closure gives exactly the obstruction test. Exposing a power gives $T^{[q]}z$ after consuming at least one head contraction. The head cost of $Tz$ is at most that of this iterate, because substituting the preceding iterate for z preserves the head steps up to the first rigid head or lambda. Apply induction to $Tz$ and the power lemma of 503 to lift its obstruction. All substitutions in this argument remain closed before the fresh probe and remain nonerasing when required. This explains why even a cycle of power tags needs no extra axiom. Confluence contradicts the exposed positive numeral.

## Replay

The method accepts **86, 302, 805 and 1,686** rows independently at sizes 38 through 41. Of the 2,879 successes, 1,100 are exclusive to this method in [the five-way run](514-operators.md). Restricting it to the first policy loses 1,913 successes, 633 of them exclusive.

Run `python3 -B -m unittest test_flow518` and `python3 -B round514.py -j 5`. The tests delete mandatory entries, corrupt a power obligation, distinguish the two kinds of cycle, check the hand identities and compare small accepted programs against bounded numerical observations. Those finite tests and the replayable grammar checker support the mathematical proof. They do not constitute a formal verification.
