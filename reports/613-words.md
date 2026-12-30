# 613. A function hidden under the final two binders

Five [37-bit programs](../results/round606/open37.csv) already had computable ceilings. How large does that computation have to be? In four of them the new operator is built out of finite composition words at every step. The fifth applies the word to the **program that generated the word**, under two unused binders. Even there the only extra state we need is a pair of integers.

**Result.** Each running numerical record is eventually below $L=F_{\omega\cdot2}$ in [our convention](167-landmarks.md), so all five lose to [B](479-rounds.md), [P](596-pairs.md) and [Clock](306-reset.md).

Give each closed source a free input $M=C_n=\lambda f x.f^{[n]}x$, where brackets denote iteration. Use full normal-order β reduction including under binders without η. Only a literal $C_k$ scores k. Keep the highest score through each cutoff starting at $-1$. We work at $n\ge4$. For an upper bound only, we may use βη equivalence inside the proof. Write $K a b=a$, $R_u z=z u$ and $D z=z z$.

## Four data loops

Write $U_x b c=b(c(c x))$, $V_x b c=c(b x)$. In each row start at $X_0=M$. In the middle column $x=X_i$.

| Rank | $X_{i+1}$ | Answer |
|---:|---|---|
| 17237546 | $x U_x$ | $X_n$ |
| 17240111 | $x(x V_x)$ | $X_n$ |
| 17253283 | $x x V_x$ | $X_n$ |
| 17785325 | $x V_x$ | $X_n M$ |

The identities doing the work are

$$U_x b=b\circ(\lambda c.c(c x)),\qquad V_x b=R_{b x}.$$

In the first case the argument b becomes a piece of the new composition. In the second the product $b x$ is stored as the payload of a new instruction. The distinction matters because a new instruction can raise the height of its payload by one.

### Grammar and quantitative bound

Use the [compiler under two binders](508-peel.md#synthesizing-a-fresh-word-at-every-application) with **only words carried across iterations**. Here are the details of the restriction in [word613.py](../word613.py). A word is a finite nonempty composition of instructions, of height equal to the largest instruction height. At zero allow I and numerals of index at least four. A numeral repeats the operand word by concatenation. A constant function of a word is an instruction one level above its payload.

An ordinary instruction at height i can also have the form $\lambda b.E$ with previously built static words below i. Give b mark 2 and static subexpressions independent of b mark 0. For a dependent application with right mark 2 require static left and give the result 2. Other dependent applications get 1. Accept root 1 as an ordinary instruction. Root 2 simply composes static words with the operand, so the abstraction can be represented by concatenation or I.

At $i\ge2$ add a compiler $\lambda b c.E$ with static words at most $i-2$. Grade subexpressions independent of c by the ordinary marks in b. Build a word for the abstraction on c by any of three rules.

1. Use ordinary marking in c with expressions of b-grade 0 or 1 as static parameters. This allows constant functions too.
2. If u has any b-grade and v compiles, compile $u\,v$ by composing u after the compiled v.
3. If u has b-grade 0 or 1 and v compiles, compile $v\,u$ by composing $R_u$ after the compiled v.

In $U_x$ the subterm $c(c x)$ has ordinary c-mark 1. Rule 2 places b after it. In $V_x$ the term $b x$ has b-grade 1, so it can be a payload in rule 1.

**Bound on height.** Applying a word at height i to one at j gives a word of height at most $\max(i-1,j)$. At maximum height d first handle all arguments strictly below d. Scanning the operator must keep them there. For an ordinary letter this uses the table through $d-1$. For a compiler, b-grade 2 yields height at most $d-1$, grades 0 and 1 at most $d-2$. In particular b applied to lower data yields a value of height at most $d-2$ even when b has height $d-1$. New instructions over low parameters and all three composition rules therefore stay below d.

Now handle top arguments in increasing order of operator height. Grade 2 allows height d, grade 1 requires strictly below d, and grade 0 is static below the builder. A static operator acting on a top argument uses a preceding operator row. All other applications in the grading use the just-proved lower-argument case. New instructions over the low parameters stay at most d, as does concatenation. For a whole scan any intermediate drop below d uses the first case again. This proves the claimed bound, including the sharper part for an operator higher than its operand.

**Cost.** Measure all expanded syntax, lists and integer slots in unary. As in [the word budget](285-word-budget.md#charging-for-data-operations), through d the application evaluator has at most $(d+1)(d+2)$ stages from the two passes. One stage scans the original operator, with a fixed number of earlier calls per letter and elementary copying operations. The instruction templates are finite and fixed by the source. In particular rule 2 copies its computed argument as a word. It need not evaluate that composition on a fresh arbitrary function. If g bounds earlier calls from size x, then $g^{[x]}(x)$ pays for x calls. Two successor steps over g suffice for any fixed multiple of x calls on a tail, with a fixed additional allowance for copying. Thus $F_{c(d+2)^2}(x)$ suffices for some fixed c from starting size x including d. Since $z=F_\omega(x)$ eventually exceeds the row index, $F_z(z)$ dominates the cost and $F_{\omega+1}$ is sufficient.

No loop carries an arbitrary procedure in these four derivations. The word $X_i$ itself is the entire state. The checker allows a step whose body is any word expression with the current state and M as parameters. It accepts a word seed, any word suffix arguments built from M, and a nested clock $Q_1(\cdots(Q_t S)\cdots)$ where each Q is a nonempty application tree of M. Numerical application uses $C_p C_q=C_{q^p}$, so the product of the clock indices is primitive recursive for fixed syntax. The same cost therefore holds with a fixed number of additional successor steps above $\omega$. Indeed one initial diagonal covers the iteration count, then a successor row over a common bound for the step pays for the scan. Reading the answer is covered below.

## Self-application with a delayed last operand

For **18672501**, take $p=2,q=1$ in the following infinite family. Let $[u]_q$ mean the q-fold composition of u waiting for its argument, allowing simply u at $q=1$. Here $p\ge0$ and $q\ge1$ are fixed by syntax. Put

$$P u=K^{[p]}([u]_q),\qquad H x b=x\,b\,x\,(P x),\qquad \text{source}=D H.$$

The spellings in the checker use p unused binders directly. With $X_i=H^{[i]} M$, the input reduces as follows.

$$D H M\longrightarrow^* H M H(P H)
\longrightarrow^* M H M(P M)(P H)
= X_n(P M)(P H).$$

Use a **separate, smaller** word algebra here, a fragment of [note 515](515-factory.md#from-data-to-suspended-operations). A proper word is a composition of numerals and appenders $R_v$ of height one above their payload v. A word value is a proper word with any number of outside K wrappers, at no extra height. A wrapped operator just drops a wrapper. In a scan of a proper operator of height i on data of height j, every intermediate value has height at most $\max(i-1,j)$. Indeed a numeral repeats an unwrapped word and fixes a wrapped one. An appender requests a product with its lower payload, a strictly smaller sorted pair of heights. This proves closure by induction on sorted pairs and gives the same quadratic count of stages as above.

Every $X_i$ is proper, since for proper x

$$H x=R_{P x}\circ R_x\circ x.$$

Thus $y=X_n(P M)$ is a word value. For later use **H also acts on wrapped values**. If $x=K u$, then $P x$ is a wrapped word and $H x=K(u\,x\,(P x))$. This costs a fixed number of word operations. No increase to the number of input routine types is needed.

Now apply y to $P H$. Initially keep the two integers $(p,q)$ denoting $K^{[p]}([H]_q)$. A wrapped y ignores the operand. Otherwise scan y in execution order.

* A numeral of index t fixes the pair if p is positive, and changes $(0,q)$ to $(0,tq)$.
* An appender $R_v$ decreases positive p by one. At $(0,q)$ it instead runs q copies of H starting from the ordinary data v.
* Once a word value appears, the rest is ordinary word application. No further pair is required.

This is why the extra delayed operand is inexpensive in hierarchy levels. Even if q has grown enormously, the iteration still carries only word data. If a pair remains at the end, supply M to strip each wrapper and once more to execute the q-fold power. All scans have fixed nesting and use only counted iteration of the preceding operations. The estimate is again $F_{\omega+c'}$ for fixed finite $c'$.

## Readout and checks

If a literal answer has index $k\ge2$, supplying M replaces it by $n^k\ge k$. In the first algebra repeat this probe until height zero. In the second, a wrapped word has an unused first binder so cannot be βη-equivalent to a numeral of index at least two. Otherwise each probe decreases positive height. At zero the composition of numerals has index equal to the product of their indices, with identity factors harmless. Distinct indices at least two give distinct βη normal forms. Thus these operations bound a hypothetical hit without inferring a literal numeral from η conversion. Probing costs another counted scan. The fixed finite successor allowance remains below L on a tail, and increasing comparison functions absorb all earlier scores.

Run **python3 -B word613.py** to check the BLC ranks and **python3 -B -m unittest test_word613** for small reductions, broader syntax, refusals and the five-step identity for 36 choices of padding and power. The growth proofs are handwritten. This result bounds the indices of all successful answers. It leaves the precise hit sets and the earliest comparison cutoffs open.
