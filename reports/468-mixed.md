# 468. Every mixed tree of feedback operators and positive numerals normalizes

The [51-bit construction](466-ladder.md) uses one H throughout its tree. We can mix any number of distinct operators of this form with arbitrary positive Church numerals, in **any** order and bracketing.

Let $C_n=\lambda f z.f^{[n]}z$ for $n\ge1$. Given a **nonempty** list $\alpha=(n_1,\ldots,n_r)$ of positive integers, put

$$
 H_\alpha=\lambda f y.y\,C_{n_1}\cdots C_{n_r}\,f\,y.
$$

Take all finite binary application trees with leaves $C_n$ or $H_\alpha$. The H of report 466 is $H_{(2)}$. Application associates left. We use full β-normalization without η and unshared BLC syntax.

**Theorem.** Every such tree normalizes. It produces a literal Church numeral exactly when the rightmost leaf is a numeral and the left sibling at **every step along the rightmost path** also has a numeral as its rightmost leaf.

For example, write $M=C_2$ and $H=H_{(2)}$. The expression $H M M$ produces a numeral. The same leaves in $H(M M)$ produce a function whose head is its only bound variable, with three operands. Only the former passes the path test.

## Why application closes

A positive power $P^a$ means $\lambda z.P^{[a]}z$, using square brackets for repeated composition. At exponent one we can keep P itself. For the closed values below P reduces to an abstraction, so $\lambda z.P z$ and P have a common β-reduct, by applying that abstraction to z. No η is needed. Powers of powers multiply counts. A power $(C_n)^a$ gives $C_{n^a}$ since each application of $C_n$ multiplies the number of copies of the given argument by n.

Use these three disjoint descriptions of normalizable values, with H allowed to be any of the displayed operators at each occurrence.

* Z consists of positive numerals.
* Y consists of $(H U)^a$ for U in Z or Y and $a\ge1$.
* X consists of $H^a$ or $(H U)^a$ for U in X and $a\ge1$.

Every class is closed under positive powers. Write D for the union of Z and Y. The application rule with $\vec C$ the numeral list belonging to the displayed H is

$$
 (H U)V\to^* V\,\vec C\,U\,V.
$$

We prove the following claims in order. A result belonging to a class means that a β-conversion to that description has been established. The normal forms are constructed below.

1. **D applied to a numeral gives a numeral.** For a numeral operator use $C_n C_m\to^*C_{m^n}$. Induct on the operator. In the case $H U$ with $U\in D$, the prefix $V\,\vec C$ is a numeral, so its index tells how many times to apply U to V. Each step stays numerical by the induction hypothesis. For a power repeat this reasoning on its base.
2. **D applied to $V\in D$ gives a positive power of V.** Again induct on the operator. A numeral makes a power directly. For $H U$, the nonempty list and step 1 ensure $V\,\vec C$ is a numeral. Iterate U on V. By induction each step produces a power of its input, so the final result is still a power of V. This also handles powers of the operator.
3. **X applied to D gives Y.** For a bare H this is the definition. For $H U$ with $U\in X$, the prefix $V\,\vec C$ is again a numeral. Its positive number of U applications sends the first D input to Y and preserves Y thereafter by induction on the operator. A positive power acts the same way.
4. **D applied to $V\in X$ gives a positive power of V.** For a numeral this is immediate. For $H U$ with $U\in D$, step 3 puts $V C_{n_1}$ in Y. Further numeral arguments, if present, give Z by step 1. Thus $V\,\vec C\in D$ and step 2 shows that $(V\,\vec C)U$ is a positive power of U. Applying it to V gives a positive power of V by induction on the operator. This is preserved through powers.
5. **X applied to X gives X.** For bare H use the definition. For $H U$ with $U\in X$ the prefix $V\,\vec C$ is in D just as above. Step 4 makes $(V\,\vec C)U$ a power of U. The operator induction handles each of its applications to V and to the later X values.

All iterations here have finite positive lengths. The induction on an operator uses the assertion for its smaller component U on **every** input of the specified class, including the outputs of previous iterations. Thus no bound on the sizes of those outputs is needed.

## Readout and a linear-time decision

Put $d=\sum_{i=1}^r (5n_i+8)$ for the cost of the list and its applications. Let $N$ denote full normal-form length. Our descriptions admit exact readout.

* $N(C_n)=5n+6$.
* $N(H_\alpha^a)=4+(11+d)a$. Starting under one binder at z, each stage wraps the previous body v as $\lambda y.y\,\vec C\,v\,y$. The layer costs $10+d$ and moves the unique z one index deeper.
* For $(H_\alpha U)^a$, start again with z and replace v by $v\,\vec C\,U\,v$, normalizing U by structural induction. The head remains z. The body sizes satisfy $b_0=2$, $b_{i+1}=2b_i+4+d+N(U)$, with answer $2+b_a$.

The body in the last case gives just one leading binder. In the middle case the head immediately inside the two leading binders is the innermost variable. A positive numeral has two leading binders and its head is the outer variable. Thus neither X nor Y can produce a numeral. The existence of these normal forms and confluence justify the conversions in the argument above.

The five rules amount to a particularly small classifier. An application inherits the class of its right child, except that an X on the left and a Z on the right yield Y. In particular a subtree is X exactly when it ends in an H leaf. A final Z survives exactly when it never sees a left sibling of class X on the rightmost path. The whole tree takes one bottom-up pass. This classifier says nothing about a kernel with an empty list or a zero numeral.

## Replay

Run `python3 -BO mixed51.py`. The [checker](../mixed51.py) implements the classifier and a bounded evaluator of the exact descriptions above. It checks all 3,405 trees with up to four leaves from $C_1,C_2,H_{(1)},H_{(2)},H_{(1,2)}$. The class counts in order Z, X, Y are 330, 2,043 and 1,032. The right-path test agrees throughout. For 3,203 small outputs the exact size from the description also agrees with direct β-normalization, including 293 literal numerals. The caps on power counts, fuel and readout only limit these cross-checks. The proof for all trees is handwritten.
