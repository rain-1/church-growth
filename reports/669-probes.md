# 669. Reading the old state at one argument

[Ledger](../results/size670/ledger.csv) · [Automatic rules](667-contracts.md) · [Summary](670-square.md)

Take the open exact **32-bit** rows of [666](../results/size666/remaining.csv) in file order, starting at one. Use the same convention as [668](668-thirty-one.md). Input $M=C_n$ is free. Read the unshared BLC size of the full normal form, without η. Work at $n\ge5$, under the outer fresh q, $X_0=q$. A prime denotes one update, a the old X, b and c formal arguments. Read $K^j t$ as j unused binders. The number of updates is n or $n^2$. The full formulas, including additional binders, appear in the ledger.

All the size bounds below are primitive recursive unless indicated. We explain how to perform each step on normal terms, including the probes that are needed to continue. Bounds are on tree nodes, so de Bruijn encoding costs a final polynomial. At a fixed update one may take products, substitute under inert heads, add binders and repeat a fixed calculation n or $n^n$ times. When invoking an older level many times, the estimates below are uniform in the size of the new payload. A linear bound on neutral-template size with coefficient L composes k times at a cost at most $(2L)^{k+1}$ on that coefficient. A polynomial bound $(L(1+x))^L$ likewise composes with primitive recursive coefficients in L and k. Thus tracking such coefficients through the levels gives primitive recursion. All claims about probes are about actual β reductions, with no external arguments added to the **scored** output.

## A class of probes with a reusable proof

Let H consist of neutral terms and positive composition powers of neutral terms. Keep the binder of a composition. Every member sends an arbitrary normalizing argument to a neutral, with a linear bound in its node count. M preserves H by repetition.

For the following group store $p=X U$ for U equal to M or I. The invariant is that p lies in H, and X sends H to neutral terms. Initially both are immediate. For each row the body on $b\in H$ uses only b, X, p, constants and neutral applications. Whenever the head is p it suffices to normalize the payload. On the exceptional input U use this table, in which $X^k v$ means k iterations, while $M X$ denotes their composition as an abstraction.

| Row | U | Next probe |
|---|---|---|
| 57 | M | $M(X^n p)$ |
| 58 | I | $X p$ |
| 59 | M | $M(p(M X))$ |
| 60 | I | $p X$ |
| 104 | M | $X^n(M p)$ |
| 105 | I | $X p$ |
| 116 | M | $p(M K)$ |
| 118 | M | $p(M M X)$ |
| 119 | M | $p(X^{n-1}p)$ |
| 121 | I | $p X$ |
| 122 | I | $p p$ |
| 128 | M | $X^{n^n} p$ |
| 129 | I | $X p$ |
| 130 | M | $(X^{n-1} p)p$ |
| 131 | I | $p p$ |
| 134 | M | $p^n(M X)$ |
| 135 | I | $p X$ |
| 159 | M | $p^{n^n}X$ |
| 160 | I | $p X$ |
| 161 | M | $p(M M)X$ |

In 59 and 118, for example, the payload $M X$ or $M M X$ is read by iterating X from a fresh variable. Each body on H has a fixed polynomial cost in the input nodes and the stored trees. Take $X$ on fresh b to update the stored normal form. All the displayed next probes meet H without treating X itself as an H member.

## Other one-argument tests

* **4, 62, 146.** Store $p=X(K X)$. The respective new bodies are $b(p b)$, $b(p(K b))$, $b p(K b)$. In the first two $p'=X'$ by immediate erasure. In the third $p'=X'(K^2 X')=X'$. The first two then only need X on b or $K b$. In 62, $X_i(K b)=b$ for positive i.
* **44, 56, 82, 110.** Probe at $K T$ with $T v=v(K v)$ in 44, and at K in the others. The new probes are T, $K(M p)$, $K p$ and M. In 82 read the new body $M(b p)$ at a fresh b. Positive numerals preserve constants.
* **45.** Put $U b c d=c b$. Then $X' b=b(X(U b))$. The extra call $X'(U b)=K((X(U(U b))) b)$ is a constant. For positive prior index the trailing b merely peels the constant in that earlier call. At zero the head is q. Unroll on the successive $U^j b$, each just adding a binder pair and an application.
* **61.** $X'=R(X^n K)$ for $R v b=b v$. The first payload $q^n K$ is neutral. For $X=R v$ with v neutral, $X^n K$ is K applied to n copies of v, again neutral.
* **68, 69, 102, 103, 167, 168.** Store $p=X U$ with $U=K^2 X$ in the first of each pair and $U=K K$ in the second. Bodies on b are $b(p b)$, $b b p$, $b p b$ respectively. Substitute the next U. In the first pair $p'=K X'$ or K, in the second $X'$ or $K p$, in the third $X'$ or K. These probes are available immediately after building the new normal form.
* **70.** Precompose with $U b=K(b D)$ where $D c=c c$. Then $U^2 b=U b$.
* **106, 136.** With $p=X D$, the bodies are $b X p$ and $p(b X)$. In 106 all $X_i X_j$ are neutral. For positive i reduce to $X_j X_{i-1}$ with a trailing $p_{i-1}$. Update by $p_{i+1}=X_i X_i p_i$. Compute the self-pair after computing the probe at that level. In 136, $p'=p(X X)$ stays neutral, and $X' X'=p(X' X)=p(p(X X))$ is neutral too.
* **125.** $X'b=b K(X M)$, so $p'=K^n p$ at M.

## Two pending arguments

* **12.** $X'b=R(b(M X))$. Every X preserves the class of arbitrary finite R towers over neutrals. On a neutral the new result is one R over a neutral. On $R v$ it is $R(X^n v)$. Read the stored $M X$ by the same invariant on a fresh variable. On this representation each map has linear node cost in the tower input, including every attached copy.
* **13–16, 20, 21.** The new result is $h(X u v)$. The triples $(h,u,v)$ are $(c,c,K b),(c,c,K I),(c,b,K c),(c,K c,b),(b,c,M),(b,c,K c)$. Unroll the parameter pairs from fresh b,c. Without M they remain unused binders around variables or I, so the return path just peels, ignores or appends. In 20 both parameters soon equal M. At the bottom $q M M$ is neutral, and successive M applications repeat its composition.
* **17, 22.** Write $U=X X$. The new bodies on b are $K(b(b U))$ and $K(b(U b))$. The new squares are $K^2(U(U U))$ and $K^2((U X')(U(U X')))$ respectively. At zero U is neutral, thereafter U has at least two wrappers and those applications only peel.
* **23.** $X_{i+1}b c=b(X_i^n c)$. Hence $X_{i+1}^k b$ on fresh c gives $b(X_i^{nk}c)$ by induction on k. Start with b fresh and k equal to one, introduce another fresh variable at each lower level, and end with at most $n^n$ copies of q. This reads all the binders.
* **28, 31–34.** Only a parameter-pair substitution occurs. The next pairs are $(c,K(cc)),(cc,K b),(cc,K I),(cb,M),(cb,K c)$ respectively. From fresh variables, squares of constants merely peel. In 33 after one step c is M and the first component is neutral, subsequently repeated by M. In 34 after one step c is a constant and each call peels. At zero attach both operands to q.
* **190.** $X'b=K(b(X M))$, hence the new probe at M is $K(M p)$.

## Iterating inside the step

* **183.** Put $U=X X$. The inner update sends b to $K(b U)$ and is composition-idempotent, giving the same rule for $X'$. The new square is $K^2(U U)$, initially with neutral U, then with at least two wrappers.
* **184.** The inner update sends b to $K(X(b X))$. Iterating it yields $X'b=K(X^n(b X))$. Each X maps unused binders around neutrals into the same class. The first call $b X$ either appends X or peels a wrapper. For the square use $X' X'=K(X^n(X' X))$ and $X' X=K(X^n(X X))$. Thus the square remains in the class, starting at $q q$. The uniform linear bounds apply here too.

## Five persistent failures

**30.** $X'b c=X X(bb)$. At level one $Y= X_1$ satisfies $Y Y=K(q q(Y Y))$ and has no normal form. At level two $X_2 b c=q q(Y Y)$ by consuming that K. All subsequent levels retain this body.

**111, 113, 143, 145.** All expanded steps are nonerasing. Write $Y=X_1$. In 111 we have $Y b=q q(b(M b))$. The second level contains $Y Y$ which demands $Y(M Y)$. More generally $Y(C_s Y)$ contains $(C_s Y)(M(C_s Y))$, reducing to $Y^{[s]}(C_{ns}Y)$. This contains the next call at the multiplied index. In 113, $Y b=q q(M b b)$, so $Y Y$ regenerates itself inside $Y^{[n]}Y$. In 143, $Y b=q(M q)(bb)$ and the second level contains $Y(M Y)$, regenerating itself inside $(M Y)(M Y)$. In 145, $Y b=M q q(bb)$, and the second level contains $Y Y$ after expanding $M Y Y$. Each infinite reduction survives later levels by the λI theorem used in [667](667-contracts.md).

See [the driver and tests](670-square.md). No outcome here uses a timeout as a test for divergence.
