# Let one side skip an application

> **Later result.** [The word evaluator](311-words.md) and [the matching lower bound](312-double.md) place the 47-bit program below the hyper-Ackermann diagonal. The original argument below is preserved.

[Note 186](186-polymorphic.md) proves that a family of self-applications returns numerals. Here is a quantitative refinement. The key is to compare two computations while allowing an extra application on the large side only.

Fix $n\ge2$ and $M=C_n$. Write $X_0=M$, $X_{i+1} a y=y\,X_i\,X_i\,a\,y$. Use full β-normalization without η and let s be numerical successor. For every $i\ge1$,

$$
\operatorname{index}(X_i M M) > F_{\omega^{i-1}}(n).
$$

The [47-bit program](186-polymorphic.md) takes $i=n$. It eventually beats every fixed $F_\alpha$ for $\alpha<\omega^\omega$ by [the coefficient argument](183-copy.md), and even $F_{\omega^\omega}(n-1)$ by [the hierarchy calculation](167-landmarks.md). Taking $i=n^2$ gives another strict solution to the matching hyper-Ackermann race in 51 bits. We do **not** know if the 47-bit program reaches $\varepsilon_0$.

## Relations in place of sets

All relations are on closed terms modulo β-equivalence. For a relation R define
$$
(f,g)\in\mathcal E(R)
\ \Longleftrightarrow\
\forall(x,y)\in R,\quad (f x,g y)\in R\quad\text{and}\quad(f x,y)\in R.
$$
This second clause licenses the skip. If $(f,g)\in\mathcal E(R)$ and $k\ge l\ge1$, the pair of composition powers $(f^{[k]},g^{[l]})$ belongs to the same relation. Perform l paired applications, then skip the remaining ones on the right. To verify the second clause skip all k. This works for intersections of such tests as well.

Let $B_j$ be the smallest relation with the following generators and rules.

* Include $(C_a,C_b)$ when $a\ge b\ge n$.
* For $1\le i\le j$ include $(X_i,X_i)$ and $(X_i,M)$.
* From $(a,b),(x,y)\in B_j$ include $(a x,b y)$ and $(a x,y)$.

At zero this is exactly numerical comparison on indices at least n. Indeed exponentiating the second operand by the first preserves this comparison and never lowers the second operand. In particular every application tree on the indicated generators is paired both with itself and with M. For the latter use the skip rule on the right subtree.

Repeat the tests in [note 186](186-polymorphic.md) with relations. To avoid a collision with the ordinal operations below write
$$
\begin{aligned}
J_h^j&=\bigcap_{h\le k\le j} C^k_1,\\
C^j_1&=\bigcap_{0\le h\le j}\mathcal E(B_j\cap J_h^{j-1}),\\
C^j_r&=\bigcap_{1\le s<r}\mathcal E(C^j_s)
     \cap\bigcap_{0\le h\le j}\mathcal E(J_h^j)\quad(r\ge2),\\
V_j&=\bigcap_{r\ge2}C^j_r .
\end{aligned}
$$
An empty intersection contains all pairs. The definition proceeds first in j then r. The relation $V_j$ is closed under paired application and skipping, since $C^j_{r+1}$ contains the test on $C^j_r$.

## The paired induction

We claim $B_j\subseteq C^j_1$ and $B_{j+1}\subseteq V_j$, in that order for each j.

For the first inclusion use the defining application rules inside $B_j$. For $h<j$ use $B_j\subseteq V_{j-1}$ from the previous stage to get the same rules on $J_h^{j-1}$. This proves all required intersections.

For $(y,y')$ in $B_j$ or any $C^j_r$ and $0\le h\le j$, put $t=y X_h X_h,\ t'=y' X_h X_h$. We need both

$$ (t,t')\in B_h,\qquad (t,M)\in B_h. $$

Indeed $(X_h,X_h)$ belongs to all the first tests from h through j. The first-order test at j therefore puts $(y X_h,y' X_h)$ in $B_j\cap J_h^{j-1}$ and hence in $C^h_1$, using the first inclusion when $h=j$. At higher orders use preservation of $J_h^j$ directly. The test on $B_h$ now gives the first pair by paired application and the second by skipping on $(X_h,M)$.

For the second inclusion prove $B_i\subseteq V_j$ successively for $i=0,\ldots,j+1$. The numerical pairs preserve each test and permit skips by the composition-power calculation, since a positive power on the left can be compared with a single copy on the right. For the step, take $(f,g)$ in any tested relation A among $C^j_s,J_h^j$. Each constituent test for A is $\mathcal E(R)$ with R contained in $B_j$ or in some $C^j_r$. For $(y,y')\in R$ use the projection above with $h=i-1$. The two resulting pairs of operators belong to $V_j$ by inner induction. Consequently
$$
(t f,t'g),\quad (t f,M g),\quad (t f,g)\ \in A.
$$
Apply their tests at $(y,y')$, also using the option to leave $y'$ unchanged. Since $X_i f y=t f y$ and likewise on the other side, this gives $(X_i f,X_i g),(X_i f,M g),(X_i f,g)$ in A. We have checked both generators for $X_i$ including their skip clauses. The closure rules on $V_j$ finish the induction.

## Extracting a numerical bound

Write B for the union of the $B_j$. We may chain any finite sequence of comparisons from B and use β conversions freely. No transitivity of the underlying inductive definition is assumed. The rules preserve these chains in a fixed application context made from the same trees, because each fixed tree is paired with itself.

Use as numerical maps the trees obtained by starting with M and repeatedly putting an arbitrary tree operator on the left. Any two such maps constructed by paired applications from $(M,M)$ belong to $J_0^j$ for a sufficiently large j, by $B_j\subseteq V_j$. In particular each such map f sends every $C_x$ with $x\ge n$ to a numeral of index at least n, by the test at zero. Write $|f|(x)$ for this index. For a pair $(a,b)\in B$ and such a map f, we may compare $|a f|$ and $|b f|$ pointwise. This is because $(a f,b f)$ is in the first test at zero. The same holds for finite comparison chains. This last readout step is why we needed all the earlier tests.

For $i\ge1$ and arbitrary trees t and u, one application of $X_i$ to t dominates two copies of t when evaluated on u. In fact
$$
 X_i t u=(u X_{i-1} X_{i-1})t u
 \ \succeq\ M t u=t^{[n]}u\ \succeq\ t(t u).
$$
The first coefficient pairs with M by the tree rule and $n\ge2$. Trailing extra copies can be discarded by skipping. It follows that for each $x\ge1$ and map f,

$$ (X_i^{[x]}X_i) f\ \succeq\ X_i^{[x]} f . $$

To see this directly, put $T_0=X_i,\ T_{k+1}=X_i T_k$. The previous inequality gives $T_{k+1}u\succeq T_k(T_k u)$. Induction with context replacement yields $T_k u\succeq X_i^{[2^k]}u$, which suffices. **For numerical readout** these comparisons can all be made in $J_0^j$ when u is a map. Every use of the first inequality applies paired operators to a common map u, and every enclosing tree operator preserves $J_0^j$. The final skips use the same test. Hence the displayed chain gives an actual pointwise comparison of indices.

Use the operations $D_0 p(x)=p^{[x]}(x)$ and $D_{j+1}p(x)=(D_j^{[x]}p)(x)$ of note 167. If $|f|\ge p$ on $x\ge n$ for an increasing function p at least successor there, then
$$
|X_i f|\ \ge\ D_{i-1}p.
$$
At $i=1$ the coefficient $C_x M M$ counts $n^{n^x}\ge x$ repetitions of f. At the step,
$$
 X_{i+1} f C_x=(X_i^{[x]}X_i) f C_x
 \quad\text{has index at least}\quad |X_i^{[x]}f|(x).
$$
The induction hypothesis applies x times to the evolving map, producing $(D_{i-1}^{[x]}p)(x)$. This proves the claim without any monotonicity assumption on the actual map f. Its lower comparison function is increasing. Finally $|M|(x)=x^n>s(x)$ on this tail and the D operations preserve strict comparison. Since $D_{i-1}s=F_{\omega^{i-1}}$, the strict lower bound follows.

## Automatic use

[The recognizer](../polymorphic.py) accepts trees of the form $W M M$ from note 186 with leaves M and $X_i$, where heights may be generated by adding one or by iterating H with a product of numeral-tree clocks. The theorem applies separately at each fixed input. Inputs zero and one are checked by literal β observation. For a single tower W the code records a lower bound on i sufficient to certify either $i\ge n$ or $i>n$. Arbitrary mixed trees get only the numericality result. A negative flag means no comparison was obtained.

```sh
python3 polymorphic.py
python3 -m unittest test_polymorphic
```

The 51-bit program is `000101010110011000000001010101101110111011010101010`. It uses $n(n H)$ in place of $n H$. These are mathematical proofs with finite checks. No global optimum or matching $\varepsilon_0$ comparison follows from this lower bound.
