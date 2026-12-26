# A 47-bit hierarchy whose operators can safely apply to themselves

Use full β-normalization without η. Write $M=C_n=\lambda f x.f^n x$, and use left association. Consider

```text
00010101011000000001010101101110111011010101010
H g a y = y g g a y
P n     = n H n n n
```

This is the three-argument version of the self-copying construction in [Tromp's BO](https://github.com/tromp/AIT/blob/c134cf1a737b4711ea515e2500d9bcac54ea5d3e/fast_growing_and_conjectures/BO.lam), with two copies of g. Put $X_0=M,\ X_{i+1}=H X_i$. The answer is $X_n M M$.

**Theorem.** For every $n\ge2$ and every finite application tree W whose leaves are arbitrary $X_i$, the term $W M M$ has a full normal form equal to a literal Church numeral of index at least two. In particular P is a strict numerical program. The proof makes no claim that every intermediate function has a normal form.

The first obstacle is
$$
X_{i+1} a C_y=(X_i^{[y]}X_i)\,a\,C_y .
$$
Each new stage iterates the previous operator **on itself**. At the next step the argument in the role of $C_y$ may itself be a function. Repeating an ordinary proof for operations of a single type would miss these calls.

## A family of nested tests

Use closed terms modulo β-equivalence. All the classes below are saturated under this equality. If A is a class, let $\operatorname{End}(A)$ be the class of terms sending every element of A into A by application. No constraint is imposed outside A.

Let $B_j$ be the class of all application trees over **numerals of index at least two** and $X_1,\ldots,X_j$, including single leaves. The definition takes β-equivalence classes of those trees. In particular $B_0$ is precisely the numerical class, because $C_p C_q=C_{q^p}$ for positive p,q. These classes are nested and each is closed under application.

Define $C^j_r$ for $j\ge0,r\ge1$ in increasing j and then increasing r. Superscripts distinguish these classes from numerals. Write
$$
E_h^j=\bigcap_{h\le i\le j} C^i_1
$$
for the simultaneous first-order tests from h through j, with an empty intersection imposing no constraint. Set
$$
\begin{aligned}
 C^j_1 &= \bigcap_{0\le h\le j}\operatorname{End}(B_j\cap E_h^{j-1}),\\
 C^j_r &= \bigcap_{1\le s<r}\operatorname{End}(C^j_s)
       \cap\bigcap_{0\le h\le j}\operatorname{End}(E_h^j)
       \qquad(r\ge2).
\end{aligned}
$$

The first line tests a map inside the current universe and also tests whether it respects every consecutive block of earlier first-order interfaces ending just below j that its operand already satisfies. The second line repeats this requirement through j while demanding preservation of every earlier sort at the current j. Every $C^j_r$ and every $E_h^j$ is an intersection of endomorphism classes, so it is closed under arbitrary positive **composition** powers.

Write $D_j=\bigcap_{r\ge2}C^j_r$. This class is closed under **application**. Indeed for any $r\ge2$, if $a,b\in D_j$ then $a\in C^j_{r+1}$ and $b\in C^j_r$, so $a b\in C^j_r$.

## The triangle induction

Prove in order for each j
$$
\text{(a)}\quad B_j\subseteq C^j_1,\qquad
\text{(b)}\quad B_{j+1}\subseteq D_j.
$$

For (a), application inside $B_j$ is automatic. This covers $h=j$ and in particular the entire base $j=0$. For $h<j$, the previous (b) gives $B_j\subseteq D_{j-1}$. These operators preserve $E_h^{j-1}$ by definition. Thus they also preserve $B_j\cap E_h^{j-1}$, proving (a). The **whole interval** of tests in E is important here.

We now have a projection law. For $0\le h\le j$ and y in $B_j$ or in any $C^j_r$,
$$
y\,X_h\,X_h\in B_h .
$$
Indeed $X_h$ lies in every $B_i$ with $h\le i\le j$, hence in $E_h^j$ by (a) through j. For $y\in C^j_1$ we get $y X_h\in B_j\cap E_h^{j-1}$, which lies in $C^h_1$ both when $h<j$ and, by (a), when $h=j$. This also handles $y\in B_j$. For $r\ge2$ the map y preserves $E_h^j$, so again $y X_h\in C^h_1$. Applying to $X_h\in B_h$ gives the claim.

For (b), fix j and prove $B_i\subseteq D_j$ for $i=0,\ldots,j+1$ successively. Every numeral of index at least two belongs to $D_j$ because each class $C^j_s$ and $E_h^j$ it has to preserve is closed under positive composition powers. This gives $i=0$.

Assume $1\le i\le j+1$ and $B_{i-1}\subseteq D_j$. We prove $X_i\in D_j$. It must preserve every $C^j_s$ and every $E_h^j$. Fix any one such class A and let $f\in A$. Membership in A is a conjunction of endomorphism tests. In any one of these tests the operand y lies in $B_j$ or in some $C^j_r$. This holds also for the older first-order tests inside $E_h^j$, since their operands lie in $B_k\subseteq B_j$ for some $k\le j$.

By projection and the inner induction,
$$
t=y\,X_{i-1}\,X_{i-1}\in B_{i-1}\subseteq D_j .
$$
Thus $t f\in A$. In particular $t f$ passes the same test at y, so $X_i f y=t f y$ passes it. The choice of t may depend on y. The fact that every such choice preserves **the entire class A** is what makes this legitimate. We have shown $X_i f\in A$, hence $X_i\in D_j$. Application closure of $D_j$ now gives $B_i\subseteq D_j$, finishing both inductions.

Finally any W in the theorem belongs to some $B_j$. Projection at $h=0$ gives $W M M\in B_0$, exactly the required numerical result. Confluence turns β-equivalence to a literal numeral into existence of its full normal form. At zero, $Z=C_0$ gives $Z H Z Z Z=Z Z Z=Z$. At one, $C_1 H$ reduces to H since it is an abstraction, and all remaining applications are between copies of $C_1$. This proves strictness.

## Replay and limits

```python
from blocks_bound import named
from blc import encode
from ait_replay import output
p = named(r"\n.n (\g\a\y.y g g a y) n n n")
assert encode(p) == "00010101011000000001010101101110111011010101010"
assert [output(p, n) for n in (0, 1)] == [0, 1]
```

The replay checks the 47-bit source and the two boundary reductions. The closure result is a mathematical proof. [Note 187](187-skip.md) refines it into a quantitative comparison. It alone establishes no ordinal lower bound for P and gives no conclusion about arbitrary other numbers of copies in the update.
