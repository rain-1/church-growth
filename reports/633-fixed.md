# 633. The first operator that settles at a numeral forces divergence

~~~text
37.18673733   0100011010000001011001011011010001110
              (λx.x x) (λx a.a (a x a) (λz.x))

37.18672415   0100011010000001011100110110000110110
              (λx.x x) (λx a.x (a x) (λz.z a))
~~~

Supply the Church numeral $M=C_n=\lambda f u.f^{[n]}u$ at no cost. Brackets mean iteration and $[f]_r=\lambda u.f^{[r]}u$. Use full normal-order β including under binders without η, scoring only a literal numeral up to renaming. The running maximum starts at $-1$.

**18673733 has no weak head normal form for $n\ge10$.** Its record is eventually constant. **18672415 has no full normal form for $n\ge12$ at every odd multiple of three.** This second conclusion excludes totality and leaves the unrestricted comparison open.

## Why erasure needs a stronger argument

Write $K a b=a$ and $H x a=a(a x a)(K x)$. Let $X_i=H^{[i]} M$. At every positive level the product $X_i y$ reduces to

$$ y(y X_{i-1} y)(K X_{i-1}). $$

The second argument in K can disappear. An arbitrary infinite subreduction would prove too little. Here the **head** of the whole call must expose y. Write $a\succ b$ if reaching weak head in k steps from a would imply reaching weak head in strictly fewer steps from b.

Two facts justify all uses of this notation.

1. An application reaching weak head must first expose its operator. In particular $X_i y\succ y$ for $i>0$, even with extra operands. The same holds for $H v$ acting on y, and hence for any positive iteration of these operators.
2. We may contract β redexes inside the term along the way. These contractions cannot increase the number of weak-head steps needed. To see it, prove the assertion for one parallel β step by induction on the original head length. At length zero the outer lambda or variable head persists. Otherwise write the term as $(\lambda x.u)v$ with any remaining operands. If the parallel step keeps the displayed redex, take it next. If it contracts that redex, no extra step is needed. Either way the result is a parallel reduct of the original first head successor by compatibility with substitution. Apply the induction hypothesis. Thus a forced head step followed by arbitrary finite reductions and discarding trailing operands gives strict decrease.

## Discover the bad height before trying to reach it

When $n\ge10$, write N for a numeral with index at least ten of the same parity as n. In finite calculations allow **independent** representatives of N at different leaves, including the bases of $X_i$. The [product check](../fixed633.py) searches the orbit of $X_{j-1}$ under $X_j$ for successive j. Here are the first heights where the orbit ends in a fixed numerical class.

| n | j | Orbit under $X_j$ |
|---|---:|---|
| even | 4 | $X_3\to X_1\to N\to N$ |
| odd | 5 | $X_4\to X_2\to X_1\to N\to N$ |

Consider $X_j [X_j]_p$ at this height for any $p\ge10$. Expanding the first operator gives

$$ [X_j]_p\big([X_j]_p X_{j-1} [X_j]_p\big)(K X_{j-1}). $$

The p outer copies force the head of the parenthesis. The orbit gives $[X_j]_p X_{j-1}=C_t$ for some N, and $C_t[X_j]_p=[X_j]_{tp}$.

We keep the outer copies. The first head expansion above, followed by the finite simplification **inside** the parenthesis, gives $X_j^{[p]}([X_j]_{tp})(K X_{j-1})$. All copies demand their input head. In particular

$$ X_j [X_j]_p\succ X_j [X_j]_{tp}. $$

There is no infinite descent of finite head lengths. The power count can change at every return.

## Reaching that height

The input gives $H H M=M(M H M)(K H)=X_n^{[n]}(K H)$. After one copy the state is $T_i=H(K X_i)$ where $i=n-1$. The second copy forces $X_n T_i$, which forces $T_i X_i$ as a prefix of $T_i X_i T_i$. Here

$$
X_a(K X_b)=
\begin{cases}
 K X_{b-a}&a\le b,\\
 K X_{a-b-1}&a>b.
\end{cases}
$$

Indeed the zero row uses $M(K x)=K x$, and each positive call becomes $X_b(K X_{a-1})$, decreasing the sum of indices. In particular $T_i X_i=X_i M(K(K X_i))$. Also for positive a,b,

$$ X_a X_b\succ X_b X_{a-1}, $$

since the head of $X_b X_{a-1} X_b$ is forced.

### Even n

$X_a M$ gives $K X_{a-1}$ at odd a and M at even a. This statement extends to $X_a N$ for positive a. In fact

$$ X_a C_t=(X_{a-1}^{[t]} C_t)^{[t]}(K X_{a-1}). $$

The first row uses only numerals in the inner iteration. For odd a above one the preceding even row again gives numerals. For even a the preceding odd row first produces $K X_{a-2}$ and then alternates with $K M$ by the K formula. Its even count ends at $K M$ and the outer repetition yields M.

Thus $T_i X_i=X_{i-1}$. The second copy $X_n T_i$ forces $X_{i-1} T_i$, hence $T_i X_{i-2}$. The K formula gives $X_{i-2}(K X_i)=K X_2$, so this call forces $X_{i-2} X_2$. With $j=n-5\ge5$ odd, the forced path continues

$$ X_{n-3} X_2\succ X_2 X_{n-4}\succ X_{n-4} X_1\succ X_1 X_j . $$

Since $X_j M=K X_{j-1}$, the last expression reduces to $X_j X_{j-1}(K M)$. Alternating adjacent pairs and equal pairs reaches $X_4 X_4$. By the orbit this is $X_4(X_1 X_4)(K X_3)$. Finally $X_1 X_4=X_4(M X_4)(K M)$, forcing our bad power at height four. The two displayed M occurrences here can represent different numerals in N.

### Odd n

$T_i X_i$ forces $X_i M$. The displayed numeral formula and strictness give $X_a M\succ X_{a-1} M$ for $a>1$. Descend to $X_8 M$. At least two inner copies of $X_7$ are forced. The finite check gives $X_7 M=X_5$. Thus the path reaches

$$ X_7 X_5\succ X_5 X_6\succ X_6 X_4\succ X_4 X_5 . $$

The same check gives $X_5 X_3=X_2$ and $X_5 X_1=N$. Hence $X_4 X_5$ forces $X_2 X_5$, which forces $X_5(N X_5)$. This is the bad power at height five.

## The other source, 18672415

Now put $R a b=b a$, $H x a=x(a x)(R a)$ and $Y_i=H^{[i]}M$. Then

$$ H H M=H(M H)(R M)=(M H)((R M)(M H))(R(R M))=Y_{2n}(R(R M)). $$

Every binder occurs on positive inputs, so an infinite subreduction excludes full normalization by [nonerasure](224-relay.md#why-an-eager-execution-can-refute-full-normalization). The product $Y_i y$ exposes $y Y_{i-1}$ in a reduct. With $i=2n$, the displayed expression therefore exposes $Y_{i-1}(R M)$, then $Y_{i-2} M$. Expanding this last call exposes $Y_{i-3}(M Y_{i-3})$, hence $Y_{i-3}^{[n]}Y_{i-4}$. It contains $Y_{i-3}Y_{i-4}$. The pair rule exposes $Y_a Y_b\leadsto Y_b Y_{a-1}$, so by alternating adjacent and equal pairs we reach $Y_2 Y_2$.

For $n\equiv3,9\pmod{12}$ the finite checker detects a repeated active product inside this last square. Each cycle has four edges. Every edge follows at least one contraction to a subterm, so the resulting reduction is infinite. This route uses the absence of erasure. We draw no weak-head conclusion here.

## How to verify the finite products

The [checker](../fixed633.py) uses the same engine for both constructors. Store a numeral as an index class. Other forms are $H x$ and $K x$ or $R x$, bare or raised to a composition count at least the threshold. Keep the entire argument tree. Use residues modulo two with threshold ten for the K case, modulo twelve with threshold twelve for the R case.

* A numeral on a numeral gives $C_a C_b=C_{b^a}$, determined modulo two by parity and modulo twelve by reduction modulo three and four for exponents at least two. On another value a numeral multiplies its waiting count, treating bare as one. A positive power of $K x$ reduces to $K x$.
* A bare operator uses the indicated body, with the direct shortcut $(H x)(K y)=y(K x)$ in the K case. A waiting power iterates the bare call until the exact tag repeats. The checker requires a repeat within the threshold and a period dividing the modulus. At a first repeat from position u to position $u+d$ it reads the answer for count p at $u+((p-u)\bmod d)$.
* By induction over completed calls every concrete representative reduces to a member of the returned class. In a skipped cycle each new representative admits the same completed transitions. At an active repetition only in the R case, every step traversed so far is compulsory under a strong normalization assumption, including all inspected orbit steps. Completed siblings work on every representative. We can repeat the pending path indefinitely, giving the contradiction. An active repetition in the K case would instead reject the certificate.

The recognizer allows $H H$ in place of its original redex and any nonempty list of probes made solely of application trees of the input. The first tree gives a numerical index at least n and preserves odd multiples of three by exponentiation. Extra arguments preserve the K head failure and cannot erase the R subreduction.

Run **python3 -B fixed633.py** and **python3 -B -m unittest test_fixed633**. The checks reconstruct both ranks, discover the two settling heights, certify the finite products and replay the K table at small heights. The unbounded inductions are handwritten. No claim is made about optimal input thresholds or a ceiling for the second source.
