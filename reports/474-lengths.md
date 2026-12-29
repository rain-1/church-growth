# 474. Keep two integers per rigid term and recover the bit count

The [rigid-variable quotient](472-second.md) counts tree nodes even when different open subterms share a computation. Can we recover **exact BLC bits** without restoring all the lost de Bruijn indices? On two related kernels the answer is yes. What matters is how many variables the next binder will move.

Use left association, full β-reduction without η, and unshared BLC lengths. For each of these [rows](../results/orders60.tsv) take $T=\lambda g f y.t$, $M=C_2=\lambda f z.f(f z)$ and $L=\lambda x.x T x$. The literal launch is $(\lambda x.x x)L\to L L\to L T L\to T T T L$.

| Row | Rule | t | Full normal form |
|---:|---:|---|---:|
| 24 | 25 | $y(M(g f))$ | 4976834135139851983770702461510 bits |
| 25 | 26 | $y(M g f)$ | 18331020384079670248402935914632398705719086831056733 bits |
| 26 | 46 | $f(g M y)$ | $20+5\cdot 2^{31}$ bits |
| 28 | 48 | $f(g M)y$ | $19+5\cdot 2^{524288}$ bits |
| 30 | 114 | $M g y f$ | 976,462 **nodes** ([3,203,463 bits](476-weights.md)) |

All five answers are below the initial tower of 18 twos used in [w218](383-triple.md). For row 30 we use the exact node count from [472](472-second.md)'s algorithm with the upper bound $s(s+1)$ bits for s nodes. The same algorithm gives 1185500467163903007496475501859 nodes on row 24. [Rows 27 and 29](475-growth.md) lack full normal forms.

## A calculus with a single tail

For rows 24 and 25 keep a word, read right to left, of unary constructors
$$
 A(u)=T u,\qquad B(u)=\lambda z.z\,u,\qquad D(u)=M u
$$
with z fresh, ending in either T or N. The latter is a placeholder for any normal neutral term, meaning a variable applied to zero or more normal arguments. Suppose its length is b and it contains c occurrences of free variables, counting repetitions and including all arguments. Regard this term as living under the current binders. Moving it under an additional fresh binder adds **exactly c** bits to its encoding. Its internal bound variables retain their indices.

To apply a word to v use the following equations and recursively perform the applications on the right. The equations mean β-conversion to a common reduct.

| Operator | Result on v |
|---|---|
| T | $A(v)$ |
| N | normalize v, then append it to the neutral head |
| $B(u)$ | $v\,u$ |
| $D(u)$ | $u(u v)$ |
| $A(u)$ in row 24 | $B(D(u v))$ |
| $A(u)$ in row 25 | $B(u(u v))$ |

In the N case, if v has length d and e free occurrences after normalization, the resulting neutral has data $(b+d+2,c+e)$. In all cases a completed action produces a new word with at most one neutral tail, even when the term represented by that tail contains many different variables. An action may retain a word whose readback has yet to finish.

## Linear arithmetic through a binder

Cache an application by the two **words** alone. Store the resulting word together with five integers such that its tail has data
$$
 (a b_x+b c_x+c b_y+d c_y+e,\quad a c_x+c c_y).
$$
Here $b_x,c_x$ are length and free count in the first tail, and likewise for y. Use zero data when the tail is T. The equations above preserve this form. In particular squaring composes two such maps, tracking both copies of the input.

A readback entry has three coefficients $(p,q,r)$ and denotes the data
$$
 (p b_x+q c_x+r,\quad p c_x)
$$
of the entire normal form. N has coefficients $(1,0,0)$. T has $(0,0,r)$ with r equal to 40 for row 24 and 25 for row 25, by reducing M under the three binders. For B, add one binder, a variable and an application, then account for moving the payload down one binder. This changes $(p,q,r)$ to $(p,p+q,r+6)$.

For an A or D word x open its residual lambda with a fresh variable. All such words reduce to abstractions, so this uses only β. Apply x to N as above, with the old tail shifted to $(b_x+c_x,c_x)$ and the new variable of data $(2,1)$. If the resulting word has readback $(p,q,r)$ and the application coefficients were $(a,b,c,d,e)$, binding the variable gives
$$
 (p a,\ p(a+b)+q a,\ 2+p(2c+d+e)+q c+r).
$$
The new variable's occurrences are now bound. Their actual bit costs have been counted at the depths where they occur. This proves both formulas by induction on a completed calculation. Only completed calls are reused. The method is partial.

The two literal launches give $L u\to u T u$ with $u=DAT$ and $u=AAT$ respectively. The resulting words are `BDABDADABDAT` and `BBAABAABAABAAT`. Including the launches in the word calculation, the first answer took 168 distinct actions and 28 readbacks, the second 4,015 actions and 168 readbacks.

## A change in parentheses moves an exponent

Use $C_n=\lambda f z.f^{[n]}z$ with brackets for iteration and $R=C_{16}$. In row 26 the source reduces to $\lambda b c.b(L(M M M)c)$, with $M M M$ giving R. Row 28 reduces to $\lambda b.L(T M M)b$ with $T M M$ also giving R, since it is $\lambda y.M(M M)y$. In both cases $L R\to R T R\to^* X_{16}$ for $X_k=T^{[k]}R$.

* In 26, $X_{k+1}b\to^*\lambda z.b(X_k M z)$. Thus $X_{k+1}M z\to^*M(X_k M z)$. The initial $R M z$ gives a power of z with exponent $2^{16}$, and each M doubles this exponent. The full result is $\lambda b c.b(\lambda z.c(\lambda q.z^{[2^{31}]}q))$.
* In 28, $X_{k+1}b\to^*\lambda y.b(X_k M)y$. Now $X_{k+1}M$ gives the numeral obtained by **squaring** the index of $X_k M$. Fifteen squarings starting at $2^{16}$ give $n=2^{524288}$. The full result is $\lambda b y.b\,C_n\,y$.

Counting the actual indices in these two normal forms gives the lengths in the table.

## Replay

~~~sh
python3 -BO last57.py
~~~

The [checker](../last57.py) compares both counters with direct normalization on short test words under binders, checks the literal launches and runs the node counter on 24 and 30. The power formulas and correctness of the coefficient rules are handwritten.
