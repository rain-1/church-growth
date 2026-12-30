# 569. A 2,650-digit size, then divergence forever

[Four of the seven sources](../results/choice565/remaining.csv) · [Executable checks and exact size calculator](../middle569.py) · [The enumeration question](565-observe.md)

Rank 221793017 has a normal form of about $2.54433\times10^{2649}$ BLC bits on Church four. On every input from five it cannot expose even the first lambda. The same mechanism that writes an enormous normal form on a variable creates an infinite sequence of calls on a particular argument. We can track these calls while ignoring almost the entire pending stack.

## The four programs

Work with untyped β conversion, without η. Write $N=C_n=\lambda f x.f^{[n]}x$, $Z=C_0$, $I=\lambda x.x$, $D=\lambda x.x\,x$, $E(t)=\lambda u.t$ with u fresh, and $B(a,m)=\lambda b.a\,b\,m$. All four programs are $U=D\,X$. In each row the displayed expression is the body of $X=\lambda m a.\cdots$.

| Rank | Body | Inputs with a full β-normal form |
|---:|---|---|
| 221787136 | $a\,B(a,m)\,E(m)$ | 0, 1, 2 |
| 221787137 | $a\,B(a,m)\,Z$ | All |
| 221793017 | $m\,B(a,m)\,E(a)$ | 0 through 4 |
| 221808117 | $a\,B(a,E(m))\,m$ | 0, 1 |

**Claim.** All other inputs have no weak head. All four sources therefore fail as β-enumerators. Three have only finitely many normalizable outputs and the total one misses every term without a normal form.

The proofs use call-by-name head reduction, stopping at an exposed lambda or a free variable. Existence of a normal form implies normalization by full normal order. A failure to reach a weak head excludes any β-convertible abstraction, by standardization and confluence. We freely simplify by β-conversion before starting a head argument.

## A return through an arbitrary number of wrappers

Write $P\leadsto Q$ when one or more head steps take P to Q with some additional arguments on the right, possibly none. A suffix already present remains behind all those arguments, so these certificates compose. A wrapper on H is H itself or $B(w,t)$ with w a wrapper on H. Since $B(w,t)\,y\to w\,y\,t$, a wrapped H receiving an argument passes it to H intact.

**Immediate return.** Suppose $X\,m\,a$ head-reduces to a prefix $a\,B(a,t)$ for some t, uniformly in m and a. Then $X\,m\,(X\,q)$ has no weak head, for arbitrary m and q. Indeed with $H=X\,q$ we start at $H\,B(H,t)$ up to suffix. For any wrapper w on H, we have
$$
H\,w\leadsto w\,B(w,t')\leadsto H\,B(w,t').
$$
The second move may be empty when $w=H$. This is an infinite head computation because the new argument is again a wrapper on H. The suffix and the values of t can change without restriction.

Three of the rows have this rule. Each has the form $X\,m\,a=a\,B(a,F(m))\,G(m)$. Substituting N into $X\,X\,N$ gives $T^{[n]}G(X)$ where $T(h)=h^{[n]}F(X)$. In the following calculations take $n>0$.

* **221787136.** Here $F(m)=m$ and $G(m)=E(m)$. Starting with $E(X)$, one update gives X, and two give $H=X^{[n]}X$. For $n\ge2$ write $H=X\,q$ and $q=X\,r$. Then
  $$
  H\,X \to^* X\,B(X,q)\,E(q)
  \to^* q\,E(B(X,q)) \to^* B(X,q)\,E(r)
  \to^* X\,E(r)\,q.
  $$
  This last call meets the immediate return rule. Since $H\,y$ calls y at the head, $H^{[n]}X$ also diverges. Every later T update preserves divergence. The answers at 0, 1 and 2 are $E(X),X,X\,(X\,X)$, each fully normalizable.
* **221808117.** Here $F(m)=E(m)$ and $G(m)=m$. Starting at X, one update gives $H=X^{[n]}E(X)=X\,q$. Now $H\,E(X)\to^*X\,q=H$. The next copy calls $H\,H$, which satisfies the rule. As above, every further copy and update preserves divergence. Inputs zero and one give X and $X\,E(X)$.
* **221787137.** Here $F(m)=m$ and $G(m)=Z$. The calls $X\,m\,X$ and $X\,m\,Z$ both reduce to Z. For fixed positive n this gives the exact orbit
  $$
  Z \xrightarrow{T} I \xrightarrow{T} X
  \xrightarrow{T} X^{[n]}X \xrightarrow{T} Z.
  $$
  Thus $n\bmod 4$ selects the displayed expression, with zero also correct at $n=0$. Each partial application $X\,m$ increases normal form size by 25 bits when m has a closed normal form. The four sizes are $6,4,31,31+25n$. Only the choice of expression repeats.

## The delayed return at rank 221793017

Here $X\,m\,a=m\,B(a,m)\,E(a)$. Put $P=B(N,X)$. Directly,
$$
X\,X\,N \to^* X\,P\,E(N) \to^* P\,B(E(N),P)\,E(E(N))
\to^* N\,B(E(N),P)\,X\,E(E(N)).
$$
The operator $B(E(N),P)$ maps every argument to $N\,P$. Thus for $n>0$ our source computes $T^{[n]} E(E(N))$ with $T(h)=h^{[n]}X$. The first four updates are
$$
E(N),\qquad N,\qquad \lambda y.X^{[n^n]}y,\qquad
A_{n^{n+1}},\quad A_j=X^{[j]}X.
$$
Indeed, applying N once to an operator raises its iteration count to the n-fold multiple. At zero the direct term gives $X\,E(E(Z))=_\beta E(Z)$.

Fix $j\ge1$. Define wrappers
$$
W_0(y)=y,\qquad W_{i+1}(y)=B(W_i(y),A_{j-1-i})\quad(0\le i<j).
$$
Write $V=W_{j-1}$, $W=W_j$, and $L(y)=B(E(V(y)),W(y))$. Each step down the left argument of X wraps the current input and sets aside one eraser. Iterating $A_{k+1}\,a\to^* A_k\,B(a,A_k)\,E(a)$ gives
$$
A_j\,y\to^* X\,W(y)\,E(V(y))\,E(W_{j-2}(y))\cdots E(W_0(y)).
$$
The list after $E(V(y))$ is empty at $j=1$. The first two operands make X call $W(y)$ on $L(y)$. Unwrapping gives the exact head segment
$$
A_j\,y\to^* y\,L(y)\,A_{j-1}\cdots A_0\,
 E(E(V(y)))\,E(W_{j-2}(y))\cdots E(W_0(y)). \tag{1}
$$

**Delayed return.** For any wrapper w on $H=A_j$, (1) gives
$$
H\,w\leadsto H\,L(w)\leadsto L(w)\,L(L(w))
\leadsto V(w)\,W(w)\longrightarrow_h^* H\,W(w)\ \cdots.
$$
In the third move $E(V(w))$ discards its argument. Both $V(w)$ and $W(w)$ are again wrappers on H. This proves divergence for every such call.

To enter that family, take $j\ge2$, $R=A_{j-1}$ and $Q=W(X)$. Keeping just the needed prefixes, (1) gives
$$
\begin{aligned}
A_j\,X &\leadsto X\,L(X)\,R
 \leadsto V(X)\,Q
 \leadsto X\,Q\,R\\
 &\leadsto Q\,B(R,Q)
 \leadsto X\,B(R,Q)\,R
 \leadsto R\,B(R,B(R,Q)).
\end{aligned}
$$
Both $V(X)$ and Q append R first upon unwrapping, since $j\ge2$. The last call is a wrapper on R supplied to R, and $j-1\ge1$. So $A_j\,X$ diverges. Equation (1) also shows that $A_j$ demands its input. The fifth T update $A_j^{[n]}X$ therefore diverges whenever needed, and all later updates preserve this.

## Why input four still normalizes

For fresh y, $W_i(y)$ with $i>0$ reduces to $\lambda b.y\,b\,A_{j-1}\cdots A_{j-i}$. Also $L(y)$ reduces to $\lambda b.y\,W(y)\,A_{j-1}\cdots A_1$ with an empty trailing list for $j=1$. Consequently (1) under the outer binder on y contains only smaller $A_k$ to normalize. The base $A_0=X$ is normal. This proves full normalization by induction. The same descent on $P_j(z)=X^{[j]}z$ for fresh z stops one stage earlier, at the head z in place of the final X. This covers input three. Inputs through two are immediate from the update formulas.

| n | β-normal form size in bits |
|---:|---:|
| 0 | 8 |
| 1 | 13 |
| 2 | 16 |
| 3 | 26,478,717,775,283,197,056,976,842,148,174 |
| 4 | $a_{1024}\approx 2.54433247 \times 10^{2649}$ |
| ≥5 | No weak head |

### Counting the copies

Let $a_j$ be the BLC length of the normal form of $A_j$. Each abstraction or application adds two bits. A variable of zero-based de Bruijn index d costs $d+2$. Define $S_i=\sum_{k=j-i}^{j-1}(a_k+2)$ for fixed j. With y at index zero the lengths $v_i$ of the normal wrappers are $v_0=2$ and $v_i=9+S_i$ for $i>0$. Each wrapper contains y once. The normal $L(y)$ therefore costs $8+v_j+S_{j-1}$ bits, including one bit to shift y inside $W(y)$ under the new binder. In (1), count the binder on y, its occurrence at the head, each operand with its application and one shift per eraser. This gives
$$
a_j=6+(8+v_j+S_{j-1})+S_j+(8+v_{j-1})
+\sum_{i=0}^{j-2}(5+v_i).
$$
Since $a_0=31$, this simplifies to $14(j-1)+\sum_{k=0}^{j-1}(k+3)(a_k+2)$ for $j\ge1$. In particular
$$
a_0=31,\qquad a_1=99,\qquad a_{j+1}=(j+4)a_j+2j+20\quad(j\ge1).
$$

For the open family let $p_j$ count $P_j(z)$ in normal form with z at index zero and $c_j$ count occurrences of z. Here $p_0=2$, $c_0=1$. For $j>0$ use the first expansion before (1) with z replacing the last X and $P_k(z)$ replacing each $A_k$. Each $P_k(z)$ occurs once in $W_j$ under two binders and k more times under three binders in erased wrappers. This gives
$$
c_j=1+\sum_{k<j}(k+1)c_k,\qquad
p_j=23+14(j-1)+\sum_{k<j}\big[(k+1)(p_k+2)+(3k+2)c_k\big].
$$
The constant 23 pays for the binder and head z, the first wrapper with its application, and the final applied $E(y)$. Each intervening erased wrapper costs another 14 before counting the smaller terms. Thus $c_j=(j+1)!$, $p_1=29$, and $p_{j+1}=(j+2)p_j+2j+16+(3j+2)c_j$ for $j\ge1$. Input three costs $2+p_{27}$.

## Replay and limitations

Run **python3 -B middle569.py** from the repository root. It reconstructs the four shapes from the census, checks finite head segments (including entry into the delayed return), and compares both arithmetic recurrences against direct β normalization through $j=5$. The large sizes use exact integer arithmetic. The checker recognizes these four source shapes and their unrolled self-applications. The two wrapper lemmas are more general than the recognizer. These are handwritten inductions with executable tests, without a Lean certificate.
