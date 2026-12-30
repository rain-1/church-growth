# 571. Two counters hidden in a 41-bit term

[Calculator and trace checks](../counters571.py) · [The seven candidates](../results/choice565/remaining.csv) · [A shorter exclusion via the last operand](568-tail.md)

The 41-bit program of rank **221828044** grows a stack in which almost every argument can be ignored. What matters is a pair of integers. Most of the time a step exchanges the integers and subtracts two from one of them. When one runs out, the machine can *manufacture another pair*.

~~~text
01000110100000010111000010111011100011010

X = λm a.m (λb.a m (λc.b)) a
U = (λx.x x) X
~~~

Give U a Church numeral $N=C_n=\lambda f x.f^{[n]}x$. Use untyped β conversion without η. A head run here means call by name, stopping at the first exposed lambda. Full normalization means normal order including under lambdas.

**Theorem.** At zero the normal form is $\lambda a b.a$ (7 BLC bits). At one it is $\lambda a b c.b\,c$ (13 bits). For **every** $n\ge2$ there is no weak head. In particular U cannot enumerate all closed lambda terms.

## The stack machine

Write $E(u)=\lambda v.u$ with v fresh. Use the following syntax for suspended terms and the indicated head rules, with any further stack left in place.

$$
\begin{aligned}
T(u)&=X\,u,             &T(u)\,v&\to^*u\,B(v,u)\,v,\\
B(a,m)&=\lambda b.a\,m\,E(b), &B(a,m)\,v&\to a\,m\,E(v),\\
D(u)&=\lambda b.u\,E(b), &D(u)\,v&\to u\,E(v).
\end{aligned}
$$

Replace $B(E(u),m)$ by $D(u)$, since the argument m is discarded. Cancel $T(E(u))$ to u **when modelling a call with at least one argument**. In fact
$$
T(E(u))\,v\to^* E(u)\,B(v,E(u))\,v\to u\,v.
$$
This is a forwarding rule. We never infer that a bare call has terminated or diverged from such a cancellation.

Compressed terms may be stored in arguments. To see the simulation formally, use a grammar consisting of the displayed constructors, the additional symbols N and R below and suspended applications. Compress from the leaves upwards by the two shortcuts. When the compressed head has an argument, any extra outer $T E$ pairs on the original head strip off by the displayed steps, keeping that argument. An original $B(E(u),m)$ implementing a D step likewise has exactly the required effect, even if the E is hidden by forwarding pairs. After an ordinary head step, compress the newly built terms by the same rules. This gives exactly the compressed successor since constructors act on compressed children. We use only infinite runs of **saturated** calls. Each constructor step accounts for at least one real contraction. Splitting a suspended application just moves an argument to the stack.

Put $L=B(N,X)$ and $R=B(N,L)$. Directly,
$$
U N\to^* X X N\to^* L\,R\,N\to^* T^n(E(R))\,N.
$$
For any u, $L\,u\to^* T^n(E(u))$ and $R\,u\to^*L^{[n]}E(u)$. Consequently in the compressed machine
$$
U N\leadsto T^{n-1}(R)\,N,\qquad
R\,u\longmapsto T^{M-1}(u),\qquad M=n(n-1).
$$
We use these rules for $n\ge2$. The powers of T are iterated constructors. For the R rule one can treat every suspended $L\,v$ as an abbreviation for $T^n(E(v))$ before compression. Upon demand the abbreviation expands by head steps. This justifies the shortcut even if a copy of the operand is saved for later.

Write $P\leadsto Q$ to keep a prefix of a head run, allowing extra arguments after Q. A previously existing stack stays behind all these arguments.

## Building and unwrapping a list

For a fixed base G write $G_i=T^i(G)$, including $G_0=G$. Expanding $G_i u$ gives
$$
G_i u\to^* G\,b_i\,b_{i-1}\cdots b_0,\qquad
b_0=u,\quad b_{j+1}=B(b_j,G_{i-1-j}).
$$
For $i>0$, unwrapping that first argument on v gives
$$
b_i v\to^* u\,G_{i-1}\,E(G_{i-2})\cdots E(G_0)\,E(v). \tag{1}
$$
There are no middle erasers for $i=1$. Both formulas follow by successive applications of the T and B rules. This reversal of the list explains the decrement by **two**. If $u=E(w)$, the first $G_{i-1}$ disappears and the next index visible to w is $i-2$.

Formula (1) may expand a D back to its defining B for one step. The compressed version skips the immediate erasure. For $i>0$, $R_i u$ first gives $R b_i b_{i-1}\cdots$. Since $M-1\ge1$, the R rule followed by the same list expansion supplies at least one argument to $b_i$. Thus (1) applies and
$$
R_i u\leadsto u\,R_{i-1}\,E(R_{i-2})\cdots E(R_0).
\tag{2}
$$

## The exceptional input two

In this case $R\,u\,v\to^* u\,B(v,u)\,v$ in the compressed machine. Write $q\succeq u$ if on every first argument a the call $q\,a$ reaches exactly $u\,a$ without changing the suffix, allowing zero steps. This relation is transitive.

Call p good if for every u and v,
$$
p\,u\,v\to^+ u'\,B(v,u'')\,v,\qquad u',u''\succeq u.
$$
R is good. If p is good, then $p\,E(u)\succeq u$, since the first forwarder hands its argument to $E(u)$ and that eraser leaves $u\,v$. Also
$$
B(N,p)\,u\,v\to^*p\,(p\,E(u))\,v.
$$
Both forwarders supplied by this last call forward to $p\,E(u)$, hence to u. So $B(N,p)$ is good too. Goodness is preserved by putting a forwarder around a good term.

Now $R_1 N\to^*R\,B(N,R)\,N$. At any state $p\,q\,N$ with both p and q good we return to another such state by a positive number of steps. This proves divergence at two.

The forwarding condition matters even in a small check. Expand the definitions literally and normalize $R\,u\,v$ for two fresh variables. Its saved copy of u inside B is $\lambda x.u\,x$. It passes an argument straight through to u, but the two are distinct β-normal forms. The [test](../test_choice574.py) keeps the extra lambda.

## From the input to a pair of counters

Let $n\ge3$. Then $d=M-2$ is even and at least four. By (2) we reach
$$
N\,R_{n-2}\,E(R_{n-3})\to^*R_{n-2}^{[n]}E(R_{n-3}).
$$
Every outer copy of $R_{n-2}$ calls its input by (2). Keep only the innermost call. For $k\ge2$,
$$
R_k\,E(R_{k-1})\leadsto R_{k-1}\,E(R_{k-2}).
$$
Thus the head reaches $R_1 E(R)$, which gives $R\,H\,E(R)$ with $H=D(R)$.

Here are all the base operators needed, with the same subscript convention for each. The letter K in this note is local to this calculation.

$$
H=D(R),\quad A=H_{d-1},\quad J=D(A),\quad K=D(J).
$$

First $H\,u\to^*T^d(u)$. For $i\ge2$ and $G\in\{H,J,K\}$ the principal transition is
$$
\boxed{G_i\,E(v)\leadsto v\,E(G_{i-2})\,E(G_{i-3})\cdots E(G_0).} \tag{3}
$$
In particular on a pair $(G_i,F_j)$ where the second entry is wrapped in E, one transition gives $(F_j,G_{i-2})$. Two transitions subtract two from **both** counters.

To prove (3), expand the list starting at $G_i\,E(v)$. We must supply an argument w to $b_i$ in order to use (1). For H this follows from $H\,b_i\to^*T^d(b_i)$ with $b_{i-1}$ waiting. For J and K use
$$
J\,b_i\to^* A\,E(b_i),\qquad
K\,b_i\to^* A\,E(E(b_i)).
$$
The H case of (3) gives the first argument of $b_i$ as $E(H_{d-3})$ for J. For K the extra eraser discards that argument, giving $w=E(H_{d-4})$. Now (1) proves (3) in both cases. In the **K case** we can retain one more argument at the end, namely $E(w)=E^2(H_{d-4})$.

Two boundary rules follow directly from the definitions.
$$
H\,E(v)\to^* T^{d-1}(v),\qquad
H_1\,E(v)\to^* H\,D(v)\,E(v)\to^* T^d(D(v))\,E(v). \tag{4}
$$
Any adjacent $T E$ cancellations here are understood as before.

## Three descents and a return

The initial $R\,H\,E(R)$ gives $H_{d+1}\,E(R)$. By (3) this reaches $R\,E(H_{d-1})\,E(H_{d-2})$, giving the first row below. Use (3) in pairs until the smaller index is zero or one.

| Starting prefix | After paired steps | One more (3) |
|---|---|---|
| $H_{2d-1}\,E(H_{d-2})$ | $H_{d+1}\,E(H)$ | $H\,E(H_{d-1})\,E(H_{d-2})$ |
| $H_{2d-2}\,E(H_{d-2})$ | $H_d\,E(H)$ | $H\,E(H_{d-2})\,E(H_{d-3})$ |
| $H_{2d-3}\,E(H_{d-3})$ | $H_{d+1}\,E(H_1)$ | $H_1\,E(A)$ |

Rule (4) connects each row to the next. At the end (4) changes $H_1\,E(A)$ into $J_d\,E(A)$. Paired steps descend to $J_2\,E(H_1)$, hence $H_1\,E(J)$, which changes into $K_d\,E(J)$. Using (3) and then the definitions gives
$$
K_d\,E(J)\leadsto J\,E(K_{d-2})
\to^* A\,E^2(K_{d-2})
\leadsto K_{d-2}\,E(H_{d-4}).
$$
Here paired steps reach $K_2\,E(H)$. The extra argument saved in the K case gives the prefix
$$
\boxed{H\,E(K)\,E^2(H_{d-4}).}
$$

**This prefix reproduces itself.** Rule (4) gives $K_{d-1}\,E^2(H_{d-4})$. Apply (3) and remove one argument with the extra eraser. What remains starts
$$
H_{d-4}\,E(K_{d-4})\cdots E(K_0)\,E^2(H_{d-4}).
$$
For $d=4$ this is already the boxed prefix. For $d\ge6$ another (3) gives $K_{d-4}\,E(H_{d-6})$, and paired steps lead back to $K_2\,E(H)$ as required. Every circuit uses actual head contractions. Any suffix can be left in place throughout. Thus the original call has no weak head.

The counter argument works for every even $d\ge4$ with the stated R rule after entry. Its dependence on the numeral is concentrated in the initial calculation of M and the proof that the entry is reached.

## Replay and limits

Run **python3 -B counters571.py** from the repository root. The script reconstructs X, checks the two small answers and the two forwarding reductions, then takes individual steps and checks the predicted prefixes through two visits to the return for every input from 3 to 12. For input twelve it takes 306,241 compressed steps and still has 302,302 arguments waiting. These counts describe the checker, not β steps. The proof at two and the induction for the infinite tail are handwritten. This is a recognizer for the given source and its first self-application expansion, without a Lean certificate.
