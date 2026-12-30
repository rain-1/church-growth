# 585. A short answer forces a long interval of divergence

[Checks](../fibonacci585.py) · [The 79-bit Fibonacci tree, with the corrected odd case](582-search.md) · [The 98-bit simulation theorem](583-relay.md)

Could a better leaf operator turn the repeating six-edge route into a programmable selector? There is a restriction on **every fixed leaf operator**, of any size. A single Church numeral result rules out the next roughly $n/12$ inputs in its residue class, even as weak heads.

Use untyped β conversion, with the free input $N=C_n=\lambda f x.f^{[n]}x$. Use call by name for weak heads and full normal order for normalization. A head normal form has the shape $\lambda x_1\ldots x_h.x_i\,Q_1\ldots Q_t$ where the operands need not normalize. A weak head can be just a lambda with an arbitrary body.

~~~text
K x y   = x                 S x y z = x z (y z)
L x     = x S K             D x a   = a x
G g x   = x (g (x S K)) (g (λa.a x))
P_Φ n   = n G Φ n
~~~

Here Φ is any fixed closed term. The [79-bit original](582-search.md) instead places the varying input N in the Φ slot. The theorem below concerns the proposed modification of delegating the stack protocol to a fixed program at every leaf. Charge the whole source, including Φ.

**Theorem.** Suppose n is even, $n\ge12$, and $P_\Phi C_n$ has a head normal form with at most eight leading binders. Then $P_\Phi C_m$ has **no weak head** whenever
$$
n<m\le 3n/2,\qquad m\equiv n\pmod6 .
$$
Odd inputs from nine already have no weak head. Consequently the number of literal Church numeral answers through input X is $O(\log X)$, uniformly in Φ. For example, a Church numeral at 50 rules out 56, 62, 68 and 74.

## Two parts of the stack

Define trees with a common leaf rule
$$
T_0(x)=\Phi x,\qquad T_{h+1}(x)=x\,T_h(Lx)\,T_h(Dx).
$$
The result at input n is $T_n(N)$. Write $v=L N$. We use three [facts from the open reductions in 582](582-search.md#the-first-choice).

1. $v\,a\,b=F_n(a,b)$ with $F_0=a,F_1=b,F_{i+2}=F_i F_{i+1}$. In particular $L^2N=I$ from seven.
2. With $A_n=T_{n-2}(I)$ and $B_n=T_{n-2}(D v)$ the operand $B_n$ has no weak head for $n\ge9$. The reduction traps the head above the leaves, regardless of Φ.
3. $A_{n+6}$ reduces to $A_n$ with **six more operands**. This follows from the open six-edge route LDLLLL. The tree on I is independent of the input except for its height, precisely where the fixed Φ assumption matters.

The top step gives
$$
P_\Phi C_n = W_n^{[n]} Y_n,\qquad
W_n=T_{n-1}(v)=F_n(A_n,B_n),\qquad Y_n=T_{n-1}(D N).
$$
Here square brackets mean iteration. For odd n this demands $B_n$. For even $n=2p$,
$$
W_n=A_n\,F_1\,F_3\cdots F_{2p-1}
$$
where the recurrence arguments are $A_n,B_n$ throughout. **All p operands have no weak head.** Each odd term begins with $B_n$. Thus the stack has a growing prefix from the tree and an unreadable suffix of exactly half the input length.

## Why an earlier answer determines a later failure

Write $\delta=m-n>0$ with $6\mid\delta$. Expanding both operators down to the same $A_n$ gives
$$
\begin{aligned}
W_n &= A_n\ \underbrace{U_1\ldots U_p}_{\text{no weak heads}},\\
W_m &= A_n\ R_1\ldots R_\delta\
        \underbrace{V_1\ldots V_{m/2}}_{\text{no weak heads}} .
\end{aligned}
$$
The R's are arbitrary for this argument. No attempt to recognize them is needed.

Suppose the first result has h leading binders in head normal form. Apply it to h fresh variables. Its head must reach one of those variables. Initially we have
$$
A_n\ U_1\ldots U_p\ (W_n^{[n-1]}Y_n)\ x_1\ldots x_h.
$$
Run the head machine with all $p+1+h$ operands marked. By the time it reaches a variable it must have demanded one of those operands, since $A_n$ is closed. Up to the first demand the trace depends only on the common operator and the available slots. None of the first p positions can be the first demand, as this would force a computation with no weak head. Thus the first demand is at some position between $p+1$ and $p+1+h$.

In the second row, if
$$
\delta\le p,\qquad 1+h\le 3\delta/2,
$$
the very same positions are all inside the V suffix. There are enough operands even in $W_m$ alone. The head follows exactly the same path until it forces a V. This precludes a weak head for $W_m$, hence for the whole root. For $h\le8$ the second inequality holds already at $\delta=6$. This proves the theorem.

In any one even residue class the next such success after n must exceed $3n/2$. For $X\ge12$, a uniform upper bound for the number of numerical hits is
$$
12 + 3\left(1+\lfloor\log_{3/2}(X/12)\rfloor\right).
$$
The first 12 inputs are counted generously. The same proof gives a logarithmic bound for **each fixed head arity** by splitting each residue further into classes spaced $6\lceil(1+h)/9\rceil$ apart. In particular no fixed normal answer can occur along a whole arithmetic progression. The [swapped 90-bit construction](586-shortfold.md) achieves exactly this for every normal answer.

## A target can still be placed anywhere in one residue

Fix $j\ge1$, let $n=6j+2$, and choose an arbitrary closed target Q. Define $E t=K t$ and
$$
\Phi=\lambda x.E^{[9j+2]}Q .
$$
For $m=6i+2$ with $1\le i\le j$, the descent gives $A_m$ as $\Phi I$ with $6i$ trailing operands. The outer recurrence adds another $3i+1$. Hence
$$
W_m=E^{[9(j-i)+1]}Q,\qquad
P_\Phi C_m=E^{[9(j-i)]}Q .
$$
At the requested n this returns Q directly, even if Q diverges. At every earlier input of this form, nine extra binders remain per missing jump. For a numerical Q the later interval of divergence follows immediately. The controller here depends on the requested position and target. This does not produce one universal source. The possibility of an extremely sparse universal sequence of answers from one fixed Φ remains open.

## Replay

Run **python3 -B fibonacci585.py**. It replays the corrected flow exclusions, checks the open six-edge rule and the Fibonacci spine, and tests the forced positions on free markers through n = 120. It also checks the placement family directly on the unexpanded programs at inputs 8, 14 and 20, and uses the stack formula for the larger examples. No timeout is interpreted as divergence. The all-input result uses the inductions and head argument above.
