# 556. A 77-bit attempt at universality that always gets stuck in the same place

[Symbolic reduction and checks](../seed556.py) · [The 90-bit enumerator](552-fold.md)

The 90-bit source pays for both S and K. Could it build the same basis on demand? Consider a fold that puts the current argument into S or wraps it in three erasers. Both letters are cheap when we write their contractions directly.

~~~text
I = λx.x
L(x) = λa b c.x
R(x) = λa b.x b (a b)
F = λg t x.g (g t (L(x))) (R(x))
U = λn.n F I n n

00010101011000000001011110010111101100000001111000000101111010011101000101010
~~~

Expand the definitions literally. Write $K=\lambda a b.a$, $S=\lambda f g x.f x(g x)$, so $L(x)=K^{[3]}x$ and $R(x)=S x$ up to β. Bracketed powers denote iteration.

**Theorem.** For every $n\ge20$, the closed application $U C_n$, with $C_n=\lambda f x.f^{[n]}x$, has no weak head normal form. Consequently it earns no Church score at any such input, even under full normal order. Its running maximum is eventually constant.

All those inputs lead to the same infinite computation pattern just **two places before the final 1/4096 of the stack**. The first 4,095 blocks of that size have almost disappeared. The proof uses a recurrence on the number of ones in a binary integer, one exceptional step that goes beyond this recurrence, and a final argument about trees over a single combinator. There is no assumption about the results below 20.

## A filter before searching for a universal basis

Consider the more general pair $L(x)=K^{[r]}x$ and $R(x)=\lambda a_1\ldots a_m.x\,P_1\cdots P_k$ where $r\ge1$. The $P_i$ may even use x and the new variables. If the current value is $K^{[c]}v$ with $c\ge k$, then R merely changes c to $c+m-k$. Every $P_i$ is erased. L adds r.

Thus a word with z leading zeros and t ones, with $rz\ge k+t\max(0,k-m)$, depends only on the two letter counts. The same holds for any path of polynomially bounded index written in n digits with leading zeros, for sufficiently large n. In particular with initial value $C_n$, such a leaf cannot reduce to an arbitrary program wrapped in $2^n-O(\mathrm{poly}(n))$ erasers as in [552](552-fold.md). Its normal form has only linearly many leading binders. This excludes a specific compiler strategy. It leaves open what can happen when a leaf uses its actual neighbors.

Here $m=k=2$. In fact after the **first** zero, every further one has no effect because $S(K^{[c]}v)\to^* K^{[c]}v$ for $c\ge2$, taking the powers on the right in their expanded eraser form. We will now follow the actual neighbors.

## When a whole leaf is a single jump

Fix n throughout. Let $x_i$ be the result of reading i as an n-digit binary word from left to right, starting at $C_n$, using L for zero and R for one. The fold expands to

$$
U C_n \to^* C_n\,x_0\,x_1\cdots x_{2^n-1}.
$$

Indeed $F^{[d]}I$ applied to t and x appends all depth-d descendants of x to t, by induction, with the left descendants first.

Write $s(i)$ for the number of ones, $k(i)$ for the length of the initial run of ones and $h(i)=3(n-s(i))$. Put $T_j=S^{[j]}C_n$. The filter gives
$$
x_i =_\beta K^{[h(i)]}T_{k(i)}.
$$
This includes the all-ones word. All conversions here can be made by opening the literal definitions and reducing to the indicated form with K wrappers expanded.

A state $(j,i)$ means $T_j\,x_i\,x_{i+1}\cdots x_{2^n-1}$. We start at $(0,0)$. Write $A_0=X,A_1=Y,A_{t+2}=A_t A_{t+1}$. Then
$$
T_j\,X\,Y\to^* C_n\,A_j\,A_{j+1}.
$$
Each S replaces the pair $(X,Y)$ by $(Y,X Y)$. For $j=2p+e$ with $e=0$ or $1$, the head of $A_j$ is $A_e$ with exactly p arguments.

Let $a=i+e$ and $b=h(a)-p$. If $b\ge1$ then $A_j$ reduces to $K^{[b]}T_{k(a)}$. Repeating this constant function n positive times on $A_{j+1}$ leaves $K^{[b-1]}T_{k(a)}$. Hence the exact jump, provided the indicated leaves exist, is

$$
\boxed{(j,i)\longrightarrow (k(a),i+1+b).}
$$

For example, at $j=0$ the new index is $i+1+3(n-s(i))$. The test does not require the other Fibonacci tree to terminate. It is erased.

## A small integer calculation that controls every large input

Partition the indices into blocks with exactly k leading ones. Block k runs from $B_k=2^n-2^{n-k}$ to $B_{k+1}-1$, of width $2^w$ with $w=n-k-1$. We only need $0\le k\le11$. Track the index $a=i+e$ used by a jump.

Within block k with $j=k$, measure distance $d=B_{k+1}-1-a$ to the last index. The final w bits of a are the complement of d. Thus $h(a)=3(1+s(d))$ and the rule is

$$
d\longmapsto d-\delta-3s(d),\qquad \delta=4-\lfloor k/2\rfloor.
$$

Apply a step only if $\delta+3s(d)\ge2$. A negative result means we entered the next block, still with $j=k$. If the step is forbidden, stop. The following table concerns this integer rule.

| k | $\delta$ | Starting d | Possible final distance |
|---|---:|---:|---|
| 0 through 5 | 4, 3 or 2 | any nonnegative | $-7$ through $-1$ |
| 6, 7 | 1 | at least 925 | $-2$ |
| 8, 9 | 0 | at least 37 | $-3,-2,-1$ |
| 10, 11 | $-1$ | at least 117 | $0$ |

For the first line a step is always allowed. With t ones we have $d\ge2^t-1$, so $\delta+3t-d\le7$. For the other lines the finite calculation below is part of the proof. It can be repeated with [`synchronize`](../seed556.py). Each line uses a fresh array. Here is the full algorithm with zero-based indexing.

~~~python
for delta, first, answers in [(1, 925, {-2}), (0, 37, {-3, -2, -1}), (-1, 117, {0})]:
    end = []
    for d in range(1024):
        t = delta + 3*d.bit_count()
        end.append(d if t < 2 else d-t if d < t else end[d-t])
    assert set(end[first:]) == answers
~~~

If $2^v\le d<2^{v+1}$ with $v\ge10$, then $d-\delta-3s(d)\ge 2^v-4-3(v+1)\ge987$. The step is allowed and the new distance is smaller. Strong induction extends the table to infinity.

**Entering the next block.** Suppose a crossing ends at $-u$, $1\le u\le7$. Now $a=B_{k+1}+u-1$ and the next jump still uses $j=k$. In the new block of width $2^{w'}$ the distance is $d_*=2^{w'}-u$. The step length in i is $\delta+3s(d_*)$. This is at least two for all crossings through block 9 since $w'\ge9$ and $s(d_*)>0$. It changes j to $k+1$. The parity correction in a changes by at most one, so the distance upon entry with $j=k+1$ is at least
$$
2^{w'}-3w'-12 .
$$
For $n\ge20$ this meets every required starting threshold through block 10. For instance $w'\ge12$ at block 7 and $w'\ge9$ at block 10. The initial distance is $2^{n-1}-1$. These bounds also ensure all the jumps are inside the stack. Thus every such input reaches
$$
(j,i)=(10,B_{11}-1).
$$

## The exceptional step

The ordinary rule now fails. Here $h(i)=3$ but $p=5$. The two relevant leaves are $X=K^{[3]}T_{10}$ and $Y=K^{[h]}T_{11}$ with $h=3(n-11)$. Expand only the head spine of the Fibonacci tree.
$$
A_{10}=X\,A_1\,A_3\,A_5\,A_7\,A_9\to^* T_{10}\,A_7\,A_9 .
$$
The head of $A_7$ is Y with three arguments, so $A_7$ becomes $K^{[h-3]}T_{11}$. Apply the same Fibonacci identity **inside this tree**. The next even head consumes five erasers and the Church iteration consumes one more. Thus $A_{10}$ becomes $K^{[h-9]}T_{11}$. The original outer iteration turns this into $K^{[h-10]}T_{11}$.

We have reached $(11,B_{11}+h-9)$. The distance in block 11, including the odd parity correction, is $2^{n-12}-h+7$. This is at least 236. Applying the last line of the table once more gives the state
$$
(11,B_{12}-2).
$$

## How the surviving tree forces divergence

Put $T=T_{11}$. Our two leaves now have six and three erasers, respectively, since the indices are two places and one place before the next block. Thus $X=K^{[6]}T$ and $Y=K^{[3]}T$.
$$
A_{11}=Y\,A_2\,A_4\,A_6\,A_8\,A_{10}\to^*T\,A_8\,A_{10}
\to^* T\,(K^{[2]}T)\,(K T).
$$

Form the Fibonacci trees again, this time from $G_0=K^{[2]}T$ and $G_1=K T$. We have
$$
G_4=G_0\,G_1\,G_3\to^*T,\qquad
G_5=G_1\,G_2\,G_4\to^*T\,T.
$$
From here on the trees consist solely of T and application. In particular $G_{11}$ has T at its head with at least two arguments.

**Invariant.** Any tree over T with at least two head arguments keeps that property under the following nonempty sequence of head reductions. Expand its head $T\,P\,Q$ to $C_n\,H_{11}\,H_{12}$ using the Fibonacci trees on P and Q, then expand the numeral to $H_{11}^{[n]}H_{12}$. The new head $H_{11}$ is Q with five further arguments. All newly supplied terms are trees over T. Any trailing arguments can simply stay in place. Equivalently, one can leave the Fibonacci trees as suspended substitutions until demanded. To see the head expansion directly, $S\,f\,u\,v$ takes three head contractions to $f\,v\,(u\,v)$. Each of the eleven S contractions in the expansion has both arguments available, followed by two head contractions for the numeral.

Therefore $G_{11}$ diverges at weak head. The positive Church iterations that put $G_{11}$ at the head of $A_{11}$ and then $A_{11}$ at the head of the original state force the same divergence. Only the finite preliminary reductions discarded arguments under binders. By confluence a leading lambda in any other reduct would persist in a common reduct, which is impossible by head standardization. This proves the theorem.

## Replay and limits

Run `python3 -B seed556.py`. It checks the source, small open identities, both exceptional expansions and the finite core of the distance proof. The code also compares ordinary and accelerated jumps for inputs 20 through 23. At input 128 it finds 1,780,233,528,951,406,438,702,000,902,289,451,565 ordinary jumps before the first exception. The acceleration splits a binary interval into halves. In the lower half there is one more zero, so the step constant increases by three. Memoizing crossings by width, constant and starting offset avoids constructing the stream.

This is a mathematical proof with a short finite calculation. No Lean certificate or minimality conclusion follows. The initial erasure filter and the ordinary jump generalize immediately to other numbers of erasers, replacing the multiplier three accordingly when $r\ge2$. The synchronized exits and final divergence argument here concern the displayed 77-bit program.
