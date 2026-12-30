# 568. A last argument can survive a thousand calls

[The two-probe test](../tail568.py) · [Shared syntax checker](../zero572.py) · [The single-probe argument](572-zero.md) · [The seven candidates](../results/choice565/remaining.csv)

The largest rank on the 41-bit list is **221828067**.

~~~text
01000110100000010111000010110001110111010

D = λx.x x
E(a) = λu.a                 (u fresh)
H(a,m) = λb.b E(a) m
X = λm a.m H(a,m) a
U = D X
~~~

**Theorem.** For every Church numeral $C_n=\lambda f x.f^{[n]}x$, including zero, $U\,C_n$ misses the β-equivalence class of $\lambda x y.y\,x$. In fact it misses every

$$
\lambda z_1\cdots z_k.z_i\,z_j,\qquad
1\le i,j\le k,\quad i\ne j,\quad j<k.
$$

This rules out enumeration. The test works on the source syntax without running even one large input. The key is the position of a in $X\,m\,a$. The call consumes a and immediately gives it back in the same position. An arbitrarily long chain of such calls still needs an origin for that argument.

## A stack with two distinct probes

Use untyped β conversion without η. Run leftmost call-by-name evaluation on $U\,C_n\,x\,y$ with rigid, distinct, fresh x and y. Push arguments as suspended closures. A lambda pops one argument, and a bound variable resumes the saved closure. Stop at a lambda with an empty stack or at a rigid head with any stack. By confluence and head standardization, conversion of the result to $y\,x$ requires the machine to expose y with a single pending operand $A=_\beta x$.

Backtrack that stack entry. It must have been pushed onto an empty stack, because any argument already underneath it could only be removed after popping it. There is one extra move compared with [the single-probe argument](572-zero.md). If the push came from a body $\lambda a.h\,P_1\cdots P_r\,a$, the entry just popped to bind a was itself the entire stack. Follow it backwards. Continue through as many such immediate transfers as necessary. This strictly decreases time in a finite trace.

At each stage the tracked closure is β-convertible to x. The initial bottom entry was y, so the chain must have started somewhere else. In particular we cannot assume that every earlier tracked entry stayed untouched until the end. Its operator may have consumed it and returned it to the stack.

## Why the two probes matter

Suppose an earlier push in this chain came from a one-operand call $h\,A$. The stack was empty before this call, so the *whole* state then satisfied
$$
h\,A=_\beta y\,x,\qquad A=_\beta x.
$$
This has a powerful consequence. **For every t, $h\,t$ reaches head y without demanding t.**

Indeed $h\,x=_\beta y\,x$. In a head computation of $h\,x$, demanding the supplied x as head would stop at x, contrary to the required y. Even if h already captures another occurrence of x, we can distinguish the supplied occurrence and all its copies. The same finite trace up to head y works when we replace just the supplied x by t. Any extra pending arguments stay behind this computation. They never get to act on y.

## Five syntax rules

Examine every maximal application spine $h\,A_1\cdots A_r$ with $r\ge1$, where h is a variable or a lambda. Only its last operand can be pushed on an empty stack. Check all subterms inside h and the operands recursively.

Inside any operand of a spine headed by a variable v, mark that particular binding of v as **forced**. Entering the operand requires the earlier call on v to have returned at least one lambda. Moreover that earlier call must have allowed some operand to be demanded. Track the binding across inner lambdas. The following alternatives suffice at each spine.

1. **Lambda.** The last operand is a lambda. It cannot convert to x.
2. **Forced argument.** The last operand is a forced variable. The saved value already returned a lambda, so it cannot convert to x either.
3. **Forced operator.** There is only one operand and h is a forced variable. By the two-probe argument, h on *any* first operand would expose y without demanding that operand or any later one. This rules out the earlier demand required to reach this code.
4. **Shared operator.** There is only one operand, of the form $h\,B_1\cdots B_s$ with $s>0$ and exactly the same h in the same environment. The two-probe argument forces this operand to have head y, incompatible with x.
5. **Immediate transfer.** The spine is the direct body of a lambda and its last operand is precisely the variable just bound. Continue tracing the stack entry backwards as above.

The fifth rule only works at the direct body. In a nested operand, other calls may already have removed entries below the one under consideration. Rules 3 and 4 need the distinct probes here. Applying the bare-head reasoning of the single-probe test to a transferred entry would leave a gap.

These cases exclude every possible origin of the final entry if all spines pass. For the larger family in the theorem put $x=z_j$ and $y=z_i$. Their distinctness gives the same one-operand argument, and $j<k$ ensures the initially bottommost $z_k$ is not x.

## Applying the test

The literal application $D\,X$ ends in a lambda. Inside D the argument is immediately transferred. Inside X the spine $m\,H(a,m)\,a$ transfers a, and the final m in $b\,E(a)\,m$ is forced by the enclosing call on m. This is the entire source check.

The numeral input is covered uniformly. Zero has no application. One transfers its last operand. At $n\ge2$ the outer $f\,(f^{[n-1]}u)$ passes rule 4. Every suspended inner application, even the innermost $f\,u$, is inside an operand of the outer f and passes rule 3. Concretely, if such an inner push had started the chain, f would have exposed y on *every* first argument. The outer f could never have demanded the suspended expression that made this inner call possible.

## Reproduction and limits

Run **python3 -B tail568.py** from the repository root. The [checker](../zero572.py) uses the retain option. The test excludes **50 of 131** incoming 40-bit programs and **86 of 370** at 41 bits in the [previous ledger](../results/choice565/decisions.csv). Among the seven remaining there it succeeds at 221744015, 221793017, 221828044 and 221828067. These are overlapping proofs.

As a separate finite check the script enumerates all 1,972 sources through 20 bits. The syntax test accepts 1,343. Across inputs zero through four a bounded evaluator observes 78 instances of $y\,x$, all outside the accepted set. There are also 118 timeouts among the 9,860 runs. Neither those timeouts nor any finite observation enters the proof.

This is a handwritten mathematical argument with an executable syntactic test. It gives no general classification of normalization or growth at rank 221828067.
