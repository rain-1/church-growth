# 572. The last operand remembers an earlier call

[Automatic test](../zero572.py) · [The seven candidates](../results/choice565/remaining.csv) · [The first exposure lemma](566-exposure.md)

The smallest rank left on the 41-bit list is **221744015**. With $E(a)=\lambda u.a$ for fresh u, the program is

~~~text
01000110100000010111010000101100011101110

D = λx.x x
X = λm a.m a (λb.b E(a) m)
U = D X
~~~

**Claim.** For every $n\ge0$, $U\,C_n$ is not β-convertible to D, where $C_n=\lambda f x.f^{[n]}x$. Here β conversion has no η rule. Thus U cannot enumerate all closed lambda terms. This is a curious omission for a source containing a literal copy of D.

## When was the last operand pushed?

Use leftmost call-by-name evaluation on open terms. At an application push its operand. At a lambda with an argument, bind and pop the argument. A variable enters its saved closure. Stop at an unapplied lambda, or at a rigid atom with any number of arguments. In particular a rigid head can never change or shed any of its pending arguments by reduction inside them.

Take a fresh rigid z and run $U\,C_n\,z$. If $U\,C_n=_\beta D$, confluence and head standardization require this run to expose z with exactly one pending operand q. Moreover $q=_\beta z$, since $z\,z$ is already normal. An operand returning a lambda, or a head with a nonempty argument list, cannot work.

Trace this single stack entry backwards. **It was pushed onto an empty stack.** Any entry already present underneath it could never have been popped without first popping this one. This statement concerns the particular surviving stack entry. A copy of its closure could have been popped earlier.

It cannot be the original z supplied to the program. While that entry is pending there is no other source of z at the head. We can therefore look inside the syntax of U and its numeral input for the application responsible for this push.

## Four tests on an application

Inspect each maximal application spine $h\,a_1\cdots a_k$, $k\ge1$. Here h is a variable or a lambda. Only the last operand $a_k$ could be the surviving entry, since all earlier ones are pushed on top of it. When visiting any operand of a spine headed by a variable h, mark that particular binding of h as **forced** in the operand and its descendants. Entering the operand requires the head h to have returned a lambda first. In a closure evaluator the operand is only passed as a suspended argument. A rigid or divergent head would have prevented its use altogether. The same saved h is therefore convertible to a lambda if the computation ever reaches that code. Shift the marks when descending under a binder.

Any one of the following tests rules out a spine as the origin of the final entry.

1. The last operand is a lambda.
2. The last operand is a forced variable.
3. There is only one operand and h is a forced variable. To keep the operand pending, h itself would have to expose bare z. A previous lambda return rules that out.
4. There is only one operand and its syntax is $h\,u_1\cdots u_j$ with $j>0$, sharing the same h in the same environment. Again h must expose bare z to preserve the pending entry. But the operand would then have head z with at least j arguments.

Apply the tests recursively within h and every operand, including inside operands excluded by a test. They may be used later on a different stack. Every possible surviving push is covered if each maximal spine passes a test. This gives a sufficient obstruction to computing D. No assumptions on evaluation time, number of copies, or normalization of ignored operands enter the argument.

## An infinite family of numeral inputs

For $n\ge2$ the outer application of $f^{[n]}x$ passes test 4. Every deeper call to f occurs within an operand of that outer call, so test 3 applies even to the innermost $f\,x$. There is no need to inspect arbitrarily many numerals.

For the source, contract $D\,X$ to $X\,X$. The right X is a lambda. Within X the outer call $m\,a\,(\lambda b.b\,E(a)\,m)$ has a lambda as its last operand. Inside that lambda the call $b\,E(a)\,m$ passes test 2. This is the decisive step. By the time any saved copy of m could become the last operand, that same m must already have returned a lambda in the enclosing call. The eraser contains no application.

The external application to $C_n$ supplies a lambda. The original z has been dealt with separately. For $n=0$ the direct head computation exposes z with **two** pending arguments. For $n=1$ it stops at a lambda. Both miss D. This completes the proof.

## Replay and scope

Run **python3 -B zero572.py**. The script reads the literal BLC sources, contracts the outer duplication when present and checks the two exceptional inputs. It also checks examples distinguishing same-name shadowing, an extra operand on the left spine, and the difference between Church one and two. The proof of the unbounded numeral case is the induction on nested operands above.

On the [501 incoming candidates](../results/choice565/decisions.csv) the test succeeds on 6 of 131 at 40 bits and 16 of 370 at 41. These overlap earlier proofs. Among the seven left open in that ledger, the other success is rank 221793017. [Report 569](569-middle.md) gives that source's exact normalization domain with a different argument. This note leaves open the full behavior of rank 221744015 on large inputs and any bounds on its numerical growth. The exclusion uses only the missing β class of D.
