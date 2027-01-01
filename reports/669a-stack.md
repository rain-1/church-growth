# 669a. The second copy sorts an entire stack

[Row 32.25](../results/size670/ledger.csv) · [Executable checks](../test_square670.py) · [Overview](670-square.md)

~~~text
λm.m (λa b c.m (a (c b)))
~~~

Supply $M=C_n=\lambda f z.f^{[n]}z$ for free. Under the answer's first binder write $X_0=q$ with q fresh, and

$$X_{i+1}b c=M(X_i(c b)).$$

**Claim.** For $n\ge2$ the answer $\lambda q.X_n$ has a full β-normal form with primitive recursive unshared BLC size, without η. The proof allows any PR number of outer steps and independent, PR-bounded multiplicities at least two at the levels. Work up to β conversion, reading every actual binder.

## A stack of unfinished calls

Represent a value at head i with payload t by $L_i(t)=M(X_i t)$, the n-fold composition. A bottom value is a bare neutral or a positive composition of a neutral, both with normalized payloads. Treat $L_0(t)$ as bottom by normalizing t and using $q t$ as the neutral. Give bottom the empty stack and $L_i(t)$ for positive i the stack i followed by the stack of t. Preserve the actual expressions as well. In particular a bottom value acts on a normal argument by building a neutral, regardless of its stack.

To apply $L_i(t)$ to b, start at $v=b$ and repeat n times

$$v\longleftarrow L_{i-1}(v\,t).$$

This is exactly the β rule. The recursive call applies v to t. At first sight there is a problem. The next call can contain t all over again, and the number of copies can be large.

**Reset lemma.** On any two stacks, if the operator starts with i, the result has exactly the stack $i-1,i-2,\ldots,1$, empty for $i=1$. The stacks supplied as input need not be decreasing.

Use simultaneous induction on the sum of the weights of the two stacks, with each entry j costing $3^j$. A bottom operator only needs a readout of the operand. At a given weight prove the positive-operator case first, then readout, then the bottom-operator case.

1. The first call $b\,t$ has lost the entry i. If b has top j, it returns the descending stack below j by induction, of weight strictly below $3^j$. If b is bottom it returns bottom.
2. Thus the second recursive call uses the original t, a new top $i-1$ if positive, and at most the descending stack below j. Its weight is strictly smaller than the original. If $i=1$ the new value is bottom and its payload has already been read.
3. By induction this second call returns the descending stack below $i-1$ (or empty). Restoring the new top gives exactly the desired stack. Each later call has the weight of t plus at most $\sum_{r=1}^{i-1}3^r<3^i$. It preserves this same answer shape.

To read a positive stack, open its composition binder on a fresh variable. The positive-operator result just proved has smaller weight. Read it and restore the binder. Bare neutral and neutral-composition readouts are immediate. For $i=1$, the readout needed to construct $L_0$ is on the result of a strictly smaller call, whose weight has not increased. This finishes the simultaneous proof. The second copy is essential to the exact shape statement.

## Cost and the original source

The call tree has depth bounded by a constant times one plus the initial weight (the three phases at equal weight). Branching is at most $2n+O(1)$. Local costs are PR on the retained explicit data, including copying neutral commands. Thus a primitive recursive bound on initial weight and n gives a primitive recursive bound on sizes by an ordinary counted traversal. For varying multiplicities take the maximum through the initial height.

Read $X_n$ on fresh b and c. Its body is $L_{n-1}(c b)$ with a neutral payload. The initial weight is at most $3^n$. This proves the claim. It leaves the precise growth inside the primitive recursive class open. The finite tests implement the stack recurrence independently of the shape shortcut, checking both the weight and readout shape on small instances.

## Moving the clock across a binder

There is another source, **31.27**, with one fewer bit.

~~~text
λm.m (λa b.m (λc.a (c b)))
~~~

Call the levels of this second program $Z_i$, with $Z_0=q$. Put $L_i(t)=Z_i t$ this time. The composition binder is now *inside* the definition of the level. On b it executes
$$v\longleftarrow Z_{i-1}(v\,t)=L_{i-1}(v\,t)$$
n times, starting at b. The bottom is $q t$ instead of its n-fold composition. Both bottom actions have precisely the same empty-stack rule. To read $Z_n$, take fresh t and read $L_n(t)$. Thus the whole proof applies, including its primitive recursive ceiling. This sharpens the bound one would obtain by charging for arbitrary word operations at growing height.

[The recognizer](../contracts667.py) allows either placement. Each of the two m clocks in either source can independently be replaced by any positive number of nested applications of m. Nesting d times changes that repetition count to $n^d$ by the composition law, so the hypotheses are preserved. No assertion of equality between the two printed answers is needed.
