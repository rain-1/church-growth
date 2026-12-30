# 612. A four-bit probe reveals an iterated self-power

Two total programs have radically different scores. Supply $C_n=\lambda f x.f^{[n]}x$ at no cost and use full normal-order β reduction including under binders, without η. Only a literal $C_k$ earns k. Compare the largest index earned on inputs zero through N, starting at $-1$.

~~~text
37.17240026   0001011000011000010101100011101101010
41.211733322  00010101100001100001010110001110110101010

P = λm.m (λa.a (λb.b (λc.a) a b)) m
Q = λm.m (λa.a (λb.b (λc.a) a b)) m m
~~~

P earns zero at zero and **never scores again**. Q gives the identity at zero. For every $n\ge1$ it gives exactly

$$Q\,C_n=C_{n^{p_n}},\qquad p_0=n,\qquad p_{i+1}=p_i^{p_i}.$$

At two this is $2^{256}$. The 37-bit calculation has already done the work of constructing the operator. Four bits for application and the bound variable let us ask it a numerical question.

## Build the answers before proving reachability

Write $K a b=a$ and $[f]_r=\lambda x.f^{[r]}x$. For $M=C_s$, $s\ge1$, take $p_0=s$ with the recurrence above. Put

$$V_0=M,\qquad O_i b=b(K V_i)V_i b,\qquad V_{i+1}=[O_i]_{p_i}.$$

This defines every stage by finite syntax. For $i>0$ the normal form of $V_i$ has exactly one initial binder. Indeed applying $O_j$ to a fresh variable produces a variable head with normalizing operands, and repeating that operation preserves this property. Induction on j handles the embedded $V_j$. In particular no positive stage can itself be a Church numeral.

The original update sends $V_i$ to $V_i O_i$. Why should this be $[O_i]_{p_i}$? The answer is a collection of constant functions, one for **each** stage.

1. Say an operator g is protected to level j when $g(K V_k)=K V_k$ for every $k<j$. Equalities mean β convertibility. Every positive composition power of g inherits its protection.
2. **If g is protected to j, then $V_j g=[g]_{p_j}$.** The numeral gives the base case. At level $j+1$, $O_j g=g(K V_j)V_j g=V_j g=[g]_{p_j}$. That power is still protected to $j+1$. Repeat $p_j$ times. Composition powers multiply their indices, giving $p_j^{p_j}$.
3. **Every $V_i$ and $O_i$ fixes every guard, including those from later stages.** Induct on i. Positive numerals fix all constant functions. If $V_i$ fixes all guards, part 2 already applies to $V_j V_i$ for arbitrary j. Thus
   $$O_i(K V_j)=V_j V_i(K V_j)=[V_i]_{p_j}(K V_j)=K V_j.$$
   A positive power gives the claim for $V_{i+1}$.

There is no induction on future reachability here. The finite expressions in part 2 were defined independently. Applying part 2 to $O_i$ now proves the desired update. Applying it instead to $C_t$, $t\ge1$, gives $V_i C_t=[C_t]_{p_i}=C_{t^{p_i}}$ by ordinary multiplication of Church iterates. This proves both formulas. At zero the two bodies reduce directly to $C_0$ and $C_0 C_0$.

## How much of the syntax matters?

Replace the middle $V_i$ in $b(K V_i)V_i b$ by **any application tree U of the current stage and the original positive input**. The protected calculation in part 2 erases U. In part 3 we need $V_j U(K V_j)=K V_j$. To see this, each leaf fixes every guard and sends every operator fixing all guards to a fixed positive composition power of itself (the operator supplied). The latter property is closed under application of two such leaves or trees. If A takes powers with index a and B with index b, then $A B=[B]_a$ fixes every guard and takes powers with index $b^a$. Hence U qualifies. The same induction proves normalization of each cargo tree since it reduces to a composition power of its rightmost leaf, whose iterated action on a variable normalizes for these leaves (for a numeral, a power is again a numeral).

The [test](../guard612.py) accepts independent pure application trees of the input as seed and as numerical probes, and a product of such trees as clock. The resulting indices are primitive recursive in n by the explicit recurrence. Thus all these records fall below $F_\omega$ eventually. We only need positive inputs for this extension.

For Q itself the score increases with n. In [our convention](167-landmarks.md), $F_2(x)=x2^x$. For $x\ge4$, $F_2(x)<x^x<F_2^{[2]}(x)$. Hence $F_3(n)<p_n<n^{p_n}\le p_n^{p_n}<F_2^{[2n+2]}(n)<F_4(n)$ eventually. Even the exposed function stays far below the [37-bit leaders](614-frontier.md).

## Replay

Run **python3 -B guard612.py**. It checks both source ranks, the zero and one cases, a 16-valued intermediate probe and the entire normal form of P at two against the independently built second stage. The large readout is evaluated by arithmetic. The general identities are handwritten.
