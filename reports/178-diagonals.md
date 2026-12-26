# Three diagonal programs and a constant argument

These are three 41-bit ranks in the [original frontier](../results/41/frontier.csv). Use full β-normalization without η and write $M=C_n$, $I x=x$, $Z=C_0$, $K a b=a$ and $D a=a\,a$. The only divergence claim below is stronger than failure of full normalization. It is divergence at weak head under call by name.

| Rank | Source | Exact result |
|---:|---|---|
| 221789483 | `01000110100000010101011101011000110000010` | $C_n$ for odd n, $C_0$ for even n |
| 221834218 | `01000110100000010101100111000111001101010` | Diverges for every $n\ge2$ |
| 221838418 | `01000110100000010101011010011100011101010` | $C_0$ at zero, a primitive recursive self-power sequence thereafter |

## One column with two states

For the first program take $F a b=a\,b\,a\,(K b)\,Z$. The answer is $D F M$. Set $X_0=M$, $X_{i+1}=F X_i$, $P_j=K^j F$ and $W=K Z$. Two expansions give

$$D F M=X_n P_1 Z (K M) Z.$$

At zero this is $Z P_1 Z (K Z) Z=Z$. Suppose $n\ge1$. Positive iteration of a constant function preserves it. Therefore

$$X_1 P_1=F P_2 Z=F W Z=Z.$$

To advance the column, $(X_{i+1} P_1)=(X_i P_1) X_i P_2 Z$. The state Z gives $P_2 Z=P_1$. Conversely $P_1$ gives $F P_2 Z=Z$. The two-state orbit is independent of every other property of $X_i$.

For odd n, $Z Z(K M)Z=M$. For even positive n,

$$P_1 Z(K M) Z=F(K M)Z=M(K M) W Z=M Z=Z.$$

The running maximum is the largest odd index so far, starting at zero. Replacing the final Z of F by I gives the [six-column identity](171-races.md). The shorter proof here owes its existence to an extra binder.

## A demanded copy of the starting problem

Now put $G a b=b\,(a(K a))\,(b b)\,b$. The fundamental point is that $G a$ must demand its operand at weak head, whatever a is. For any positive numeral $N=C_v$, write $X=G N$ and $L=X(K X)$. Then

$$L\ \longrightarrow^+\ X X (K X)
\ \longrightarrow^*\ X(K N)(X X)X(K X)
\ \longrightarrow^*\ N X (K X)
\ \longrightarrow^*\ X^{[v]}(K X).$$

Here $N(K N)=K N$ and $X(K N)=N N(K N)=K N$ by forward β reduction. Brackets mean iterations. At least one contraction at the start is a genuine call-by-name head step.

Suppose L had finite weak-head cost. The first head step decreases this cost, and arbitrary further β contractions cannot increase it by [the head-cost lemma](115-spine.md). Yet the final expression is L with $v-1$ additional copies of X around it. Each such X demands its argument, so the cost cannot be smaller than the cost of L. This proves weak-head divergence for all $v\ge1$.

Write $L_a=a(K a)$. The implication $L_a\uparrow\Rightarrow L_{G a}\uparrow$ follows by expanding $L_{G a}$ first to $(G a)(G a)(K(G a))$ and then to $(G a)L_a$ with trailing arguments. The last call demands $L_a$. This argument uses only forward contractions, so finite head cost would persist throughout. Thus $G^{[v]} N$ on a positive numeral diverges for every $v\ge2$, since the numeral iterates an already divergent $L_a$ at least once.

Finally $U=G(K G)$ acts by $U b=b\,G\,(b b)\,b$. For any numeral $b=C_v$ with $v\ge2$ the call $U b$ diverges by the preceding result with $N=b b$. Also U demands its argument. Therefore $D G M=M U (M M) M$ diverges for $n\ge2$.

## The other side of a self-pair

Finally take $H a b=b\,b\,(a(K a))\,b\,b$. Again consider $X_0=Y$ a positive numeral and $X_{i+1}=H X_i$. The key observation holds for **all pairs of indices**,

$$X_i (K X_j)=K X_j.$$

Prove this by maximum index h, then by the sum of indices at that maximum. At $i=0$ it is positive iteration of a constant. For $i>0$ the diagonal at $i-1$ is available from the smaller maximum. Therefore

$$
\begin{aligned}
X_i(K X_j)
&=X_j(K X_{i-1})(K X_j)(K X_j)\\
&=(K X_{i-1})(K X_j)(K X_j)\\
&=X_{i-1}(K X_j)=K X_j.
\end{aligned}
$$

The two off-diagonal uses have smaller sum. Consequently $X_i Y=Y Y$ for all i. Indeed for $i>0$, $X_i Y=(Y Y)(K X_{i-1})Y Y=X_{i-1} Y$.

Now $V=H(K H)$ acts by $V b=b\,b\,H\,b\,b$. For $b=Y$ positive the application $Y Y$ is a positive numeral and its iteration of H from Y gives the tower just analyzed. Hence $V Y=Y Y$. The original program on positive input is

$$D H M=M M V M M.$$

Set $u_0=n$, $u_{i+1}=u_i^{u_i}$. It follows that the result has index $n^{u_{n^n}}$. This is primitive recursive. At zero $V Z=H Z Z=I$ and $D H Z=V Z Z=Z$.

## Replay and limits

The following checks identify the sources, exercise the alternating law and small instances of the joint observation before the very large outer iteration. They are separate from the proofs above.

```python
from blocks_bound import named
from blc import encode
from ranges import rank
from ait_replay import output
from atlas import numeral
from symbolic import I
f = named(r"D (\a\b.a b a (\c.b) Z)")
g = named(r"D (\a\b.b (a (\c.a)) (b b) b)")
h = named(r"D (\a\b.b b (a (\c.a)) b b)")
assert [rank(encode(u)) for u in (f, g, h)] == [221789483, 221834218, 221838418]
assert [output(h, n) for n in (0, 1)] == [0, 1]
for n in range(5):
    assert output(f, n) == (n if n % 2 else 0)
Y = numeral(2)
ys = [Y]
for i in range(4):
    ys.append((h[1], ys[-1]))
for x in ys:
    assert output(x, 2) == 4
    for y in ys:
        # Observe both constants by applying I and two.
        assert output(((x, (y,)), I), 2) == 4
```

The induction on ordered pairs and the weak-head decrease are mathematical arguments. The two positive laws immediately exclude these sources from the hyper-Ackermann race.
