# 277. Four bits for a correct zero

Take full β-normalization without η on Church inputs $C_n=\lambda f x.f^{[n]}x$. A literal numeral $C_k$ contributes k to the [running numerical maximum](275-partial.md). All other outcomes leave it unchanged. Only the program is charged.

The most economical change to [the feedback ladder](160-feedback-ladder.md) is to let its seed tree be a single leaf. This saves four bits at every level.

```text
V t a = a t a a
H₀    = (λb.b b) V
H₁    = (λb.b (b b)) V
H₂    = (λb.b (b (b b))) V
```

| Level | Bits | Source | Eventually beats every strict program through |
|---|---:|---|---:|
| 0 | 29 | `01000110100000010101101101010` | 32 bits |
| 1 | 33 | `010001100110100000010101101101010` | 34 bits |
| 2 | 37 | `0100011001100110100000010101101101010` | 38 bits |

Here **strict** means numerical on every input. These comparisons use the [32-bit](31-leaders.md), [34-bit](39-diagonals.md) and [38-bit](84-ceiling38.md) results. In the new partial ordering even the 29-bit program has a [rival of the same size](280-exchange.md).

## One failure and an infinite family

For any fixed nonempty application tree Q on a use $V_Q\,t\,a=a\,t\,Q(a)\,a$. Thus $H_0=V_Q V_Q$ and $H_{k+1}=V_Q H_k$, sharing $V_Q$ in the source. With m leaves in Q the length is $25+4m+4k$. At zero let $Z=C_0$ and $I=\lambda z.z$. Then $V_Q\,t\,Z=Q(Z)Z$. The tree returns either Z or I since these are closed under application. The whole program therefore gives I when the tree gives Z, and Z when it gives I. The single leaf gives Z. At one every tree gives $C_1$ and so does every level, by direct β-conversion.

For $x\ge2$ write $q(x)$ for the tree index, starting at x and composing by $(a,b)\mapsto b^a$. Both the index and its argument grow strictly. For the base level freeze the input n. On arguments $y\ge n$ define

$$
h_0(y)=y^{q(n)},\qquad h_{i+1}(y)=y^{h_i^{[y]}(q(y))}.
$$

Then the numerical answers satisfy

$$
H_0(n)=h_n(n),\qquad H_{k+1}(n)=n^{H_k^{[n]}(q(n))}.
$$

Indeed $V_Q V_Q C_n=C_n V_Q Q(C_n) C_n$. Start with the map on numerals given by $Q(C_n)$. Applying $V_Q$ once to a map g constructs the map taking the numeral of index y through y applications of g from $q(y)$ and then using the resulting index as an exponent on y. The last operand reads the newly constructed map at n. The same update with the previous *program* as g gives the second equation. Both inductions use only finite iteration of total numerical maps. All rows increase with the argument, the level and the frozen input. Thus the tail answers are their own records.

## The exact scale of a level

In [the hierarchy of note 167](167-landmarks.md), for each fixed seed tree and level, eventually

$$ F_{\omega+k}(x)<H_k(x)<F_{\omega+k}^{[2]}(x). $$

The earlier proof used the zero-compatible seeds. Here are the details that remove the restriction. Write $Df(x)=f^{[x]}(x)$, so $D F_\alpha=F_{\alpha+1}$, $F_0(x)=x+1$, $F_\omega(x)=F_x(x)$. On a sufficiently late tail $x\le q(x)\le F_4(x)$. The upper bound follows by charging one $F_3$ step per tree application to a common bound for both operands and then using x such steps. In particular this holds for $q(x)=x$.

For $p\ge F_5$ increasing, if $g\le p^{[2]}$, the update $x^{g^{[x]}(q(x))}$ costs at most $2x+2$ calls to p from x. One reaches the seed and one covers the last power. Two calls of Dp pay for $x+p^{[x]}(x)>2x+2$ calls, so the new bound is strictly less than $(Dp)^{[2]}$. On the lower side the update strictly exceeds Dg for increasing g above the identity. Starting with $F_0<h_0<F_5^{[2]}$ on $y\ge n$ gives $F_i<h_i<F_{i+5}^{[2]}$. For $z=F_n(n)>n+6$ we therefore have

$$F_\omega(n)<h_n(n)<F_{n+5}^{[2]}(n)<F_{n+6}(z)\le F_z(z)=F_\omega^{[2]}(n).$$

Now iterate the same estimate without freezing n to obtain the displayed bounds for all feedback levels. In particular one higher level wins against every fixed seed tree at the previous level, since $F_{\omega+k+1}$ uses x calls to the preceding row. For equal levels compare the tree functions by [note 42](42-tree-clocks.md). An eventual strict advantage propagates through the seed and every update, and eventual equality propagates as equality. This proves the extended comparison algorithm.

At 29 bits the lower bound beats any primitive recursive record. At 33 and 37 bits compare the preceding strict champions with the upper bounds of [note 167](167-landmarks.md). Allowing the incorrect zero permits the **next** level at precisely the old winner's bit budget. [Note 282](282-ranks.md) compares all twenty choices of the four-leaf constructor with one t and three a at level one. [The 33-bit reset](278-reset.md) is stronger still and fails on infinitely many inputs.

## Replay

```sh
python3 feedback_ladder.py --partial
python3 feedback_ladder.py --partial 010001100110100000010101101101010 010001101000000101011011001101010
python3 -m unittest test_partial29.Partial.test_feedback
```

The flag accepts trees with either zero behavior. Omitting it retains the earlier strict convention. This is a comparator for the indicated syntax, with no numerical verdict on unsupported programs. The tests check sources, boundary β reductions and comparison dispatch. The inequalities are mathematical proofs.
