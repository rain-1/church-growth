# 288. Squaring a stack of appenders forces an old divergence

Consider the 33-bit program

```text
000101100001101000000101101110110
P m = m D (λa b.b m a)
D x = x x
```

With $M=C_4=\lambda f x.f^{[4]}x$ as input, **P has no weak head normal form**. Consequently the function is not total for full β-normalization either. No η steps or argument evaluations are part of the call-by-name head rule. This argument is specific to the input four. It puts no upper bound on the numerical answers at other inputs.

Write
$$W a b=b\,M\,a,\qquad Y_i=W^{[i]}W,\qquad p=4^4=256.$$

In particular $Y_0=W$ and $Y_1=W W$. Every positive level $Y_i$ is an appender sending b to $b\,M\,Y_{i-1}$, so to expose its head on an argument it must first expose the head of that argument.

[Note 211](211-gap.md) proved that $Y_h^{[r]}M$ has no weak head normal form for $h\ge4$ and $r\ge2$ with this same W and M. Its four-offset proof uses the constants of this particular input. We show that repeated squaring eventually demands one of these calls.

## A diagonal reveals the previous diagonal

Since $M M$ reduces to $C_p$, for $a,b\ge1$ we have

$$
Y_a Y_b = Y_b\,M\,Y_{a-1}
         = M\,M\,Y_{b-1}\,Y_{a-1}
         = Y_{b-1}^{[p]}Y_{a-1}.
$$

These equations are forward β reductions. Thus for $i\ge2$ the call $Y_i Y_i$ demands $Y_{i-1} Y_{i-1}$, since the remaining $p-1$ copies of $Y_{i-1}$ are strict. This stops one level above W itself. At the bottom

$$Y_1 Y_1=W^{[p]} W=Y_p.$$

A fresh stack of p levels has appeared where the old one ended. The very next enclosing $Y_1$ forces

$$
Y_1 Y_p = Y_{p-1}^{[p]}W.
$$

Its innermost application now gives

$$
Y_{p-1}W=W\,M\,Y_{p-2}
         =Y_{p-2}\,M\,M
         =Y_{p-3}^{[p]}M.
$$

Here $p-3=253$, so the theorem of note 211 applies. Each strict surrounding copy preserves head divergence. This proves it for $Y_2 Y_2$ and hence **every** $Y_i Y_i$ for $i\ge2$. The use of forward reductions away from the head is justified also by confluence. An abstraction reached from a closed source would have a common reduct with every reduct of that source, and reducing an abstraction cannot remove its outer lambda.

## Returning to the input

$D W=Y_1$ and $D^{[2]}W=Y_p$. Thus $D^{[3]} W$ is precisely the divergent diagonal $Y_p Y_p$. Each further D forces its operand, including the fourth square in $P M$. In fact any iteration count at least three gives the same conclusion for this fixed M inside W.

## Check

The following checks the source, the finite offset calculation inherited from note 211 and the numerical conditions in the descent. The unbounded demand argument is a hand proof.

```python
from blc import parse
from blocks_bound import named
from finish41b import strip

bits = "000101100001101000000101101110110"
assert parse(bits) == named(r"\m.m D (\a\b.b m a)")
p = 4**4
assert strip(p - 1) == 12
assert p - 3 >= 4 and p >= 2
```

For the auxiliary induction and the parity of the forced returns run `python3 -m unittest test_finish41b`. Divergence at four suffices to exclude this program as a total competitor. It would be premature to exclude it from the unrestricted record race on that basis.
