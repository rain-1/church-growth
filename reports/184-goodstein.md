# Exactly how many Goodstein steps does the tower diagonal count?

Use the fundamental sequences of [note 175](175-towers.md), extending the tower convention by $\tau_0=1$, $\tau_{i+1}=\omega^{\tau_i}$. Write $E(n)=F_{\tau_n}(n)$ with **x** iterations at a successor evaluated at x. This is the $\varepsilon_0$ diagonal with $\varepsilon_0[n]=\tau_n$. Shifting the tower-height convention shifts the answer.

For base $b\ge2$ write $t_0(b)=1$, $t_{i+1}(b)=b^{t_i(b)}$. Let $\ell_b(m)$ count the number of ordinary hereditary Goodstein steps to zero, starting at m in base b. Each step raises the base by one throughout the hereditary representation, then subtracts one. Count the subtractions. Zero has length zero.

**Exact matching formula.** For $n\ge3$,

$$
\boxed{E(n)=n+\ell_{n-1}\big(t_{n+1}(n-1)\big).}
$$

There is also a base-two comparison using only two nonzero binary digits. With $t_i=t_i(2)$ and $n\ge4$,

$$
\ell_2(t_{n+1})+3
< E(n)
< \ell_2(t_{n+1}+t_n)+3.
$$

This also settles the indexing question in [the optimized Goodstein fold](163-goodstein.md). The numerical index of Tromp's repaired fold on j is **exactly $\ell_2(j)+1$**. The unrepaired version has the same result at positive inputs and returns I at zero.

## One subtraction as a sequence of ordinal steps

Write $B_b(m)$ for the Cantor normal form obtained by replacing b by $\omega$ in the hereditary base-b expansion of m. Use repeated summands for coefficients. Both increasing the base and replacing it by $\omega$ preserve strict order. Indeed, compare the highest differing digit, recursively using order preservation on the smaller exponents. The unchanged digits are still below the new base and the exponents keep their order. Thus if v results from changing b to $c=b+1$ without the subtraction, then $B_c(v)=B_b(m)$.

Let $P_c(\alpha)$, for $\alpha>0$, follow the fundamental sequences at index c until it finds a successor, then remove that one successor. The limits use the last Cantor summand, with

$$
(\gamma+\omega^{\delta+1})[c]=\gamma+\omega^\delta c,\qquad
(\gamma+\omega^\lambda)[c]=\gamma+\omega^{\lambda[c]}
$$

for a nonzero limit exponent $\lambda$. The process is finite by ordinal descent. The exact borrowing identity is

$$P_c(B_c(v))=B_c(v-1)\qquad(v>0).$$

To prove it, isolate the last copy of $c^j$ in v. Earlier copies and higher digits are untouched. For $j=0$ we just remove a successor. For $j>0$, the exponent $B_c(j)$ follows the same limit steps until it is $B_c(j-1)+1$ by induction on the smaller argument j. At that moment the next branch of the outer power produces c copies of $\omega^{B_c(j-1)}$. Leave $c-1$ copies untouched. On the last copy the induction hypothesis for $c^{j-1}<v$ gives $B_c(c^{j-1}-1)$. This is precisely the borrow that replaces $c^j$ by $c^j-1$. The argument is a strong induction on v.

Define the Hardy functions by $H_0(x)=x$, $H_{\alpha+1}(x)=H_\alpha(x+1)$ and $H_\lambda(x)=H_{\lambda[x]}(x)$. All the branches in one subtraction leave x fixed until the final successor. Hence for $m>0$,

$$
H_{B_b(m)}(b+1)=H_{B_{b+1}(v-1)}(b+2).
$$

The ordinal decreases strictly at every subtraction, proving termination. Following the invariant to zero gives

$$\boxed{\ell_b(m)=H_{B_b(m)}(b+1)-(b+1).}$$

The binary trees of note 163 use exactly these fundamental sequences. The companion fold there returns $H_{B_2(j)}(3)$ and the original numerical index is two less. This accounts for the shift by one. For example the first four lengths are $0,1,3,5$, so the repaired fold returns indices $1,2,4,6$.

## Reading the tower

When concatenating the Cantor summands of $\alpha,\beta$ keeps their order, $H_{\alpha+\beta}(x)=H_\alpha(H_\beta(x))$ by induction on $\beta$. In particular

$$H_{\omega^\gamma}(x)=F_\gamma(x).$$

The zero exponent gives successor, a successor exponent gives x repetitions by the concatenation law, and a limit exponent takes the same branch as F. Since $B_b(t_{n+1}(b))=\tau_{n+1}=\omega^{\tau_n}$, we obtain

$$
\ell_b(t_{n+1}(b))+b+1=F_{\tau_n}(b+1).
$$

Choosing $b=n-1$ proves the matching formula. At $b=2$, the input 4 already has length $F_\omega(3)-3$. For example, $F_2(x)=x2^x$ gives $F_\omega(3)=F_2^{[3]}(3)=3\cdot2^{402653211}$.

For the other binary input the same identities give

$$
\ell_2(t_{n+1}+t_n)+3
=F_{\tau_n}(F_{\tau_{n-1}}(3)).
$$

By [the iteration argument](175-towers.md), successive tower rows at 3 increase strictly. They start at $F_{\tau_0}(3)=6$. Hence $F_{\tau_{n-1}}(3)>n$ for $n\ge1$. Strict numerical increase on this tail proves the binary comparison. The input recodings are primitive recursive.

At input three the matching formula becomes especially concrete. The [117-bit program](182-epsilon.md) has output index $3+\ell_2(65536)$ because $t_4(2)=2^{2^{2^2}}=65536$. This is an equality about the index of the output, independent of how many β contractions an evaluator uses.

## The first binary starting value to reach the diagonal

For $n\ge4$ even the offset from a power tower has a simple description. Define $a(n)=\min\{r:\ell_2(r)+3\ge n\}$. Then

$$
\min\{j:\ell_2(j)+3\ge E(n)\}=t_{n+1}+a(n).
$$

Indeed, for $0\le r<t_{n+1}$ the leading binary digit is separate from all the digits of r. Concatenation gives

$$
\ell_2(t_{n+1}+r)+3=F_{\tau_n}(\ell_2(r)+3).
$$

The row on the right is strictly increasing on arguments at least three. The first such r that reaches the target is therefore $a(n)$, which is at most $t_n$ by the preceding bound. Smaller j below the whole block also fail by monotonicity of the length, proved below.

This offset stays **exactly four** throughout $9\le n\le 3\cdot 2^{402653211}$. The shifted lengths at three and four are respectively eight and $F_\omega(3)$. This enormous plateau occurs in the inverse length function even as the leading tower gains one layer on every input.

## A direct 148-bit implementation of the exact diagonal

Here is an independent derivation via an ordinal tree. The [unfinished application](182-epsilon.md) implements the same function in 117 bits. Apply the Church operator to $C_n$ for every $n\ge0$. Require full β-normalization with literal Church output, without η. No list of hereditary numerals is needed when only the powers forming the tower are requested.

```text
W a s l = a (λp z.l (λi.i p z)) (λq z.l (λi.q i z)) s
One s l = s
D f x   = x f x
L g x   = g x x
S m f x = f (m f x)
P n     = n W One D L S n

0001010101010110000000010101111000000111100001011011101100000011110000101111010110110000011000000101101101000000101110101000000001110010111101101010
```

Expand each definition in place. The tree fold uses handlers s and l, followed by a zero case z. One selects s so that `One s l z` gives `s z` by β. W implements exponentiation by $\omega$ on these trees by [the function-carrier argument](163-goodstein.md). Consequently `n W One` builds the tree for $\tau_n$.

This time fold that tree into numerical routines, starting from successor S. At a successor the handler D on a routine f produces $x\mapsto f^{[x]}(x)$. At a limit the handler L on a branch family g produces $x\mapsto g(x)(x)$. Formally relate a closed term f to a numerical function h if $f C_k$ is β-convertible to $C_{h(k)}$ for every k. Each of D and L preserves the required relation, with L testing its family at literal indices only. Induction on the tree gives a realizer of $F_{\tau_n}$. The final argument therefore gives exactly $C_{E(n)}$. At n zero $F_1(0)=0$ and at one $F_\omega(1)=2$. The size is an upper bound on the shortest exact implementation.

## What this implies about proof difficulty

The binary length $\ell_2$ increases strictly with its input. Comparing two paths, a larger positive starting value remains strictly larger at every simultaneous step by strict order preservation of rebasing. It therefore takes at least one further step after the smaller path stops.

In particular any function eventually at least $E(n-d)$ for a fixed nonnegative d eventually exceeds $\ell_2(n)$. Indeed $t_{n-d+1}\ge n$ eventually, so use the lower binary comparison and monotonicity of the **length**. This argument assumes no unrestricted pointwise monotonicity in ordinals.

A standard result from outside this notebook is needed here. The proof-theoretic classification of the provably recursive functions of Peano arithmetic and Cichoń's reduction imply that the binary Goodstein length function is outside that class, even extensionally. See [Stanford Encyclopedia of Philosophy, Appendix E, definition E.2 and the discussion of Cichoń's proof](https://plato.stanford.edu/entries/proof-theory/appendix-e.html). See also [A Walk with Goodstein, sections 7.1 and 7.3](https://www.cambridge.org/core/journals/bulletin-of-symbolic-logic/article/walk-with-goodstein/FA21BEB7DF1B04340FBD0E962A7327B4) for a related Hardy domination argument using a different convention for limit steps. The exact offsets above come from our explicit conventions.

Consequently, for the displayed P, **PA cannot prove that every Church input admits a finite β-reduction to a full normal form**, with the usual primitive recursive coding of finite traces. This holds even if the statement omits all mention of numerical shape or Goodstein. Otherwise search for such a trace by increasing code, read out the index if the result is a numeral and return zero otherwise. This procedure would be provably total in PA. By confluence it computes E in the standard natural numbers. Using that result as a bound, simulate at most that many Goodstein steps, returning a default on exhaustion and patching finitely many small inputs. PA proves totality of this bounded procedure by elementary closure under primitive recursive operations. Externally we have proved it computes $\ell_2$ exactly. The contradiction does not require PA to prove the correctness of that last simulation. The same argument applies to any strict Church program whose index *pointwise* eventually dominates $\ell_2$, or whose running maximum does, by taking a finite maximum of the readouts.

Each fixed input still has a finite trace verifiable in PA. This is a distinction between an individual halting proof and one universal statement. It supplies no independence conclusion for the corresponding weak-head assertion.

## Replay

[The bounded simulator](../goodstein.py) compares hereditary rebasing with the ordinal predecessor after every subtraction. `python3 goodstein.py 3` returns 5. Run `python3 -m unittest test_epsilon.Goodstein` to check 480 borrows, the small lengths, the ordinal towers, overflow and the 148-bit source. A timeout gives no verdict.

For a shorter independent check run the following from the repository root. The test checks the bit count, two boundary outputs, and the borrowing identity at 90 base-and-value pairs. A tuple represents the exponents of the Cantor summands, with repeated entries for coefficients. The uniform results above are mathematical proofs.

```python
from blocks_bound import named
from blc import encode
from ait_replay import output
p = named(r"\n.n (\a\s\l.a (\p\z.l (\i.i p z)) (\q\z.l (\i.q i z)) s) (\s\l.s) (\f\x.x f x) (\g\x.g x x) (\m\f\x.f (m f x)) n")
assert len(encode(p)) == 148
assert [output(p,n) for n in range(2)] == [0,2]


def tree(m,b):
    if not m:
        return ()
    digits = []
    j = 0
    while m:
        m,r = divmod(m,b)
        digits.extend([tree(j,b)] * r)
        j += 1
    return tuple(reversed(digits))

def read(t,c):
    return sum(c ** read(i,c) for i in t)

def branch(t,c):
    e = t[-1]
    if not e[-1]:
        return t[:-1] + (e[:-1],) * c
    return t[:-1] + (branch(e,c),)

def pred(t,c):
    while t[-1]:
        t = branch(t,c)
    return t[:-1]

for b in range(2,8):
    for m in range(1,16):
        t = tree(m,b)
        c = b+1
        new = read(t,c)
        assert tree(new,c) == t
        assert pred(t,c) == tree(new-1,c)
```
