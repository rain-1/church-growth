# 551. A 90-bit enumerator that reads its arguments as data

[Fold and selector proof](552-fold.md) · [Address compiler](../wire551.py) · [Independent replay](../test_wire551.py) · [How often does an arbitrary program recur?](554-density.md)

We shortened the [93-bit program](531-enumerator.md) by replacing $\lambda a b.b\,x$ with $\lambda a.a\,x$. This destroyed its instruction for building K. Recovering K solved the universality problem, but the first compiler took **79,033,495 binary digits** to address the identity. A second idea brought that down to **210,444** for the very same source.

~~~text
U = λn.n (λg t x.g (g t (x S K)) (λa.a x)) I n n

I = λx.x
S = λf g x.f x (g x)
K = λx y.x

000101010110000000010111100101111011001011000000001011110100111010000011000011011000101010
~~~

Expand S, K and I literally. Supply one Church numeral $C_n=\lambda f x.f^{[n]}x$ for free. Use full normal-order β reduction without η. Only a literal numeral $C_j$ earns score $j$. For any closed target P we can compute an input n such that $U C_n=_\beta P$. This includes unsolvable P. The running maximum of scores through N, starting at $-1$, eventually exceeds every total computable function and has the Turing degree of the halting problem, by the argument in [552](552-fold.md#records-and-checks). The program itself is partial.

**The stronger compiler guarantee.** Write b for a prefix SK tree for P, using A for application. Let p be any nonempty binary prefix starting with one. Put
$$
L(b,p)=210296+35\,\#A(b)+28\,\#K(b)+12\,\#S(b)+2\,\#0(p)+4\,\#1(p).
$$
For **every** $k\ge L(b,p)+6$ we can prescribe exactly k digits and prefix p for the binary expansion of n. The estimate is in the SK size of the target. Bracket abstraction of a general BLC input can enlarge it.

## Where the data comes from

The [selector lemma](552-fold.md#the-fold-still-chooses-a-program) states that when $n\equiv4\bmod5$ and $n\ge9$, the leaf at position $m=n+2$ receives exactly $2^n-n-2$ unwanted arguments. Its path is m in binary with leading zeros to length n. Each zero acts on the current value x by $x\,S\,K$, each one by $\lambda a.a\,x$. We will write words for those operations, concatenated in time order.

Three capabilities from [552](552-fold.md#rediscovering-k) suffice. The reset `111010100` gives I on any x. For an SK tree a the word $E(a)$, replacing its letters using the following table, takes x to $x\,a^*$ where $a^*$ is the term it denotes.

| Letter | Path word in E | Action |
|---|---|---|
| A | `1110111101100110111011000011101100` | $\lambda u v.x(u v)$ |
| K | `1101111011001101110110000` | $x\,K$ |
| S | `1101100` | $x\,S$ |

The third capability is implicit in the definition of zero. It sends **two arguments at once**. If the recipient knows to expect a message, the pair of arguments can stand for a letter. We can skip building the SK tree for a quoted letter.

| Data sent | Path word | Arguments received in order |
|---|---|---|
| A | `0` | $S,K$ |
| K | `100` | $S,(K S),K$ |
| S | `10100` | $S,(K S),(K S),K$ |
| End of field | `1100` | $K,S$ |

Indeed `10` acts by $\lambda z.x\,z\,(K z)$. Repeat this j times and append `0`. The result is x applied to S, j copies of $(K S)$, and K. For `1100` the initial one changes x to $\lambda a.a\,x$, so `100` gives $S\,x\,(K S)\,K=x\,K\,S$. Each argument identity holds on a free x. Write $W(w)$ for sending the letters of w followed by the end marker.

## A receiver inside the lambda calculus

Use K for true and $Z=C_0$ for false. These tests are only used on the indicated inputs.

~~~text
isS  t = t K K Z I (K K) Z            on S, K
isKS t = t (λu v.Z) (λu v.K) I I      on (K S), K
~~~

Substitution gives K on the first input in each row and Z on the second. At the start of a letter, K ends the field and the receiver discards S. After S it counts copies of $(K S)$ up to two, consuming the terminal K in each case.

Accumulate a string in a fold $l$. Start with $\lambda a k s x.x$. For a letter with action d chosen from a, k, s, replace l by $\lambda a k s x.d(l\,a\,k\,s\,x)$. Thus the action of the latest letter is performed last. The receiver takes a continuation c to which it supplies the final fold. In [the implementation](../wire551.py) the loop is `r r l c` with the next token as its next argument. It repeats with the extended l only upon consuming a letter. Induction on the remaining letters proves that it hands the right fold value to c and leaves all later arguments in place. In particular the end marker calls c without entering the loop again.

To read several fields, if r reads one and t reads the rest, use $\lambda c.r\,(\lambda l.t\,(c\,l))$. Iterating this extension three times from the one-field reader gives a four-field reader. Branches are selected lazily, so no recursive call in an unused branch is required.

## Why the address can contain itself

Use the following digits for m. In a data field for p write A for zero and K for one, denoting this string by $\widehat p$. The string d is padding.

~~~text
p   RESET   E(a)   W(p̂)   W(a)   W(b)   W(d)   E(b)
~~~

First design a fixed closed receiver T. It reads four strings and thereby has every piece of information needed to rebuild m. Fold $\widehat p$ from zero by appending bits with $v\mapsto2v+i$, append the constant reset, then fold a with the three E actions. Fold the four strings again with the short data actions, appending an end marker each time. Finally fold b with the E actions. All the action words used here are constants.

T then returns
$$
\big(m\ \mathrm{pred}\ ((\mathrm{pred}(\mathrm{pred}\ m))\ \mathrm{double}\ C_1)\big)\ K.
$$
This iterates K exactly $2^{m-2}-m$ times on the next argument. **Now** let a be the SK tree of T, which was constructed without knowing a. The selected path resets the arbitrary prefix to I, supplies T, sends the four fields and pushes P with the final $E(b)$. Consequently the leaf is $K^{[2^n-n-2]}P$, precisely enough to erase its unwanted arguments. No property of P was used. The construction works even for $\Omega=(\lambda x.x x)(\lambda x.x x)$.

## Every length and every prefix

The compiled T has 7,611 SK nodes. Its E word costs 191,364 digits and its data costs 18,907 before the end marker. Add nine for the reset and sixteen for four end markers to get 210,296. A target letter costs its E word plus its data word. Each prefix digit costs itself plus its repeated data. These are exactly the terms of $L(b,p)$.

Reserve six digits at the end of the padding data. Fill any earlier space with A. The six remaining digits have representatives for every residue.

| d suffix | digits | modulo five |
|---|---|---:|
| AAAAAA | `000000` | 0 |
| AKAA | `010000` | 1 |
| KAAA | `100000` | 2 |
| AAKA | `001000` | 3 |
| AAAK | `000100` | 4 |

The remaining suffix after these digits is fixed. Appending it permutes residues because its multiplier is a power of two. Hence we can make $m\equiv1\bmod5$. Set $n=m-2$. The reset starts with ones, so the subtraction preserves p and the length. The address is easily large enough for the selector lemma.

## A window for the executable compiler

For a fixed target let $C=210302+35\,\#A(b)+28\,\#K(b)+12\,\#S(b)$. At length k we can prescribe the first $s_k=\lfloor(k-C)/4\rfloor$ bits whenever $k\ge C+4$. In particular, if N has k such digits, take the next complete block of numbers sharing a prefix of this length. At a power of two use the first block at the new length, with its corresponding prefix length. Each block contains a compiled address. Its distance from N is at most $3\cdot 2^{k-s_k}=O_b(N^{3/4})$, since the new block is at most twice as wide as the old one. The constant depends heavily on the target. [554](554-density.md) improves the exponent to $13/24$ by changing the receiver.

## Reproduce

~~~sh
python3 -B wire551.py --blc 0010
python3 -B wire551.py --sk AASKK --prefix 101101 --length 211000
python3 -B -m unittest -v test_wire551 test_fold552
~~~

[Saved transcript](551-replay.txt). The identity uses the tree AASKK. Its default address has SHA-256 `5c9e8ee3f65171490a50ac5be8461b14285e8400269c91ec327a718d92cbc42f` on ASCII digits without a newline. Add `--output address.txt` to save an address.

The replay splits the emitted digits back into actual SK trees and arguments, reduces the receiver with graph sharing, and compares every reconstructed digit of m for the identity and Ω. It treats the bit constructors, final arithmetic and target as symbols. Separate checks cover open β identities, small selectors and small arithmetic. The enormous unary input and fold are never materialized. These are mathematical proofs and finite regression checks. Global minimality and historical priority are open.
