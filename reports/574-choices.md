# 574. The seven exclusions and the cost of returning a program

[Combined ledger](../results/choice574/decisions.csv) · [Run the new methods](../choice574.py) · [Tests](../test_choice574.py) · [Replay](574-replay.txt)

**No closed binary lambda term through 41 bits enumerates all closed lambda terms from one Church numeral.** The shortest possible source now lies in **[42,90]**. The seven hardest cases give five exact normalization domains and two exclusions that need no decision about termination on large inputs.

At the other end of the search a [75-bit source](573-vertex.md) builds a tree with the right program at a fixed, input-determined position. We know how to read that position from outside. We still need a small way to make it control the result.

## The question

Use untyped lambda calculus with β conversion alone. Let $C_n=\lambda f x.f^{[n]}x$, including zero. Charge the BLC length of the closed source U and ask whether
$$
\forall P\text{ closed}\quad\exists n\ge0\qquad U\,C_n=_\beta P.
$$
This includes P without a weak head. We do not require a computable map back from P to n for the lower bound. The [90-bit upper bound](552-fold.md) actually gives such a map.

A weak-head computation stops at the first exposed lambda. Full normalization uses normal order under lambdas too. A program with finitely many normalizable outputs misses some normal forms by confluence. One that always returns a lambda misses $\Omega=(\lambda x.x\,x)(\lambda x.x\,x)$. A third way to exclude enumeration is to give a single β class the source cannot hit.

## Every remaining source at 41

Ranks are zero-based in the [original closed-source order](561-census.md). All seven sources have the form $(\lambda x.x\,x)\,X$. The [input list](../results/choice565/remaining.csv) gives the bits and the [previous report](565-observe.md#the-remaining-seven) gives each X in named syntax.

| Rank | Inputs with a full normal form | Why enumeration fails |
|---:|---|---|
| 221744015 | Open in general | Misses both [self-application](572-zero.md) and [reverse application](568-tail.md) |
| 221787136 | 0–2 | [A wrapper sends the computation back to itself](569-middle.md) |
| 221787137 | All | [Four cases modulo four](569-middle.md), with one output size growing linearly |
| 221793017 | 0–4 | [Delayed return](569-middle.md#the-delayed-return-at-rank-221793017) after a last output of about $2.54433 \times 10^{2649}$ bits |
| 221808117 | 0–1 | [Immediate return](569-middle.md) from the second iterate |
| 221828044 | 0–1 | [Two counters](571-counters.md) rebuild their own initial call |
| 221828067 | Open in general | Misses [every $\lambda z_1\cdots z_k.z_i\,z_j$ with $i\ne j$ and $j<k$](568-tail.md) |

For each finite domain in the table all later inputs **diverge at weak head**. At the two open domains we know that enumeration is impossible. We make no inference here about a computable ceiling on their numerical scores. The separate interval for a running numerical record eventually beating every total computable function remains [35](302-census.md)–[90](552-fold.md).

## Which arguments are reusable?

The [last-operand proof](572-zero.md) asks where the remaining argument of a proposed result $z\,z$ was pushed. At rank 221744015 one possible origin is m in $b\,(\lambda u.a)\,m$. But to reach that call the machine already had to obtain a lambda from this very m. A lambda cannot convert to the fresh atom z.

With [two distinct probes](568-tail.md) the test survives arbitrarily many immediate transfers of the bottom entry. In a proposed result $y\,x$, a suspended x could not have been demanded as the operator. That would have stopped the machine at x. This lets us replay an earlier call with a different value and exclude even the suspended inner calls inside an arbitrarily large Church numeral.

| Test, applied independently | Of the original 131 at 40 | Of the original 370 at 41 | Of the final seven |
|---|---:|---:|---:|
| Single-probe last operand | 6 | 16 | 2 |
| Two-probe transfer | 50 | 86 | 4 |
| Exact-domain recognizers | 0 | 5 | 5 |

These counts overlap. A syntax test and a detailed dynamical proof both cover ranks 221793017 and 221828044. That is a useful distinction in proof difficulty. At 221828044 a few local checks suffice to rule out one result. Explaining *all* its weak-head outcomes took a stack calculation, two counters and a separate boundary argument at two. The domain recognizers currently match the proved operator shapes, including their first self-application expansion. The two probe procedures accept arbitrary closed BLC sources.

## The census and its limits

We reran the [C++ sieve](../enumerate561.cpp) and compared both the counts and the intermediate frontier byte for byte with the original archive. The [previous Python tests](../test_observe565.py) replay the [501 decisions](../results/choice565/decisions.csv), including the seven marked open. The new pass starts with the literal sources, checks their ranks and evaluates the new methods independently. For a single proof column it keeps earlier decisions, then prefers an exact domain when available.

| BLC size | Closed sources | After C++ sieve | After 561 | After 565 | After this round |
|---|---:|---:|---:|---:|---:|
| Through 39 | 152,937,208 | 106 | 0 | 0 | 0 |
| 40 | 130,880,047 | 481 | 131 | 0 | 0 |
| 41 | 242,222,714 | 976 | 370 | 7 | 0 |
| **Total** | **526,039,969** | **1,563** | **501** | **7** | **0** |

The earlier shortcut for a shorter convertible source uses induction on bit length. Since the smaller sizes are closed, it is valid here. This is a computer-assisted exclusion using the arguments of [561](561-census.md), [562](562-front.md), [565](565-observe.md) and [566](566-exposure.md) plus this round. A repeated run checks reproducibility. It shares the same sieve and does not provide an independent formal verification.

## From making a tree to using it

The [79-bit experiment](564-synthesis.md) needed the compiler to specify parentheses. The new programs use one simple step, with S and K expanded literally.

~~~text
G = λg x.g (x S K) (g (λa.a x))
U = λn.n G I n               77 bits
V = λn.n G n n               75 bits
~~~

Both build a perfect binary application tree of height n. Number its root 1 and its children recursively by $2i,2i+1$. For any closed target P we can compute **one n** such that vertex n in *each* expansion represents P. Vertex n sits only $\lfloor\log_2 n\rfloor$ edges below the root. The [first compiler](570-tree.md) pays for the entire height left below that vertex. The [second compiler](573-vertex.md) arranges the residue so that both roots have a known outcome on the same address.

For instance choose P to be $\Omega$. The 75-bit root has a normal form of $8n+6$ bits, while the 77-bit root exposes infinitely many lambdas. The divergent program is present at the chosen vertex in both cases. This is why a successful search for a smaller enumerator needs to follow the operands that actually get demanded. Merely seeing a universal set of internal subtrees is insufficient.

## Replay

Run from the repository root with Python 3.10+ and a C++17 compiler.

~~~sh
tmp=$(mktemp -d)
g++ -std=c++17 -O3 enumerate561.cpp -o "$tmp/rebuild"
"$tmp/rebuild" 41 > "$tmp/frontier.csv" 2> "$tmp/count.csv"
cmp "$tmp/frontier.csv" results/choice561/frontier.csv
cmp "$tmp/count.csv" results/choice561/count.csv
for m in tail568 middle569 tree570 counters571 zero572 vertex573 choice574
do
    python3 -B "$m.py" || exit 1
done
python3 -B -m unittest -v test_choice574 test_observe565 test_choice561 test_fold552 test_wire551
~~~

The Python tests also check the large size by summing wrapper costs, and trace the emitted SK arithmetic on small quoted inputs with the primitive arithmetic operations kept symbolic. Use **python3 -B choice574.py --save** to rebuild the combined CSV. The proofs are mathematical arguments and executable checks without a Lean certificate.
