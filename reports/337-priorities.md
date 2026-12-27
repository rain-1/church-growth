# 337. The exact local exception set at every height

A surprise from trying to extend the seven proof is that we can dispense with the search for **local** priorities entirely. Four scores and a tie rule suffice. The answer matches [the moving lower bound of note 329](329-lift.md) at every height.

~~~text
H g a b y = y g g a b y
D m       = m H m m m m
0001010101011000000000010101010110111101111011101101010101010
~~~

Use full β-normalization without η and $C_h=\lambda f x.f^{[h]}x$. For $D\,C_h$ use the tree with initial path $000h$, phase $p=(d-3)\bmod 5$ at depth d, and raw labels at most $\max(0,h-p)$. The operator is the operand's last child. A rightmost zero repeats its residual parent, or at depth one saves a numerical application. A positive head a replaces itself by $l,l,W$ with $l=a-1$ and W the third ancestor stripped of its last child. See [note 319](319-phase.md).

## The local question

For a fixed height h, use a priority on a phase and three raw ancestors followed by a positive label. Set zero priority at zero labels. Test the following over **all** assignments within the phase bounds.

1. The three new chain and copy-root prices must be strictly below the old head price.
2. A child or grandchild of W whose price rises must still end strictly below the head price.
3. A grandchild's price may rise only if its raw label is in a chosen set S.

**Theorem.** The least possible S under inclusion is exactly

$$
\{1,\ldots,h-4\},
$$

interpreted as empty through height four. This counts labels, regardless of which phases need them. The theorem asserts no minimal number of phase-label pairs.

These conditions are necessary in one particular family of simulations. Handling the exceptions in a descending game is **additional work**. This theorem alone proves no termination result at eight or beyond.

## Construction

Give a positive occurrence of raw label x at its own phase j a score

$$
s(j,x)=4x+b_j,\qquad (b_0,b_1,b_2,b_3,b_4)=(6,3,0,0,3).
$$

For a window $v,u,w,a$ with positive a, ignore zero entries. Give the entries secondary keys $1,2,3,0$ respectively. Take the lexicographically largest (score, key) of the entries. Append the current label a as the last coordinate. Order the resulting triples lexicographically. Equivalently, if the winning pair is $(s,k)$, use the integer $(4s+k)(h+1)+a$.

The tie rule is worth a moment. When a third ancestor becomes the new head, it keeps its raw label and its phase. Its key falls from one to zero. A parent moving to either older ancestor position also loses. Giving the head the *lowest* key makes this possible.

**Strict steps.** The two new labels l have lower score than a, whether they appear at the same or the next phase. The largest upward jump of a bias is three and a decrement costs four. At the first position $v,u,w,l$ the winning pair cannot grow, and even in a tie the last coordinate decreases. At the second position $u,w,l,l$ the surviving u and w drop from keys 2 and 3 to 1 and 2. At the third position $w,l,l,v$ the surviving w and v drop from 3 and 1 to 1 and 0. Thus every new positive position is strictly cheaper.

**Copied descendants.** Only children and grandchildren change windows. The old entries surviving in those windows keep their keys and phases. A price increase must therefore be won by one of the newly inserted l entries. Both have score strictly below the head's. This proves the second condition.

**Exemptions.** For a grandchild at phase j the only incoming entry is the new third ancestor at phase $j+2$, created by a trigger at phase $j+1$. Thus its raw label is at most $h-1-((j+1)\bmod5)$. If the grandchild has label at least $h-3$, its own score alone wins over that incoming entry, as the following scores after subtracting $4h$ show.

| Grandchild phase j | Own score at least | Incoming score at most |
|---:|---:|---:|
| 0 | −6 | −8 |
| 1 | −9 | −12 |
| 2 | −12 | −13 |
| 3 | −12 | −14 |
| 4 | impossible | — |

At phase 4 the raw bound is already $h-4$. The estimate concerns positive incoming entries only. These strict inequalities prove the upper bound.

## Why no label can be removed

For clarity, the following is a lower bound for the full local test, independent of any termination assumption. Use **depth modulo five** in this display, then subtract three to recover the phase. Write $r.ijkl$ for a rank at residue r. For each $0\le t\le h-5$ add t to all four entries of every word, including its zeros. If label $1+t$ has no exception, the following cycle must hold.

~~~text
4.0001 ≥ 4.2001 > 1.0002 > 2.0011 ≥ 2.1011 > 4.1001 ≥ 4.0001
~~~

The three strict comparisons are the copy root, second chain position and copy root respectively. The three weak comparisons come from the grandchild transfers with triggering words $0.0033$, $3.0112$ and $0.0031$, translated by the same t. Each incoming ancestor is the triggering label minus one. The trigger residues and all window letters fit the bounds already at $h=5+t$. Consequently each $1+t$ must be allowed to rise. [Note 329](329-lift.md#reading-off-the-obstruction) proves a stronger reachability statement for proposed proofs of the actual calculation, using the waiting lemma.

## What is left for an all-height prover

The [seven proof](336-seven.md) uses a specially synthesized table. It pays a second family of descendants out of a senior label's reserve. A natural further goal is to do this simultaneously at every raw threshold. At a threshold m, the two positions above a high sibling can finance successive decreases in the younger siblings, their children and their grandchildren. The reason for the last generation is that its activation can bring the old sibling back three edges below that very position.

The unresolved problem is what happens on a **change of ancestry**. At seven the proof can use strong facts about labels six and seven. In particular a seven has no positive descendants and certain external triggers have absolute bounds of three or four. At a general threshold m a much larger external label can enter a later copy. A fixed ceiling has to survive that move, or the simulation must ensure the relevant interior gets repainted. A large outer paint can actually prevent such repainting under the old-root rule. The formula above settles the local transfer costs and leaves that precise global issue open.

## Reproduction

~~~sh
python3 hydra_tokens.py
python3 -m unittest test_hydra_seven.Seven.test_local_formula
~~~

[Formula and finite regression](../hydra_tokens.py) · [Original comparison generator](../hydra_reserve.py)

The expanded checks find 0, 992, 10,965, 60,980 and 236,370 grandchild increases at heights 4 through 8 respectively. These are comparison counts. The proof for every height is the argument above.

For a separate experiment the [compressed solver](../hydra_seven.py) finds local tables even with a more selective phase policy.

~~~python
from hydra_seven import synthesize

for h in range(5, 11):
    marks = tuple(max(0, h-4-((j+1) % 5)) for j in range(5))
    r = synthesize(h, marks, local=True)
    print(h, marks, len(r), max(r.values()))
~~~

| h | Entries | Highest rank |
|---:|---:|---:|
| 5 | 744 | 33 |
| 6 | 2,154 | 55 |
| 7 | 4,894 | 78 |
| 8 | 9,594 | 107 |
| 9 | 17,004 | 136 |
| 10 | 27,994 | 167 |

This last policy is an experimental observation through ten. The explicit all-height construction uses the same exception set at every phase.
