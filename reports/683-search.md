# 683. A search for fast total programs from 35 through 40 bits

> **Update.** [686](686-reverse.md) solves the reversed mixed program. [687](687-blocks.md) reduces these six queues to 16,140 sources including 171 at 35 bits. The tables below preserve the original pass.

[New 40-bit return theorem](684-mixed.md) · [Eight-way comparison](685-bands.md) · [Summary CSV](../results/size683/summary.csv) · [Replay](683-replay.txt)

**One old mystery has an answer.** The 40-bit program `λm.m (λx.x (λa b.b a x m)) m` normalizes on every Church input. Its answer eventually beats every fixed number of $F_{\omega\cdot3}$ calls. This holds even on the two progressions where it returns a function instead of a numeral. The [39-bit program](486-constructions.md) with `b a x x` at the core still wins, even if the mixed program is allowed arbitrary fixed trees of input numerals for its clock and starting seed.

## What was searched

Give a closed term the Church numeral $C_n=\lambda fz.f^{[n]}z$ for free. Require a full β-normal form at every sufficiently large n, using normal order without η. Compare the BLC bit lengths of the entire unshared answers **at the same input**. Write $F_0(x)=x+1$, $F_{\alpha+1}(x)=F_\alpha^{[x]}(x)$ and $A(n)=F_n(n)$.

The [33-bit census](678-census.md) examined all closed programs of one length. Here we trade breadth of syntax for six lengths of **one family**. Enumerate every literal source

~~~text
λm.m STEP m
~~~

with STEP arbitrary in the scope of m. This includes arbitrary redexes, unused binders and additional uses of m. A round can turn the previous answer into the next iteration count or into a completely new instruction. Several earlier fast growers have exactly this form. The wrapper uses ten bits, so at length b we generate every term of length $b-10$ in a context of depth one. Distinct sources count separately even if they reduce to the same term. Ranks are in the full closed enumeration at that length.

| Bits | Sources | Primitive recursive ceiling | Other ceiling below $A(A(n))$ | Infinitely many failures | Higher witnesses | Open |
|---|---:|---:|---:|---:|---:|---:|
| 35 | 40,966 | 39,727 | 594 | 454 | 0 | [191](../results/size683/open35.csv) |
| 36 | 76,900 | 74,211 | 1,238 | 1,011 | 0 | [440](../results/size683/open36.csv) |
| 37 | 135,944 | 131,004 | 2,381 | 1,727 | 1 | [831](../results/size683/open37.csv) |
| 38 | 253,961 | 243,926 | 4,556 | 3,554 | 1 | [1,924](../results/size683/open38.csv) |
| 39 | 455,033 | 436,315 | 8,262 | 6,357 | 1 | [4,098](../results/size683/open39.csv) |
| 40 | 848,077 | 808,919 | 16,912 | 13,361 | 1 | [8,884](../results/size683/open40.csv) |
| **Total** | **1,810,881** | **1,734,102** | **33,943** | **26,464** | **4** | **16,368** |

These are first successful arguments. A ceiling can be loose. Both ceiling columns include eventual normalization. Higher witnesses have written lower bounds exceeding $A(A(n))$ eventually. Open means this particular pipeline abstained. Some open programs may have older proofs under other scoring rules. A zero in the witness column does not rule out a fast grower. Neither this table nor the eight comparisons establish a champion at any of the six lengths.

## What the proof searches did

1. [Generate and screen](../scan683.py) with the [33-bit classifier](../size678.py), including the [positive rules](654-positive.md). Each spelling is parsed and re-encoded. The six `methods*.csv` files in [the results](../results/size683) retain aggregate first hits. This leaves 68,760 sources.
2. [Screen](../screen683.py) the original and a bounded forward reduct. Use [tail flow](30-six-inputs.md), [fixed maps](673-seeds.md), [simultaneous hypotheses](680-questions.md), [forced cycles and full readout](679-recipes.md) and [demand](100-demands.md). A failure on a single input would be insufficient. The residue searches use symbolic tails, so a divergent progression suffices for exclusion while a positive readout must cover all classes. After this pass 24,305 remain.
3. [Refine](../deep683.py) once per distinct remaining representative with [moving resets](490-raised.md), [arrow contracts](667-contracts.md), more tail flow and readout modulo six and twelve. This leaves 16,373 source spellings.
4. [Join by literal source](../pack683.py) and apply [five written results](../results/size683/written.csv). [Cascade](628b-depth.md) fails on all sufficiently large odd inputs despite its immense even answers. [Pair](655-witnesses.md), [square and XX](685-bands.md), and [XM](684-mixed.md) are total. The adjacent 36-bit identity and 38-bit power clock in 685 are controls outside the grammar.

The compressed `audit*.csv.gz` files list **every source passed to stage two**, its final classification, method and available representative. The representative can be a reduct even when the written argument starts from the original. The `open*.csv` files give full ranks, bits and readable syntax. No timeout or observed finite sample counts as a proof.

## Reproducing it

From the repository root run these commands in order. The first three take a worker count.

~~~sh
python3 -B scan683.py 5
python3 -B screen683.py 5
python3 -B deep683.py 5
python3 -B pack683.py
python3 -B bands685.py
python3 -B mixed684.py
python3 -B -m unittest test_size683 test_witnesses655 test_size678
~~~

The first three regenerate intermediate tables. The packer checks counts against the grammar, duplicate keys, exact refinement coverage and the source at each retained global rank. The tests can also run on the committed tables alone. The [replay](683-replay.txt) records the final accounting and tests. The search ran on kbld.uk. This is exploratory mathematics with executable checks. The growth inductions and search rules have no Lean verification here.

## The next experiment

Change just the last two operands of XM. [40.110713911](../results/size683/open40.csv) has `b a m x` where XM has `b a x m`. In XM the final m converts a numeral of index y to one of index $n^y$. In the reversed program x can be the waiting power itself. A useful next rule would infer which of these changing operands preserve a class of numerical maps. The 191 short cases at 35 bits give a separate test of whether such rules help outside the motivating examples.
