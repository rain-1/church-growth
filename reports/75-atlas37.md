# A placement for every numerical program through 37 bits

Start with 44,739,908 closed binary lambda terms. Keep exactly the 5,305,195 which return a Church numeral on **every** Church input, including zero, by [the census](65-census37.md). Use full β-normalization without η. An output Cₓ costs 5x+6 bits, counting the whole unshared tree. At budget N take the maximum over inputs 0,…,N. The atlas compares these records for all sufficiently large N.

**All 3,394 original growth holdouts now have a placement.** The result is a complete research ledger with a mixture of automated comparisons and mathematical arguments. There is no independent formal verification of the whole order. In particular the entries with hand-supplied cuts are worthwhile targets for independent checking. The [first edition](https://github.com/rain-1/church-growth/tree/84ab29a94589f32851d8a3f05cc15b22e0e8814d/results/records37) preserves the 190-case checkpoint.

[Download the offline atlas](https://raw.githubusercontent.com/rain-1/church-growth/main/results/records37/index.html) and open the saved HTML. Paste a program or compare two law IDs. Try **#112 and #113** for a race that never ends. The winning mask is `====BBAABBBB`. Even the running maxima trade places because the next peaks arrive on different schedules.

| Through 37 bits | Count |
|---|---:|
| Numerical programs placed | 5,305,195 |
| Eventual record laws | 4,886 |
| Laws added to the 36-bit edition | 1,585 |
| Strata by recurring peaks | 4,873 |
| Longest chain of strict dominance | 4,799 |
| Strictly ordered pairs | 11,933,082 |
| Pairs trading wins | 884 |
| Pairs with recurring ties and one intermittent winner | 89 |

The three pair counts sum to 4,886 choose two. A law is an equivalence class for eventual equality of the maximum. Comparing the twelve coordinates at **matching** budgets gives strict eventual order only when all signs agree strictly. For browsing we also sort the twelve positions from greatest to least and group by that sorted vector, as in [note 54](54-records.md). A greater stratum alone cannot certify strict dominance. The [exception table](../results/records37/incomparable.csv) is the complete list of pairs for which the displayed order needs qualification.

## Ten programs above the 33-bit champion

Each occupies a separate law with one program. Here the comparisons are strict on all sufficiently large budgets. The old winner is #4876. None of the final 190 changed the top five.

| Place | Law | Case | Argument |
|---:|---:|---|---|
| 1 | 4886 | G673 | [Feedback](66-feedback.md) |
| 2 | 4885 | G672 | [Feedback](66-feedback.md) |
| 3 | 4884 | G674 | [Feedback](66-feedback.md) |
| 4 | 4883 | G660 | [Tree clock](71-seeds.md) |
| 5 | 4882 | G595 | [Large depth](71-seeds.md) |
| 6 | 4881 | G591 | [Counting copies of maps](78-quadratic.md) |
| 7 | 4880 | G652 | [Repeated diagonal](71-seeds.md) |
| 8 | 4879 | G375 | [Repeated undecorated diagonal](74-windows.md) |
| 9 | 4878 | G656 | [Changing the start](71-seeds.md) |
| 10 | 4877 | G662 | [Changing the last powers](71-seeds.md) |

G591 is `0001010101101000011000010110110101010`. Its update is a ↦ a (λb.b a b). The input supplies n^n updates. A second hierarchy appears when we count the number of copies of each constructor returned on the next one. In [note 78](78-quadratic.md) two further programs actually acquire triangular depths from just a linear number of source updates. Their degree formulas differ by n−2 even though their source difference is only reassociation.

## What the new provers do

* [Tracking a changing argument](73-transport.md) converts two-sided updates of a function into two ordinary iterations. It recovers 24 expressions including 18 identities. [Map equations](../results/records37/maps.csv) also give the remaining consumers when this conversion fails.
* [Uniform comparison windows](74-windows.md) separate linear, square and self-power iteration counts. One program loses its enormous seed advantage on the second call.
* [Alternating lists](76-lists.md) record a two-step law and carry the intervening list through a numerical consumer. [List equations](../results/records37/lists.csv)
* [Composition counts](77-powers.md) distinguish the clocks of b (b b) and (b b) b. They also show G403 and G404 are one law. [Counter equations](../results/records37/powers.csv)
* [Triangular depths](78-quadratic.md) infer a growth bound from the direction of contraction in a rank-preserving body. [Degree certificates](../results/records37/degrees.csv)
* [Right-hand multiplicities](79-pairs.md) extend the numericality proof to separate C134 and C133. [Pair equations](../results/records37/pairs.csv)
* [The other tails](80-tails.md) include a third-period record and a fold whose starting value is itself a transformer.

For the preceding 3,204 placements see [note 70](70-atlas37.md), including [the two corrected comparisons from 36 bits](69-correction.md). The method field of the final ledger gives the last insertion mechanism. It is not a proof-complexity measure. Extracting an equation, identifying it with another formula and ordering two genuinely different equations are three different tasks.

## Reproduction and audit

On goblin with the earlier results in place and assertions enabled run

    python3 records37.py
    python3 browse_records.py --37
    python3 -m unittest discover

The [resolution table](../results/records37/resolutions.csv) joins by one-based data row in [the original frontier](../results/37/frontier.csv). The [final frontier](../results/records37/frontier.csv) contains the header only. [Membership](../results/records37/members.csv.gz) lists each bit string and record ID. [Laws](../results/records37/laws.csv) lists program counts, representatives and residue vectors. [Branches](../results/records37/branches.csv) gives raw formulas. A C or G label denotes the index of the named reduct on that branch. An @-d suffix shifts **all** occurrences of the input to N−d. The [remap](../results/records37/remap.csv) translates 36-bit IDs.

The [test suite](../test_records37.py) checks the membership stream, partition, remapping, offline display data and every exceptional mask. [Additional tests](../test_transport37.py) re-extract the new equations and check regression cases. The [comparison ledger](../results/records37/certificates.csv) and [conditional checkpoints](../results/records37/checkpoints.csv) cover portions of the order. The scripts also replay named hand placements. Passing the tests establishes consistency of those data and checks the implemented rules. It cannot exclude an error in a mathematical comparison outside the checked rules. This project concerns strict numerical programs. It leaves cofinite domains and arbitrary normal forms separate.

### Finding an old 37-bit record

The [first-edition translation](../results/records37/edition37.csv) preserves the order of all 4,734 previously placed laws. All 728 old masks are unchanged. The [audit](../audit37.py) uses representatives and also checks each earlier frontier resolution. With the Git history present the replay is

    mkdir -p work/first37
    git archive 84ab29a results/records37/{laws,resolutions,incomparable}.csv | tar xf - -C work/first37 --strip-components=2
    python3 audit37.py work/first37 >work/edition37.csv
    cmp work/edition37.csv results/records37/edition37.csv
