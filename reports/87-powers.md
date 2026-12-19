# Observing every power of an unknown function

Of the [334 open programs](85-stacks-and-probes.md), this pass resolves **112**. The question is whether F Cₙ has full β-normal form exactly a Church numeral for every n≥0, without η. A single failure suffices for rejection.

| Size | New yes | New no | Open | All yes | All no |
|---:|---:|---:|---:|---:|---:|
| 39 | 36 | 0 | 44 | 7,893,360 | 62,231,998 |
| 40 | 75 | 1 | 178 | 14,589,862 | 116,290,007 |

The ledgers of changes at [39 bits](../results/39/round2.csv) and [40 bits](../results/40/round2.csv) retain the original case numbers. Each row gives the entire program. This round leaves the 38-bit growth frontier unchanged.

## 64 proofs by observation

Let P mean a term reducing to Cₖ for some k≥2. Write X^[j] for j-fold composition, with a lambda around the input. The [earlier observation test](85-stacks-and-probes.md) could remember X X. But often the next computation needs **X applied to an arbitrary positive power of X**. A finite table can contain that entire universal statement in one column.

For example, consider 39-bit cases 284 and 291, with M=Cₙ for n≥2 and K a b=a. Start at X=K M. Either update below can be iterated in any order, with the exponent n even allowed to change.

    Y b = b X (M X)         or         Y b = b (M X) X

Claim that X N and X (X^[j]) are in P for every N in P and j≥1. All X have abstraction form. The seed works. Any positive power of X on another such power gives a numeral, first by the second guarantee and then the first. Thus Y N is numerical. Also Y acting on a positive power of X gives a positive power of X, because its first application produces a numeral and the last operand is X or M X. So an arbitrary positive power of Y takes X or M X to a power of X. Substitution into the defining equation proves Y (Y^[j]) numerical. This closes the induction. In the actual programs the last argument is M.

The same inference engine proves [a faster diagonal](88-coupled.md), including C331 whose early tests had stalled at three. It derives guarantees without solving an index recurrence first.

### What the checker is allowed to forget

[The evaluator](../powers40.py) tests a fresh X on fixed probes from note 85, on itself and on an arbitrary positive power of itself. It also tests constant functions returning those arguments or an opaque value. A column is retained only for an answer justified for the entire probe class. The deeper mode records another table for a returned map. Nested tables can answer ordinary probes, with self-references disabled when the map has lost its identity. An abstraction flag is checked separately when looking under output binders.

To test a power on a value, follow the abstract orbit. Its counter carries a lower bound and optionally a residue modulo twelve. Nested powers multiply these data, saturating the lower bound at 16. A cycle can be used when the count has reached its start and the period divides the available modulus. In particular a completely arbitrary positive count can use a fixed point reached after one step. A power of a numeral in P belongs to P, a power of I is I and a positive power of a constant abstraction is itself.

To iterate the update use a fresh name for each row and require the transition to work for **every** realization. When a row repeats but the precise final phase is unknown, take only entries shared by every possible remaining row, including reachable transient rows. Once a row name is lost, matching table contents alone cannot justify a self-application. A blank entry asserts nothing. Limits on execution and table depth can lose proofs.

There are 48 first-level proofs, 14 using nested tables and two using nested tables separately on all twelve residue classes from eight. Earlier inputs are checked independently. The [history and cancellation rules](89-history.md) add 47 positive verdicts.

## One failure

40-bit case 865 has the form

    λn.n (n (λa b.b a (K b))) n n n

It passes inputs zero through six and fails at seven. The [shared evaluator](../dag38.py) with cutoff 64 can follow the 49 updates at seven before needing a cycle. The table entries beyond the cutoff use residues as in [note 43](43-six.md). This is a finite negative witness. It gives no general law for that program.

## Reproduction and limits

Run `python3 -m unittest test_census40 test_continue40` on the published data. To regenerate this round from the previous census use `python3 continue40.py 39 40` after the publish step in [note 85](85-stacks-and-probes.md). The script updates the compressed lookup table, the counts, the frontier and the detailed ledgers together. It needs no new enumeration of the 201 million programs.

The checks ran on the requested SSH host. As a negative control the new tail rules were also tested at 2,898 previously recorded rejection witnesses ≥2 in the two second-pass ledgers, with no contradictory acceptance. Run `python3 continue40.py controls` to repeat the check including the new rejection, giving 2,899 controls. This check is experimental. The correctness claims rest on the inductions and executable checks above. No proof assistant was used.
