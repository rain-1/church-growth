# Church Growth working papers

1. [The fourth call](#the-fourth-call) compares two closed lambda terms and links the Lean proofs.
2. [A 93-bit lambda enumerator](93/README.md) compiles any closed program to a Church numeral address and bounds how often it recurs. [PDF](../output/pdf/enumerator-93.pdf) · [Manuscript](93/enumerator.typ) · [Proof and examples](../reports/531-enumerator.md)
3. [The 61-bit hydra](61/README.md) studies Patcail’s two-copy function, from its finite iterators at input two to every normalizing path at seven. [PDF](../output/pdf/hydra-61.pdf) · [Manuscript](61/hydra.typ) · [Proofs](../reports/532-hydra.md)

## The fourth call

*A verified separation between two binary lambda terms*

Church Growth project · Working paper · December 2026

[Read the paper](https://github.com/rain-1/church-growth/blob/main/output/pdf/fourth-call.pdf) · [Editable manuscript](fourth-call.typ) · [Figures](figures.py) · [Proof revision](https://github.com/rain-1/church-growth/tree/801f17c381d5f66a025171dc96781440347a1729) · [Replay record](https://github.com/rain-1/church-growth/blob/eb13fe418617fbddc26ff401f2466bf7a269e933/reports/audit87/README.md)

Patcail’s 90-bit hydra uses three copies of a variable. An 87-bit term trades one copy for a taller starting clock. Let $N$ be the size in bits of the full normal form of the 90-bit term. The 87-bit term has a full normal form of more than $2^{f(N)}$ bits, with $f=F^B_{B_{11}}$ defined in §5. Both sizes count all repetitions, with no sharing.

## Reading guide

- **§§1–3** give the literals, the bit accounting and a worked tree step.
- **§§4–7** show why two copies suffice for termination and how the 87-bit calculation supports four calls to one fast-growing function.
- **§§8–11** bound the three-copy run and explain why the fourth call may use the other normal form’s entire length as an argument.
- **§12** maps the argument to the Lean sources and gives replay commands.
- **Appendices A–C** give the local reserve inequalities, the context construction and the connection with the 61-, 65-, 68- and 69-bit functions on Church numerals.

The separation concerns these particular programs. It leaves optimality, the comparison with the 94-bit clock and the exact reduction lengths open. The project used AI assistance for mathematical exploration, implementation, review and writing. The paper has not undergone independent peer review.

## Build the paper

Run these commands from the directory containing `paper/`, either in the project or after unpacking the source archive. The three vector diagrams are included. Typesetting needs no Lean installation, research data or external fonts.

```sh
mkdir -p output/pdf
uv run --with typst==0.15.2 python -c "import typst; typst.compile('paper/fourth-call.typ', output='output/pdf/fourth-call.pdf', ignore_system_fonts=True)"
```

The Python binding above uses Typst 0.15.1. With the standalone Typst CLI an equivalent build is

```sh
typst compile --ignore-system-fonts paper/fourth-call.typ output/pdf/fourth-call.pdf
```

To edit a diagram, change `paper/figures.py` and regenerate all three figures before typesetting again.

```sh
uv run --with reportlab==5.2.0 python paper/figures.py
```

## Check the mathematical claims

The manuscript links to immutable proof and audit snapshots. Start with [the statement joining both literals](https://github.com/rain-1/church-growth/blob/801f17c381d5f66a025171dc96781440347a1729/OrdinalBridge/Bridge/Ranking.lean#L78-L89), [the prefix bound and the gap in bits](https://github.com/rain-1/church-growth/blob/801f17c381d5f66a025171dc96781440347a1729/OrdinalBridge/Bridge/Gap.lean#L76-L91) and [the family of competitors](https://github.com/rain-1/church-growth/blob/801f17c381d5f66a025171dc96781440347a1729/OrdinalBridge/Bridge/ForestBound.lean). The proof checkout is separate from the manuscript build. Section 12 gives commands for a fresh clone.
