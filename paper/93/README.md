# A 93-bit lambda enumerator

*How a Church numeral can select any closed term*

Church Growth project · Working paper 02 · December 2026

[Read the paper](https://github.com/rain-1/church-growth/blob/main/output/pdf/enumerator-93.pdf) · [Editable manuscript](enumerator.typ) · [Research note](https://github.com/rain-1/church-growth/blob/main/reports/531-enumerator.md) · [Earlier comparison with other interpreters](https://github.com/rain-1/church-growth/blob/main/reports/530-enumerators.md)

The 93-bit decoder is $U=\lambda n.n\,G\,I\,n\,n$ where $G=\lambda g t x.g\,(g\,t\,(x\,S\,K))\,(\lambda a b.b\,x)$. All three combinators are literal lambda terms. The compiler chooses a Church numeral address at which the decoder reduces to any specified closed program. Sections 10–12 bound the gaps between occurrences, including for programs with no weak head normal form.

## Reproduce the examples

From the repository root or the root of the unpacked source archive, change to `paper/93`. The mathematical checks use Python 3.10+ and its standard library. The complete replay needs a few hundred MB of memory. It took about two minutes on the test host.

~~~sh
cd paper/93
python3 -B check.py
python3 -B -m unittest -v test_address
python3 -B address.py --blc 0010
python3 -B address.py --blc 010001101000011010
python3 -B window.py --prefix 101
~~~

Both compilers report lengths and digests by default. Add `--output index.txt` to write the binary representation of the integer $n$ as ASCII without a newline. Add `--payload payload.sk` to `address.py` to save its fixed SK program. The output files can be large. The commands below give two equivalent ways to specify the identity.

~~~sh
python3 -B address.py --sk AASKK
python3 -B address.py --blc 0010
~~~

In prefix SK, `A` takes two subtrees and `S` and `K` are leaves. The BLC front end uses ordinary bracket abstraction without η. It expects one closed term. The supplied Python frontend is intended for small source trees and uses recursion. The mathematical size bound concerns the resulting SK tree.

| Compiler and target | Binary digits of $n$ | SHA-256 of those digits |
|---|---:|---|
| Basic, identity | 26,863,706 | `caeb5539c4b4c9a9b6522da532e6da26dae0d33a20143a7e35dde4a22ce06511` |
| Basic, $\Omega$ | 26,883,367 | `0892eed38521183c6fa61091d89da8da2519bab6020a4184b67d7563d604d28e` |
| Prescribed prefix `101`, identity | 50,995,803 | `372cb292c3ded9dd1fe261a33ec9d87e3bbb0f5f255301bef4c7eb21274f3a4d` |

## What is checked

- [check.py](check.py) uses de Bruijn substitution to reconstruct the literal, reduce the instructions on a free variable, check residues and test the fold and selector on small examples.
- [address.py](address.py) builds the arithmetic program of Sections 6–9, quotes the code, emits the entire packet and computes the index.
- [window.py](window.py) implements the case $q=1$ of Theorem 7. It accepts `--sk`, `--prefix` and optionally `--length`. With no length specified it adds 688,800 digits of padding to the unpadded length. Every greater length is attainable. Smaller choices can have no solution with the two padding letters. The program treats the prefix as a numeral $p$. Iterating the cyclic permutation of five projections $p$ times selects the suffix with value $(312-512p)\bmod 320$. Each of the five values is positive and fits in nine digits. Appending this suffix yields a header congruent to 312 modulo 320. This avoids computing a general modular inverse inside the term.
- [test_address.py](test_address.py) parses the actual SK programs and quoted strings. It reduces them on an inert target, recognizing the final count and the two digit operations as symbolic primitives. The quotation constructor shortcut is checked by reduction on free variables and compared with unaccelerated SK on small words. The five-way prefix selector performs real arithmetic on the test prefix. For each of the two identity examples the trace reconstructs **every digit of $n+3$** and compares them with the integer computed by the compiler. For $\Omega$ the test checks the target syntax, index length and digest. Small arithmetic checks are separate.

These tests do not evaluate $U\,C_n$ at the compiled addresses. The general theorems, including the arbitrary progression extension, have handwritten proofs. The project used AI assistance for mathematical exploration, writing and implementation. The paper has not undergone independent peer review.

## Rebuild the PDF

Run from the root of the checkout or source archive. The four vector figures are included. Typesetting uses Typst with bundled fonts only.

~~~sh
mkdir -p output/pdf
uv run --with typst==0.15.2 python -c "import typst; typst.compile('paper/93/enumerator.typ', output='output/pdf/enumerator-93.pdf', ignore_system_fonts=True)"
~~~

To edit the diagrams, change [figures.py](figures.py) and regenerate them before typesetting.

~~~sh
uv run --with reportlab==5.2.0 python paper/93/figures.py
~~~
