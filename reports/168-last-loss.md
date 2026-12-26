# How late can a one-unit lead change hands?

A question about the [first missing input](05-first-failure.md) can be turned into a question about the [running maxima](75-atlas37.md). For any closed BLC program P we can effectively build two **total** Church programs with strictly increasing indices. Their outputs always differ by exactly one index, or five unshared BLC bits. The number of times the left program loses is exactly the first missing input of P. If there is no missing input, it loses infinitely often.

This gives a $\Sigma^0_2$-complete comparison on promised total functions. It also relates the last loss to a Busy Beaver with a halting oracle and gives a limit on provability. These are mathematical arguments. The small finite replays below illustrate the construction.

## What counts as a missing input?

Apply P to the literal Church numeral $C_i=\lambda f x.f^i x$. For the original question a success means there is a full β-normal form. For strict numericality require that form to be a literal Church numeral. Use no η. Either convention works throughout, provided it stays fixed. Define $H(P,i,t)$ by full leftmost outermost reduction for at most t β contractions and the chosen final test. This is primitive recursive on codes. Term sizes can grow very rapidly, but bounded iteration of an effective primitive recursive syntax operation is still primitive recursive. Normal order finds any existing normal form.

| Question | Formula or criterion | Level |
|---|---|---|
| A specified input succeeds | $\exists t\,H(P,i,t)$ | $\Sigma^0_1$ |
| A specified input fails | $\forall t\,\neg H(P,i,t)$ | $\Pi^0_1$ |
| Some input fails | $\exists i\,\forall t\,\neg H(P,i,t)$ | $\Sigma^0_2$ |
| Every input succeeds | $\forall i\,\exists t\,H(P,i,t)$ | $\Pi^0_2$ |
| All sufficiently late inputs succeed | $\exists N\,\forall i\ge N\,\exists t\,H(P,i,t)$ | $\Sigma^0_3$ |
| A eventually wins, given two strict total programs | $\exists N\,\forall n\ge N$ A has the larger record | $\Sigma^0_2$ on the promise |

A failure can mean a terminating answer with the wrong shape when using the strict convention. A lambda at weak head is insufficient to certify success even for the first convention. For background see [Gasarch's notes, p. 8](https://www.cs.umd.edu/~gasarch/COURSES/858/S13/650notes.pdf#page=8) for finite and cofinite domains and the [lambda representation of recursive functions](https://plato.stanford.edu/entries/lambda-calculus/recursive-functions.html).

For a direct hardness proof, take any predicate $\exists i\,\forall j\,R(e,i,j)$ with R decidable. On i, search for a j with $\neg R(e,i,j)$, returning $C_0$ when found. A standard unbounded search that must evaluate its test before returning diverges at the head if it never finds j. Thus the predicate holds exactly when this program misses an input. This also proves the hardness of the complementary totality problem by complementation.

## Paying one loss for each success

At stage zero set $k_0=0$ and give the left side a win. At stage $t\ge1$ run exactly one bounded test, on the next unconfirmed input.

$$
e_t=\mathbf 1[H(P,k_{t-1},t)],\qquad k_t=k_{t-1}+e_t,\qquad e_0=0.
$$

Put
$$
a_P(t)=3t+2-2e_t,\qquad b(t)=3t+1.
$$

The indices are primitive recursive in t for each P, uniformly in its code. Compile them to literal Church outputs. Even the largest possible left output at t is smaller than the smallest possible left output at $t+1$. Thus each function is its own running maximum. The difference $a_P-b$ is always $+1$ or $-1$. There are **exactly $k_t$ losses through t**.

If P first fails at m, the counter can never pass m. It eventually reaches m because every earlier input has a finite success time and the test budget increases without bound while waiting. The losses therefore number m, and if $m>0$ the last one occurs at a stage at least m. If P is total the same induction reaches every counter value, giving infinitely many losses. This proves $\Sigma^0_2$ hardness of eventual strict dominance even with the right program fixed and both indices within one of $3t+1$.

For membership on the promise, a counterexample at n has a finite witness. Exhibit enough reduction steps to read **all** the answers of both programs through n and compare the two maxima. Eventual dominance says there exists N with no such counterexample witness at any $n\ge N$. This is $\Sigma^0_2$. It does not certify totality. If the task also requires confirming the two programs are total, there is an additional $\Pi^0_2$ condition. The distinction matters for the census.

One can add the same increasing total function to both sides, for example the [41-bit index](167-landmarks.md) after taking its running maximum. The loss set stays identical. Even very tight growth estimates on both sides can miss the whole comparison problem.

## The last-loss function

For a pair of strict total programs A,B write $A\succ B$ if A's record eventually strictly exceeds B's. Define the cutoff

$$
\ell(A,B)=\min\{N:\forall n\ge N,\ \mathrm{record}_A(n)>\mathrm{record}_B(n)\}.
$$

It is zero if A always wins and otherwise one plus the last loss or tie. Leave it undefined unless $A\succ B$. Let $L(b)$ be the largest defined cutoff for pairs of combined length at most b. Let $D(b)$ be the [first-failure maximum](05-first-failure.md) at budget b, with either success convention. In this section set empty maxima to zero.

* The construction above gives $D(b)\le L(cb+c)$ for a fixed c. Supply the syntax of P as data to a fixed bounded interpreter. A bit list costs constant BLC bits per bit by applying a closed list constructor to a closed bit and closed tail. The second program is fixed. This direction still works if L admits only the increasing one-unit races above.
* Conversely $L(b)\le D(b+c')$ for a fixed $c'$. Given the programs themselves, use a fixed context which takes A and B as arguments. On input i it searches through $n\ge i$ for a loss or tie of A's record against B's, returning $C_0$ on success. Each comparison terminates by the promise. Use a head-demanding search as before. Its first failing input is exactly $\ell(A,B)$, including cutoff zero. The context contains each closed program once.

These bounds are about bit budgets. They make no prediction about how large the compilation constants are.

## Comparison with oracle Busy Beaver

[Aaronson's survey, section 3](https://scottaaronson.com/bb.pdf#page=6) discusses Busy Beaver with a HALT oracle. The [BBλ reference](https://wiki.bbchallenge.org/wiki/BB%CE%BB#Oracle_Busy_Beaver) also describes an oracle extension. For precision, use $U^{0'}(b)$ for the **largest integer output** by any halting program of at most b bits on a fixed universal machine with a halting oracle. Use a standard binary program format allowing a fixed interpreter with literal binary data at linear cost. No particular state count or oracle λ syntax is assumed.

**Claim.** $U^{0'}$, D and L bound one another after linear changes of bit budget. Even restricting L to the one-unit races suffices for the lower bound.

For $D\le U^{0'}$ up to the encoding, scan inputs and ask the oracle whether the search for a successful reduction terminates. Print the first failure. Only programs with such a failure need contribute. The analogous bound for L also follows from the fixed search context above.

In the other direction, take an oracle program M. Encode a tentative finite halting computation of M as a natural number i. Include complete query answers and a finite halting witness for every positive answer. Choose a coding for which i is at least the claimed output, for instance by pairing the output with the rest of the transcript using Cantor pairing. On i an ordinary program carries out the following search.

1. Check the syntax, start, halt, output, ordinary transitions and positive witnesses. Return $C_0$ if anything is wrong.
2. Dovetail the ordinary machines for the negative answers. Return $C_0$ if any of them halts. With no negative answers loop forever. Otherwise keep searching until a mistake is found.

There is a missing input precisely when a genuine halting transcript exists. Determinism forces every genuine transcript to have the same output v, so the first missing input is at least v. The verifier is fixed and only M is supplied as data. This proves the claimed lower bound. If desired, impose canonical encoding, exact first-halting times and no padding or steps after halt. Then a halting M gives **exactly one missing input**, and all other answers are zero.

In fact the cutoff of these elementary-looking races eventually exceeds **every** $0'$-computable bound as a function of budget. For any total $0'$-computable h, hardwire b in binary into an oracle program outputting $h(b)+1$. The transcript construction and race together use $O(\log(b+2))$ bits, hence fit within b for all sufficiently large b. Their cutoff exceeds $h(b)$. The oracle appears only in the comparison proof. Each actual competitor is an ordinary total lambda program.

## A consequence for proof difficulty

Fix any sound computably enumerable collection of proofs asserting that a pair is strict total and the left record eventually wins. For all sufficiently large b, **no pair attaining $L(b)$ has such a proof**, regardless of allowed proof length. This also holds for the maximum restricted to the increasing one-unit races.

Indeed there are finitely many candidate pairs at budget b. With $0'$ we can decide whether a proof will ever appear for each pair. For each proved pair, use $0'$ to ask successively whether a finite counterexample witness exists at or beyond $N=0,1,\ldots$. Soundness ensures the search reaches the cutoff. The largest cutoff among proved pairs, or zero if none, is a total $0'$-computable function of b. The preceding paragraph eventually beats it.

This differs from the proof-length result in Lambweh note 183 for individual halting statements. Here a fixed effective system eventually misses the champions even with no proof budget. The argument gives no practical threshold. It makes no prediction of independence for a particular short program.

## Replaying a tiny example

Use the [24-bit first-failure champion](05-first-failure.md) $P=\lambda n.n\,(\lambda x.x\,\delta)\,n$, $\delta=\lambda x.x\,x$. It first lacks a normal form at two. With the full-normalization convention the first few stages are

| t | Next input after stage | Left | Right |
|---:|---:|---:|---:|
| 0 | 0 | 2 | 1 |
| 1 | 0 | 5 | 4 |
| 2 | 0 | 8 | 7 |
| 3 | 1 | 9 | 10 |
| 4 | 1 | 14 | 13 |
| 5 | 1 | 17 | 16 |
| 6 | 2 | 18 | 19 |
| 7 | 2 | 23 | 22 |

The loss stages are 3 and 6. The proof of failure at two, plus the recurrence, certifies that the cutoff is 7. A finite plot alone cannot certify that.

```sh
python3 last_loss.py 000101100001100001101010 --through 10
python3 last_loss.py 000101100001100001101010 --through 10 --strict
python3 -m unittest test_landmarks.Races
```

[The replay](../last_loss.py) implements the stage algorithm in Python. It does not emit a universal BLC interpreter or claim optimal compilation constants. It uses explicit terms and is intended for small examples. Resource exhaustion gives no verdict. The [tests](../test_landmarks.py) include delayed failures, total functions, failure under lambdas, and the difference between returning I and returning a numeral.
