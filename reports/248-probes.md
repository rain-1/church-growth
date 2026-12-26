# How little of the preceding function do we need?

The [third pass](../results/strict42-round3.csv) includes ten 42-bit decisions by [a lazy evaluator with probe induction](../probe_round42.py). Its strongest transfer result is at 44 bits, where it proves strictness for 59 previously open programs. The programs can build a new higher-order function at every step. A few facts about how it acts on arguments are often enough to certify the whole iteration.

We use full β-normalization up to α-renaming, without η. Write $M=C_n=\lambda f x.f^{[n]}x$, $I x=x$, $Z=C_0$, $K x y=x$, $E=C_1$. For every accepted program the result on M is a literal numeral at all natural n. [Direct graph reduction](../negative42.py) handles zero and one on the original source. Assume $n\ge2$ in the proofs below.

## A small example

Row 359 starts at $X_0=E$ and builds

$$X_{i+1}b=b(b X_i)E b.$$

The final call is $X_{n^2} M$. We claim $X_i E=E$. This holds at zero. For the successor, $E X_i=X_i$ by unfolding its lambda head. Thus the new call becomes $X_i E E=E$. Now

$$X_{i+1} M=M(M X_i)E M=X_i^{[n^2]}E\,M=E M=M.$$

Row 360 changes the update to $b b X_i E b$. The same probe works. On M the number of copies is now $n^n$. In either case we never need a description of $X_i X_i$.

Row 256 uses $B b c d=b c d$, repeatedly appending B starting at $K M$, and finally appending M. The first state is M, the second is $M B$, and the third is B because $B B=B$. This state is fixed and $B M=M$. The second state already returns M on M. The two-binder check matters here. For an arbitrary variable v, $B v$ and v do not have the same normal form.

## The proof interpreter

A symbolic expression is a β-term with closed holes. N denotes an arbitrary numeral of index at least two. A denotes a prior map satisfying every entry of a finite table. A table entry $u\mapsto v$ asserts that the map sends **every** instance of u to a term β-convertible to an instance of v. The independent holes semantics is important. Copies introduced by substitution can be equal, but none of the rules requires distinct N occurrences to have equal indices.

The evaluator first reduces the operator. An ordinary abstraction substitutes the still unevaluated operand. This permits arguments without termination proofs to disappear. There are four further rules.

1. For N on N use exponentiation. On I, E, or an unused binder $K T$, positive repetition preserves that operand. All other $N g$ are saved as suspended composition powers.
2. On entering such a power with argument x, compute representations $y=g x$ and $z=g y$. If $z=y$ syntactically, then **the entire class y** is preserved by g since the second calculation started with its symbolic description. Otherwise require $g z$ to return class z. Every represented count is at least two. This induction allows the exact numeral value to change at every step.
3. For A on x first reduce x to one of the recorded probe descriptions and use its entry. An absent entry aborts this calculation. E preserves an argument known to have a lambda head, including A with a nonempty table, since even one successful application requires that head. B uses the stronger test for two lambdas. These are β-conversions by substitution under the exposed binders.
4. Accept N, E or Z. There is also a test for a result already exposing one binder. Substitute a fresh inert variable in its body and require I as the answer. Reabstracting gives exactly $Z=\lambda f.I$. An I result for the **whole program** would fail this test.

Each successful calculation gives a universal inclusion of β-equivalence classes by induction on its finite derivation. The power rule adds an ordinary induction on a natural count. Syntactically identical representations suffice for containment, even if they lose precision. No recursive promise is made when a particular term is already being evaluated. Exhausted fuel, excessive syntax and recursion limits all yield no answer.

## Synthesizing the induction

Recognize an iterator on the left spine, with a seed and an update, followed by any remaining operands. The count is a product of positive homogeneous clocks, hence at least two. For both inputs and results the search alphabet is

$$E,\ N,\ I,\ Z,\ K N,\ B,\ N B.$$

Compute every successful table entry for the seed, then do the same calculation on the update with the preceding state replaced by A. Keep only results in this alphabet. This yields a deterministic sequence of partial tables. A missing entry loses information safely. Every retained entry holds simultaneously because each proof uses only the preceding table.

Beginning at iteration two, check the entire original suffix with the current table. Require success at every visited table until an earlier checked table repeats. All later tables then repeat by determinism, proving the result at every possible stopping time. The implementation searches up to 16 tables. Rows 256, 292, 351, 359 and 360 pass. Rows 346, 358, 377 and 378 instead reduce by the lazy rules directly. Row 377 uses the fresh-variable test for zero.

## Guess a constructor hiding in a self-application

Row 375 starts as $(\lambda m.m m)G$ where $G x=x(K(S x))x$ and $S a b=b a I b$. Ordinary head reduction on the open input M exposes $M G I M$. The additional search reads S from the ignored binder inside G.

Take any a satisfying $a I=I$. Then $(S a)I=I$ and $(S a)M=a^{[n]}I M=M$. Also $G I=S I$. For $x=S a$ write $T=K(S x)$. Then

$$G x=x T x=T a I T x=S x I T x=I T x=S x.$$

Thus every positive iterate from I is of the form $S a$ with $a I=I$. Its final probe M returns M. The wrapper rule requires these equations by symbolic reduction, with a fresh prior-map hole having only the column $I\mapsto I$. It requires G to be independent of M and checks the actual extracted constructor syntax. Guessing the wrong constructor cannot discharge a failed equation.

## Replay

```sh
python3 -m unittest test_round42
python3 census42_round3.py --transfer
```

These are sufficient proofs for the selected probes. A program whose input-dependent clock must stop at a particular point can defeat the table search even when its complete trajectory is easy to describe. [The constant-stack prover](249-stack.md) handles several such examples.
