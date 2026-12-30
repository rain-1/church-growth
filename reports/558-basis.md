# 558. A lambda needs two captured values to offer a choice

[The 90-bit enumerator](552-fold.md) · [Count the candidates](../basis558.py) · [A 76-bit basis producer](560-supply.md) · [A lower bound for all sources](561-census.md)

What stops a short program from synthesizing its own combinatory basis? One obstruction is that it must eventually let the caller **choose between two values that arrived earlier**. This demands a specific local syntactic feature. No amount of iteration, substitution or self-application will compensate for its absence.

The test excludes 28,968,804 of the 29,612,124 programs in the fold family below 80 bits. An erasure test brings the total excluded to **29,130,308**. These exclusions concern the whole enumerator, even when its compiler might work by some entirely different method.

## The programs and the test

Use untyped lambda calculus with β reduction only. We allow reduction under binders. A closed source U enumerates if for every closed term P there exists an input $C_n=\lambda f x.f^{[n]}x$ with $U C_n=_\beta P$. Full normal order would find any normal form. We use weak-head reduction for a necessary condition, since a single demanded head can witness failure of enumeration.

In an abstraction $\lambda u.M$ call the binder **active** if $u\in FV(M)$. Count variables by binding identity. Bound names can always be chosen distinct. Our test looks for an active binder with

$$
\big|FV(M)\setminus\{u\}\big|\ge2.
$$

These are the variables captured from outside the abstraction. Call an expression **restricted** if it has no such binder, including in its subterms. An unused binder can capture arbitrarily many variables.

**Theorem.** No closed restricted term is β-convertible to the pairing operation

$$
P=\lambda a b k.k\,a\,b.
$$

In fact no restricted term can offer two different free atoms as alternative head results under argument lists containing neither atom. The theorem applies to expressions with arbitrary redexes. A simple count of free variables *after* reduction would be unreliable, because substitution can enlarge that count.

## Proof by following one copy

Let $\alpha,\beta$ be two fresh constants with no reduction rules. Use ordinary leftmost weak-head evaluation. On a head application push the argument, on a head abstraction pop an argument and substitute it, and stop at an atom even if arguments remain. Count only β contractions.

We need to discuss expressions partway through evaluation. An admissible closure is an atom or a restricted piece of ordinary lambda syntax (no literal atoms) with a finite environment mapping its free variables to admissible closures. Use finite acyclic environments. Its meaning is the expression obtained by capture-free substitution. A closure may contain both atoms at once. In particular a whole application of two closures is admissible, by using two variables in an application as the syntax.

Suppose some admissible closure q has two finite lists of arguments, all closed and free of both atoms, on which the head results are respectively $\alpha$ and $\beta$. We place **no restriction** on the syntax of these lists. Choose such a witness minimizing the sum of the two β counts.

Run q before touching any argument from the supplied lists. Both witnesses must agree up to the first head abstraction about to take an external argument. An earlier head atom would force the same result, and an infinite internal computation would preclude either witness. Neither list can be exhausted at this point, since a head lambda by itself is not a head atom.

The abstraction is an instance of a piece of the original restricted syntax, say $\lambda u.M$. Indeed head evaluation up to this point can use closures throughout. An internal application saves the operand together with its environment, an internal β operation adds that saved closure to the environment, and variable lookup enters a saved closure. No external argument has entered the computation. Thus all the captured values at this abstraction are admissible.

* If u is unused, drop the first argument of each list. The instance of M gives a smaller witness.
* Otherwise M has at most one other free variable. There must be one, since the incoming arguments contain neither atom. Write p for its captured closure. After the first external β step the only possible source of either atom is p.

We claim that p itself can supply both head results to lists containing neither atom, using strictly fewer contractions. The subtle point is that p might be duplicated, and an invocation of p might receive arguments containing earlier copies of p.

In one run, represent the captured occurrence or occurrences in M by a fresh constant H. Expand H to the fully unfolded expression for p, including all its captured descendants, whenever H reaches the head. This only postpones substitution and costs no β steps. Give the atoms inside each expansion a new color. Subsequent substitution copies colors along with the atoms. The final head atom has a color, which identifies **one particular expansion**.

At that expansion the computation is p applied to some argument list. The arguments existed before this color was introduced. In those arguments replace all atoms by the identity I, and every H by the expansion of p with both atoms replaced by I. Leave the newly entered p untouched. The resulting argument list contains neither atom. The same remaining β contractions still lead to the chosen head atom. To see this, project the remainder of the colored trace by erasing every other color to I and expanding pending markers with atoms erased. Each β contraction commutes with the projection, and every subsequent marker expansion projects to equality. No earlier head atom could have interrupted this trace, since it would already have ended the original run.

Do this separately in the two runs. The closure p is the same in both. Each new trace omits at least the first external β step, contradicting minimality. This proves the claim about alternate heads.

Finally suppose a closed restricted Q were β-convertible to P. The closure for $Q\,\alpha\,\beta$ is admissible. Supply the one-element lists $[K]$ and $[Z]$, with $K=\lambda a b.a$ and $Z=\lambda a b.b$. The two applications are convertible to $\alpha$ and $\beta$ respectively. By confluence and normal-order normalization, their weak-head evaluations therefore reach those atoms. This is the forbidden witness.

## Applying the test to a repeated fold

Vary the two expressions L and R in the [fold of 552](552-fold.md#the-fold-still-chooses-a-program).

~~~text
U = λn.n F I n n
F = λg t x.g (g t L) R
I = λx.x
~~~

Each expression can mention x freely and has no other free variable. It may also be closed. The fixed syntax costs 45 BLC bits. There are no normality, distinctness or linearity assumptions.

Applying our test directly to F would immediately find a binder that captures g and t. Instead, first unroll the fold by β reductions. For each fixed n it gives $C_n$ applied to the $2^n$ leaves in lexicographic order, starting at $C_n$ and replacing the current value by L or R with x set to that value. Every leaf is closed. This identity follows by induction on the fold depth, including depth zero. Substituting a **closed** expression for x contributes no free variable to any surrounding abstraction.

So, when checking L and R, count only the variables bound locally inside the actions. Ignore the static placeholder x. If neither action has an active binder capturing two other local variables, every unrolled expression is restricted. No input selects P. The same argument permits additional static placeholders whenever they are filled by closed restricted terms.

A second necessary condition is **erasure**. If the actions have no unused local binder, unroll at $n>0$. Every binder is used, including those of $C_n$. This property is preserved by β reduction, because the substituted argument is used at least once and cannot disappear with its free occurrences. Hence the normal form K is impossible. At zero the fold gives $C_0 C_0=_\beta I$, also missing K.

## Why the input numeral matters

There is a useful additional test for [synthesizing instructions from an open operand](557-fold.md). If every right operand N in every application $M\,N$ has at most one free variable besides the static x, a path starting from I cannot produce S. This property is preserved by β reduction. Every affected operand either keeps its old free variable or replaces its only free variable by an argument with at most one free variable. In contrast, the right operand $g\,z$ in $S=\lambda f g z.f\,z\,(g\,z)$ needs two.

This last argument has a real limitation. The input $C_n$ for $n\ge2$ already contains the operand $f\,x$. We must allow for a compiler that uses it. Even $C_2$ suffices to bypass the syntax test in the following construction.

~~~text
λa b c.C₂ (λx k.k b x) c (λd p.p (λe y f q.f y (q I)) a p)
~~~

Outside the numeral, each operand has at most one free variable. To reduce, write $A=\lambda x k.k\,b\,x$ and $H=\lambda e y f q.f\,y\,(q I)$. The numeral supplies $A(A c)$, which sends b and $p=A c$ to the last argument. We obtain $p\,H\,a\,p=H\,b\,c\,a\,p=a\,c\,(p I)=a\,c\,(b c)$, giving S under the outer binders. The active-binder test survives unrolling because every Church numeral is restricted.

### The same synthesis works at every input from two

A fixed template can use the unknown input numeral itself to supply the missing operation. In these definitions substitute the right sides literally, keeping the indicated parameters in scope. All three occurrences of N stand for the same closed $C_n$.

~~~text
A     = λx k.k b x
T     = λw.w Z
Q     = λk.k I (λl.l I p)
J     = N T Q
G     = λe y f.f y (J I)
H     = λd p.J G a
term  = λa b c.N A c H
~~~

For $n\ge2$ write $P_0=c$ and $P_i=A P_{i-1}=\lambda k.k\,b\,P_{i-1}$ for $i>0$. The outer iteration gives $P_n H=H b P_{n-1}$. Thus p in H is $P_{n-1}$. The term Q wraps p in two extra pairs. Each application of T takes the second member of a pair. Consequently J peels the two extra layers and then $n-2$ real layers, leaving $P_1=\lambda k.k\,b\,c$. The final computation is

$$
P_1\,G\,a=G\,b\,c\,a=a\,c\,(P_1 I)=a\,c\,(b\,c).
$$

This is exactly S. Every ordinary operand outside the supplied numerals still has at most one free variable. For instance A captures b, H captures a, G captures p, and both occurrences of J depend only on p. The template supplies a counterexample to extending the operand test to arbitrary numeral-assisted constructions. It does not fit the tiny bit budget. The [checker](../basis558.py) inspects the operands and normalizes the instances from two through twelve.

## Census

Run `python3 -B basis558.py` with Python 3.10 or later. Each row keeps the pairs that passed all tests so far.

| Required local features | All ordered pairs through 79 bits |
|---|---:|
| No filters | 29,612,124 |
| Active binder capturing two variables | 643,320 |
| Also an unused binder | 481,816 |

The first positive row for the active binder test occurs at 66 bits. To see the cost, the body needs three locally bound variables including the active binder itself, costing at least $2+3+4$ bits. Three abstractions and two applications bring the minimum to 19. The other action costs at least two, and the fold adds 45.

The counter is a dynamic program over bit size and lexical depth. A profile stores a mask of the locally bound variables free in the current subtree and the features already seen. In an application take the union of the masks and inspect the operand mask. At a lambda, inspect the current binder bit and count the other bits, then shift the mask. Occurrences of the static placeholder are recorded separately. Multiplication counts independent child choices, and addition combines the disjoint BLC syntax cases. The final convolution counts both orders and permits equal actions.

For comparison, require two distinct actions, both using x, neither the bare placeholder, and forget their order. There are 2,646,707 pairs, of which 3,842 satisfy all three syntactic conditions including the two-variable operand needed for direct synthesis. Requiring in addition a repeated local variable leaves 1,088. With β-normal syntax only, these three counts are 464,143, 1,506 and 516. Repetition is relevant to synthesis of instructions on an open operand. The input numeral itself can duplicate, so we impose neither of these last two conditions on the whole fold.

## Scope

Failure of either whole-fold condition disproves the claim that the source enumerates all closed terms. It need not exclude growth of the running record beyond all total computable functions. Passing all tests establishes no positive result. The counts apply to this fixed fold architecture only.
