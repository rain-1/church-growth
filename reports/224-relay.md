# Two calls suffice to force a third

Five 42-bit programs have **no β-normal form at any positive Church input**. Two of them are especially deceptive. Their operators taken alone normalize, and merely changing the bracketing makes a different proof necessary. We can detect the failure by counting letters in a word of unary operations. The count can drop all the way to zero before it recovers.

This is a strict numericality question. Start at zero, apply the closed program to $C_n=\lambda f x.f^{[n]}x$, and ask for a full β-normal form literally equal to a Church numeral up to renaming. No η is allowed. A single failure suffices. The arguments below prove fourteen rejections on [the 42-bit list](../results/42/frontier.csv). They are mathematical proofs with executable searches, without proof-assistant verification.

## The five programs

Write

$$
B_p(K)=\lambda a z.a(K(a z)),\qquad
B_q(K)=\lambda a z.K(a(a z)),\qquad
A_{s,r}=\lambda x.x^{[r]}(B_s(x)).
$$

In the table $A$ denotes the choice in its row. Juxtaposition associates to the left. Ranks start at zero among programs of exactly 42 bits.

| Rank | A | Source |
|---:|---|---|
| 414410029 | $A_{p,2}$ | $(\lambda u.u\,u)\,A$ |
| 418589386 | $A_{p,1}$ | $(\lambda u.u\,(u\,u))\,A$ |
| 418589457 | $A_{q,1}$ | $(\lambda u.u\,(u\,u))\,A$ |
| 418857196 | $A_{p,1}$ | $(\lambda u.u\,u\,u)\,A$ |
| 418857267 | $A_{q,1}$ | $(\lambda u.u\,u\,u)\,A$ |

The [closed Lambweh census](https://github.com/rain-1/lambweh/blob/master/results/bb42_complete.csv), rows 182, 184, 250, 251 and 420, motivated this analysis. Rows 250 and 251 give normal forms for the two right-associated operators. In row 251 the full normal form already costs 535,167,167 bits. The proof here uses no result from that census as a premise.

## Why an eager execution can refute full normalization

Work in the non-erasing calculus $\lambda I$. Every binder has a free occurrence of its variable in its body. β-reduction preserves this property, and all five applications at positive inputs have it. Zero is different.

In this calculus, existence of a β-normal form implies strong normalization. Here is a proof. By standardization, the leftmost outermost reduction to normal form is finite. Induct lexicographically on its length and the size of the starting term. For a lambda, or a variable with arguments, the relevant subterms have no longer leftmost reductions and are smaller. Thus all are strongly normalizing. In the remaining case the first contraction is

$$
(\lambda x.M)\,N\,\vec R \longrightarrow M[N/x]\,\vec R.
$$

The result is strongly normalizing by induction. So are the arguments $\vec R$ and $N$, since $N$ occurs in the result. Also $M$ is strongly normalizing since substitution transports each of its steps. Thus no infinite reduction can postpone the displayed contraction forever. If we first reduce inside these pieces, contracting afterwards gives a reduct of $M[N/x]\,\vec R$, by replaying the internal steps and reducing every surviving copy of $N$. This proves the claim.

Consequently even one infinite weak call-by-value execution suffices to refute full normalization here. It would be unsafe to infer this for an arbitrary erasing program. We make **no assertion about weak-head divergence** from this argument.

## Compiling a program to words

Write operations in **execution order**, innermost first. An active letter $A$ and the numeral letter $N_j$ for $j\ge1$ denote their actual lambda values. A letter $B(K)$ carries the word of a captured value. A composition value $\lambda z.T_m(\cdots(T_1 z))$ denotes the concatenation of the words for the closed values $T_1,\ldots,T_m$.

Use a pending word $W$ and a current value word $X$. Each instruction removes the first letter of $W$.

* $N_j$ replaces $X$ by the concatenation of $j$ copies of $X$.
* $B_p(K)$ replaces $X$ by $X K X$. The other order $B_q(K)$ gives $X X K$.
* $A_{s,r}$ prepends $r$ copies of $X$ to the remaining pending word and sets the current value to the single letter $B_s(X)$.

An application first computes its two value words. The operator word becomes pending and the operand word becomes current. These rules follow directly from the β steps on closed values. More precisely, every finite eager evaluation of such a product gives a finite execution of its words. Induct on the eager evaluation derivation. Applying a composition evaluates its constituent calls in order. Applying a numeral or a $B$ returns exactly the indicated composition lambda. Applying an $A$ calls its operand $r$ times starting at the displayed $B$. Each constituent call is a smaller derivation. In particular a one-factor composition remains an actual lambda in the derivation. Recording its word never requires identifying two normal forms by η.

The [prover](../negative42.py) accepts any positive number of copies and any order of $X$ and $K$ starting with $X$ and containing $K$. These conditions ensure that every passive operation preserves all exposed active letters of $X$, and that $B(K)$ also exposes all the active letters of $K$. A letter inside a payload does **not** count until exposed.

## The relay

Let $h=2$, or take $h=1$ if every active letter pushes at least twice. Suppose some active letter is pending and $X$ has at least $h$ exposed active letters. Then execution is infinite.

Indeed, skip the passive prefix. It preserves the lower bound. The next active letter dispatches a word with at least two active letters and sets the value to $B(X)$, using $X$ for the word at dispatch. Until the first dispatched active letter executes, the new value still **starts** with $B(X)$, since every passive instruction preserves the initial copy. This first active letter therefore dispatches a word starting with $B(X)$. Its very first instruction exposes $X$ again. There are now at least $h$ active letters in the value and at least one active letter still pending from the earlier dispatch. This restores the hypothesis after a positive finite number of steps. Repeat indefinitely.

One further test detects the same situation a little earlier. Suppose the next instruction is active, a second active instruction is pending, and $X$ has no exposed active letters. If the payloads of its $B$ letters contain at least $h$ exposed active letters in total, dispatching $X$ and executing its passive letters releases all those letters while the second active instruction waits.

## Following the five examples

For $r=2$, applying $A$ to $A$ already meets the one-letter threshold. For the other rows put $U=B(A)$ and $V=B(U)$. Treat each single letter as a one-letter word. Computing $A\,A$ gives

$$
W_p=V A V,\qquad W_q=V V A.
$$

For $(A\,A)\,A$ the first $V$ acting on $A$ gives $A U A$ or $A A U$, and an active instruction is pending. This proves divergence before the input is needed.

For $A\,(A\,A)$ put $Y=B(W_s)$. Executing $W_s$ on $Y$ reaches its active instruction with current word

$$
L_p=Y U Y,\qquad L_q=Y Y U Y Y U U.
$$

Write $Z=B(L_s)$. The instruction dispatches $L_s$ with current value $Z$. In case p a final $V$ also remains. The following finite computation suffices.

| Case | Pending instructions on $Z$ | Result length | Exposed $A$ count | Prefix |
|---|---|---:|---:|---|
| p | $Y U Y V$ | 51 | 14 | $Z V A$ |
| q | $Y Y U Y Y U U$ | 471 | 127 | $Z Z V V A$ |

For example, the first $Y$ yields $Z W_p Z$ or $Z Z W_q$. Each further instruction duplicates the current word and inserts its own payload. Its active count therefore doubles and gains the active count of that payload.

Finally supply the letter $N_n$ for any $n\ge1$. At the first pending $A$ the current word has no exposed $A$. But the first $Z$ has inserted $L_s$, containing at least two copies of $Y$, and the passive prefix retains them. Each $Y$ carries a copy of $W_s$ with one exposed $A$. There is another $A$ pending. The earlier test applies independently of $n$. This proves the five positive-input claims, while the strict ledger needs only the witness one.

## Six further failures by shared evaluation

The other method in [negative42.py](../negative42.py) uses a graph of suspended applications, lambda bodies with environments, and two distinct fresh atoms. Only free variables of the lambda contribute to its environment key. This projection preserves the represented expression because a body cannot inspect an unused binding. Equal keys share exactly the same computation.

| Rank | Witness input | Failure |
|---:|---:|---|
| 414360115 | 2 | Recursive demand before the first lambda |
| 414387485 | 0 | Wrong normal-form shape |
| 414410354 | 0 | Wrong normal-form shape |
| 414423586 | 0 | Wrong normal-form shape |
| 418836626 | 0 | Wrong normal-form shape |
| 421844379 | 1 | Wrong normal-form shape |

To read a numeral we require two actual lambdas, opening them with fresh $f,x$ in turn. Then require either $x$ with no operands or $f$ with exactly one operand and continue on that operand. All weak-head calls use call by name. A rigid mismatch or an extra binder at any required position rules out a Church numeral by confluence. Repetition in the unary tail would force a finite normal form to be a proper subterm of itself. An unfinished weak-head call reached recursively would force a finite evaluation derivation to be its own proper subderivation. The graph records these two kinds of repetition separately.

For example, rank 414360115 is $(\lambda u.u\,u)(\lambda n a.n\,(\lambda b.a\,(b\,a))\,n\,a)$. Its results at zero and one are $C_0$ and $C_1$. On input two the graph re-enters a demanded call **before** finding a lambda, proving weak-head divergence. Here the cycle is observed after 604 distinct nodes in a direct head query. This measures the chosen representation, not the number of unshared β steps.

## A three-cycle with an exact domain

Rank **388124404**, `000101000110100110000111001011000100011010`, exhibits a different kind of recurrence. Write $I=\lambda x.x$, $D=\lambda x.x\,x$, $K x=\lambda y.x$. Its source is

$
P=\lambda n.D\,(n\,(\lambda a.n\,(a\,I\,(K a))))\,n.
$

The result at zero is $C_0$ by direct reduction. At **every positive multiple of three** it diverges at weak head. On positive inputs congruent to one it returns $C_n$, and on those congruent to two it returns $C_0$.

To prove this allow the two occurrences of the iterator to have independent positive indices $j,m$. Define

$
F x=C_m\,(x\,I\,(K x)), \qquad X_j=\lambda y.F^{[j]}y.
$

Then $D\,(C_j F)$ reduces to $F^{[j]}X_j$. Positive iteration of a constant function gives that same constant function, and positive iteration of $I$ gives $I$. Hence

$
I\xrightarrow{F} K I\xrightarrow{F}K^2 I\xrightarrow{F} I.
$

Thus $X_j I$ is determined by $j\bmod 3$. For $j\equiv 1$ we get $F X_j\to^* I$, so $F^{[j]}X_j\to^* I$. For $j\equiv 2$ we get $F X_j\to^* K I$, so $F^{[j]}X_j\to^* K^2 I$. Apply the remaining argument $C_n$ with $j=m=n$ to obtain the two claimed literal outputs. In particular $K I=C_0$.

Now suppose $3\mid j$ and $j>0$. Then $F X_j\to^* K X_j$. Since $F(K^2 X_j)\to^* C_m X_j\to^* X_{mj}$, the **second** iterate makes the following return.

$
\begin{aligned}
F^{[2]}X_j
 &\to^* F(K X_j)
 \to^* C_m\,(X_j(K^2 X_j))\\
 &\to^* C_m\,(F^{[j-1]}X_{mj}).
\end{aligned}
$

The new index $mj$ is another positive multiple of three. Crucially $j-1\ge 2$, so the return makes available another second iterate. It remains to show that this second iterate is forced.

Take any closed argument $v$. If $F^{[2]}X_j\,v$ had finite call-by-name head cost, the displayed forward β contractions could not increase that cost by [the head-cost lemma](115-spine.md). The resulting $C_m\,Y\,v$ takes two genuine head steps to $Y^{[m]}v$, demanding $Y=F^{[j-1]}X_{mj}$ with an argument. For every $F Z$ supplied with an argument $u$, the call $C_m\,(Z\,I\,(K Z))\,u$ likewise demands $Z\,I$ before it can return a lambda, since $m>0$. Drop surplus arguments and repeat this observation $j-3$ times. We have found a call $F^{[2]}X_{mj}\,v'$ with strictly smaller finite head cost. Repeating is impossible. The same demand observation strips the initial $j-2$ extra copies of $F$, so the result holds for $D\,(C_j F)$ supplied with **any** argument.

The automatic test accepts independent positive numeral trees for the two clocks at input three. Every application of $C_a$ to $C_b$ with $a,b>0$ yields $C_{b^a}$, divisible in index by three exactly when $3\mid b$. Thus a tree calculation with two labels checks the divisibility hypothesis without materializing either number. Arbitrary trailing arguments are allowed. Even with **no** trailing argument, the operator cannot be a numeral since every numeral returns a lambda when supplied with one argument.

## The even inputs never return

Rank **414317051**, `010001101000000101010110110011101000110110`, has source $D\,T$ with

$
T x y=y\,x\,(x\,y)\,(K y)\,x .
$

At zero and every odd input it returns the input unchanged. At every **positive even** input it diverges at weak head. Here is why the two parities behave differently.

Put $N=C_n$, $a_i=T^{[i]}N$ and $b_i=a_i(K N)$. Then

$
D\,T\,N\to^* b_{n+1}\,T,\qquad
b_{i+1}\to^* N\,b_i\,(K^2 N)\,a_i .
$

At zero the result is $C_0$ by direct reduction. For $n>0$, all $a_i$ fix $K^2 N$. At index zero this is iteration of a constant function. At higher indices $K^2 N$ drops the first two arguments, leaving $N(K^3 N)a_{i-1}\to^*K^2 N$. Now $b_0\to^*K N$ and by induction

$
b_{2k}\to^* K N,\qquad b_{2k+1}\to^* N\,a_{2k}.
$

Indeed $N(K N)$ reduces to $K N$. In the other direction $N\,(N\,a_{2k})\,(K^2 N)$ amounts to positive iteration of a function fixing $K^2 N$, leaving $K^2 N$ to consume the final argument. This proves the odd answer immediately. For even $n>0$ the remaining call is $a_n^{[n]}T$.

Every $a_i$ for $i>0$ demands its operand at the head. It therefore suffices to show that $a_n T$ diverges. Put $H_j=\lambda z.T^{[j]}z$ for $j>0$. All calls $a_i H_j$ with $i,j>0$ diverge at weak head. To see the return, use

$
a_i H_j \to^+
a_{i+j-1}\,(a_{i-1} H_j)\,(K H_j)\,a_{i-1}.
$

As long as $i>1$ the demanded inner call has index $i-1$. At $i=1$ the expression instead begins with $a_j\,(N H_j)$. Reduce $N H_j$ to $H_{nj}$ and drop the two trailing arguments. The new call is $a_j H_{nj}$ with both indices positive again. Each descent or return spends a genuine head step, and the internal reductions and removal of trailing arguments cannot increase a putative finite head cost. This would give an infinite descent. Since $H_1$ β-reduces to the actual lambda $T$, the required claim follows by confluence for weak-head normalization.

The rule also allows the final $x$ of $T$ to be replaced by $\lambda z.x^{[r]}z$ for any positive $r$. In the calculation of $b_{i+1}$ replace its last argument by this power of $a_i$. The fixed point survives positive iteration and the eventual even call still demands $a_n T$. The calculation of $a_i H_j$ only changes the last discarded argument. As with the preceding rule, the input can itself be a positive numeral tree. Testing divisibility by two now suffices.

## A failure on the whole tail

Rank **414189337**, `010001101000000101110100101100111000111010`, has source $D\,T$ with

$
T x y=x\,y\,(y^{[\ell]}(x(K x))\,y),\qquad \ell=1 .
$

At zero and one it returns its input by finite reduction. We prove weak-head divergence at **every $n\ge2$**, allowing any $\ell\ge1$ in the proof.

Write $N=C_n$ and $a_i=T^{[i]}N$. One application of $T X$ to $Y$ demands the prefix $X Y$. Thus whenever $T^{[i]}X$ has at least one operand, peeling off copies of $T$ preserves that first operand and only adds trailing arguments.

**Returning call.** The call $a_\ell\,T\,v$ diverges for every closed $v$. Strip the outer $\ell-1$ copies of $T$ until $a_1 T$ is demanded with at least one more argument. Then

$
a_1 T \to^* T^{[n]}\big((T^{[\ell]}(K N))\,T\big)
$

since $N(K N)\to^* K N$. Strip the $n$ copies using the extra argument, then strip $\ell-1$ copies inside. The prefix now required with at least one extra argument is

$
T(K N)\,T \to^* N\,((T^{[\ell]}N)\,T)= N\,(a_\ell T).
$

Supplying the pending argument forces $a_\ell T$ with an argument once more. This contradicts finite head cost by the same strict descent as above. Moreover $a_i T$ with one extra argument diverges for **every** $i\ge1$, since the calculation starting at $a_1 T$ suffices.

**Starting the return.** Put $G=T(K T)$. Then

$
G y\to^* T\,(y^{[\ell]}T\,y),\qquad
G N\to^* a_{1+n^\ell},\qquad
D\,T\,N\to^* T\,N\,(G^{[n]}N).
$

The middle calculation uses $N^{[\ell]}T$ as the $n^\ell$-fold iterate of $T$. Write $a=a_{1+n^\ell}$. Then $G^{[2]}N$ reduces to $T\,(a^{[\ell]}T\,a)$. Its application to any argument demands $a^{[\ell]}T\,a$ with another argument. For $\ell=1$ the returning call applies immediately. For $\ell>1$ the outer $a$ with an operand demands its argument, since $T^{[i]}N$ supplied with $Y$ exposes $N Y$ with at least one more argument for $i>0$, and $n>0$. Repeating demands $a T$ with an argument. Thus $G^{[2]}N$ diverges whenever applied. If $Y$ has that property, so does $G Y$ by the formula for $G y$. Hence $G^{[n]}N$ has it. Finally $T N$ demands its operand, proving the claim.

## Reproduce

Run `python3 -m unittest -v test_negative42` from the repository root. The [tests](../test_negative42.py) exercise the induction on different word orders and copy counts, include an erasing counterexample to unrestricted eager reasoning, check the demanded cycle and compare the entire 42-bit frontier against the fourteen expected ranks. The ranks occur only in the regression test. The prover uses syntax and evaluation. Its graph and word budgets are search limits. A refusal proves nothing.
