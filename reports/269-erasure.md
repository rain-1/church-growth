# A self-call that erases itself, and a power with three states

Here are two strict numericality theorems found while asking a different question about [record growth](267-record-race.md). Both programs return literal Church numerals $C_k=\lambda f x.f^{[k]}x$ at every input $M=C_n$, starting at zero. Use full β-normalization without η. Write $K a b=a$ and $I a=a$. Equalities below follow by β conversion, so confluence gives the claimed normal form.

## Row 347. Compute one edge beside the diagonal

```text
010001101000000100011000110010110110011010
D x   = x x
L b   = b (K b)
G m a = L (a m (a a))
program = D G
```

The index is zero at zero. For $n\ge1$ it is exactly
$$
p=n^n,\qquad q=p^p,\qquad u(n)=q^q.
$$

In fact $G G M=L(M G (M M))$. Put $X_0=M M$ and $X_{i+1}=G X_i$. The answer is $L X_n$. For positive n, $X_0=C_p$. Write $Q=(X_0 X_0)(X_0 X_0)=C_{q^q}$. A positive numeral applied to a constant function gives back that constant. Thus $L Q=K Q$.

**Claim.** For every $i\ge1$ both $X_i X_{i-1}$ and $X_i X_i$ reduce to $K Q$.

The first off-diagonal entry is $X_1 X_0=L Q$. Given an off-diagonal entry, expand the left copy on the diagonal just once.
$$
X_i X_i=L\big((X_i X_{i-1})(X_i X_i)\big)
       \longrightarrow_\beta^* L\big((K Q)(X_i X_i)\big)
       \longrightarrow_\beta^* L Q.
$$
The second occurrence of the very problem being solved goes away. No induction hypothesis about it is needed. The next off-diagonal entry follows by
$$
X_{i+1} X_i=L\big((X_i X_i)(X_i X_i)\big)=L Q.
$$
This closes the induction. In the final call,
$$
L X_n=X_n(K X_n)=L(X_n X_n)=L(K Q)=Q.
$$
At zero, $M M=I$, so $L X_0=L I=K I=C_0$.

The same proof works with any positive iteration count and any positive numerical seed. The seed alone determines the answer. The code checks the displayed self-application and the expanded family with numerical application trees for count and seed. Both have a fixed arithmetic bound. An eager attempt to evaluate the nested self-call before using the constant can miss this proof entirely.

## Row 335. Distinguish an operator from its own iterate

```text
000101010110000110000001110011011110101010
T a b = a (b M)
X_0 = M
X_(i+1) = X_i T
answer = X_n M M
```

[One extra probe](264-size-change.md) suffices for a growth bound on numerical answers. We still have to recover the literal shape. For $n\ge2$ generalize $b M$ to $A(b)=b N_1\cdots N_l$ with $l\ge1$, each $N_j$ a numeral of index at least two. Allow arbitrary such seed and final operands. Take any finite clock.

Let W be a nonempty composition of instructions, each either a numeral of index at least two or an append of one of the $N_j$. On a numerical argument every instruction returns a numeral of index at least two by exponentiation. In execution order $T a$ prepends the entire append list A to a. Hence $T^{[p]}a$ prepends p lists. Here $T^{[p]}$ denotes the unary composition power of T, and $A^{[p]}$ acts by successive trailing operands.

The following states are closed under the update $x\mapsto x T$.

1. **A word W.** Scan W on T. Before the first append we have $T^{[p]}$ with p initially one, multiplied by each numeral index. At the first append this becomes $T^{[p]}N_j$, a word. Remaining numerals repeat that word and further appends give numerals. If there is no append then at least one numeral occurred, leaving state 2.
2. **A power $T^{[p]}$, $p\ge2$.** On T this gives $V_p=\lambda b.T(A^{[p]}b)$, state 3.
3. **$V_p$.** On T this gives $T(A^{[p]}T)$. The inner expression supplies at least two trailing numerals to T. Already $T N N'=N(A(N'))$ is numerical, and so is the result after all remaining operands. T applied to this result is a word.

All three states become numerical after two final numerical operands B and C. For a word this is immediate. The other results are $B(A^{[p]}C)$ and $(A^{[p]}B)(A(C))$ respectively. Additional numerical operands preserve that property. This is a fixed calculation on words, counts and indices by [note 169](169-words.md).

For the literal source, at zero the answer is $C_0 C_0 C_0=C_0$. At one, $C_1 T=T$ by exposing T's abstraction and the final two ones yield $C_1$. The [general recognizer](../record_extra.py) requires separate successful prefix checks at zero and one. It need not assume any behavior of the generalized clock there.

## Replay

```sh
python3 record_race.py --lookup 010001101000000100011000110010110110011010
python3 record_race.py --lookup 000101010110000110000001110011011110101010
python3 -m unittest test_record_race.Rules.test_positive
```

The tests include independent full β observations of $L(G^{[j]} C_2)$ at five different positive counts. Each gives 256. The inductions here justify the unbounded cases.
