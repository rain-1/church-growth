# Hydra has two kinds of halt

[Tromp's hydra.lam](https://github.com/tromp/AIT/blob/c134cf1a737b4711ea515e2500d9bcac54ea5d3e/fast_growing_and_conjectures/hydra.lam) runs a walk starting at $(2,2)$. Its comments identify three halting patterns. All three are halts for weak-head call-by-name evaluation. **Only two have full β-normal forms.** Here is an exact classification for every starting pair, and an eight-bit repair if the desired observable is full normalization.

Use the unoptimized recursive binding, with no η rule. Let T and F select the first and second of two arguments. Write $I=\lambda a.a$ and $P=\lambda a b c.c$ for the final marker. Use $A_x$ for the function sending a to a applied to x copies of T, so $A_0=I$. Define the state

$$
B(x,y,z)=f\,A_x\,\underbrace{T\ldots T}_{y}\,\underbrace{F\ldots F}_{z}\,P.
$$

The starting pair $(n,m)$ means $B(0,n,m)$. All counts are nonnegative. Let f denote the fixed point in the source and $U=f I$. Unfolding once on a,j,i gives

```text
f a j i = i (f (λv. a v i i i)) (j (a U j) (a U i i i i)).
```

Equality means β conversion here. Evaluating with the displayed arguments forces the corresponding head choices.

## The walk

| Available prefix | Next state |
|---|---|
| T T | $B(x+3,y-2,z)$ |
| T F, with $y=1$ | $B(0,x+1,z-1)$ |
| F F, with $y=0$ | $B(0,x,z+2)$ |

The T T case adds three T arguments to the accumulator. The T F case emits its contents and one extra T. The F F case consumes two F and emits four. Thus stripping the pairs of T gives the two macro steps

$$
(2k,m)\mapsto(3k,m+2)\quad(m\ge2),\qquad
(2k+1,m)\mapsto(3k+1,m-1)\quad(m\ge1).
$$

If the walk continues forever the term diverges at weak head. Every step consumes a positive finite number of head contractions. Whenever f is unfolded there are enough arguments to demand the next selector. No step leaves an unapplied abstraction at the root.

## The three exits

With one data token left, whether T or F, the third argument i is P. Selecting with P on two arguments returns I. This is already a full normal form.

With **zero** tokens left, the second argument j is P and i is missing. The state reaches a lambda. Reducing the second argument of its rigid head gives

$$
f\,A_x\,P =_\beta \lambda i.\ i\,(f\,(\lambda v.A_x\,v\,i\,i\,i))\,I.
$$

For every expression a, the head normal form of `f a` starts with `λj i. i (f a') …` where `a' = λv. a v i i i`. Under a rigid i the first argument is demanded by full normalization, and contains another instance of precisely this obligation. Following first arguments would give an infinite path in a finite normal form. Thus this exit **has no full normal form**. This argument also allows a to contain variables from the surrounding binders.

For example, $(3,1)$ goes to $(4,0)$ and then exhausts the T tokens in pairs. The walk ends. The BLC term reaches weak head and diverges under full normalization. This is a counterexample to using walk termination as the full-normalization criterion **uniformly over starts**. It does not show that the specific start $(2,2)$ ever reaches this exit.

## One extra argument

Apply the whole program to F. This costs two application bits plus the six bits of F.

* At a one-token exit, `I F` returns F.
* At a zero-token exit, i is now F, so it discards the infinite branch and returns I.
* An infinite walk remains weak-head divergent, since the extra argument cannot be inspected before the operator reaches weak head.

The repaired program therefore has a full normal form **if and only if** the walk ends. Its result also records which exit occurred. No minimality claim is intended.

[The raw-source replay](../ait_replay.py) tests weak heads and repaired full outputs for $(1,0),(2,1),(2,0),(3,1),(5,1)$. The proof of the infinite branch is mathematical. No timeout is used as evidence. See [the reproduction commands](165-ait.md).
