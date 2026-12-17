# Three successes before the first failure

The 27-bit program `000101100001100001101000110` has domain exactly {0,1,2}. Its first failure beats every program through 26 bits. Scores count unshared BLC bits after full β-normalization, without η, on Church numerals Cₙ starting at zero.

## Spending three bits per delay

Let δ x = x x, K x y = x and A x = x δ. Study

    Fⱼ n = n A (K^j n).

Encode the seed as j unused binders around the input variable. Each costs two bits and lengthens the reference by one bit. Thus Fⱼ costs 24+3j bits. The record above has j=1.

Each step strips one unused binder until the seed becomes Cₙ. Consequently for n ≤ j the score is 5n+6+2(j−n). At n=j+1 we obtain Cₙ δ, whose normal form is λz.δⁿ z with its body expanded into a complete binary tree of 2ⁿ copies of z. The score is 4·2ⁿ. At n ≥ j+2 we reach Cₙ δ δ. This reduces to δⁿ δ, containing Ω = δ δ. All subsequent applications to δ preserve the infinite reduction and all binders here are used. The [λI argument](07-collisions.md) proves absence of a normal form.

Therefore the maximum first failure among non-total programs of budget b ≥ 24 is at least 2+floor((b−24)/3). This inexpensive construction complements the [compressed numeral method](05-first-failure.md) for much later failures.

## Another 27-bit witness

`000100011000110011000011010` applies λx.x (K x) to X = Cₙ δ. At zero X reduces to I and the result is K I, scoring 6. For positive n we have

    X (K X) →* δⁿ (K X) →* δ^(n−1) X.

The innermost δ (K X) discards its second copy. At one the result normalizes to δ, scoring 8. For n ≥ 2 the innermost δ X reduces to X X, then to δⁿ X, containing δ X again. From this point all binders are used, so λI applies.

## Search status

On goblin run `python3 -m unittest test_orbits` and `python3 frontier.py 27`. The [initial list](../results/initial27.csv) contains 54 programs. The two witnesses above leave [52 open domains](../results/frontier27.csv). The six sample columns use a budget of 450 and question marks represent incomplete evaluation. They do not prove anything about later inputs. The exact maximum at 27 bits remains open.
