# Smaller BBλ witnesses for independent review

Two comparisons at **equal source cost**. The references are the [61- and 82-bit rows of the Busy Beaver wiki](https://wiki.bbchallenge.org/w/index.php?title=Lambda_Calculus&oldid=13469#Champions). We compare to the **programs themselves**, independently of any fast-growing hierarchy estimate in the table. These are lower bounds at exact sizes. We welcome pointers to stronger or earlier constructions.

Let $N(t)$ count unshared BLC bits of the full β-normal form, without η. Write $E(x)=2^x$. Each line below gives one-based de Bruijn syntax and the exact binary encoding. Application associates left.

## 61 bits

$$
 N(B)>E(E(E(N(W)))).
$$

~~~text
W   (λ111)(λ1(1(λλλ132(λλ2(21)))))
    0100010110101000011001100000000101011011101100000011100111010
B   (λ11)(λ1(λλλ132(λλ2(21)))11)
    0100011010000101011000000001010110111011000000111001110101010
~~~

W is [w218, credited by John Tromp to 50_ft_lock and Sam](https://tromp.github.io/blog/2026/01/28/largest-number-revised). Move one application and one variable occurrence into the inner abstraction, changing the grouping. Both programs reach the same tower of eighteen twos. B feeds the result through **three rounds** and finally spends the answer building a ternary tree. Its output is a full normal form with a variable at the head of its body. The result concerns BBλ. It does not assert an improvement in the largest Church numeral. A 63-bit wrapper ignoring its input gives the same improvement over the corresponding $w218$ bound for self-delimiting BLC.

[Proof and exact size formula](reports/383-triple.md) · [Lean](Church/Sixty.lean) · [Printed theorem](reports/audit384/core.txt#L169-L187) · [Literal β-replay](verify_61.py)

## 82 bits

$$
 N(R)>E(E(N(P))).
$$

~~~text
P   (λ1(λ1(λλλλ14321)1111)1)(λλ2(21))
    0100010110000101010101100000000001010101101111011101101010101010100000011100111010
R   (λ1(1(λ1(12)))(λλλλ144321))(λλ2(21))
    0100010110011000011001101100000000001010101011011110111101110110100000011100111010
~~~

Here both results are Church numerals. R repeats the operation $x\mapsto x(x\, C_2)$ four times, starting with the two-copy operator. It beats three of the 83-bit placements, but the [83-bit twins](REVIEW-83.md) still beat R. In particular the 83-bit proposal improves on this new 82-bit lower bound too. Replacing the inner body by $(x\,x)\,C_2$ instead gives a weak-head diverger of exactly the same length.

[Proof, divergence and search](reports/384-shared.md) · [Lean ordering](Church/Shared.lean) · [Lean divergence](Church/Brackets.lean) · [Printed theorems](reports/audit384/core.txt#L188-L221)

## Checks

From the repository root with its pinned Lean toolchain and Lake dependencies, run

~~~sh
bash replay-lean.sh
python3 -BO verify_61.py
python3 -BO cheap_search.py
~~~

The first command builds the proofs, prints the statements and axioms, runs leanchecker, then exports the selected theorems and their dependencies to Nanoda. The [saved replay](reports/audit384/core.txt) covers the 61 and 82 comparisons, divergence, and the [80–81–82 tower bounds](reports/381-one.md). Both formal size proofs give directed reduction paths to closed β-normal forms. The ordinary uniqueness of β-normal forms justifies reading these as the normal-order outputs. The independent Python checks cover the finite reductions only. The bounded discovery searches have no role in the Lean proofs.

For the other proposed entries see [83 and 87 bits](SUBMISSIONS.md).
