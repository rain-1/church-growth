"""Report 434. Exact marker passes and a symbolic shift calculation."""
from remaining49 import chunks, power_f
from verify_61 import require


def obligations():
    # A^2 Z^3 first scans to F_V^2(F_A^3(N)). Require V^2 A^3.
    a3 = power_f("A", ".", 3)
    words = set(power_f("V", a3, 2).split("."))
    require(words == {"V"*i+"AAA" for i in range(3)} | {"A"*i for i in range(4)},
            "A squared")
    # g(V^2 A^3) = Phi_X^2(F_V^3(N)). Peel the two markers, then
    # expand only the final marker, already a word with neutral boundaries.
    p = chunks(chunks({()}))
    t = power_f("V", ".", 3)
    segments = set()
    for prefix in p:
        segments.update(("".join("RLX"[i] for i in prefix)+t).split("."))
    whole = "LLLXXXVVV"
    require(segments == {whole[i:] for i in range(10)}, "second descent")
    return sorted(segments-{""}, key=len)


def affine(word):
    # Shift s goes to a*s+b. Q stands for Q_3, H for H_2.
    a, b = 1, 0
    for ch in reversed(word):
        require(ch in "LQH", "shift rule")
        a, b = 3*a, 3*b+int(ch == "L")
    return a, b


def expansion(word):
    # Syntactic action on a variable, using R and J as opaque shift 1,0.
    acc = "t"
    for ch in reversed(word):
        acc = ("R" if ch == "L" else "J")+acc*3
    return acc


if __name__ == "__main__":
    for term in obligations():
        print(term, {0: "430", 1: "434"}.get(term.count("L"), "open"))
    w = power_f("L", "Q", 3)
    require(len(w) == 40 and w.endswith("LQQQ"), "final three")
    for j in range(1, 10):
        small = expansion(w[-j:])
        require(affine(w[-j:]) == (small.count("t"), small.count("R")), "small shifts")
    a, d = affine("HHH"+w*3)
    require(a == 3**123, "slope")
    print("shift witness for x2", d, "+ 3s")
