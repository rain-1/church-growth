"""Five numerical bounds for previously computable records. See 613-budgets."""
import blc
from atlas import numeral
from blocks_bound import named
from ranges import program
from shortlist35 import nf, literal

TEXT = {
    17228250: r"\m.m (\a\b.a m b D) m",
    17260556: r"\m.m (\a.m (a m) (\b\c.c b)) m",
    17784445: r"\m.m (\a\b.a (\c.b) (b a)) m m",
    17785365: r"\m.m (\a.a (\b\c.c b I)) m m",
    18891428: r"(\x.x (x x)) (\m\a.m (\b.a) m a)",
}
SOURCES = {named(s): k for k, s in TEXT.items()}


def prove(t):
    if t in SOURCES:
        return "below-L"


def check():
    for t, k in SOURCES.items():
        assert blc.encode(t) == program(37, k)
        assert prove(t)
        print(k, blc.encode(t))
        if k in (17784445, 18891428):
            for n in range(1, 5):
                assert literal(nf((t, numeral(n)))) == (n if k == 17784445 else n**n)
        if k == 17785365:
            for n in range(3, 10):
                assert literal(nf((t, numeral(n)))) == (n if n % 4 == 0 else None)
        if k == 17228250:
            assert literal(nf((t, numeral(1)))) is None
        if k == 17260556:
            for n in (1, 2):
                assert literal(nf((t, numeral(n)))) == (None if n == 1 else 4)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("use assertions")
    check()
