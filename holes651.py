"""Finite replays for report 651. Each emitted value codes a Church index.

The program sees only bounded refutations. Knowing the last refutation in
the tests lets the *test harness* compute the true finite records.
"""
from collections import Counter
from itertools import product


def stages(refuted, test):
    """Yield (live count, visit, even output, cancelled odd inputs).

    refuted(p,s) means that candidate p has failed by stage s.
    test(d,j) is the binary test for column 2*d+1 on visit j.
    A cancellation at s pays index 2*s on the affected odd inputs.
    """
    live = []
    visits = Counter()
    candidate = 0
    s = 0
    while True:
        cancelled = ()
        for pos, (p, slot) in enumerate(live):
            if refuted(p, s):
                cancelled = tuple(i for _, i in live[pos:])
                del live[pos:]
                candidate = p+1
                break
        d = len(live)
        j = visits[d]
        visits[d] += 1
        score = 2*s + (2 if test(d, j) else 0)
        live.append((candidate, 2*s+1))
        candidate += 1
        yield d, j, score, cancelled
        s += 1


def replay(deadlines, test, through):
    """Finite instance with known candidate fates, indexed from zero.

    None means true forever. Unlisted candidates fail immediately.
    Return answers through 2*through+1 including late cancellations.
    """
    deadlines = tuple(deadlines)
    if through < 0 or any(t is not None and t < 0 for t in deadlines):
        raise ValueError("negative stage")

    def refuted(p, s):
        return p >= len(deadlines) or (deadlines[p] is not None and deadlines[p] <= s)

    end = max((t for t in deadlines if t is not None), default=0)
    # After the last refutation any false active code will be removed
    # at the next stage. Fresh false codes last one step.
    stream = stages(refuted, test)
    paid = {}
    observations = []
    for s in range(max(through, end)+2):
        d, j, value, cancelled = next(stream)
        if s <= through:
            observations.append((d, j))
            paid[2*s] = value
        for slot in cancelled:
            assert slot < 2*s and slot not in paid
            paid[slot] = 2*s
    return [paid.get(i) for i in range(2*through+2)], observations


def records(values):
    high = -1
    for v in values:
        if v is not None:
            high = max(high, v)
        yield high


def check():
    checked = 0
    for deadlines in product((None, 0, 3, 9), repeat=5):
        d = deadlines.count(None)
        for last in (2*d, 2*d+1):
            # A_i is true iff 1 <= i <= last. False columns lose
            # every third visit. Other visits may still look positive.
            def test(depth, visit):
                return 2*depth+1 <= last or visit % 3 != 0

            answers, visits = replay(deadlines, test, 32)
            assert answers.count(None) == d
            high = list(records(answers))
            for s in range(16, 33):
                depth, j = visits[s]
                assert depth == d
                assert (high[2*s] > 2*s) == test(d, j)
                # Even a failed even test can be followed by a win.
                # Every late odd slot here is cancelled next stage.
                assert high[2*s+1] == 2*s+2
            assert all(high[i] > i for i in range(32, 66)) == bool(last % 2)
            checked += 1
    return checked


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("use assertions")
    print(check(), "finite schedules checked")
    for deadlines in ([5], [None]):
        answers, _ = replay(deadlines, lambda d, j: d == 0, 6)
        print("refutations", deadlines, "answers", answers, "records", list(records(answers)))
