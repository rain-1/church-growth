"""Replay the published changes and test the delayed duplication family."""
import csv
import unittest

import records482 as p


class Updates(unittest.TestCase):
    def test_artifacts(self):
        for name, rows in p.replay().items():
            with (p.NEW / (name + ".csv")).open() as f:
                self.assertEqual(list(csv.DictReader(f)),
                                 [{k: str(v) for k, v in row.items()} for row in rows])

    def test_sources(self):
        p.small()
        p.shortlist35.checks()

    def test_delay(self):
        for n in range(3, 19):
            for h, nticks in [(0, n), ((0, 0), n**n)]:
                for v, d in [(0, n), ((0, 0), n**n)]:
                    seed = p.D
                    for j in range(22):
                        program = (((h, ((v, p.R), 0)), seed),)
                        self.assertEqual(p.delayed(program), (h, v, j))
                        self.assertEqual(p.below(h, n, j+1), min(nticks, j+1))
                        for m in (2, 3, 4):
                            self.assertEqual(p.residue(v, n, m), d%m)
                        r = 2 if n%2 else 3 if n%6 == 0 else (3, 2, 4)[d%3]
                        self.assertEqual(p.scores(program, n),
                                         nticks > j and (nticks-j-1)%r == 0)
                        seed = (seed,)
        self.assertIsNone(p.scores(p.src("m (m R m) (K I)"), 6))


if __name__ == "__main__":
    unittest.main()
