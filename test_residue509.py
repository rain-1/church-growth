"""Independent finite controls for the counter-grammar witnesses of note 509."""
import unittest

import blc
import residue509 as rg
from ait_replay import output
from ranges import program


class CounterGrammars(unittest.TestCase):
    def test_examples(self):
        b = blc.parse(program(38,32113963))
        witness = "phase-012012111-012222012"
        self.assertEqual(rg.prove(b),witness)
        self.assertEqual(rg.control(b), "split")
        self.assertEqual(rg.synthesize(b),witness)
        self.assertTrue(rg.check(b,witness))
        self.assertFalse(rg.check(b,"phase-012012111-012012111"))
        self.assertFalse(rg.check(b,"phase-012222012-012012111"))
        self.assertFalse(rg.check(b,"phase-012222012-012222012"))
        self.assertFalse(rg.check(b,"phase-123-012012111"))
        self.assertFalse(rg.prove((0,)))
        with self.assertRaises(ValueError):
            rg.prove(0)

    def test_family(self):
        # T m a = a ((a^k (m a)) m)
        label = "phase-0123111131134111-0123111131134111"
        for k in range(1,7):
            u = (1,0)
            for _ in range(k):
                u = 0,u
            t = (((0,(u,1)),),)
            b = (((0,0),),t)
            if k == 2:
                self.assertEqual(blc.encode(b),program(38,34779204))
                self.assertEqual(rg.control(b), "stationary")
            self.assertTrue(rg.check(b,label))

    def test_row_powers(self):
        for code in rg.BANK:
            rows = rg._decode(code)
            self.assertTrue(any(rg._valid(rows,p) for p in (0,1)))
            for p in (0,1):
                if not rg._valid(rows,p):
                    continue
                for i,h in enumerate(rows[0]):
                    if i == 0 or h == 4:
                        continue
                    for j,v in enumerate(rows[h]):
                        if v == 4:
                            continue
                        x = j
                        for q in range(1,50):
                            x = rows[i][x]
                            self.assertLess(x,4)
                            if q >= 6 and q%2 == p:
                                self.assertEqual(x,v)

    def test_numerals(self):
        count = 0
        for size in range(4,21):
            for b in blc.generate("bits",size):
                if w := rg.prove(b):
                    self.assertTrue(rg.check(b,w))
                    for n in (6,7):
                        try:
                            ans = output(b,n,limit=1000)
                        except (ValueError,RecursionError,TimeoutError):
                            continue
                        if type(ans) is int:
                            self.assertEqual(ans,0)
                            count += 1
        self.assertGreater(count,10)


if __name__ == "__main__":
    unittest.main()
