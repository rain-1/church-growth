import unittest

from phase_search49 import CHAIN, boundary, certificate, check, exhaustive, nearest, synthesize


class ScheduleSearch(unittest.TestCase):
    def test_exact(self):
        self.assertEqual(exhaustive(), 30)

    def test_shape(self):
        for p in range(3, 65):
            row = ("H", "H", "RL", "OAH") + (CHAIN,)*(2*p-5) + ("R",)
            self.assertEqual(synthesize(p), row)
            cert = certificate(p)
            self.assertEqual(cert["count"], 6*5**(2*p-5))
            self.assertEqual(cert["wiring"], (1, 0))
            self.assertEqual(cert["observation"], "M -> H")
            self.assertEqual(cert["word"], "HHLO" + "HR"*(p-2))

    def test_obligations(self):
        new = "HHLO" + "HR"*9
        old = "HRLO" + "HR"*9
        self.assertEqual(nearest(synthesize(11, "fixed")), old)
        self.assertEqual(check(old), ["renewal"])
        self.assertEqual(check(new), [])
        self.assertEqual(check(new, "rigid"), ["guard"])
        self.assertEqual(nearest(synthesize(11, "rigid")), "HHRO" + "HR"*9)
        self.assertIn("ceiling", check("HHLRHR"))
        self.assertIn("return", check("RHLOHR"))
        self.assertIn("last application", check("RHLOHR"))
        self.assertIn("outer reset", check("HHLOHH"))
        self.assertEqual(check("HHROHR", "rigid"), [])

    def test_reject(self):
        for word in ("HHLO", "HHLOHRA", "HHZOHR", "HHLO"*40):
            with self.assertRaises(ValueError):
                check(word)
        for p in (True, 1, 2, 65):
            with self.assertRaises(ValueError):
                synthesize(p)
        with self.assertRaises(ValueError):
            synthesize(11, "guess")

    def test_boundary(self):
        self.assertEqual(len(boundary()[2]), 5)


if __name__ == "__main__":
    unittest.main()
