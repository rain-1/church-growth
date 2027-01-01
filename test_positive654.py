import unittest

import atlas
import blc
import positive
import positive654 as ceiling
import rank
import words


class PositiveSizes(unittest.TestCase):
    def test_examples(self):
        ceiling.check()
        for policy in ceiling.POLICIES:
            p = positive.attempt(atlas.I, policy, 3000)
            self.assertTrue(ceiling.verify(atlas.I, p))
            self.assertEqual(ceiling.classify(atlas.I, p), "primitive")

    def test_replay(self):
        t = blc.parse(ceiling.EXAMPLES["arrows"][0])
        p = positive.attempt(t, "arrows", 3000)
        for q in (None, {}, "arrows", dict(p, rule="normal"), dict(p, judgments=22),
                  dict(p, policy="bad"), dict(p, invariants=1)):
            self.assertFalse(ceiling.verify(t, q))
        self.assertFalse(ceiling.verify(atlas.OMEGA, p))
        self.assertFalse(ceiling.verify(0, p))
        self.assertIsNone(ceiling.prove(0))

    def test_specialists(self):
        for bits, policy, rule, expected in (
            ("0001100000011001110001110", "families", "wrapped-test", "primitive"),
            ("00011000000111100111000110", "orbits", "neutral-power", "primitive"),
            ("000110000001100001111011110", "closure", "neutral-powers", "primitive"),
            ("000110000000011111001111010", "closure", "constant-tower", "primitive"),
            ("0001100101100001101100000110", "words", "projection-algebra", "primitive"),
            ("0001100000011001110000111010", "words", "map-lift", "primitive"),
            ("0001100000011001110000110110", "words", "map-lift", "omega-twice"),
            ("0000010101110000110110110110", "words", "word", "primitive"),
            ("0001100101100001100000111010", "words", "word", "omega-twice"),
            ("0001100000011110010111011010", "words", "word-map", "primitive"),
            ("0000011100000011001110001110", "words", "word-map", "omega-twice"),
            ("0001011000000101110100011010", "words", "seeded-map", "omega-twice"),
            ("00011000011100001011100011010", "rank", "nested-map", "omega-twice"),
            ("00011001011000000111001101010", "rank", "map-power", "primitive"),
            ("01000110100000010101101101010", "rank", "numeral-thread", "omega-twice"),
        ):
            with self.subTest(bits=bits):
                t = blc.parse(bits)
                p = positive.attempt(t, policy, 3000)
                self.assertEqual(p["rule"], rule)
                self.assertEqual(ceiling.classify(t, p), expected)
                self.assertEqual(ceiling.prove(t), expected)

    def test_numeral_actions(self):
        for j, pair in enumerate(rank.PAIRS):
            t = ((((0, ((pair,),)), 0), 0),)
            p = rank.prove(t)
            self.assertEqual(ceiling.classify(t, p),
                             "omega-twice" if j == 4 else "primitive")
            if j in (0, 4):
                t = atlas.diagonal(((0, (pair,)),))
                self.assertEqual(ceiling.classify(t, rank.prove(t)),
                                 "omega-twice" if j == 4 else "primitive")

    def test_depth(self):
        env = (words.W,)
        self.assertEqual(ceiling._depth(((0, 1),), env, (5,), 0), 6)
        self.assertEqual(ceiling._depth(((1, 0),), env, (5,), 0), 5)
        self.assertEqual(ceiling._depth((0, 1), env * 2, (5, 2), 0), 4)
        with self.assertRaises(ceiling.NoDepth):
            ceiling._depth((0, 1), (words.MAP, words.W), (2, 3), 2)
