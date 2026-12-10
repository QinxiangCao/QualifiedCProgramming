"""Test deterministic annotation candidates without changing source formulas."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent / "Support"))
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
from compare_type_annotations import annotation_spans, definitions, ml_string


class AnnotationTests(unittest.TestCase):
    def marked(self, source):
        data = source.encode("utf-8")
        return [data[a:b].decode("utf-8") for a, b in annotation_spans(source)]

    def test_binder_is_not_an_expression_candidate(self):
        self.assertEqual(self.marked(r"(\<forall>x::int. x = (0::int))"), ["::int"])

    def test_parenthesized_mixed_binders_are_retained(self):
        self.assertEqual(self.marked(r"(\<forall>(x::int) (xs::int list). x = (0::int))"), ["::int"])
        self.assertEqual(self.marked(r"EX (x::int). F (x::int)"), ["::int"])

    def test_nested_type_and_unicode_offsets(self):
        self.assertEqual(self.marked("(λx. x) = (f :: (int ⇒ bool))"), [":: (int ⇒ bool)"])

    def test_literal_colons_are_not_annotations(self):
        self.assertEqual(self.marked("(''::int)'' = s) ∧ ((0::int) = 0)"), ["::int"])

    def test_definition_order_and_signatures(self):
        self.assertEqual(definitions('definition g :: "bool" where "g = ((0::int) = 0)"'),
                         [("g", '"bool"', "g = ((0::int) = 0)")])

    def test_ml_byte_escaping(self):
        self.assertEqual(ml_string('\\<forall>\n"'), '"\\092<forall>\\010\\034"')


if __name__ == "__main__":
    unittest.main()
