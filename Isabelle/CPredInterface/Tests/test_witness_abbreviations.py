"""Generated witness declaration and audit structure checks."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))
from check_generated import witness_declarations


class WitnessDeclarations(unittest.TestCase):
    def body(self, declaration):
        return ('theory case_goal imports Main begin\n'
                '(* definition ignored :: bool where "ignored = True" *)\n'
                'locale case_goal_Operations = begin\n' + declaration + '\nend\nend')

    def test_order_types_and_comments(self):
        body = self.body('abbreviation one :: "bool" where "one \\<equiv> True"\n'
                         'abbreviation pair :: "\'a itself => \'b itself => bool" '
                         'where "pair TYPE(\'a) TYPE(\'b) \\<equiv> True"')
        self.assertEqual(list(witness_declarations(body, 'case_goal')), ['one', 'pair'])

    def test_definition_rejected(self):
        with self.assertRaisesRegex(ValueError, 'must be an abbreviation'):
            witness_declarations(self.body('definition one :: bool where "one = True"'), 'case_goal')

    def test_duplicate_rejected(self):
        declaration = 'abbreviation one :: bool where "one \\<equiv> True"\n'
        with self.assertRaisesRegex(ValueError, 'duplicate'):
            witness_declarations(self.body(declaration * 2), 'case_goal')

    def test_wrong_owner_rejected(self):
        with self.assertRaisesRegex(ValueError, 'operation locale'):
            witness_declarations(self.body(''), 'another_goal')

    def test_cartouche_is_not_a_declaration(self):
        body = self.body('text \\<open>definition fake :: bool where "fake = True"\\<close>\n'
                         'abbreviation one :: bool where "one \\<equiv> True"')
        self.assertEqual(list(witness_declarations(body, 'case_goal')), ['one'])


if __name__ == '__main__':
    unittest.main()
