"""Check generated ROOT session references without conflating them with symbols."""
import importlib.util
from pathlib import Path
import sys
import unittest
from unittest.mock import patch


ROOT = Path(__file__).resolve().parents[3]
TOOLS = ROOT / 'Isabelle/CPredInterface/tools'
SPEC = importlib.util.spec_from_file_location('generated_session_check', TOOLS / 'check_generated.py')
CHECK = importlib.util.module_from_spec(SPEC)
with patch.object(sys, 'path', [str(TOOLS), *sys.path]):
    SPEC.loader.exec_module(CHECK)


class SessionNamesTests(unittest.TestCase):
    def test_quoted_dependency_style_name_is_not_truncated(self):
        root = 'session "Printer-Case" = SimpleC_Printer_Interface +\n'
        self.assertEqual(CHECK.root_session_names(root), ['Printer-Case'])

    def test_plain_session_and_multiple_headers(self):
        root = 'session Existing_Case = HOL +\nsession "Other-Case" = HOL +\n'
        self.assertEqual(CHECK.root_session_names(root), ['Existing_Case', 'Other-Case'])

    def test_invalid_header_is_not_a_valid_prefix(self):
        self.assertEqual(CHECK.root_session_names('session Printer-Case trailing = HOL +'), [])

    def test_check_root_quotes_names_and_parent(self):
        root = CHECK.check_session_root('Printer-Case_Audit', '"Printer-Extra"',
                                        ['Case_Goal'], parent='Printer-Parent')
        self.assertIn('session "Printer-Case_Audit" = "Printer-Parent" +', root)
        self.assertIn(' sessions "Printer-Extra"\n', root)
        self.assertEqual(CHECK.root_session_names(root), ['Printer-Case_Audit'])

    def test_simple_names_keep_existing_root_form(self):
        self.assertTrue(CHECK.check_session_root('Case_Audit', '', ['Case_Goal']).startswith(
            'session Case_Audit = SimpleC_Printer_Interface +\n'))

    def test_root_command_injection_is_rejected(self):
        for name in ('Case" +\nsession Other', 'Case/Other', 'Case\\Other', 'Case Other'):
            with self.subTest(name=name):
                with self.assertRaises(ValueError):
                    CHECK.root_session_reference(name)


if __name__ == '__main__':
    unittest.main()
