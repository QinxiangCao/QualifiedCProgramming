"""Local case-library protection and default name-policy regression tests."""
import importlib.util
import json
import sys
import tempfile
import unittest
from pathlib import Path

ROOT=Path(__file__).resolve().parents[3]
TOOLS=ROOT/'Isabelle/CPredInterface/tools'
sys.path.insert(0,str(TOOLS))
spec=importlib.util.spec_from_file_location('case_checker',TOOLS/'check_generated.py')
checker=importlib.util.module_from_spec(spec);spec.loader.exec_module(checker)


class SupportTests(unittest.TestCase):
    def test_transitive_library_support_receipt_is_checked(self):
        with tempfile.TemporaryDirectory() as temporary:
            directory=Path(temporary)
            source=directory/'Shared.thy'
            source.write_text('theory Shared imports Main begin end',encoding='utf-8')
            row=dict(copy=source.name,sha256=checker.digest(source))
            (directory/'LIBRARY_SUPPORT_INPUTS.json').write_text(json.dumps([row]),encoding='utf-8')
            self.assertEqual(checker.validate_sources(directory,[],{},'goals'),[source])
            source.write_text('changed',encoding='utf-8')
            with self.assertRaisesRegex(ValueError,'changed or missing case support copy'):
                checker.validate_sources(directory,[],{},'templates')

    def test_default_has_no_reserved_names_or_old_case_session(self):
        text=(ROOT/'QCP_examples/LLM_bench/Algorithms/bubble_sort/bubble_sort.c').read_text(encoding='utf-8')
        self.assertNotIn('reserved_theory',text)
        self.assertNotIn('session InsertionSort',text)
        self.assertIn('Import Isabelle imports bubble_sort_lib',text)

    def test_support_copy_must_match_recorded_digest(self):
        with tempfile.TemporaryDirectory() as temporary:
            directory=Path(temporary)
            p=directory/'case_lib.thy';p.write_text('library input',encoding='utf-8')
            row=dict(copy=p.name,sha256=checker.digest(p))
            (directory/'SUPPORT_INPUTS.json').write_text(json.dumps([row]),encoding='utf-8')
            self.assertEqual(checker.validate_sources(directory,[],{},'goals'),[p])
            p.write_text('modified input',encoding='utf-8')
            with self.assertRaisesRegex(ValueError,'changed or missing case support copy'):
                checker.validate_sources(directory,[],{},'goals')

    def test_support_receipt_cannot_escape_case_directory(self):
        with tempfile.TemporaryDirectory() as temporary:
            directory=Path(temporary)
            (directory/'SUPPORT_INPUTS.json').write_text(json.dumps([dict(copy='../outside.thy',sha256='0'*64)]),encoding='utf-8')
            with self.assertRaisesRegex(ValueError,'changed or missing case support copy'):
                checker.validate_sources(directory,[],{},'templates')


if __name__=='__main__': unittest.main()
