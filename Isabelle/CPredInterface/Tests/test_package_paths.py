"""Portable paths never use historical completion as proof evidence."""
from pathlib import Path
import hashlib
import json
import sys
import tempfile
import unittest
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'tools'))
from package_paths import same_content_path,case_strategy_directories,annotated_library_files


class PackagePathsTests(unittest.TestCase):
    def test_preferred_source_outside_isabelle_directory(self):
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp); source=root/'rules.h'
            source.write_text('/*@ Import Isabelle imports rules_lib */')
            original=root/'local/rules_lib.thy'
            original.parent.mkdir()
            original.write_text('theory rules_lib imports Main begin end')
            self.assertEqual(annotated_library_files(root,[source],preferred=[original.parent]),[original])

    def test_strategy_publication_keeps_original_library_identity(self):
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp); source=root/'rules.h'
            source.write_text('/*@ Import Isabelle imports Strategy_rules.rules_lib */')
            original=root/'Isabelle/examples/demo/rules/rules_lib.thy'
            copy=root/'Isabelle/examples/demo/Strategies/rules/rules_lib.thy'
            for path in (original,copy):
                path.parent.mkdir(parents=True,exist_ok=True)
                path.write_text('theory rules_lib imports Main begin end')
            self.assertEqual(annotated_library_files(root,[source]),[original])
            (copy.parent/'STRATEGY_TASK.json').write_text(json.dumps({'session':'Strategy_rules'}))
            self.assertEqual(annotated_library_files(root,[source]),[original])
            copy.write_text('theory rules_lib imports Main begin lemma changed: True by simp end')
            with self.assertRaisesRegex(ValueError,'ambiguous'):
                annotated_library_files(root,[source])

    def test_strategy_only_library_is_supported_before_and_after_publication(self):
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp); source=root/'rules.h'
            source.write_text('/*@ Import Isabelle imports Strategy_rules.rules_lib */')
            library=root/'Isabelle/examples/demo/Strategies/rules/rules_lib.thy'
            library.parent.mkdir(parents=True)
            library.write_text('theory rules_lib imports Main begin end')
            self.assertEqual(annotated_library_files(root,[source]),[library])
            (library.parent/'STRATEGY_TASK.json').write_text(json.dumps({'session':'Strategy_rules'}))
            self.assertEqual(annotated_library_files(root,[source]),[library])

    def test_repository_source_is_selected_in_current_checkout(self):
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp);source=root/'QCP_examples/demo.c';source.parent.mkdir();source.write_bytes(b'current')
            digest=hashlib.sha256(b'current').hexdigest()
            self.assertEqual(same_content_path('C:/original/QCP_examples/demo.c',digest,repo=root),source)
            source.write_bytes(b'changed')
            with self.assertRaises(ValueError):same_content_path('C:/original/QCP_examples/demo.c',digest,repo=root)

    def test_adjacent_config_requires_matching_bytes(self):
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp);config=root/'case.tsv';config.write_bytes(b'config')
            digest=hashlib.sha256(b'config').hexdigest()
            self.assertEqual(same_content_path('C:/original/Isabelle/examples/maintenance/case.tsv',digest,root,repo=root),config)
            config.write_bytes(b'changed')
            with self.assertRaises(ValueError):same_content_path('C:/original/Isabelle/examples/maintenance/case.tsv',digest,root,repo=root)

    def test_discovery_does_not_require_reports_or_task_owner(self):
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp);case=root/'case';case.mkdir();strategy=root/'Isabelle/Strategies/rules';strategy.mkdir(parents=True)
            (strategy/'ROOT').write_text('session Strategy = HOL + theories rules')
            (strategy/'ISABELLE_GOALS.tsv').write_text('input\tC:/original/QCP_examples/demo/rules.strategies\n')
            (case/'STRATEGY_DEPENDENCIES.json').write_text(json.dumps(dict(format=1,strategy_sources=['QCP_examples/demo/rules.strategies'],check_directories=['Isabelle/Strategies/rules'])))
            self.assertEqual(case_strategy_directories(root,case),[strategy])
            (case/'STRATEGY_DEPENDENCIES.json').write_text(json.dumps(dict(format=1,strategy_sources=['QCP_examples/other.strategies'],check_directories=['Isabelle/Strategies/rules'])))
            with self.assertRaises(ValueError):case_strategy_directories(root,case)


if __name__=='__main__':unittest.main()
