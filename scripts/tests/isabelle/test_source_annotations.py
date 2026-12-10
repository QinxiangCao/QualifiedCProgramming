"""Source-annotation discovery, freezing and entry-point regression tests."""
from pathlib import Path
from contextlib import redirect_stderr
import io
import json
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[3]
sys.path[:0] = [str(ROOT / 'Isabelle/CPredInterface/tools'),
               str(ROOT / '.agents/scripts/verification-orchestrator'),
               str(ROOT / '.agents/scripts/vc-proving')]
from package_paths import source_dependencies, annotated_theories, annotated_library_files, imported_sessions
from spec_freeze import isabelle_annotation_entries, spec_freeze_findings, extract_spec_surface


class SourceAnnotationsTest(unittest.TestCase):
    def test_standard_parent_is_not_a_local_library_file(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            library = root/'Isabelle/examples/case_lib.thy'
            library.parent.mkdir(parents=True)
            library.write_text('theory case_lib imports Main begin end', encoding='utf-8')
            header = root/'case.h'
            header.write_text('/*@ Import Isabelle imports case_lib */', encoding='utf-8')
            self.assertEqual(annotated_library_files(root, [header]), [library])
            header.write_text('/*@ Import Isabelle imports missing_lib */', encoding='utf-8')
            with self.assertRaisesRegex(ValueError, 'missing explicitly imported case theory'):
                annotated_library_files(root, [header])

    def test_generated_library_copy_does_not_change_source_identity(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            original = root/'Isabelle/examples/case/case_lib.thy'
            original.parent.mkdir(parents=True)
            original.write_text('theory case_lib imports "Parent.Theory" begin end', encoding='utf-8')
            source = root/'case.h'
            source.write_text('/*@ Import Isabelle imports Strategy_case.case_lib */', encoding='utf-8')
            self.assertEqual(annotated_library_files(root, [source]), [original])
            copied = root/'Isabelle/examples/Strategies/case/case_lib.thy'
            copied.parent.mkdir(parents=True)
            copied.write_bytes(original.read_bytes())
            (copied.parent/'STRATEGY_TASK.json').write_text('{"format":1}', encoding='utf-8')
            self.assertEqual(annotated_library_files(root, [source]), [original])
            self.assertEqual(annotated_library_files(root, [source], preferred=[copied.parent]), [original])
            (copied.parent/'STRATEGY_TASK.json').unlink()
            (copied.parent/'LIBRARY_SUPPORT_INPUTS.json').write_text(json.dumps([
                {'source':original.relative_to(root).as_posix(),'copy':copied.name}]), encoding='utf-8')
            self.assertEqual(annotated_library_files(root, [source], preferred=[copied.parent]), [original])
            copied.write_text('theory case_lib imports "Other.Theory" begin end', encoding='utf-8')
            with self.assertRaisesRegex(ValueError, 'ambiguous case theory copies'):
                annotated_library_files(root, [source])

    def test_strategy_owned_library_keeps_its_explicit_session_identity(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            original = root/'Isabelle/examples/Strategies/owner/shared_lib.thy'
            original.parent.mkdir(parents=True)
            original.write_text('theory shared_lib imports "Parent.Theory" begin end', encoding='utf-8')
            (original.parent/'STRATEGY_TASK.json').write_text(
                '{"session":"Strategy_owner"}', encoding='utf-8')
            header = root/'case.h'
            header.write_text('/*@ Import Isabelle imports Strategy_owner.shared_lib */', encoding='utf-8')
            self.assertEqual(annotated_library_files(root, [header]), [original])
            for folder, marker, content in [
                    ('Isabelle/examples/a_program', 'LIBRARY_SUPPORT_INPUTS.json', json.dumps([
                        {'source':original.relative_to(root).as_posix(),'copy':original.name}])),
                    ('Isabelle/examples/Strategies/a_consumer', 'STRATEGY_TASK.json',
                     '{"session":"Strategy_consumer"}')]:
                copied = root/folder/original.name
                copied.parent.mkdir(parents=True)
                copied.write_bytes(original.read_bytes())
                (copied.parent/marker).write_text(content, encoding='utf-8')
                self.assertEqual(annotated_library_files(root, [header], preferred=[copied.parent]), [original])

    def test_header_closure_and_real_annotations(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root/'input.c').write_text('#include "header.h"\nconst char *s = "/*@ Import Isabelle imports fake */";\n', encoding='utf-8')
            (root/'header.h').write_text('// #include "missing.h"\n/*@ Import Isabelle imports "Library-Session.Theory" local_lib */\n//@ Import Isabelle unbundle local_notation\n', encoding='utf-8')
            paths = source_dependencies(root/'input.c')
            self.assertEqual([p.name for p in paths], ['input.c', 'header.h'])
            self.assertEqual(annotated_theories(paths), ['Library-Session.Theory','local_lib'])
            self.assertEqual(isabelle_annotation_entries(root/'input.c'), {})

    def test_name_and_bundle_changes_are_frozen(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp)/'case.c'
            original = '/*@ Import Isabelle unbundle local_notation */\n/*@ Printing Isabelle Name f := (Library.f eval_addr_expr) */\n'
            path.write_text(original, encoding='utf-8')
            record = {'baseline':extract_spec_surface(path,None),'functions':[],
                      'isabelle_annotations':{str(path):isabelle_annotation_entries(path)}}
            self.assertEqual(spec_freeze_findings(record,c_file=path,lib_file=None), [])
            path.write_text(original.replace('Library.f','Other.f'),encoding='utf-8')
            self.assertTrue(spec_freeze_findings(record,c_file=path,lib_file=None))
            path.write_text(original.replace('local_notation','wrong_notation'),encoding='utf-8')
            self.assertTrue(spec_freeze_findings(record,c_file=path,lib_file=None))

    def test_root_dependencies_follow_local_library_imports(self):
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp)
            (root/'goal.thy').write_text('theory goal imports local_lib begin end',encoding='utf-8')
            (root/'local_lib.thy').write_text('theory local_lib imports "AUXLib.ListLib" begin end',encoding='utf-8')
            self.assertEqual(imported_sessions(root), ['AUXLib'])

    def test_generation_registry_has_no_semantic_configs(self):
        cases=json.loads((ROOT/'Isabelle/CPredInterface/config/cases.json').read_text(encoding='utf-8'))
        for value in cases.values():
            self.assertNotIn('config',value)
        self.assertNotIn('status',cases['LLM_bench/Algorithms/bubble_sort'])

    def test_removed_cli_options(self):
        import controller_cli
        errors=io.StringIO()
        with redirect_stderr(errors), self.assertRaises(SystemExit):
            controller_cli.build_parser().parse_args(['init-run','--case','c','--target-c-file','c.c','--isabelle-config','old.tsv'])
        self.assertIn('unrecognized arguments: --isabelle-config',errors.getvalue())


if __name__=='__main__': unittest.main()
