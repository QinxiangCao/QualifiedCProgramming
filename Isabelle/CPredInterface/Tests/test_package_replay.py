"""Source-only replay path regression checks, not kernel proof checks."""
from pathlib import Path
import hashlib
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))
import package_replay
from package_paths import imported_library_files


class ReplayLibraryPaths(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.root = Path(self.temporary.name)
        self.case = self.root / 'Isabelle/examples/case'
        self.case.mkdir(parents=True)
        self.inputs = {
            'ROOT': 'session Case = HOL + theories case_goal\n',
            'case_goal.thy': 'theory case_goal imports case_lib begin end\n',
            'case_lib.thy': 'theory case_lib imports Main begin end\n',
        }
        for name, content in self.inputs.items():
            (self.case / name).write_text(content, encoding='utf-8')
        self.root_patch = patch.object(package_replay, 'ROOT', self.root)
        self.root_patch.start()
        self.replay_paths = []

    def tearDown(self):
        package_replay.reset()
        package_replay._factories.pop(str(self.case.resolve()), None)
        self.root_patch.stop()
        self.temporary.cleanup()

    def generate(self, output):
        self.replay_paths.append(output)
        for name, content in self.inputs.items():
            (output / name).write_text(content, encoding='utf-8')
        # This is the generation resolver that rejected external replay copies.
        found = imported_library_files(self.root, ['case_lib'], preferred=[output])
        self.assertEqual(found, [output / 'case_lib.thy'])
        (output / 'ISABELLE_FILES.tsv').write_text(''.join(
            name + '\t' + hashlib.sha256((output / name).read_bytes()).hexdigest() + '\n'
            for name in self.inputs), encoding='utf-8')
        (output / 'ISABELLE_GOALS.tsv').write_text('interface_version\t6\n', encoding='utf-8')
        (output / 'GENERATION_TOOL.json').write_text('{}', encoding='utf-8')

    def test_case_library_replay_preserves_source_and_os_temp(self):
        os_temp = tempfile.gettempdir()
        before = package_replay.snapshot(self.case)
        package_replay.register(self.case, self.generate)
        view = package_replay.materialize(self.case)
        self.assertEqual((view / 'case_lib.thy').read_bytes(), (self.case / 'case_lib.thy').read_bytes())
        self.assertEqual(package_replay.snapshot(self.case), before)
        self.assertEqual(tempfile.gettempdir(), os_temp)
        package_replay.verify_inputs()
        package_replay.reset()
        self.assertFalse(view.exists())

    def test_replay_still_rejects_changed_published_goal(self):
        package_replay.register(self.case, self.generate)
        (self.case / 'case_goal.thy').write_text('changed goal', encoding='utf-8')
        with self.assertRaisesRegex(ValueError, 'does not regenerate published file'):
            package_replay.materialize(self.case)

    def test_replay_rejects_linked_temporary_base(self):
        outside = self.root / 'outside'
        outside.mkdir()
        try:
            (self.root / '.tmp').symlink_to(outside, target_is_directory=True)
        except OSError as error:
            self.skipTest(str(error))
        package_replay.register(self.case, self.generate)
        with self.assertRaisesRegex(ValueError, 'linked package replay directory'):
            package_replay.materialize(self.case)


if __name__ == '__main__':
    unittest.main()
