"""Ownership identity tests; actual datatype interoperability also needs Isabelle."""
from pathlib import Path
import json
import hashlib
import sys
import tempfile
import unittest
from unittest.mock import patch
from types import SimpleNamespace

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))
from package_paths import (HEADER_OWNERSHIP_RECEIPT, collect_header_owners, digest,
                           finish_header_ownership, read_header_ownership,
                           validate_header_owner_dependencies)
from package_replay import _definition_replay_args


class HeaderOwnershipTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.root = Path(self.temporary.name)
        self.header = self.root / 'node.h'
        self.header.write_text('struct node { int value; };\n', encoding='utf-8')
        self.source = self.root / 'case.c'
        self.source.write_text('#include "node.h"\n', encoding='utf-8')

    def tearDown(self):
        self.temporary.cleanup()

    def package(self, name, *, kind='header_definition', theory=None, arch='32', endian='big', directory=None):
        directory = directory or self.root / name
        directory.mkdir(parents=True)
        theory = theory or name + '.node_program'
        leaf = theory.rsplit('.', 1)[1]
        root = directory / 'ROOT'
        root.write_text('session ' + name + ' = HOL +\n theories ' +
                        (leaf if kind == 'header_definition' else '"' + theory + '"') + '\n', encoding='utf-8')
        files = {'ROOT': digest(root)}
        theory_text = 'theory ' + leaf + ' imports Main begin datatype node = Node int end\n'
        if kind == 'header_definition':
            target = directory / (leaf + '.thy')
            target.write_text(theory_text, encoding='utf-8')
            files[target.name] = digest(target)
        rows = [['interface_version', '6'], ['input_mode', 'source-annotations'],
                ['input', str(self.header)], ['input_sha256', digest(self.header)],
                ['profile', 'QCP' + arch + ('BE' if endian == 'big' else 'LE')],
                ['input_dependency', str(self.header), digest(self.header)],
                [kind, str(self.header), digest(self.header), arch, endian, theory,
                 hashlib.sha256(theory_text.encode()).hexdigest()]]
        (directory / 'ISABELLE_GOALS.tsv').write_text(''.join('\t'.join(r) + '\n' for r in rows), encoding='utf-8')
        files['ISABELLE_GOALS.tsv'] = digest(directory / 'ISABELLE_GOALS.tsv')
        (directory / 'ISABELLE_FILES.tsv').write_text(''.join(k + '\t' + v + '\n' for k, v in files.items()), encoding='utf-8')
        return directory

    def owners(self, packages=(), **kw):
        return collect_header_owners(self.source, packages=packages, root=self.root, **kw)

    def replace_manifest(self, package, text):
        manifest = package / 'ISABELLE_GOALS.tsv'
        manifest.write_text(text, encoding='utf-8')
        file_manifest = package / 'ISABELLE_FILES.tsv'
        rows = [line.split('\t') for line in file_manifest.read_text(encoding='utf-8').splitlines()]
        file_manifest.write_text(''.join(name + '\t' + (digest(manifest) if name == manifest.name else value)
                                        + '\n' for name, value in rows), encoding='utf-8')

    def test_exact_owner_and_native_echo(self):
        owner = self.package('HeaderNode')
        selected = self.owners([owner])
        self.assertEqual(selected[str(self.header)]['theory'], 'HeaderNode.node_program')
        consumer = self.package('Consumer', kind='header_import', theory='HeaderNode.node_program')
        receipt = finish_header_ownership(consumer, selected)
        self.assertFalse((consumer / 'node_program.thy').exists())
        self.assertEqual(receipt['headers'][0]['theory_sha256'], digest(owner / 'node_program.thy'))
        validate_header_owner_dependencies(consumer)

    def test_replay_preserves_explicit_header_module(self):
        owner = self.package('HeaderNode', theory='HeaderNode.custom_header')
        receipt = finish_header_ownership(owner, {})
        self.assertEqual(_definition_replay_args(self.header, receipt, []),
                         ['--def-file-name=custom_header'])
        with self.assertRaisesRegex(ValueError, 'published identity'):
            _definition_replay_args(self.header, receipt, ['--def-file-name=wrong'])

    def test_replay_preserves_program_module_not_imported_header(self):
        receipt = {'headers': [], 'owned_files': {'node_program.thy': 'hash'},
                   'generated_definitions': {'node_program.thy': 'hash', 'chosen_def.thy': 'hash'}}
        self.assertEqual(_definition_replay_args(self.source, receipt, []),
                         ['--def-file-name=chosen_def'])
        self.assertEqual(_definition_replay_args(self.source, receipt,
                         ['--def-file-name=chosen_def']), ['--def-file-name=chosen_def'])

    def test_replay_rejects_ambiguous_current_module(self):
        receipt = {'headers': [], 'owned_files': {},
                   'generated_definitions': {'one_def.thy': 'hash', 'two_def.thy': 'hash'}}
        with self.assertRaisesRegex(ValueError, 'ambiguous'):
            _definition_replay_args(self.source, receipt, [])

    def test_archived_metadata_retains_identity_and_theory_hash(self):
        owner = self.package('HeaderNode')
        finish_header_ownership(owner, {})
        consumer = self.package('Consumer', kind='header_import', theory='HeaderNode.node_program')
        finish_header_ownership(consumer, self.owners([owner]))
        for package in (owner, consumer):
            (package / 'ISABELLE_GOALS.tsv').unlink()
            (package / 'ISABELLE_FILES.tsv').unlink()
        validate_header_owner_dependencies(consumer)
        self.assertEqual(self.owners([consumer])[str(self.header)]['package'], owner)

    def test_two_owners_are_not_identified_by_same_source_bytes(self):
        one, two = self.package('One'), self.package('Two')
        with self.assertRaisesRegex(ValueError, 'multiple header owners'):
            self.owners([one, two])

    def test_changed_source_is_rejected(self):
        owner = self.package('HeaderNode')
        self.header.write_text('struct node { long value; };\n', encoding='utf-8')
        with self.assertRaisesRegex(ValueError, 'source missing or changed'):
            self.owners([owner])

    def test_wrong_abi_is_rejected(self):
        owner = self.package('HeaderNode')
        with self.assertRaisesRegex(ValueError, 'ABI mismatch'):
            self.owners([owner], arch='64')
        with self.assertRaisesRegex(ValueError, 'ABI mismatch'):
            self.owners([owner], endian='little')

    def test_native_manifest_tampering_is_rejected(self):
        owner = self.package('HeaderNode')
        manifest = owner / 'ISABELLE_GOALS.tsv'
        manifest.write_text(manifest.read_text(encoding='utf-8') + 'status\tchanged\n', encoding='utf-8')
        with self.assertRaisesRegex(ValueError, 'native manifest digest mismatch'):
            self.owners([owner])

    def test_definition_receipt_survives_metadata_archive_and_checks_program_def(self):
        owner = self.package('HeaderNode')
        program_def = owner / 'owner_def.thy'
        program_def.write_text('theory owner_def imports node_program begin end\n', encoding='utf-8')
        manifest = owner / 'ISABELLE_FILES.tsv'
        manifest.write_text(manifest.read_text(encoding='utf-8') + 'owner_def.thy\t' + digest(program_def) + '\n', encoding='utf-8')
        record = finish_header_ownership(owner, {})
        self.assertEqual(record['generated_definitions']['owner_def.thy'], digest(program_def))
        (owner / 'ISABELLE_GOALS.tsv').unlink()
        manifest.unlink()
        validate_header_owner_dependencies(owner)
        program_def.write_text('theory owner_def imports Main begin end\n', encoding='utf-8')
        with self.assertRaisesRegex(ValueError, 'generated definition missing or changed'):
            validate_header_owner_dependencies(owner)

    def test_changed_theory_is_rejected(self):
        owner = self.package('HeaderNode')
        (owner / 'node_program.thy').write_text('theory node_program imports Main begin end', encoding='utf-8')
        with self.assertRaisesRegex(ValueError, 'definition missing or changed'):
            self.owners([owner])

    def test_missing_transitive_owner_is_rejected(self):
        consumer = self.package('Consumer', kind='header_import', theory='Missing.node_program')
        with self.assertRaisesRegex(ValueError, 'no exact owning package'):
            self.owners([consumer])

    def test_native_ignored_owner_is_rejected(self):
        owner = self.package('HeaderNode')
        consumer = self.package('Consumer')
        with self.assertRaisesRegex(ValueError, 'did not echo every'):
            finish_header_ownership(consumer, self.owners([owner]))

    def test_native_changed_identity_is_rejected(self):
        owner = self.package('HeaderNode')
        consumer = self.package('Consumer', kind='header_import', theory='Wrong.node_program')
        with self.assertRaisesRegex(ValueError, 'differs from requested owner'):
            finish_header_ownership(consumer, self.owners([owner]))

    def test_native_changed_parsed_layout_fingerprint_is_rejected(self):
        owner = self.package('HeaderNode')
        consumer = self.package('Consumer', kind='header_import', theory='HeaderNode.node_program')
        manifest = consumer / 'ISABELLE_GOALS.tsv'
        rows = [line.split('\t') for line in manifest.read_text(encoding='utf-8').splitlines()]
        next(r for r in rows if r[0] == 'header_import')[6] = '0' * 64
        self.replace_manifest(consumer, ''.join('\t'.join(r) + '\n' for r in rows))
        with self.assertRaisesRegex(ValueError, 'differs from requested owner'):
            finish_header_ownership(consumer, self.owners([owner]))

    def test_old_header_row_without_parsed_fingerprint_fails_closed(self):
        owner = self.package('HeaderNode')
        manifest = owner / 'ISABELLE_GOALS.tsv'
        rows = [line.split('\t') for line in manifest.read_text(encoding='utf-8').splitlines()]
        next(r for r in rows if r[0] == 'header_definition').pop()
        self.replace_manifest(owner, ''.join('\t'.join(r) + '\n' for r in rows))
        with self.assertRaisesRegex(ValueError, 'invalid generated header ownership row'):
            self.owners([owner])

    def test_archived_receipt_freezes_macro_only_dependencies(self):
        owner = self.package('HeaderNode')
        configuration = self.root / 'configuration.h'
        configuration.write_text('#define ELEMENTS 1\n', encoding='utf-8')
        manifest = owner / 'ISABELLE_GOALS.tsv'
        self.replace_manifest(owner, manifest.read_text(encoding='utf-8') +
                              'input_dependency\t' + str(configuration) + '\t' + digest(configuration) + '\n')
        finish_header_ownership(owner, {})
        manifest.unlink()
        (owner / 'ISABELLE_FILES.tsv').unlink()
        configuration.write_text('#define ELEMENTS 2\n', encoding='utf-8')
        with self.assertRaisesRegex(ValueError, 'generation input missing or changed'):
            validate_header_owner_dependencies(owner)

    def test_local_duplicate_of_import_is_rejected(self):
        consumer = self.package('Consumer', kind='header_import', theory='HeaderNode.node_program')
        (consumer / 'node_program.thy').write_text('theory node_program imports Main begin end', encoding='utf-8')
        with self.assertRaisesRegex(ValueError, 'local duplicate'):
            read_header_ownership(consumer)

    def test_registered_owner_is_discovered_without_an_annotation_import(self):
        owner = self.package('HeaderNode', directory=self.root / 'Isabelle' / 'Strategies' / 'HeaderNode')
        finish_header_ownership(owner, {})
        self.assertEqual(self.owners()[str(self.header)]['package'], owner)

    def test_regenerating_own_package_does_not_import_itself(self):
        owner = self.package('HeaderNode')
        self.assertEqual(self.owners([owner], output=owner), {})

    def test_retained_import_rejects_owner_theory_drift_even_if_owner_republishes(self):
        owner = self.package('HeaderNode')
        consumer = self.package('Consumer', kind='header_import', theory='HeaderNode.node_program')
        finish_header_ownership(consumer, self.owners([owner]))
        target = owner / 'node_program.thy'
        target.write_text(target.read_text(encoding='utf-8') + '(* changed *)\n', encoding='utf-8')
        files = owner / 'ISABELLE_FILES.tsv'
        files.write_text('ROOT\t' + digest(owner / 'ROOT') + '\nnode_program.thy\t' + digest(target)
                         + '\nISABELLE_GOALS.tsv\t' + digest(owner / 'ISABELLE_GOALS.tsv') + '\n', encoding='utf-8')
        with self.assertRaisesRegex(ValueError, 'bytes changed'):
            validate_header_owner_dependencies(consumer)

    def test_retained_receipt_requires_source_identity_not_only_theory(self):
        owner = self.package('HeaderNode')
        finish_header_ownership(owner, {})
        receipt = owner / HEADER_OWNERSHIP_RECEIPT
        record = json.loads(receipt.read_text(encoding='utf-8'))
        record['headers'][0]['theory'] = 'HeaderNode.other_program'
        receipt.write_text(json.dumps(record), encoding='utf-8')
        with self.assertRaisesRegex(ValueError, 'manifest differs'):
            read_header_ownership(owner)

    def test_generation_entrypoint_passes_checked_owner_to_native(self):
        import generate_package
        owner = self.package('HeaderNode')
        output = self.root / 'Consumer'
        def native(command):
            expected = self.owners([owner])[str(self.header)]
            self.assertIn('--isabelle-header-owner=' + str(self.header) + '=HeaderNode.node_program@' + expected['fingerprint'], command)
            self.package('Consumer', kind='header_import', theory='HeaderNode.node_program')
            return SimpleNamespace(returncode=0)
        with patch.object(generate_package.subprocess, 'run', side_effect=native), \
                patch.object(generate_package, 'inspect', return_value=(output, '', [], [], {}, 'QCP32BE')):
            self.assertEqual(generate_package.main(['--input', str(self.source), '--output', str(output),
                '--session', 'Consumer', '--header-owner-package', str(owner),
                '--symexec-command', 'fake-native']), 0)
        validate_header_owner_dependencies(output)

    def test_raw_owner_flag_cannot_bypass_package_validation(self):
        import generate_package
        with patch.object(generate_package.subprocess, 'run') as native:
            with self.assertRaises(SystemExit):
                generate_package.main(['--input', str(self.source), '--output', str(self.root / 'Consumer'),
                    '--session', 'Consumer', '--extra-arg=--isabelle-header-owner=x=Owner.x',
                    '--symexec-command', 'fake-native'])
            native.assert_not_called()


if __name__ == '__main__':
    unittest.main()
