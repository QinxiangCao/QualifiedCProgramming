import importlib.util
from pathlib import Path
import unittest
import tempfile
from unittest.mock import patch
import production_inventory
from production_inventory import inventory, theory

class InventoryTests(unittest.TestCase):
    def test_unreferenced_snapshot_duplicates_are_not_production(self):
        with tempfile.TemporaryDirectory() as directory:
            root=Path(directory);(root/'lib/snapshot').mkdir(parents=True)
            (root/'lib/ROOT').write_text('session One = HOL +\n theories Entry\n')
            (root/'lib/Entry.thy').write_text('theory Entry imports Main begin end')
            (root/'lib/snapshot/Entry.thy').write_text('theory Entry imports Main begin end')
            with patch.object(production_inventory,'ISA',root),patch.object(production_inventory,'ROOTS',{'lib':'One'}):
                data=inventory()
            self.assertEqual([r['name'] for r in data['theories']],['One.Entry'])
    def test_imported_snapshot_duplicate_is_rejected(self):
        with tempfile.TemporaryDirectory() as directory:
            root=Path(directory);(root/'lib/snapshot').mkdir(parents=True)
            (root/'lib/ROOT').write_text('session One = HOL +\n theories Entry\n')
            (root/'lib/Entry.thy').write_text('theory Entry imports "snapshot/Entry" begin end')
            (root/'lib/snapshot/Entry.thy').write_text('theory Entry imports Main begin end')
            with patch.object(production_inventory,'ISA',root),patch.object(production_inventory,'ROOTS',{'lib':'One'}):
                with self.assertRaisesRegex(ValueError,'Duplicate active theory'):inventory()
    def test_only_active_headers_are_required_to_parse(self):
        with tempfile.TemporaryDirectory() as directory:
            root=Path(directory);(root/'lib/scratch').mkdir(parents=True)
            (root/'lib/ROOT').write_text('session One = HOL +\n theories Entry\n')
            (root/'lib/Entry.thy').write_text('theory Entry imports Main begin end')
            (root/'lib/scratch/Broken.thy').write_text('unfinished scratch text')
            with patch.object(production_inventory,'ISA',root),patch.object(production_inventory,'ROOTS',{'lib':'One'}):
                self.assertEqual(len(inventory()['theories']),1)
                (root/'lib/Entry.thy').write_text('unfinished active text')
                with self.assertRaisesRegex(ValueError,'Unsupported active theory header'):inventory()
    def test_explicit_sibling_directory_is_owned_without_absorbing_nested_session(self):
        with tempfile.TemporaryDirectory() as directory:
            root=Path(directory);(root/'lib').mkdir();(root/'compat/nested').mkdir(parents=True)
            (root/'lib/ROOT').write_text('session One = HOL +\n directories "../compat"\n theories Entry\n')
            (root/'lib/Entry.thy').write_text('theory Entry imports "../compat/External" begin end')
            (root/'compat/External.thy').write_text('theory External imports Main begin end')
            (root/'compat/nested/Private.thy').write_text('theory Private imports Main begin end')
            with patch.object(production_inventory,'ISA',root),patch.object(production_inventory,'ROOTS',{'lib':'One'}):
                data=production_inventory.inventory()
            names={r['name']for r in data['theories']}
            self.assertEqual(names,{'One.Entry','One.External'})
    def test_nested_production_session_keeps_its_own_theory_identity(self):
        with tempfile.TemporaryDirectory() as directory:
            root=Path(directory);(root/'lib/Support/ieee').mkdir(parents=True)
            (root/'lib/ROOT').write_text('session One = HOL +\n theories Entry\n')
            (root/'lib/Entry.thy').write_text('theory Entry imports Two.Floating begin end')
            (root/'lib/Support/ieee/ROOT').write_text('session Two = HOL +\n theories Floating\n')
            (root/'lib/Support/ieee/Floating.thy').write_text('theory Floating imports Main begin end')
            roots={'lib/Support/ieee':'Two','lib':'One'}
            with patch.object(production_inventory,'ISA',root),patch.object(production_inventory,'ROOTS',roots):
                data=inventory()
            nodes={r['name']:r for r in data['theories']}
            self.assertEqual(set(nodes),{'One.Entry','Two.Floating'})
            self.assertEqual(nodes['One.Entry']['imports'],['Two.Floating'])
            self.assertEqual(nodes['Two.Floating']['path'],'lib/Support/ieee/Floating.thy')

    def test_actual_entrypoint_cover(self):
        data=inventory(); nodes={r['name']:r for r in data['theories']}
        reached=set()
        def visit(n):
            if n in reached:return
            reached.add(n)
            for parent in nodes[n]['imports']:visit(parent)
        for entry in data['entrypoints']:visit(entry)
        self.assertEqual(reached,set(nodes))
        for name in ('AUXLib.BinaryTree','AUXLib.EqDec','AUXLib.ListLib',
                     'MonadLib.StateRelMonad','MonadLib.StateRelMonadErr',
                     'SimpleC_Common.CTypes','ListLib.Length'):
            self.assertIn(name,reached)
        self.assertNotIn('AUXLib.Bool',nodes)
        self.assertEqual(nodes['SimpleC_IEEE_Support.IEEE754Compat_Core']['path'],
                         'SeparationLogic/Support/ieee_support/IEEE754Compat_Core.thy')
        self.assertNotIn('SimpleC_SL.IEEE754Compat_Core',nodes)
        self.assertFalse(any(row['path'].startswith('compat/') for row in data['files']))
        self.assertIn('Context.ancestors_of',theory(data))
        self.assertIn('missing production ancestors',theory(data))

if __name__=='__main__':unittest.main()
