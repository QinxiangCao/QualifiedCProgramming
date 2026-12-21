"""Structural and worker-edit tests; these do not substitute for kernel checks."""
from pathlib import Path
import json
import sys
import subprocess
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent / 'Support'))
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))
from proof_manifest import tokens, declarations, check_edit
from check_generated import inspect, validate_sources, digest, goal_application, registered_source_inputs, shared_source_imports, check_session_root, localize_template_sorries, template_dependency_copies, imported_source_contracts
from test_workflow_mutations import primary_manual_declaration


class InterfaceGenerationTests(unittest.TestCase):
    library = Path(__file__).resolve().parents[1]
    generator = library / 'tools/generate_interface.py'
    generated = ('IsabellePrinterPrelude.thy', 'Printer_String_Instances.thy',
                 'config/PROFILES.json')

    def test_imported_source_contracts_cover_each_source_module(self):
        contracts = imported_source_contracts()
        expected = {
            'SimpleCSeparationLogic.' + module + str(bits) + '.literal_pool_contract'
            for module in ('CRules', 'naiver_C_Rules', 'naive_C_Rules', 'Snaive_C_Rules')
            for bits in (32, 64)}
        self.assertEqual({row['declaration'] for row in contracts}, expected)
        self.assertEqual(len(contracts), len(expected))
        self.assertTrue(all(row['scope'] == 'imported-source-contract' for row in contracts))
        # Exclusions belonged to the removed CNotation.fixed_source_contract.
        # No literal-pool declaration may hide an address or layout dependency.
        for row in contracts:
            self.assertEqual(set(row), {'declaration', 'scope', 'condition'})
            self.assertIn('five StringLibSig laws', row['condition'])

    def test_literal_pool_binding_is_shared_only_within_architecture(self):
        profiles = json.loads((self.library / 'config/PROFILES.json').read_text(encoding='utf-8'))['profiles']
        for bits in (32, 64):
            expected = 'SimpleCSeparationLogic.naive_C_Rules' + str(bits)
            self.assertEqual(profiles['QCP' + str(bits) + 'BE']['literal_pool_module'], expected)
            self.assertEqual(profiles['QCP' + str(bits) + 'LE']['literal_pool_module'], expected)
        self.assertNotEqual(profiles['QCP32BE']['literal_pool_module'],
                            profiles['QCP64BE']['literal_pool_module'])

    def test_private_operation_builder_uses_implementation_element_interfaces(self):
        text=(self.library/'IsabellePrinterPrelude.thy').read_text(encoding='utf-8')
        for tag in ('Bool','Char','UChar','Short','UShort','Int','UInt','Int64','UInt64',
                    'Int128','UInt128','Ptr','Float','Double','LongDouble'):
            self.assertIn('Cell: Store'+tag+'AsElement_Internal ',text)
            self.assertNotIn('Cell: Store'+tag+'AsElement ',text)

    def run_generator(self, *args):
        return subprocess.run([sys.executable, '-B', str(self.generator), *map(str, args)],
                              capture_output=True, encoding='utf-8', errors='strict', timeout=30)

    def official_hashes(self):
        return {name: digest(self.library / name) for name in self.generated}

    def test_official_interface_check_is_read_only(self):
        before = self.official_hashes()
        result = self.run_generator('--check')
        self.assertEqual(self.official_hashes(), before)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_isolated_regeneration_matches_all_official_outputs(self):
        before = self.official_hashes()
        with tempfile.TemporaryDirectory() as tmp:
            directory = Path(tmp)
            result = self.run_generator('--output-directory', directory)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            actual = {p.relative_to(directory).as_posix() for p in directory.rglob('*') if p.is_file()}
            self.assertEqual(actual, set(self.generated))
            for name in self.generated:
                # Only CRLF/LF differences are ignored; no term normalization.
                self.assertEqual((directory / name).read_text(encoding='utf-8'),
                                 (self.library / name).read_text(encoding='utf-8'), name)
                self.assertNotIn(b'\r', (directory / name).read_bytes())
            hashes = {name: digest(directory / name) for name in self.generated}
            result = self.run_generator('--check', '--output-directory', directory)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            self.assertEqual(hashes, {name: digest(directory / name) for name in self.generated})
        self.assertEqual(self.official_hashes(), before)

    def test_missing_address_parser_and_bundle_are_rejected(self):
        before = self.official_hashes()
        with tempfile.TemporaryDirectory() as tmp:
            directory = Path(tmp)
            result = self.run_generator('--output-directory', directory)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            prelude = directory / 'IsabellePrinterPrelude.thy'
            text = prelude.read_text(encoding='utf-8')
            for first, following in (
                ('\nparse_translation \\<open>', '\nbundle qcp_c_notation'),
                ('\nbundle qcp_c_notation', '\nbundle qcp_integer_notation'),
            ):
                with self.subTest(removed=first):
                    start = text.index(first)
                    end = text.index(following, start)
                    prelude.write_text(text[:start] + text[end:], encoding='utf-8', newline='\n')
                    mutated = digest(prelude)
                    result = self.run_generator('--check', '--output-directory', directory)
                    self.assertNotEqual(result.returncode, 0)
                    self.assertIn('generated interface differs:', result.stdout + result.stderr)
                    self.assertEqual(digest(prelude), mutated)
        self.assertEqual(self.official_hashes(), before)


class WorkflowTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory(); self.root = Path(self.tmp.name)
    def tearDown(self): self.tmp.cleanup()
    def test_pending_strategy_templates_use_proof_local_copies(self):
        package=self.root/'strategy';package.mkdir()
        proof=package/'rules_strategy_proof.thy'
        proof.write_text('theory rules_strategy_proof imports Main begin\nlemma p: "True" sorry\nend\n',encoding='utf-8')
        goal=package/'rules_strategy_goal.thy'
        goal.write_text('theory rules_strategy_goal imports Main begin end',encoding='utf-8')
        (package/'ISABELLE_GOALS.tsv').write_text('interface_version\t5\n',encoding='utf-8')
        (package/'ROOT').write_text('session Strategy_rules = HOL +\n options [quick_and_dirty=false]\n theories rules_strategy_proof\n',encoding='utf-8')
        original={p.name:digest(p) for p in package.iterdir()}
        with patch('check_generated.inspect',return_value=(package,'',[],[('p','strategy')],{proof.name:'unused'},'QCP32BE')):
            directories,inputs,copies=template_dependency_copies([package],self.root/'copies')
        self.assertEqual(original,{p.name:digest(p) for p in package.iterdir()})
        rewritten=(directories[0]/proof.name).read_text(encoding='utf-8')
        self.assertIn('using [[quick_and_dirty=true]] sorry',rewritten)
        self.assertNotIn('declare [[quick_and_dirty=true]]',rewritten)
        self.assertEqual((directories[0]/goal.name).read_bytes(),goal.read_bytes())
        self.assertEqual(inputs[str(proof)],original[proof.name])
        self.assertNotEqual(copies[str(proof)],original[proof.name])
    def write(self, name, text):
        path = self.root / name; path.write_text(text, encoding='utf-8'); return path
    def test_mutation_targets_registered_primary_not_first_split(self):
        self.write('ISABELLE_GOALS.tsv', 'goal\tf_split_goal_1\tsplit\ngoal\tf\tprimary-manual\n')
        manual = self.write('case_proof_manual.thy', 'theory T imports Main begin\nlemma proof_of_f_split_goal_1: True by simp\nlemma proof_of_f: True by simp\nend\n')
        self.assertEqual(primary_manual_declaration(self.root, manual)['name'], 'proof_of_f')
    def test_check_session_never_skips_package_generated_proofs(self):
        for name in ('Case_Goals', 'Case_Templates', 'Case_Project', 'Case_Strict'):
            root = check_session_root(name, 'External_Strategy', ['case_goal', 'Printer_VC_Audit'])
            self.assertIn('quick_and_dirty=false', root)
            self.assertNotIn('quick_and_dirty=true', root)
            self.assertIn('sessions External_Strategy', root)
            self.assertIn('theories case_goal Printer_VC_Audit', root)
        self.assertNotIn(' sessions ', check_session_root('Case', '', ['case_goal']))
    def test_placeholder_configuration_is_proof_local_and_preserves_statements(self):
        text = 'theory T imports Main begin\n(* sorry *)\ntext ‹sorry›\nlemma a: "True" sorry\nlemma b: "True" by simp\nend\n'
        staged = localize_template_sorries(text)
        self.assertEqual(staged.count('using [[quick_and_dirty=true]] sorry'), 1)
        self.assertIn('(* sorry *)\ntext ‹sorry›', staged)
        before = self.write('before.thy', text)
        after = self.write('after.thy', staged)
        self.assertEqual([d['header'] for d in declarations(before)], [d['header'] for d in declarations(after)])
        self.assertIn('lemma b: "True" by simp', staged)
    def test_comments_and_strings_are_not_proof_commands(self):
        values = [t[0] for t in tokens('(* sorry (* oops *) *) "sorry" lemma x: "True" by simp')]
        self.assertNotIn('sorry', values); self.assertIn('"sorry"', values)
    def test_strategy_type_arguments_preserve_order(self):
        rows=[['type_parameter','rule','B',"'b",'hol-nonempty-type'],
              ['type_parameter','rule','A',"'a",'hol-nonempty-type']]
        self.assertEqual(goal_application('rule',rows,True),"vc.rule TYPE('b) TYPE('a)")
    def test_strategy_type_parameter_merge_is_rejected(self):
        rows=[['type_parameter','rule','B',"'a",'hol-nonempty-type'],
              ['type_parameter','rule','A',"'a",'hol-nonempty-type']]
        with self.assertRaises(ValueError):goal_application('rule',rows)
    def test_changed_source_header_is_rejected(self):
        header=self.write('types.h','/* type declaration */')
        rows=[['input_dependency',str(header),digest(header)]]
        self.assertIn(str(header.resolve()),registered_source_inputs(rows))
        header.write_text('/* changed type declaration */')
        with self.assertRaises(ValueError):registered_source_inputs(rows)
    def test_cartouches_keep_binding_text(self):
        self.assertEqual(tokens('‹proof ‹qed› sorry›')[0][0], '‹proof ‹qed› sorry›')
    def test_nested_comment_rejected(self):
        with self.assertRaises(ValueError): tokens('(* unclosed')
    def test_shared_theory_uses_exact_imported_ancestor(self):
        lib = self.write('case_lib.thy', 'theory case_lib imports Main begin lemma x: "True" by simp end')
        goal = self.write('case_goal.thy', 'theory case_goal imports "Rules.case_lib" begin end')
        dependency = self.root / 'dependency'; dependency.mkdir()
        (dependency / 'ROOT').write_text('session Rules = HOL +\n theories case_lib\n', encoding='utf-8')
        external = dependency / lib.name; external.write_bytes(lib.read_bytes())
        aliases, inputs = shared_source_imports([lib, goal], [dependency])
        self.assertEqual(aliases, {'case_lib': 'Rules.case_lib'})
        self.assertEqual(inputs, {str(external): digest(lib)})
        external.write_text(lib.read_text() + '\n(* different source *)', encoding='utf-8')
        with self.assertRaisesRegex(ValueError, 'differs'):
            shared_source_imports([lib, goal], [dependency])
    def test_shared_theory_does_not_guess_instance_or_accept_ambiguity(self):
        lib = self.write('case_lib.thy', 'theory case_lib imports Main begin end')
        goal = self.write('case_goal.thy', 'theory case_goal imports Main begin end')
        self.assertEqual(shared_source_imports([lib, goal], []), ({}, {}))
        goal.write_text('theory case_goal imports "Rules.case_lib" begin end', encoding='utf-8')
        with self.assertRaisesRegex(ValueError, 'missing or ambiguous'):
            shared_source_imports([lib, goal], [])
    def test_shared_global_program_reuses_exact_source_only(self):
        from strategy_heap_cache import audit_source_imports
        import check_generated
        local = self.write('pair_c_program.thy', 'theory pair_c_program imports Main begin end')
        dep = self.root / 'dependency'; dep.mkdir()
        root = dep / 'ROOT'
        root.write_text('session Pair = HOL +\n theories pair_c_program (global)\n', encoding='utf-8')
        remote = dep / local.name
        remote.write_bytes(local.read_bytes())
        aliases, inputs = shared_source_imports([local], [dep])
        self.assertEqual(aliases, {'pair_c_program': 'pair_c_program'})
        self.assertEqual(inputs, {str(remote): digest(local), str(root): digest(root)})
        self.assertEqual(audit_source_imports('Pair', [remote], [dep], check_generated),
                         (aliases, inputs))
    def test_shared_global_program_rejects_different_source(self):
        local = self.write('pair_h_program.thy', 'theory pair_h_program imports Main begin end')
        dep = self.root / 'dependency'; dep.mkdir()
        root = dep / 'ROOT'
        (dep / local.name).write_bytes(local.read_bytes() + b'\n(* different layout *)')
        root.write_text('session Pair = HOL +\n theories pair_h_program\n', encoding='utf-8')
        self.assertEqual(shared_source_imports([local], [dep]), ({}, {}))
        root.write_text('session Pair = HOL +\n theories pair_h_program (global)\n', encoding='utf-8')
        with self.assertRaisesRegex(ValueError, 'differs from global owner'):
            shared_source_imports([local], [dep])
    def test_only_registered_strategy_owns_program_and_root_is_replayable(self):
        from package_paths import finalize_generated_imports
        root = self.write('ROOT', 'session Strategy_sll = HOL +\n  theories sll_strategy_goal\n')
        manifest = self.write('ISABELLE_FILES.tsv',
                              'sll_strategy_goal.thy\tg\nsll_def_h_program.thy\th\n'
                              'sll_c_program.thy\tc\nprivate_c_program.thy\tp\nROOT\tr\n')
        finalize_generated_imports(self.root)
        expected = root.read_bytes()
        self.assertIn(b'sll_def_h_program (global) sll_c_program (global)', expected)
        self.assertNotIn(b'private_c_program', expected)
        self.assertIn('ROOT\t' + digest(root), manifest.read_text(encoding='utf-8'))
        finalize_generated_imports(self.root)
        self.assertEqual(root.read_bytes(), expected)
        unrelated = 'session Strategy_other = HOL +\n  theories sll_strategy_goal\n'
        root.write_text(unrelated, encoding='utf-8')
        finalize_generated_imports(self.root)
        self.assertEqual(root.read_text(encoding='utf-8'), unrelated)
    def test_source_only_replay_keeps_explicit_library_in_repository(self):
        import package_replay
        from package_paths import imported_library_files
        repository = self.root.resolve()
        package = repository / 'case'
        package.mkdir()
        def regenerate(directory):
            theory = directory / 'LocalLib.thy'
            theory.write_text('theory LocalLib imports Main begin end', encoding='utf-8')
            self.assertEqual(imported_library_files(repository, ['LocalLib'], [directory]), [theory])
            (directory / 'ISABELLE_FILES.tsv').write_text('', encoding='utf-8')
            (directory / 'ISABELLE_GOALS.tsv').write_text('', encoding='utf-8')
            (directory / 'GENERATION_TOOL.json').write_text('{}', encoding='utf-8')
        with patch.object(package_replay, 'ROOT', repository), \
             patch.dict(package_replay._factories, {str(package): regenerate}):
            self.addCleanup(package_replay.reset)
            self.assertTrue(package_replay.materialize(package).is_dir())
    def test_source_only_replay_rejects_changed_program_without_receipt(self):
        import package_replay
        local = self.write('pair_h_program.thy', 'theory pair_h_program imports Main begin end')
        def regenerate(directory):
            actual = directory / local.name
            actual.write_bytes(local.read_bytes() + b'\n(* changed layout *)')
            (directory / 'ISABELLE_FILES.tsv').write_text(
                actual.name + '\t' + digest(actual) + '\n', encoding='utf-8')
        with patch.dict(package_replay._factories, {str(self.root.resolve()): regenerate}):
            with self.assertRaisesRegex(ValueError, 'does not regenerate published file: pair_h_program'):
                package_replay.materialize(self.root)
    def pair(self, body='by simp', suffix='end'):
        a=self.write('a.thy','theory T imports Main begin\nlemma x [proofs]: "True" sorry\nend\n')
        b=self.write('b.thy','theory T imports Main begin\nlemma x [proofs]: "True" '+body+'\n'+suffix+'\n')
        return a,b
    def test_worker_body_can_change(self): check_edit(*self.pair())
    def test_worker_structured_body_can_change(self): check_edit(*self.pair('proof -\n show ?thesis by simp\nqed'))
    def test_worker_unfolding_is_proof_body(self): check_edit(*self.pair('unfolding True_def by simp'))
    def test_worker_apply_body_can_change(self): check_edit(*self.pair('apply simp\ndone'))
    def test_worker_apply_by_body_can_change(self): check_edit(*self.pair('apply (rule TrueI)\nby simp'))
    def test_unfinished_apply_cannot_consume_the_next_theorem(self):
        with self.assertRaises(ValueError): check_edit(*self.pair('apply simp\nlemma y: "True" apply simp\ndone'))
    def test_worker_statement_cannot_change(self):
        a,b=self.pair(); b.write_text(b.read_text().replace('"True"','"False"'))
        with self.assertRaises(ValueError): check_edit(a,b)
    def test_worker_context_cannot_change(self):
        a,b=self.pair(); b.write_text(b.read_text().replace('begin','begin\ncontext assumes H: "False" begin',1))
        with self.assertRaises(ValueError): check_edit(a,b)
    def test_worker_registration_cannot_change(self):
        a,b=self.pair(); b.write_text(b.read_text().replace('[proofs]','[other]'))
        with self.assertRaises(ValueError): check_edit(a,b)
    def test_worker_post_body_declaration_cannot_change(self):
        with self.assertRaises(ValueError): check_edit(*self.pair(suffix='ML ‹bad›\nend'))
    def package(self):
        self.write('ROOT','session Case = SimpleC_Printer_Interface +\n theories case_goal case_proof_auto case_proof_manual case_goal_check\n')
        self.write('case_goal.thy','theory case_goal imports Main begin\nnamed_theorems case_goal_vc_proofs\nlocale case_goal_Operations = begin\nabbreviation a :: bool where "a \\<equiv> True"\nabbreviation m :: bool where "m \\<equiv> True"\nend\nlocale VC_Correct =\n assumes proof_of_a: "a" and proof_of_m: "m"\nend\n')
        self.write('case_proof_auto.thy','theory case_proof_auto imports case_goal begin\nlemma proof_of_a [case_goal_vc_proofs]: "vc.a" sorry\nend\n')
        self.write('case_proof_manual.thy','theory case_proof_manual imports case_goal begin\nlemma proof_of_m [case_goal_vc_proofs]: "vc.m" by simp\nend\n')
        self.write('case_goal_check.thy','theory case_goal_check imports case_proof_auto case_proof_manual begin end\n')
        self.write('ISABELLE_GOALS.tsv','interface_version\t6\ninput_mode\tsource-annotations\nmodel\tFunAssertion.SL.model\nprofile\tQCP32BE\ngoal\ta\tprimary-auto\ngoal\tm\tprimary-manual\n')
        self.write('ISABELLE_FILES.tsv',''.join(p.name+'\t'+digest(p)+'\n' for p in self.root.iterdir() if p.suffix=='.thy' or p.name in ('ROOT','ISABELLE_GOALS.tsv')))
        return inspect(self.root)
    def test_old_generated_model_version_requires_regeneration(self):
        self.package()
        manifest=self.root/'ISABELLE_GOALS.tsv'
        manifest.write_text(manifest.read_text().replace('interface_version\t6','interface_version\t5'))
        with self.assertRaisesRegex(ValueError, 'regenerate'):
            inspect(self.root)
    def test_model_identity_cannot_be_relabelled(self):
        self.package()
        manifest=self.root/'ISABELLE_GOALS.tsv'
        manifest.write_text(manifest.read_text().replace('FunAssertion.SL.model','ConAssertion.model'))
        with self.assertRaisesRegex(ValueError, 'model'):
            inspect(self.root)
    def test_project_allows_generated_auto_seed(self):
        directory,_,_,entries,files,_=self.package(); validate_sources(directory,entries,files,'project')
    def test_selected_split_cannot_be_missing_or_unregistered(self):
        directory,_,_,entries,files,_=self.package()
        with self.assertRaises(ValueError):
            validate_sources(directory,entries,files,'project',required_splits=['m_split_goal_1'])
        entries.append(('m_split_goal_1','split'))
        with self.assertRaises(ValueError):
            validate_sources(directory,entries,files,'project',required_splits=['m_split_goal_1'])
    def test_unselected_split_placeholder_is_still_rejected_if_present(self):
        directory,_,_,entries,files,_=self.package()
        p=directory/'case_proof_manual.thy'
        p.write_text(p.read_text().replace('end','lemma proof_of_m_split_goal_1: "vc.m_split_goal_1" sorry\nend'))
        entries.append(('m_split_goal_1','split'))
        with self.assertRaises(ValueError): validate_sources(directory,entries,files,'project')
    def test_project_rejects_manual_sorry(self):
        directory,_,_,entries,files,_=self.package(); p=directory/'case_proof_manual.thy';p.write_text(p.read_text().replace('by simp','sorry'))
        with self.assertRaises(ValueError): validate_sources(directory,entries,files,'project')
    def test_project_rejects_helper_sorry(self):
        directory,_,_,entries,files,_=self.package();self.write('helper.thy','theory helper imports Main begin lemma bad: "False" sorry end')
        with self.assertRaises(ValueError): validate_sources(directory,entries,files,'project')
    def test_project_rejects_auto_reclassification(self):
        directory,_,_,entries,files,_=self.package();p=directory/'case_proof_auto.thy';p.write_text(p.read_text()+'\n(* changed *)')
        with self.assertRaises(ValueError): validate_sources(directory,entries,files,'project')
    def test_strict_rejects_auto_seed(self):
        directory,_,_,entries,files,_=self.package()
        with self.assertRaises(ValueError): validate_sources(directory,entries,files,'strict')
    def test_contract_omission_is_rejected(self):
        self.package();p=self.root/'case_goal.thy';p.write_text(p.read_text().replace('and proof_of_m: "m"',''))
        # Refreshing only the file digest cannot conceal the missing field.
        hashes=self.root/'ISABELLE_FILES.tsv';hashes.write_text('\n'.join(line.split('\t')[0]+'\t'+digest(self.root/line.split('\t')[0]) for line in hashes.read_text().splitlines())+'\n')
        with self.assertRaises(ValueError): inspect(self.root)


if __name__=='__main__': unittest.main()
