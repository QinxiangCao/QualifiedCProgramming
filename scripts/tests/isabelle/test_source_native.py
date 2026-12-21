"""Native annotation-interface checks; set QCP_TEST_SYMEXEC to a matching build."""
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[3]


@unittest.skipUnless(os.environ.get('QCP_TEST_SYMEXEC'), 'set QCP_TEST_SYMEXEC for native integration tests')
class NativeSourceAnnotationsTest(unittest.TestCase):
    def setUp(self):
        self.temporary=tempfile.TemporaryDirectory(prefix='qcp annotations ')
        self.root=Path(self.temporary.name)
        self.source=self.root/'case.c'
        self.output=self.root/'generated'

    def tearDown(self): self.temporary.cleanup()

    def program(self, annotations='', declarations='', spec='Ensure pending_predicate(0) && emp'):
        self.source.write_text(annotations+'\n/*@ Extern Coq (pending_predicate : Z -> Prop) */\n'+declarations+'\nint f(void)\n/*@ Require emp '+spec+' */\n{return 0;}\n',encoding='utf-8')

    def run_native(self, *options, ok=True):
        result=subprocess.run([os.environ['QCP_TEST_SYMEXEC'],'--input-file='+str(self.source),
            '--isabelle-output-dir='+str(self.output),'--isabelle-session=AnnotationCase',
            '--no-exec-info',*options],capture_output=True,text=True,encoding='utf-8',errors='replace',timeout=60)
        self.assertEqual(result.returncode==0,ok,result.stdout+result.stderr)
        return result

    def test_import_order_duplicates_and_quoted_session(self):
        self.program('/*@ Import Isabelle imports First "HOL-Library.Multiset" First */\n//@ Import Isabelle imports Second\n')
        self.run_native()
        goal=(self.output/'case_goal.thy').read_text(encoding='utf-8')
        self.assertIn('"First" "HOL-Library.Multiset" "Second"',goal)
        self.assertEqual(goal.count('"First"'),1)
        self.assertIn('sessions "HOL-Library"',(self.output/'ROOT').read_text(encoding='utf-8'))

    def test_bundles_are_local_in_all_generated_contexts(self):
        self.program('/*@ Import Isabelle unbundle case_notation */')
        self.run_native()
        for path in self.output.glob('*.thy'):
            text=path.read_text(encoding='utf-8')
            self.assertIn('unbundle case_notation',text)
            self.assertGreater(text.index('unbundle case_notation'),text.index('begin'))

    def test_duplicate_and_partial_name_mapping(self):
        self.program('/*@ Printing Isabelle Name pred :=\n ( Library.pred\n eval_addr_expr ) */\n//@ Printing Isabelle Name pred := (Library.pred eval_addr_expr)\n',
            '/*@ Extern Coq (pred : Z -> Prop) */','Ensure pred(0) && emp')
        self.run_native()
        goal=(self.output/'case_goal.thy').read_text(encoding='utf-8')
        self.assertIn('(Library.pred eval_addr_expr)',goal)
        self.assertIn('Printer_External_Syntax.check @{context}',goal)
        self.assertIn('Unbound external symbol', (ROOT/'Isabelle/CPredInterface/Printer_External_Syntax.ML').read_text(encoding='utf-8'))

    def test_conflicting_mapping_fails_before_output(self):
        self.program('/*@ Printing Isabelle Name pred := A.pred */\n/*@ Printing Isabelle Name pred := B.pred */')
        result=self.run_native(ok=False)
        self.assertIn('conflicting Isabelle declaration',result.stdout+result.stderr)
        self.assertIn(str(self.source),result.stdout+result.stderr)
        self.assertFalse(list(self.output.glob('*.thy')))

    def test_loaded_strategies_are_shared_and_keep_independent_types(self):
        (self.root/'case.h').write_text('/*@ Extern Coq (external_pred : {A} -> A -> Prop) */\n',encoding='utf-8')
        for name in ('first','second'):
            (self.root/(name+'.strategies')).write_text('#include "case.h"\nid : 0\npriority : core(0)\nleft : (?x : ?A == x) at 0\naction : left_erase(0);\n',encoding='utf-8')
        includes='/*@ include strategies "first.strategies" */\n/*@ include strategies "second.strategies" */\n'
        self.program(includes)
        self.run_native()
        original=(self.output/'ISABELLE_GOALS.tsv').read_text(encoding='utf-8')
        dependencies=[line.split('\t') for line in original.splitlines() if line.startswith('strategy_source\t')]
        self.assertEqual(len(dependencies),2)
        goal=(self.output/'case_goal.thy').read_text(encoding='utf-8')
        self.assertIn('first_Strategy_Correct',goal)
        self.assertIn('second_Strategy_Correct',goal)
        self.assertIn(' itself',goal)
        self.source=self.root/'other.c';self.output=self.root/'other-output'
        self.program(includes)
        self.run_native()
        other=(self.output/'ISABELLE_GOALS.tsv').read_text(encoding='utf-8')
        self.assertEqual(dependencies,[line.split('\t') for line in other.splitlines() if line.startswith('strategy_source\t')])

    def test_unknown_external_is_not_silently_replaced(self):
        self.program('', '/*@ Extern Coq (unknown_predicate : Z -> Prop) */','Ensure unknown_predicate(0) && emp')
        self.run_native()
        goal=(self.output/'case_goal.thy').read_text(encoding='utf-8')
        self.assertIn('unknown_predicate',goal)
        self.assertIn('Printer_External_Syntax.check @{context} ["unknown_predicate"]',goal)
        self.assertIn('Variable.is_fixed', (ROOT/'Isabelle/CPredInterface/Printer_External_Syntax.ML').read_text(encoding='utf-8'))
        self.assertIn('external_symbol\tunknown_predicate', (self.output/'ISABELLE_GOALS.tsv').read_text(encoding='utf-8'))

    def test_original_external_name_needs_no_override(self):
        self.program('/*@ Import Isabelle imports case_lib */',
            '/*@ Extern Coq (step : Z -> Z) */', 'Ensure step(0) == 0 && emp')
        self.run_native()
        goal=(self.output/'case_goal.thy').read_text(encoding='utf-8')
        self.assertIn('"case_lib"',goal)
        self.assertIn('step',goal)
        self.assertNotIn('case_lib.step',goal)
        rows=(self.output/'ISABELLE_GOALS.tsv').read_text(encoding='utf-8')
        self.assertIn('external_symbol\tstep',rows)
        self.assertNotIn('Printing Isabelle Name step',rows)

    def test_new_manifest_has_no_configuration_input(self):
        self.program('/*@ Import Isabelle imports local_lib */')
        self.run_native()
        rows=[r.split('\t') for r in (self.output/'ISABELLE_GOALS.tsv').read_text(encoding='utf-8').splitlines()]
        self.assertIn(['interface_version','6'],rows)
        self.assertIn(['input_mode','source-annotations'],rows)
        self.assertNotIn('config',{r[0] for r in rows})
        self.assertTrue(any(r[0]=='source_annotation' for r in rows))
        self.assertTrue(any(r[0]=='input_dependency' for r in rows))

    def test_edited_proof_and_changed_goal_are_preserved(self):
        self.program()
        self.run_native()
        proof=self.output/'case_proof_manual.thy'
        edited=proof.read_text(encoding='utf-8').replace('sorry','by simp')
        proof.write_text(edited,encoding='utf-8')
        self.run_native()
        self.assertEqual(proof.read_text(encoding='utf-8'),edited)
        self.program(spec='Ensure pending_predicate(1) && emp')
        result=self.run_native(ok=False)
        self.assertIn('edited proof preserved',result.stdout+result.stderr)
        self.assertEqual(proof.read_text(encoding='utf-8'),edited)

    def test_fixed_profile_has_no_caller_operations_or_rule_premise(self):
        self.program()
        self.run_native()
        for path in self.output.glob('*.thy'):
            text=path.read_text(encoding='utf-8')
            self.assertNotIn('for sizeof_struct_type',text)
            self.assertNotIn('fixes sizeof_struct_type',text)
            self.assertNotIn('assumes RULES:',text)
            self.assertNotIn('[OF printer_rules]',text)
        proof=(self.output/'case_proof_manual.thy').read_text(encoding='utf-8')
        self.assertIn('QCP32BE_Rules by unfold_locales',proof)

    def test_old_configuration_flag_is_rejected(self):
        self.program()
        self.run_native('--isabelle-config=old.tsv',ok=False)
        self.assertFalse(list(self.output.glob('*.thy')))

    def test_other_backends_ignore_isabelle_annotations(self):
        extras='/*@ Import Isabelle imports Unused_Theory */\n//@ Import Isabelle unbundle unused_bundle\n/*@ Printing Isabelle Name unused := Other.unused */\n'
        for backend in ('coq','lean'):
            outputs=[]
            for name,annotations in (('base',''),('annotated',extras)):
                directory=self.root/(backend+'-'+name);directory.mkdir()
                source=directory/'case.c'
                source.write_text(annotations+'int f(void)\n/*@ Require emp Ensure __return == 0 && emp */\n{return 0;}\n',encoding='utf-8')
                output=directory/'output'
                result=subprocess.run([os.environ['QCP_TEST_SYMEXEC'],'--input-file='+str(source),
                    '--'+backend+'-output-dir='+str(output),'--no-exec-info'],capture_output=True,text=True,encoding='utf-8',errors='replace',timeout=60)
                self.assertEqual(result.returncode,0,result.stdout+result.stderr)
                suffix='.v' if backend=='coq' else '.lean'
                outputs.append((output/('case_goal'+suffix)).read_text(encoding='utf-8'))
            self.assertEqual(outputs[0],outputs[1],backend)

    def test_strategy_basename_collision_is_rejected(self):
        for number,name in enumerate(('a','b')):
            directory=self.root/name;directory.mkdir()
            (directory/'shared.h').write_text('',encoding='utf-8')
            (directory/'shared.strategies').write_text('#include "shared.h"\nid : '+str(number)+'\npriority : core(0)\nleft : (?x : Z == x) at 0\naction : left_erase(0);\n',encoding='utf-8')
        self.program('/*@ include strategies "a/shared.strategies" */\n/*@ include strategies "b/shared.strategies" */')
        result=self.run_native(ok=False)
        self.assertIn('loaded strategy files share a theory name',result.stdout+result.stderr)
        self.assertFalse(list(self.output.glob('*.thy')))

    def assert_nested_layout(self, goal, pointer):
        arch = 'CArch.Arch32.ptr_size qcp_selected_env'
        address = pointer
        for tag, field in (('outer', 'nested'), ('inner', 'value')):
            ty = f"(FET_struct ''{tag}'')"
            address = f"(field_address_for_arch {arch} ({address}) (COT_base {ty}) ''{field}'')"
        self.assertIn(address, goal)
        self.assertNotRegex(goal, r'checked_(field_type|eval_addr)|qcp_layout_\d+')

    def test_program_surface_fields_and_arithmetic(self):
        self.source.write_text('''struct inner {int value;};
struct outer {struct inner nested;};
int f(struct outer *p, int n)
/*@ With v Require n > 0 && store(&(p->nested.value), v)
    Ensure __return == (v / n) % 2 && store(&(p->nested.value), v) */
{return (p->nested.value / n) % 2;}
''',encoding='utf-8')
        self.run_native()
        goal=(self.output/'case_goal.thy').read_text(encoding='utf-8')
        self.assert_nested_layout(goal, 'p')
        self.assertIn('\\<div>',goal)
        self.assertIn(' % ',goal)

    def test_universal_binders_keep_each_source_type(self):
        self.source.write_text('''int f(int x)
/*@ With ghost Require ghost < 50 Ensure __return == 0 */
{ return 0; }
''', encoding='utf-8')
        self.run_native()
        goal = (self.output/'case_goal.thy').read_text(encoding='utf-8')
        binders = re.findall(r'\\<forall>([^.]+)\.', goal)
        self.assertTrue(binders, goal)
        self.assertTrue(any('(ghost::int)' in b for b in binders), goal)
        for binder in binders:
            self.assertRegex(binder.strip(), r'^\([^()]+::[^()]+\)(?:\s+\([^()]+::[^()]+\))*$')

    def test_short_external_keeps_original_binding(self):
        self.program('/*@ Printing Isabelle Name pred := (Library.pred eval_addr_expr) */',
            '/*@ Extern Coq (pred : Z -> Prop) */','Ensure pred(0) && emp')
        self.run_native()
        goal=(self.output/'case_goal.thy').read_text(encoding='utf-8')
        body=goal.split('\nabbreviation f_safety_wit_1 ',1)[1].split('\nML_val',1)[0]
        self.assertIn('Printer_External_Syntax.bind [("pred", "(Library.pred eval_addr_expr)")]',goal)
        self.assertNotIn('Library.pred',body)
        self.assertIn('(pred (0::int))',body)
        self.assertIn('external_symbol\tpred\t(Library.pred eval_addr_expr)',
            (self.output/'ISABELLE_GOALS.tsv').read_text(encoding='utf-8'))

    def test_strategy_surface_preserves_address_and_division_kinds(self):
        (self.root/'case.h').write_text('struct inner {int value;};\nstruct outer {struct inner nested;};\n',encoding='utf-8')
        source=self.root/'case.strategies'
        source.write_text('''#include "case.h"
id : 0
priority : core(0)
left : (field_addr(field_addr(?p, outer, nested), inner, value) == field_addr(field_addr(p, outer, nested), inner, value)) at 0
action : left_erase(0);
id : 1
priority : core(0)
left : ((?x : Z / 2) % 3 == (x / 2) % 3) at 0
action : left_erase(0);
id : 2
priority : core(0)
left : (?x : Z + sizeof(I32) == x + sizeof(I32)) at 0
action : left_erase(0);
''',encoding='utf-8')
        executable=Path(os.environ['QCP_TEST_SYMEXEC']).with_name('StrategyCheck.exe' if os.name=='nt' else 'StrategyCheck')
        result=subprocess.run([str(executable),'--input-file='+str(source),
            '--isabelle-output-dir='+str(self.output),'--isabelle-session=AnnotationStrategy'],
            capture_output=True,text=True,encoding='utf-8',errors='replace',timeout=60)
        self.assertEqual(result.returncode,0,result.stdout+result.stderr)
        goal=(self.output/'case_strategy_goal.thy').read_text(encoding='utf-8')
        self.assert_nested_layout(goal, 'sp')
        self.assertIn('qcp_strategy_div',goal)
        self.assertIn(' % ',goal)
        self.assertIn('(sx + (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))', goal)
        self.assertNotRegex(goal, r'checked_sizeof|qcp_size_')
        self.assertNotIn('\\<div>',goal)
        self.assertNotIn('LE_dot_field',goal)

    def test_strategy_contracts_are_assembled_without_program_vcs(self):
        (self.root/'case.h').write_text('',encoding='utf-8')
        (self.root/'case.strategies').write_text('''#include "case.h"
id : 0
priority : core(0)
left : (?x : Z == x) at 0
action : left_erase(0);
''',encoding='utf-8')
        self.source.write_text('/*@ include strategies "case.strategies" */\n',encoding='utf-8')
        self.run_native()
        manifest=(self.output/'ISABELLE_GOALS.tsv').read_text(encoding='utf-8')
        self.assertNotIn('\ngoal\t',manifest)
        self.assertIn('\nstrategy\t',manifest)
        check=(self.output/'case_goal_check.thy').read_text(encoding='utf-8')
        self.assertIn('rule qcp_strategy_proofs',check)

    def test_surface_words_do_not_capture_bound_variables(self):
        self.source.write_text('''int f(int n)
/*@ With AND OR XOR NOT Require emp
    Ensure __return == AND + OR + XOR + NOT && emp */
{return n;}
''',encoding='utf-8')
        self.run_native()
        goal=(self.output/'case_goal.thy').read_text(encoding='utf-8')
        for word in ('AND','OR','XOR','NOT'):
            self.assertRegex(goal,word+r'_id\d+')

    def test_unused_pool_printing_declarations_do_not_create_bindings(self):
        self.program('/*@ Printing Isabelle Name GlobalStrings := Library.pool */\n/*@ Printing Isabelle Name GlobalStrings_missing := Library.missing */')
        self.run_native()
        goal=(self.output/'case_goal.thy').read_text(encoding='utf-8')
        self.assertNotIn('Printer_External_Syntax.bind',goal)

    def test_all_string_profiles_omit_fixed_instance_parameters(self):
        self.source.write_text('''void f(void)
/*@ With (LitMap : String -> Z)
    Require GlobalStrings(LitMap)
    Ensure GlobalStrings(LitMap) */
{}
''',encoding='utf-8')
        for bits in (32,64):
            for endian in ('big','little'):
                with self.subTest(bits=bits,endian=endian):
                    self.output=self.root/('pool'+str(bits)+endian)
                    self.run_native('--arch='+str(bits),'--endian='+endian)
                    profile='QCP'+str(bits)+('BE' if endian=='big' else 'LE')+'_String'
                    manifest=(self.output/'ISABELLE_GOALS.tsv').read_text(encoding='utf-8')
                    self.assertIn('profile\t'+profile+'\n',manifest)
                    for path in self.output.glob('*.thy'):
                        text=path.read_text(encoding='utf-8')
                        self.assertNotRegex(text,r'\b(?:fixes|for|and)\s+(?:GlobalStrings|GlobalStrings_missing|sizeof_struct_type|eval_addr_expr)\s*::')
                        self.assertNotIn('assumes RULES:',text)


if __name__=='__main__':unittest.main()
