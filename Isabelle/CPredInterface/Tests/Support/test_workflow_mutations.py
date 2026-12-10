"""Run isolated rejection checks against a completed project-mode case."""
from pathlib import Path
import argparse
import json
import shutil
import subprocess
import tempfile
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'tools'))
from proof_manifest import declarations


def primary_manual_declaration(directory, manual):
    names = {'proof_of_' + fields[1]
             for fields in (line.split('\t') for line in (directory / 'ISABELLE_GOALS.tsv').read_text(encoding='utf-8').splitlines())
             if len(fields) == 3 and fields[0] == 'goal' and fields[2] == 'primary-manual'}
    return next(declaration for declaration in declarations(manual) if declaration['name'] in names)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('generated',type=Path);p.add_argument('--input-source',type=Path,required=True)
    p.add_argument('--config-source',type=Path,required=True);p.add_argument('--directory',action='append',default=[])
    p.add_argument('--report',type=Path,required=True)
    p.add_argument('--isabelle-command',nargs=argparse.REMAINDER,required=True);args=p.parse_args()
    tool=Path(__file__).with_name('check_generated.py');results=[]
    with tempfile.TemporaryDirectory(prefix='printer-mutations-') as temp:
        baseline=Path(temp)/'control';shutil.copytree(args.generated,baseline)
        control_report=baseline/'result.json'
        control_cmd=['python','-B',str(tool),str(baseline),'--mode','project','--input-source',str(args.input_source.resolve()),'--config-source',str(args.config_source.resolve()),'--report',str(control_report)]
        for d in args.directory:control_cmd+=['--directory',d]
        control_cmd+=['--isabelle-command']+args.isabelle_command
        control=subprocess.run(control_cmd,capture_output=True,text=True)
        control_data=json.loads(control_report.read_text(encoding='utf-8'))
        results.append(dict(mutation='control',classification='control-passed' if control.returncode==0 else 'environment-or-control-failure',detected=control.returncode==0,result=control_data,output=control.stdout+control.stderr))
        if control.returncode:
            args.report.write_text(json.dumps(results,ensure_ascii=False,indent=2)+'\n',encoding='utf-8');return 1
        for kind in ('manual-sorry','helper-sorry','auto-drift','manual-hidden-oracle','statement-change'):
            case=Path(temp)/kind;shutil.copytree(args.generated,case)
            manual=next(case.glob('*_proof_manual.thy'));text=manual.read_text(encoding='utf-8')
            if kind in ('manual-sorry','manual-hidden-oracle'):
                decl=primary_manual_declaration(case,manual)
                body='sorry' if kind=='manual-sorry' else 'by (tactic \\<open>Skip_Proof.cheat_tac \\<^context> 1\\<close>)'
                manual.write_text(text[:decl['body_start']]+body+text[decl['end']:],encoding='utf-8')
            elif kind=='helper-sorry':
                (case/'Unfinished_Helper.thy').write_text('theory Unfinished_Helper imports Main begin\nlemma bad: "False" sorry\nend\n',encoding='utf-8')
            elif kind=='auto-drift':
                auto=next(case.glob('*_proof_auto.thy'));auto.write_text(auto.read_text(encoding='utf-8')+'\n(* drift *)\n',encoding='utf-8')
            else:
                decl=primary_manual_declaration(case,manual)
                old=next(t for t in decl['header'] if t.startswith('"vc.'))
                manual.write_text(text.replace(old,'"True"',1),encoding='utf-8')
            report=case/'result.json'
            cmd=['python','-B',str(tool),str(case),'--mode','project','--input-source',str(args.input_source.resolve()),'--config-source',str(args.config_source.resolve()),'--report',str(report)]
            for d in args.directory:cmd+=['--directory',d]
            cmd+=['--isabelle-command']+args.isabelle_command
            run=subprocess.run(cmd,capture_output=True,text=True)
            data=json.loads(report.read_text(encoding='utf-8'))
            if kind=='manual-hidden-oracle':
                reason='Oracle is not from registered external-auto proofs'
                detected=run.returncode!=0 and reason in run.stdout+run.stderr
                category='proof-detected' if detected else 'environment-or-unexpected-failure'
            else:
                detected=run.returncode!=0 and bool(data.get('error'))
                category='structure-detected' if detected else ('survived' if run.returncode == 0 else 'environment-or-unexpected-failure')
            results.append(dict(mutation=kind,classification=category,detected=detected,result=data,output=run.stdout+run.stderr))
    args.report.write_text(json.dumps(results,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    return int(not all(r['detected'] for r in results))


if __name__=='__main__':raise SystemExit(main())
