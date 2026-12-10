"""Only publish a new proof helper when groups actually add proved lemmas."""
from pathlib import Path
import sys

import pytest

SCRIPTS=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(SCRIPTS/name) for name in ('verification-orchestrator','vc-proving')]
from isabelle_backend.proving import IsabelleProvingContext, helper_seed, merge, seed_manual, empty_helper, replace_helper_import


def context_for(tmp_path, *, existing=None, additions=('', '')):
    imported=' case_proof_lib' if existing is not None else ''
    manual=('theory case_proof_manual imports Main'+imported+' begin\n'
        'lemma proof_of_a: True sorry\nlemma proof_of_b: True sorry\nend\n')
    files={'case_proof_manual.thy':manual.encode()}
    if existing is not None:
        files['case_proof_lib.thy']=existing.encode()
    reports=tmp_path/'reports'
    reports.mkdir()
    context=IsabelleProvingContext(state={'target_files':{'goal_file':'case_goal.thy'}},
        main_root=tmp_path,run_root=tmp_path,round_id='round',directory=tmp_path/'round',
        report_directory=reports,proof_manual=Path('case_proof_manual.thy'),
        formal_case_lib=Path('case_lib.thy'),groups=[],files=files,library=None)
    for number,(name,witness) in enumerate([('one','a'),('two','b')]):
        directory,report=tmp_path/name,reports/name
        directory.mkdir();report.mkdir()
        group=dict(id=name,directory=str(directory),report_directory=str(report),
            proof_manual=str(directory/'case_proof_manual.thy'),group_worker_lib=str(directory/'case_proof_lib.thy'),
            helper_theory='case_proof_lib',helper_namespace={'suffix':'__'+name},
            witnesses=[{'name':witness,'split_goals':[]}])
        context.groups.append(group)
        for filename,payload in files.items():
            (directory/filename).write_bytes(payload)
        (directory/'case_proof_manual.thy').write_text(seed_manual(context,group).replace(
            'proof_of_'+witness+': True sorry','proof_of_'+witness+': True by simp'))
        seed=existing if existing is not None else helper_seed('case_proof_lib','case_goal')
        end=seed.rfind('end')
        (directory/'case_proof_lib.thy').write_text(seed[:end]+additions[number]+seed[end:])
        (report/'group_worker_report.json').write_text('{"status":"completed"}')
    return context


@pytest.mark.parametrize('comments',[False,True])
def test_no_new_lemmas_does_not_publish_or_import_helper(tmp_path,comments):
    additions=('(* no helper needed *)\n','') if comments else ('','')
    context=context_for(tmp_path,additions=additions)
    result=merge(context)
    assert result['status']=='passed',result
    assert result['candidate']['helpers']==[]
    output=Path(result['directory'])
    assert not (output/'case_proof_lib.thy').exists()
    assert 'case_proof_lib' not in (output/'case_proof_manual.thy').read_text()
    # Worker copies retain their editable seeds and are never removed.
    assert all(Path(g['group_worker_lib']).is_file() for g in context.groups)


def test_one_nonempty_group_publishes_one_helper(tmp_path):
    context=context_for(tmp_path,additions=('', 'lemma useful__two: True by simp\n'))
    result=merge(context)
    assert result['status']=='passed',result
    assert result['candidate']['helpers']==['case_proof_lib.thy']
    output=Path(result['directory'])
    assert 'useful__two' in (output/'case_proof_lib.thy').read_text()
    assert (output/'case_proof_manual.thy').read_text().count('case_proof_lib')==1


@pytest.mark.parametrize('comments', ['', '(* reserved for helpers (* nested comment *) *)\n'])
def test_existing_default_empty_shell_is_removed_from_candidate(tmp_path, comments):
    seed=helper_seed('case_proof_lib','case_goal').replace('\n\n', '\n'+comments+'\n')
    context=context_for(tmp_path,existing=seed)
    result=merge(context)
    assert result['status']=='passed',result
    assert result['candidate']['helpers']==[]
    assert result['candidate']['removed_helpers']==['case_proof_lib.thy']
    output=Path(result['directory'])
    assert not (output/'case_proof_lib.thy').exists()
    manual=(output/'case_proof_manual.thy').read_text()
    assert 'case_proof_lib' not in manual and 'case_goal' in manual
    assert context.files['case_proof_lib.thy']==seed.encode()
    assert all(Path(g['group_worker_lib']).is_file() for g in context.groups)


def test_existing_shell_with_new_lemma_is_kept(tmp_path):
    context=context_for(tmp_path,existing=helper_seed('case_proof_lib','case_goal'),
                        additions=('', 'lemma needed__two: True by simp\n'))
    result=merge(context)
    assert result['status']=='passed',result
    assert result['candidate']['helpers']==['case_proof_lib.thy']
    assert result['candidate']['removed_helpers']==[]


def test_empty_shell_removal_does_not_change_readonly_imports(tmp_path):
    context=context_for(tmp_path,existing=helper_seed('case_proof_lib','case_goal'))
    context.files['ROOT']=b'session C = HOL + theories case_proof_lib\n'
    for group in context.groups:
        (Path(group['directory'])/'ROOT').write_bytes(context.files['ROOT'])
    result=merge(context)
    assert result['status']=='failed'
    assert 'read-only input: ROOT' in str(result)


@pytest.mark.parametrize('body', ['ML \\<open>val x = 1\\<close>\n',
                                  'notation True (\"test_truth\")\n',
                                  'declare refl[simp]\n'])
def test_nonlemma_commands_are_not_empty(body):
    text=helper_seed('case_proof_lib','case_goal').replace('\n\n', '\n'+body+'\n')
    assert not empty_helper(text,'case_proof_lib','case_goal')


def test_replacing_empty_import_preserves_other_imports_and_proof_bytes():
    text='theory M imports "case_proof_lib" Other case_goal begin\nlemma a: True by simp\nend\n'
    result=replace_helper_import(text,'case_proof_lib','case_goal')
    assert 'case_proof_lib' not in result
    assert result.count('case_goal')==1 and 'Other' in result
    assert text[text.index('begin'):]==result[result.index('begin'):]


def test_zero_group_round_also_omits_existing_shell(tmp_path):
    context=context_for(tmp_path,existing=helper_seed('case_proof_lib','case_goal'))
    context.groups=[]
    context.state['case']='case'
    result=merge(context)
    assert result['status']=='passed',result
    assert result['candidate']['removed_helpers']==['case_proof_lib.thy']


@pytest.mark.parametrize('body',['', 'lemma existing: True by simp\n'])
def test_existing_helper_is_preserved_byte_for_byte(tmp_path,body):
    seed='theory case_proof_lib imports case_goal HOL-Library.Multiset begin\n'+body+'\nend\n'
    context=context_for(tmp_path,existing=seed)
    result=merge(context)
    assert result['status']=='passed',result
    assert result['candidate']['helpers']==['case_proof_lib.thy']
    assert (Path(result['directory'])/'case_proof_lib.thy').read_bytes()==seed.encode()


def test_empty_shell_publication_and_rollback(tmp_path, monkeypatch):
    from types import SimpleNamespace
    from isabelle_backend import final
    import controller_rounds
    import controller_proving
    context=context_for(tmp_path,existing=helper_seed('case_proof_lib','case_goal'))
    formal=tmp_path/'formal'
    formal.mkdir()
    for name,data in context.files.items():
        (formal/name).write_bytes(data)
    state=dict(main_root=str(tmp_path),run_root=str(tmp_path/'run'),report_root=str(tmp_path/'reports'),
               final_candidate={'round':'round'},attempts={'round':{}},
               target_files={'formal_directory':'formal','proof_manual_file':'formal/case_proof_manual.thy'})
    monkeypatch.setattr(final,'load_run',lambda args:state)
    monkeypatch.setattr(final,'checkpoint',lambda value:value)
    monkeypatch.setattr(final,'_save_state',lambda *args:None)
    monkeypatch.setattr(final,'check_package',lambda *args,**kwargs:{'status':'passed'})
    monkeypatch.setattr(controller_rounds,'require_action',lambda *args:None)
    monkeypatch.setattr(controller_proving,'_context',lambda *args:context)
    assert final.final_apply(SimpleNamespace())==0
    assert not (formal/'case_proof_lib.thy').exists()
    assert 'case_proof_lib' not in (formal/'case_proof_manual.thy').read_text()
    assert state['final_apply']['sha256']['removed_helper_0'] is None
    assert final.publication_fingerprint(tmp_path,'formal/case_proof_lib.thy') is None
    (formal/'case_proof_lib.thy').write_text('external replacement')
    assert final.publication_fingerprint(tmp_path,'formal/case_proof_lib.thy') is not None
    (formal/'case_proof_lib.thy').unlink()
    final.rollback(state)
    for name,data in context.files.items():
        assert (formal/name).read_bytes()==data
