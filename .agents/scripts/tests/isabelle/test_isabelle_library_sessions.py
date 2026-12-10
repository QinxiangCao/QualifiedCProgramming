"""Library checks derive sessions from actual imports, not printer configuration."""
from pathlib import Path
import json
import re
import sys
from types import SimpleNamespace
import pytest

sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'vc-proving'))
from isabelle_backend import tooling


def case(tmp_path, imports='"MaxMinLib.MaxMin" "HOL-Library.Multiset"'):
    source=tmp_path/'case_lib.thy'
    source.write_text(f'theory case_lib imports {imports} begin end',encoding='utf-8')
    state={'main_root':str(tmp_path),'backend':'isabelle',
           'backend_options':{'input_mode':'source-annotations','session':'QCP_case','command':['isabelle'],'arch':'32','endian':'big'},
           'target_files':{'formal_case_lib':'case_lib.thy',**{role:role+'.thy' for role in ('goal_file','proof_auto_file','proof_manual_file','goal_check_file')}}}
    return source,state


def test_library_root_follows_imports_without_weakening_checks(tmp_path,monkeypatch):
    source,state=case(tmp_path)
    def run_check(state,argv,**kwargs):
        audit=Path(re.sub(r'^/cygdrive/([A-Za-z])/',lambda m:m[1]+':/',argv[-2]))
        root=(audit/'ROOT').read_text(encoding='utf-8')
        assert 'sessions "MaxMinLib" "HOL-Library"' in root
        assert 'quick_and_dirty=false' in root
        assert 'Library oracle dependency' in (audit/'Workflow_Library_Audit.thy').read_text(encoding='utf-8')
        return {'status':'passed'}
    monkeypatch.setattr(tooling,'run_check',run_check)
    result=tooling.check_library(state,source,tmp_path/'check')
    assert result['status']=='passed'
    assert result['library_sessions']==['MaxMinLib','HOL-Library']


@pytest.mark.parametrize('imports',['"QCP_case.Other"','"Bad Name.Other"'])
def test_invalid_or_own_session_rejected(tmp_path,monkeypatch,imports):
    source,state=case(tmp_path,imports)
    monkeypatch.setattr(tooling,'run_check',lambda *a,**kw:pytest.fail('must reject before build'))
    assert tooling.check_library(state,source,tmp_path/'check')['status']=='failed'


@pytest.mark.parametrize('support',[False,True])
def test_library_and_local_support_are_frozen_during_build(tmp_path,monkeypatch,support):
    source,state=case(tmp_path)
    selected=source
    if support:
        selected=tmp_path/'Support.thy'
        selected.write_text('theory Support imports Main begin end',encoding='utf-8')
    def run_check(*a,**kw):
        selected.write_text(selected.read_text(encoding='utf-8')+'\n(* external change *)',encoding='utf-8')
        return {'status':'passed'}
    monkeypatch.setattr(tooling,'run_check',run_check)
    assert tooling.check_library(state,source,tmp_path/'check')['status']=='failed'


def test_unrelated_strategy_needs_no_completed_task(tmp_path,monkeypatch):
    source,state=case(tmp_path,'Main')
    monkeypatch.setattr(tooling,'run_check',lambda *a,**kw:{'status':'passed'})
    assert tooling.check_library(state,source,tmp_path/'check')['library_sessions']==[]


def test_library_private_outputs_do_not_inherit_long_report_path(tmp_path,monkeypatch):
    source,state=case(tmp_path,'Main')
    report=tmp_path/'reports'/('annotation_'*10)/('library_check_'*6)
    seen=[]
    def run_check(state,argv,**kwargs):
        audit=Path(re.sub(r'^/cygdrive/([A-Za-z])/',lambda m:m[1]+':/',argv[-2]))
        assert not audit.is_relative_to(report)
        assert audit.name.startswith('qcp-lib-')
        assert kwargs['report']==report/'library-check.json'
        assert (audit/source.name).read_bytes()==source.read_bytes()
        assert 'Library oracle dependency' in (audit/'Workflow_Library_Audit.thy').read_text()
        seen.append(audit)
        return {'status':'passed'}
    monkeypatch.setattr(tooling,'run_check',run_check)
    assert tooling.check_library(state,source,report)['status']=='passed'
    assert seen and not seen[0].exists()


def ancestor_case(tmp_path,monkeypatch):
    source,state=case(tmp_path,'"Strategy_sll.sll_lib"')
    (tmp_path/'.tmp').mkdir()
    cache=tmp_path/'.tmp/isabelle-strategy-tasks.json'
    cache.write_text(json.dumps({'current':'sll-done'}),encoding='utf-8')
    parent=tmp_path/'Strategies/sll';parent.mkdir(parents=True)
    (parent/'ROOT').write_text('session Strategy_sll = HOL +\n theories Main\n',encoding='utf-8')
    child={'main_root':str(tmp_path),'run_id':'sll-done','phase':'done','backend':'isabelle','task_kind':'strategy',
           'backend_options':{'input_mode':'source-annotations','session':'Strategy_sll','strategy_version':'current','arch':'32','endian':'big'},
           'target_files':{'source_file':'QCP_examples/verification/sll.strategies'}}
    errors=[]
    def load(path):
        if path.name not in ('sll-done','other-done'):raise SystemExit('no matching task')
        return child
    def accepted(view):
        if not view.get('strategy_dependencies'): return []
        if child['phase']!='done':raise ValueError('strategy task is not independently complete')
        return [parent]
    strategies=SimpleNamespace(strategy_input_errors=lambda view:errors,
        accepted_dependency_directories=accepted,
        template_dependency_directories=lambda view:[parent] if view.get('strategy_dependencies') else [])
    monkeypatch.setitem(sys.modules,'controller_state',SimpleNamespace(_load_state=load))
    monkeypatch.setitem(sys.modules,'isabelle_backend.strategies',strategies)
    return source,state,parent,child,errors,cache


def test_current_completed_ancestor_is_passed_to_build(tmp_path,monkeypatch):
    source,state,parent,child,errors,cache=ancestor_case(tmp_path,monkeypatch)
    def run_check(state,argv,**kwargs):
        assert tooling.isabelle_path(parent) in argv
        return {'status':'passed'}
    monkeypatch.setattr(tooling,'run_check',run_check)
    result=tooling.check_library(state,source,tmp_path/'check')
    assert result['status']=='passed'
    assert result['library_dependency_directories']==[str(parent)]
    assert result['library_strategy_ancestors'][0]['run_id']=='sll-done'
    assert not state.get('strategy_dependencies')


@pytest.mark.parametrize('change',['unfinished','stale','wrong-session','wrong-profile','wrong-version','missing-root','outside','ambiguous'])
def test_invalid_strategy_ancestor_rejected(tmp_path,monkeypatch,change):
    source,state,parent,child,errors,cache=ancestor_case(tmp_path,monkeypatch)
    if change=='unfinished':child['phase']='vc-proving'
    elif change=='stale':errors.append('input changed')
    elif change=='wrong-session':child['backend_options']['session']='Other'
    elif change=='wrong-profile':child['backend_options']['endian']='little'
    elif change=='wrong-version':child['backend_options']['strategy_version']='changed'
    elif change=='missing-root':(parent/'ROOT').unlink()
    elif change=='outside':cache.write_text(json.dumps({'current':'../../outside'}))
    else:cache.write_text(json.dumps({'current':'sll-done','other-version':'other-done'}))
    monkeypatch.setattr(tooling,'run_check',lambda *a,**kw:pytest.fail('must reject before build'))
    if change=='outside':
        with pytest.raises(SystemExit):tooling.check_library(state,source,tmp_path/'check')
    else:assert tooling.check_library(state,source,tmp_path/'check')['status']=='failed'


def test_ancestor_rechecked_after_build(tmp_path,monkeypatch):
    source,state,parent,child,errors,cache=ancestor_case(tmp_path,monkeypatch)
    def run_check(*a,**kw):errors.append('changed during build');return {'status':'passed'}
    monkeypatch.setattr(tooling,'run_check',run_check)
    assert tooling.check_library(state,source,tmp_path/'check')['status']=='failed'


def test_unrelated_new_task_does_not_invalidate_ancestor(tmp_path,monkeypatch):
    source,state,parent,child,errors,cache=ancestor_case(tmp_path,monkeypatch)
    def run_check(*a,**kw):
        cache.write_text(json.dumps({'current':'sll-done','unrelated':'new-run'}))
        return {'status':'passed'}
    monkeypatch.setattr(tooling,'run_check',run_check)
    assert tooling.check_library(state,source,tmp_path/'check')['status']=='passed'


@pytest.mark.parametrize('old_phase', ['done', 'vc-proving'])
@pytest.mark.parametrize('old_first', [True, False])
def test_obsolete_same_session_does_not_hide_current_completed_ancestor(
        tmp_path, monkeypatch, old_phase, old_first):
    source,state,parent,child,errors,cache=ancestor_case(tmp_path,monkeypatch)
    old={**child, 'run_id':'sll-old', 'phase':old_phase,
         'backend_options':{**child['backend_options'], 'strategy_version':'old'}}
    entries=[('old','sll-old'),('current','sll-done')]
    cache.write_text(json.dumps(dict(entries if old_first else reversed(entries))))
    monkeypatch.setitem(sys.modules,'controller_state',SimpleNamespace(
        _load_state=lambda path: old if path.name=='sll-old' else child))
    strategies=sys.modules['isabelle_backend.strategies']
    strategies.strategy_input_errors=lambda view: ['publication belongs to current version'] if view is old else errors
    monkeypatch.setattr(tooling,'run_check',lambda *a,**kw:{'status':'passed'})
    result=tooling.check_library(state,source,tmp_path/'check')
    assert result['status']=='passed'
    assert [entry['run_id'] for entry in result['library_strategy_ancestors']]==['sll-done']
    assert old['phase']==old_phase


def test_obsolete_ancestor_does_not_allow_stale_current_task(tmp_path,monkeypatch):
    source,state,parent,child,errors,cache=ancestor_case(tmp_path,monkeypatch)
    old={**child, 'run_id':'sll-old',
         'backend_options':{**child['backend_options'], 'strategy_version':'old'}}
    cache.write_text(json.dumps({'old':'sll-old','current':'sll-done'}))
    monkeypatch.setitem(sys.modules,'controller_state',SimpleNamespace(
        _load_state=lambda path: old if path.name=='sll-old' else child))
    sys.modules['isabelle_backend.strategies'].strategy_input_errors=lambda view: ['inputs changed']
    monkeypatch.setattr(tooling,'run_check',lambda *a,**kw:pytest.fail('no valid ancestor may build'))
    result=tooling.check_library(state,source,tmp_path/'check')
    assert result['status']=='failed'
    assert 'inputs changed' in str(result)


def test_current_unfinished_ancestor_still_blocks_with_obsolete_history(tmp_path,monkeypatch):
    source,state,parent,child,errors,cache=ancestor_case(tmp_path,monkeypatch)
    old={**child, 'run_id':'sll-old',
         'backend_options':{**child['backend_options'], 'strategy_version':'old'}}
    cache.write_text(json.dumps({'old':'sll-old','current':'sll-done'}))
    child['phase']='vc-proving'
    monkeypatch.setitem(sys.modules,'controller_state',SimpleNamespace(
        _load_state=lambda path: old if path.name=='sll-old' else child))
    sys.modules['isabelle_backend.strategies'].strategy_input_errors=lambda view: ['publication superseded'] if view is old else []
    monkeypatch.setattr(tooling,'run_check',lambda *a,**kw:pytest.fail('unfinished current ancestor may not build'))
    assert tooling.check_library(state,source,tmp_path/'check')['status']=='failed'
