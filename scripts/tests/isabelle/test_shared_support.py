"""Session-owned libraries are tracked without publication as local copies."""
from pathlib import Path
import sys
import pytest

ROOT=Path(__file__).resolve().parents[3]
sys.path.insert(0,str(ROOT/'Isabelle/CPredInterface/tools'))
from package_paths import annotated_library_files


def shared(root,session='SharedLibrary',folder='shared',body=''):
    base=root/'Isabelle'/folder
    base.mkdir(parents=True)
    (base/'ROOT').write_text(f'session {session} = HOL +\n theories Shared\n')
    (base/'Shared.thy').write_text('theory Shared imports Child begin\n'+body+'\nend')
    (base/'Child.thy').write_text('theory Child imports Main begin end')
    return base/'Shared.thy',base/'Child.thy'


def test_qualified_session_does_not_stage_its_unqualified_children(tmp_path):
    library,child=shared(tmp_path)
    source=tmp_path/'case.c';source.write_text('/*@ Import Isabelle imports SharedLibrary.Shared */')
    assert annotated_library_files(tmp_path,[source])==[library,child]
    assert annotated_library_files(tmp_path,[source],local_only=True)==[]


def test_qualified_self_session_stages_library_and_children(tmp_path):
    library,child=shared(tmp_path)
    source=tmp_path/'case.c';source.write_text('/*@ Import Isabelle imports SharedLibrary.Shared */')
    assert annotated_library_files(tmp_path,[source],local_only=True,
                                   local_session='SharedLibrary')==[library,child]
    assert annotated_library_files(tmp_path,[source],local_only=True,
                                   local_session='OtherSession')==[]


def test_qualified_owner_wins_over_different_same_leaf_files(tmp_path):
    library,child=shared(tmp_path)
    shared(tmp_path,'OtherLibrary','other','definition unrelated where "unrelated = True"')
    source=tmp_path/'case.c';source.write_text('/*@ Import Isabelle imports SharedLibrary.Shared */')
    assert annotated_library_files(tmp_path,[source])==[library,child]


def test_local_helper_is_staged_but_qualified_dependency_is_not(tmp_path):
    library,child=shared(tmp_path)
    local=tmp_path/'case';local.mkdir()
    helper=local/'Helper.thy';helper.write_text('theory Helper imports SharedLibrary.Shared begin end')
    source=tmp_path/'case.c';source.write_text('/*@ Import Isabelle imports Helper */')
    assert annotated_library_files(tmp_path,[source],preferred=[local],local_only=True)==[helper]
    assert set(annotated_library_files(tmp_path,[source],preferred=[local]))=={helper,library,child}


def test_ambiguous_session_owner_is_rejected_even_for_equal_files(tmp_path):
    shared(tmp_path)
    shared(tmp_path,'SharedLibrary','duplicate')
    source=tmp_path/'case.c';source.write_text('/*@ Import Isabelle imports SharedLibrary.Shared */')
    with pytest.raises(ValueError,match='ambiguous session theory'):
        annotated_library_files(tmp_path,[source])


def test_missing_theory_in_known_session_is_rejected(tmp_path):
    shared(tmp_path)
    source=tmp_path/'case.c';source.write_text('/*@ Import Isabelle imports SharedLibrary.Missing */')
    with pytest.raises(ValueError,match='session theory'):
        annotated_library_files(tmp_path,[source])
