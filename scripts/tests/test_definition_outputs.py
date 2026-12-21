"""Definition ownership bookkeeping, without executing or changing C contracts."""

from pathlib import Path
import asyncio
import io
import sys

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import generation_tasks as tasks
import generate
import generate_lean


def fixture(root, relative, content):
    path = root / relative
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(content, encoding="utf-8")
    return Path(relative)


def optional_names(task, root):
    return {file.source.name for file in tasks.outputs(task, root=root) if file.optional}


def definition_family(*owners):
    return {owner + suffix for owner in owners
            for suffix in (".v", "_spec.v", "_spec_proof.v")}


@pytest.mark.parametrize("family,source,stem,bits,endian", tasks.STDLIB_CASES)
def test_libc_uses_checked_in_owners(family, source, stem, bits, endian):
    directory = Path("QCP_examples/stdlib") / family
    path = directory / source
    assert tasks.output_directory(directory) == Path("Rocq/examples/stdlib") / family
    assert tasks.logic_path(directory) == "SimpleC.EE.stdlib." + family
    assert tasks.configured_value(path, "--arch") == str(bits)
    assert tasks.configured_value(path, "--endian") == endian
    assert (tasks.configured_value(path, "--input-file-name") or source) == stem + ".c"
    assert stem + "_c_program.v" in optional_names(tasks.ProgramVC(path), tasks.ROOT)


def test_stdlib_public_namespace_is_preserved():
    root = Path("QCP_examples/stdlib")
    assert tasks.output_directory(root) == Path("Rocq/stdlib")
    assert tasks.logic_path(root) == "SimpleC.StdLib"
    assert tasks.logic_path(root / "musl") == "SimpleC.EE.stdlib.musl"


def test_header_closure_and_program_env_are_separate(tmp_path):
    source = fixture(tmp_path, "QCP_examples/demo/read.c", '#include "node.h"\n')
    fixture(tmp_path, "QCP_examples/demo/node.h", '#include "value.h"\nstruct node { int x; };\n')
    fixture(tmp_path, "QCP_examples/demo/value.h", 'typedef unsigned int value;\n')
    task = tasks.ProgramVC(source)
    assert optional_names(task, tmp_path) == definition_family("read_c_program", "node_h_program", "value_h_program")
    assert {f.source.parent for f in tasks.outputs(task, root=tmp_path)} == {
        Path("Rocq/examples/demo")
    }


def test_collision_tracks_program_fallback(tmp_path):
    source = fixture(tmp_path, "QCP_examples/demo/node.c", '#include "node_def.h"\n')
    fixture(tmp_path, "QCP_examples/demo/node_def.h", '/* Coq Def node_c_program */\nstruct node { int x; };\n')
    assert optional_names(tasks.ProgramVC(source), tmp_path) == definition_family("node_c_program", "node_program_def")


@pytest.mark.parametrize("flag", ["--def-file-name", "--coq-def-file-name"])
def test_override_and_rules_are_retained(tmp_path, monkeypatch, flag):
    source = fixture(tmp_path, "QCP_examples/demo/value.c", 'int value;\n')
    monkeypatch.setitem(tasks.EXTRA_ARGS, "demo/value.c", [flag, "value_layout", "--CRules", "naiver_C_Rules32"])
    task = tasks.ProgramVC(source)
    assert optional_names(task, tmp_path) == definition_family("value_layout")
    args, _ = tasks.command(task)
    assert args[-4:] == [flag, "value_layout", "--CRules", "naiver_C_Rules32"]


def test_cdcl_strategy_does_not_overwrite_included_c_fragment(tmp_path):
    root = "QCP_examples/Applications_human/CDCL/"
    strategy = fixture(tmp_path, root + "CDCL_qcp.strategies", '#include "CDCL_qcp.h"\n')
    wrapper = fixture(tmp_path, root + "wrapper.c", '#include "CDCL_qcp.c"\n')
    fixture(tmp_path, root + "CDCL_qcp.c", '#include "CDCL_qcp.h"\n')
    fixture(tmp_path, root + "CDCL_qcp.h", 'struct node { int x; };\n')
    strategy_files = optional_names(tasks.StrategyVC(strategy), tmp_path)
    wrapper_files = optional_names(tasks.ProgramVC(wrapper), tmp_path)
    assert "CDCL_qcp_strategy_program.v" in strategy_files
    assert "CDCL_qcp_c_program.v" in wrapper_files
    assert strategy_files & wrapper_files == {"CDCL_qcp_h_program.v"}


def test_strategy_definitions_use_same_header_inventory(tmp_path):
    source = fixture(tmp_path, "QCP_examples/demo/node.strategies", '#include "node.h"\n')
    fixture(tmp_path, "QCP_examples/demo/node.h", 'struct node { int x; };\n')
    assert optional_names(tasks.StrategyVC(source), tmp_path) == {"node_c_program.v", "node_h_program.v"}


@pytest.mark.parametrize("options", [
    ["--input-file-name=read.c"], ["--input-file-name", "read.c"],
])
def test_output_name_override_preserves_source_and_header_names(tmp_path, monkeypatch, options):
    source = fixture(tmp_path, "QCP_examples/demo/READ.c", '#include "node.h"\n')
    fixture(tmp_path, "QCP_examples/demo/node.h", 'struct node { int x; };\n')
    monkeypatch.setitem(tasks.EXTRA_ARGS, "demo/READ.c", options)
    task = tasks.ProgramVC(source)
    files = tasks.outputs(task, root=tmp_path)
    assert {f.source.name for f in files if not f.optional} == {
        "read_goal.v", "read_goal_check.v", "read_proof_auto.v", "read_proof_manual.v"
    }
    assert optional_names(task, tmp_path) == definition_family("read_c_program", "node_h_program")
    args, _ = tasks.command(task)
    assert args[args.index("--input-file") + 1] == source.as_posix()
    assert args[-len(options):] == options


def test_output_override_is_used_for_prebuilt_header_validation(tmp_path, monkeypatch):
    source = fixture(tmp_path, "QCP_examples/demo/READ.c", '#include "node.h"\n')
    fixture(tmp_path, "QCP_examples/demo/node.h", '/* Coq Def shared_node */\nstruct node { int x; };\n')
    monkeypatch.setitem(tasks.EXTRA_ARGS, "demo/READ.c", ["--input-file-name=read.c"])
    fixture(tmp_path, "generated/read_goal.v", "From SimpleC.EE.demo Require Import read_c_program.\n")
    fixture(tmp_path, "generated/read_c_program.v", "Require Export SimpleC.EE.demo.shared_node.\n")
    with pytest.raises(FileNotFoundError, match="shared_node"):
        tasks.validate_prebuilt_headers(tasks.ProgramVC(source), tmp_path / "generated", tmp_path)


@pytest.mark.parametrize(("relative", "expected"), [
    ("y2001/P1026/P1026.c", "p1026"),
    ("y2021/P7961/P7961.c", "p7961"),
    ("y2016/P2822/P2822.c", "P2822"),
    ("y2016/P2822/caoshuyuan/P2822.c", "binomial"),
    ("y2014/P2118/P2118.c", "ratio_revision"),
    ("y2020/P7116/P7116.c", "walk_compact"),
])
def test_imported_rocq_module_names(relative, expected):
    assert tasks.output_stem(tasks.SOURCES / "LLM_bench/NOIP" / relative) == expected


def test_legacy_rocq_case_override_does_not_rename_lean_modules(tmp_path):
    source = "QCP_examples/LLM_bench/NOIP/y2002/P1031/P1031.c"
    assert tasks.output_stem(Path(source)) == "p1031"
    item = next(item for item in generate_lean.read_manifest() if item.source == source)
    assert item.stem == "P1031"
    assert not any(arg.startswith("--input-file-name")
                   for arg in generate_lean.command(item, tmp_path))


def test_marked_header_is_not_silently_generated(tmp_path):
    source = fixture(tmp_path, "QCP_examples/demo/node.c", '#include "node.h"\n')
    fixture(tmp_path, "QCP_examples/demo/node.h", '/* Coq Def shared_node */\nstruct node { int x; };\n')
    task = tasks.ProgramVC(source)
    assert optional_names(task, tmp_path) == definition_family("node_c_program")
    generated = tmp_path / "generated"
    fixture(tmp_path, "generated/node_goal.v", "From SimpleC.EE.demo Require Import node_c_program.\n")
    fixture(tmp_path, "generated/node_c_program.v", "Require Export SimpleC.EE.demo.shared_node.\n")
    with pytest.raises(FileNotFoundError, match="SimpleC.EE.demo.shared_node"):
        tasks.validate_prebuilt_headers(task, generated, tmp_path)
    fixture(tmp_path, "Rocq/examples/demo/shared_node.v", "(* prebuilt header *)\n")
    tasks.validate_prebuilt_headers(task, generated, tmp_path)


def test_inactive_marked_header_does_not_require_a_definition(tmp_path):
    source = fixture(tmp_path, "QCP_examples/demo/add.c", '#if 0\n#include "node.h"\n#endif\n')
    fixture(tmp_path, "QCP_examples/demo/node.h", '/* Coq Def shared_node */\nstruct node { int x; };\n')
    fixture(tmp_path, "generated/add_goal.v", "From SimpleC.Verification Require Import VCPrelude.\n")
    # The native generator may leave an old optional def behind after types are
    # removed. It is irrelevant when the current goal no longer imports it.
    fixture(tmp_path, "generated/add_c_program.v", "Require Export SimpleC.EE.demo.shared_node.\n")
    tasks.validate_prebuilt_headers(tasks.ProgramVC(source), tmp_path / "generated", tmp_path)


def test_header_marker_has_same_line_limit_and_identifier_rules(tmp_path):
    header = fixture(tmp_path, "QCP_examples/demo/node.h", "// Coq Def a.b\n")
    assert tasks.header_owner(header, tmp_path) == "a"
    fixture(tmp_path, header, "\n" * 64 + "// Coq Def too_late\n")
    assert tasks.header_owner(header, tmp_path) is None


def test_arithmetic_program_does_not_require_definition_output(tmp_path):
    source = fixture(tmp_path, "QCP_examples/demo/add.c", "int add(int x) { return x + 1; }\n")
    outputs = tasks.outputs(tasks.ProgramVC(source), root=tmp_path)
    definitions = [file for file in outputs if file.source.name == "add_c_program.v"]
    assert len(definitions) == 1 and definitions[0].optional
    assert not definitions[0].manual


def test_header_filename_sanitizing_matches_printer():
    assert tasks.module_stem("data-node") == "data_node"
    assert tasks.module_stem("-node") == "C__node"
    assert tasks.module_stem("7node") == "C_7node"


def test_default_owner_includes_source_kind():
    assert tasks.header_module_stem("node_program") == "node_program_h_program"
    assert tasks.header_module_stem("node_def") == "node_def_h_program"


def test_header_derivation_proofs_are_preserved_as_manual(tmp_path):
    source = fixture(tmp_path, "QCP_examples/demo/node.c", '#include "node.h"\n')
    fixture(tmp_path, "QCP_examples/demo/node.h", 'struct node { int x; };\n')
    files = tasks.outputs(tasks.ProgramVC(source), root=tmp_path)
    proof = next(f for f in files if f.source.name == "node_h_program_spec_proof.v")
    assert proof.manual and proof.optional
    assert proof.candidate.name == "node_h_program_spec_proof.v.in"


def test_native_runner_reports_missing_import_after_successful_generation(tmp_path, monkeypatch):
    task = tasks.ProgramVC(Path("QCP_examples/demo/node.c"))
    monkeypatch.setattr(generate, "command", lambda task: ([], tmp_path))

    async def successful_process(self, args):
        self.code = 0

    def missing_header(task, output):
        raise FileNotFoundError("marked header shared_node is missing")

    monkeypatch.setattr(generate.Job, "run_process", successful_process)
    monkeypatch.setattr(generate, "validate_prebuilt_headers", missing_header)
    log = io.BytesIO()
    job = generate.Job(task, log)
    asyncio.run(job.run())
    assert job.code == 1 and not job.succeeded
    assert b"shared_node is missing" in log.getvalue()
