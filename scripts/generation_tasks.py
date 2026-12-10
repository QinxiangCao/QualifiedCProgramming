"""Generation tasks, input discovery and command construction for QCP examples."""

from collections import OrderedDict
from dataclasses import dataclass
from functools import cache
from pathlib import Path
import re
from typing import TypeAlias

from binaries import find_binary

ROOT = Path(__file__).resolve().parents[1]
SOURCES = Path("QCP_examples")
BUILTIN_SOURCES = SOURCES / "verification/builtin"
BUILTIN_PROOFS = Path("Rocq/Verification/BuiltIn")

EXCLUDED = {
    "Applications_human/typeinfer_rc/post_transport.c",  # Diagnostic fixture, not a verification case.
    "Applications_human/minisat/main_qcp.c",  # Native command-line frontend.
    # Generated through the split wrappers; keep aggregate proof modules intact.
    "Applications_human/CDCL/CDCL_qcp.c",
    # Codeforces
    "LLM_bench/Codeforces/examples_shard00/P025_1207B_square_filling.c",
    "LLM_bench/Codeforces/examples_shard00/P028_1941D_rudolf_and_the_ball_game.c",
    "LLM_bench/Codeforces/examples_shard00/P060_1725M_moving_both_hands.c",
    "LLM_bench/Codeforces/examples_shard00/P065_2001D_longest_max_min_subsequence.c",
    "LLM_bench/Codeforces/examples_shard00/P066_1280C_jeremy_bearimy.c",
    "LLM_bench/Codeforces/examples_shard00/P069_2014F_sheriffs_defense.c",
    "LLM_bench/Codeforces/examples_shard00/P072_276E_little_girl_and_problem_on_trees.c",
    "LLM_bench/Codeforces/examples_shard00/P074_507E_breaking_good.c",
    "LLM_bench/Codeforces/examples_shard00/P075_796D_police_stations.c",
    "LLM_bench/Codeforces/examples_shard00/P076_1039C_network_safety.c",
    "LLM_bench/Codeforces/examples_shard00/P077_1704E_count_seconds.c",
    "LLM_bench/Codeforces/examples_shard00/P079_505D_mr_kitayutas_technology.c",
    "LLM_bench/Codeforces/examples_shard00/P083_547C_mike_and_foam.c",
    "LLM_bench/Codeforces/examples_shard00/P084_1527D_mex_tree.c",
    "LLM_bench/Codeforces/examples_shard00/P085_375D_tree_and_queries.c",
    "LLM_bench/Codeforces/examples_shard00/P086_83C_track.c",
    "LLM_bench/Codeforces/examples_shard00/P088_1725E_electrical_efficiency.c",
    "LLM_bench/Codeforces/examples_shard00/P090_317C_balance.c",
    "LLM_bench/Codeforces/examples_shard00/P092_1495D_bfs_trees.c",
    "LLM_bench/Codeforces/examples_shard00/P093_541D_super_j.c",
    "LLM_bench/Codeforces/examples_shard00/P094_500F_new_year_shopping.c",
    "LLM_bench/Codeforces/examples_shard00/P095_827D_best_edge_weight.c",
    "LLM_bench/Codeforces/examples_shard00/P097_1612F_armor_and_weapons.c",
    "LLM_bench/Codeforces/examples_shard00/P099_1535F_string_distance.c",
    "LLM_bench/Codeforces/examples_shard00/P100_896E_welcome_home_chtholly.c",
    "LLM_bench/Codeforces/examples_shard03/P001_110A_nearly_lucky_number.c",
    "LLM_bench/Codeforces/examples_shard03/P002_1398B_substring_removal_game.c",
    "LLM_bench/Codeforces/examples_shard03/P003_1656A_good_pairs.c",
    "LLM_bench/Codeforces/examples_shard03/P004_1684A_digit_minimization.c",
    "LLM_bench/Codeforces/examples_shard03/P005_1900A_cover_in_water.c",
    "LLM_bench/Codeforces/examples_shard03/P006_1935A_entertainment_in_mac.c",
    "LLM_bench/Codeforces/examples_shard03/P007_1808A_lucky_numbers.c",
    "LLM_bench/Codeforces/examples_shard03/P008_1927B_following_the_string.c",
    "LLM_bench/Codeforces/examples_shard03/P009_2042B_game_with_colored_marbles.c",
    "LLM_bench/Codeforces/examples_shard03/P010_215A_bicycle_chain.c",
    "LLM_bench/Data_structures/union_find/union_find.c",  # Implementation sketch.
    "QCP_demos_LLM/simple_arith/test.c",  # Local scratch example.
}

# Per-example options
EXTRA_ARGS = {
    "LLM_bench/Algorithms/convex_hull_float/convex_hull_float.c": ["--float-finite-vc"],
    "LLM_bench/NOIP/y2001/P1026/P1026.c": [
        "-slp", "QCP_examples/verification/builtin/", "SimpleC.Verification.BuiltIn",
    ],
    # Keep the libc models' established architecture and byte order; see
    # QCP_examples/stdlib/tools/verify.py. These are not host defaults.
    "stdlib/musl/strstr_RL.c": ["--arch", "64", "--endian", "big"],
    "stdlib/musl/strstr_rel_cleanup.strategies": ["--arch", "64", "--endian", "big"],
    "stdlib/glibc/two-way_RL.c": ["--arch", "32", "--endian", "big"],
    "stdlib/glibc/horspool_memmem_RL.c": ["--arch", "32", "--endian", "big"],
    "stdlib/glibc/available.c": ["--arch", "32", "--endian", "big"],
    "stdlib/glibc/two-way_dynamic_RL.c": ["--arch", "32", "--endian", "big"],
    "stdlib/glibc/horspool_dynamic_RL.c": ["--arch", "32", "--endian", "big"],
    "stdlib/glibc/strstr_tw_bridge.c": ["--arch", "32", "--endian", "big"],
    "stdlib/glibc/strstr_RL.c": ["--arch", "32", "--endian", "big"],
    "stdlib/glibc/strlen_word.c": ["--arch", "64", "--endian", "little", "--CRules", "naive_C_Rules"],
    "stdlib/glibc/memmove_bytes.c": ["--arch", "64", "--endian", "little"],
    "stdlib/glibc/memmove_loops.c": ["--arch", "64", "--endian", "little"],
    "stdlib/glibc/memmove.c": ["--arch", "64", "--endian", "little"],
}

# Keep existing proof module names when they differ from the C filename.
OUTPUT_STEMS = {
    "LLM_bench/NOIP/y2001/P1025/P1025.c": "p1025",
    "LLM_bench/NOIP/y2001/P1026/P1026.c": "p1026",
    "LLM_bench/NOIP/y2002/P1031/P1031.c": "p1031",
    "stdlib/musl/strstr_RL.c": "strstr_rel",
    "stdlib/glibc/two-way_RL.c": "two_way_rel",
    "stdlib/glibc/horspool_memmem_RL.c": "horspool_memmem_rel",
    "stdlib/glibc/two-way_dynamic_RL.c": "two_way_dynamic",
    "stdlib/glibc/horspool_dynamic_RL.c": "horspool_dynamic",
    "stdlib/glibc/strstr_RL.c": "strstr",
}

# These libc cases prove every VC in manual, including solver-classified
# automatic obligations. Preserve their admission-free assembly on refresh.
MANUAL_ONLY_CASES = frozenset({
    "stdlib/glibc/available.c",
    "stdlib/glibc/memmove_bytes.c",
    "stdlib/glibc/memmove_loops.c",
    "stdlib/glibc/memmove.c",
    "stdlib/glibc/strstr_tw_bridge.c",
})

# Explicitly retain existing, kernel-checked manual proofs when regeneration
# moves the same VC into the automatic classification.
PREFER_MANUAL_FIELDS = {
    "stdlib/musl/strstr_RL.c": {
        "proof_of_twoway_strstr_partial_solve_wit_36":
            "proof_of_twoway_strstr_partial_solve_wit_36",
        "proof_of_twoway_strstr_partial_solve_wit_37":
            "proof_of_twoway_strstr_partial_solve_wit_37",
    },
    "stdlib/glibc/horspool_memmem_RL.c": {
        "proof_of_horspool_memmem_refinement_entail_wit_10_2":
            "proof_of_horspool_memmem_refinement_entail_wit_10_2",
    },
    "stdlib/glibc/horspool_dynamic_RL.c": {
        "proof_of_horspool_memmem_refinement_entail_wit_11_2":
            "proof_of_horspool_memmem_refinement_entail_wit_11_2",
    },
    "stdlib/glibc/two-way_RL.c": {
        "proof_of_two_way_long_needle_entail_wit_16":
            "proof_of_two_way_long_needle_entail_wit_16",
    },
    "stdlib/glibc/two-way_dynamic_RL.c": {
        "proof_of_two_way_long_needle_entail_wit_18":
            "proof_of_two_way_long_needle_entail_wit_18",
    },
    "test_code_verify/mpz_gcd_divides_check.c": {
        "proof_of_mpz_gcd_divides_check_partial_solve_wit_12":
            "verified_mpz_gcd_divides_check_partial_solve_wit_12",
    },
    "LLM_bench/NOIP/y2001/P1026/P1026.c": {
        "proof_of_max_words_entail_wit_4": "verified_max_words_entail_wit_4",
    },
    "LLM_bench/Engineering/string/memchr.c": {
        "proof_of_memchr_entail_wit_2": "verified_memchr_entail_wit_2",
    },
    "LLM_bench/Engineering/string/search.c": {
        "proof_of_memchr_entail_wit_2": "verified_memchr_entail_wit_2",
    },
    "LLM_bench/Codeforces/examples_shard00/P010_48A_rock_paper_scissors.c": {
        "proof_of_solver_entail_wit_2_1": "verified_solver_entail_wit_2_1",
        "proof_of_solver_entail_wit_2_2": "verified_solver_entail_wit_2_2",
    },
    "LLM_bench/Codeforces/examples_shard00/P063_1977C_nikita_and_lcm.c": {
        "proof_of_solver_entail_wit_1": "verified_solver_entail_wit_1",
    },
    "LLM_bench/Codeforces/examples_shard00/P047_1523C_compression_and_expansion.c": {
        "proof_of_solver_entail_wit_7": "proof_of_solver_entail_wit_7",
    },
    "LLM_bench/Codeforces/examples_shard09/P002_1382A_common_subsequence.c": {
        "proof_of_solver_entail_wit_5": "verified_solver_entail_wit_5",
    },
    "LLM_bench/Codeforces/examples_shard09/P004_2008B_square_or_not.c": {
        "proof_of_solver_entail_wit_7_5": "verified_solver_entail_wit_7_5",
    },
    "LLM_bench/Codeforces/examples_shard09/P005_707A_brains_photos.c": {
        "proof_of_solver_entail_wit_2": "verified_solver_entail_wit_2",
    },
    "LLM_bench/Codeforces/examples_shard09/P018_1382B_sequential_nim.c": {
        "proof_of_solver_entail_wit_2": "verified_solver_entail_wit_2",
    },
    "LLM_bench/Codeforces/examples_shard09/P053_1594D_the_number_of_imposters.c": {
        "proof_of_solver_entail_wit_14_3": "verified_solver_entail_wit_14_3",
    },
    "LLM_bench/Codeforces/examples_shard09/P083_938E_max_history.c": {
        "proof_of_solver_entail_wit_6": "verified_solver_entail_wit_6",
    },
    "Applications_human/CDCL/CDCL_qcp_solver.c": {
        "proof_of_decide_entail_wit_5": "verified_decide_entail_wit_5",
    },
    "Applications_human/CDCL/CDCL_qcp.c": {
        "proof_of_decide_entail_wit_5": "verified_decide_entail_wit_5",
    },
}

# The excluded, manually maintained aggregate exports these three modules.
# This layout only supports checker refresh; it does not add a generation task.
AUTO_PROOF_FIELD_SOURCES = {
    "Applications_human/CDCL/CDCL_qcp.c": (
        "CDCL_qcp_solver_proof_auto.v",
        "CDCL_qcp_bcp_proof_auto.v",
        "CDCL_qcp_backtrack_proof_auto.v",
    ),
}

# Public source roots, their Rocq output directories and logical namespaces.
LIBRARIES = OrderedDict(
    [
        ("verification", ("Rocq/Verification", "SimpleC.Verification")),
        ("stdlib", ("Rocq/stdlib", "SimpleC.StdLib")),
    ]
)

# Array/data-structure headers still in demos until the next extraction phase.
EXTRA_INCLUDE_DIRS = OrderedDict(
    [
        ("LLM_bench", ["QCP_demos_LLM"]),
        ("Applications_human/CDCL", ["QCP_demos_LLM"]),
    ]
)


@dataclass(frozen=True)
class ProgramVC:
    source: Path


@dataclass(frozen=True)
class StrategyVC:
    source: Path


@dataclass(frozen=True)
class BuiltinExport:
    pass


GenerationTask: TypeAlias = ProgramVC | StrategyVC | BuiltinExport
TASK_TYPES = {"builtin": BuiltinExport, "strategy": StrategyVC, "program": ProgramVC}


@dataclass(frozen=True)
class GeneratedFile:
    """A source-tree destination and its path inside a candidate output directory."""

    source: Path
    candidate: Path
    manual: bool = False
    optional: bool = False


def output_stem(source: Path) -> str:
    return OUTPUT_STEMS.get(source.relative_to(SOURCES).as_posix(), source.stem)


def apply_proof_assembly_policy(task: GenerationTask, output: Path) -> None:
    """Retain per-case proof ownership without changing any generated VC."""
    if not isinstance(task, ProgramVC):
        return
    case = task.source.relative_to(SOURCES).as_posix()
    if case not in MANUAL_ONLY_CASES and case not in PREFER_MANUAL_FIELDS:
        return
    stem = output_stem(task.source)
    path = output / f"{stem}_goal_check.v"
    text = path.read_text(encoding="utf-8")
    header = f"Require Import {stem}_goal {stem}_proof_auto {stem}_proof_manual."
    include = f"  Include {stem}_proof_auto.\n"
    if text.count(header) != 1 or text.count(include) != 1 or "Module VC_Correctness : VC_Correct." not in text:
        raise ValueError(f"Unexpected generated goal-check structure: {path}")
    if case in MANUAL_ONLY_CASES:
        text = text.replace(header, f"Require Import {stem}_goal {stem}_proof_manual.").replace(include, "")
        comment = ("(* Generated with the manual-only policy in scripts/generation_tasks.py.\n"
                   "   Every VC, including automatic obligations, is checked from manual. *)\n")
    else:
        preferred = PREFER_MANUAL_FIELDS[case]
        fields = []
        for filename in AUTO_PROOF_FIELD_SOURCES.get(case, (f"{stem}_proof_auto.v",)):
            auto = (output / filename).read_text(encoding="utf-8")
            fields.extend(re.findall(r"^Lemma (proof_of_\w+)\s*:", auto, re.MULTILINE))
        if (len(fields) != len(set(fields)) or not preferred.keys() <= set(fields)
                or any(not re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*", helper)
                       for helper in preferred.values())):
            raise ValueError(f"Unexpected automatic proof fields for manual preference: {path}")
        aliases = "".join(f"  Definition {name} := {stem}_proof_auto.{name}.\n"
                          for name in fields if name not in preferred)
        aliases += "".join(f"  Definition {name} := {stem}_proof_manual.{helper}.\n"
                           for name, helper in preferred.items() if name != helper)
        text = text.replace(include, aliases)
        comment = ("(* Generated with explicit manual field ownership in scripts/generation_tasks.py.\n"
                   "   Automatic aliases exclude the configured, proved manual fields. *)\n")
    path.write_text(
        comment + text,
        encoding="utf-8",
    )


def outputs(task: GenerationTask, builtin_names=()) -> list[GeneratedFile]:
    match task:
        case BuiltinExport():
            files = []
            for name in builtin_names:
                files.append(GeneratedFile(BUILTIN_SOURCES / f"{name}.strategies",
                                           Path("strategies") / f"{name}.strategies"))
                for suffix in ("goal", "proof", "goal_check"):
                    filename = f"{name}_strategy_{suffix}.v"
                    manual = suffix == "proof"
                    files.append(GeneratedFile(BUILTIN_PROOFS / filename,
                        Path("proofs") / (filename + (".in" if manual else "")), manual))
            return files
        case ProgramVC(source):
            suffixes = ("goal", "proof_auto", "goal_check", "def", "proof_manual")
            manual_suffix = "proof_manual"
        case StrategyVC(source):
            suffixes = ("strategy_goal", "strategy_goal_check", "strategy_proof")
            manual_suffix = "strategy_proof"
        case _:
            raise TypeError(f"Unknown generation task: {task!r}")
    stem = output_stem(source)
    return [GeneratedFile(
        output_directory(source.parent) / f"{stem}_{suffix}.v",
        Path(f"{stem}_{suffix}.v" + (".in" if suffix == manual_suffix else "")),
        manual=suffix == manual_suffix, optional=suffix == "def",
    ) for suffix in suffixes]


@cache
def strategy_directories() -> frozenset[Path]:
    """Only scan when constructing a tool command, once per CLI process."""
    return frozenset(
        path.parent.relative_to(ROOT) for path in (ROOT / SOURCES).rglob("*.strategies")
        if (ROOT / BUILTIN_SOURCES) not in path.parents
    )


def task_name(task: GenerationTask) -> str:
    match task:
        case ProgramVC(source) | StrategyVC(source):
            return source.relative_to(SOURCES).as_posix()
        case BuiltinExport():
            return "builtin strategies"
    raise TypeError(f"Unknown generation task: {task!r}")


def logic_path(directory: Path) -> str:
    relative = directory.relative_to(SOURCES)
    # libc case proofs and models predate the shared StdLib extraction.
    if relative.parts[:2] in (("stdlib", "glibc"), ("stdlib", "musl")):
        return ".".join(("SimpleC", "EE", *relative.parts))
    if relative.parts[:2] == ("verification", "builtin"):
        return ".".join(("SimpleC.Verification.BuiltIn", *relative.parts[2:]))
    if relative.parts and relative.parts[0] in LIBRARIES:
        return ".".join((LIBRARIES[relative.parts[0]][1], *relative.parts[1:]))
    return ".".join(("SimpleC", "EE", *relative.parts))


def search_args(source: Path) -> list[str]:
    # Nearest directory first, then ancestors and the shared example library.
    directories = list(source.parents)[: len(source.relative_to(SOURCES).parts) - 1]
    relative = source.relative_to(SOURCES)
    directories += [SOURCES / name for name in LIBRARIES]
    for prefix, names in EXTRA_INCLUDE_DIRS.items():
        if Path(prefix) in relative.parents:
            directories += [SOURCES / name for name in names]
    directories.append(SOURCES)
    args = []
    for directory in OrderedDict.fromkeys(directories):
        args += [
            "-I" + directory.as_posix() + "/",
            "-slp",
            directory.as_posix() + "/",
            logic_path(directory),
        ]
    # -slp is not recursive: also map sibling strategy libraries (e.g. GMP).
    for directory in sorted(strategy_directories() - set(directories), key=lambda path: path.parts):
        args += ["-slp", directory.as_posix() + "/", logic_path(directory)]
    return args


def output_directory(directory: Path) -> Path:
    relative = directory.relative_to(SOURCES)
    if relative.parts[:2] in (("stdlib", "glibc"), ("stdlib", "musl")):
        return Path("Rocq/examples") / relative
    if relative.parts[:2] == ("verification", "builtin"):
        return Path("Rocq/Verification/BuiltIn").joinpath(*relative.parts[2:])
    if relative.parts and relative.parts[0] in LIBRARIES:
        return Path(LIBRARIES[relative.parts[0]][0]).joinpath(*relative.parts[1:])
    return Path("Rocq/examples") / relative


def command(task: GenerationTask, *, output: Path | None = None,
            builtin_export: Path | None = None,
            manual_templates: bool = False) -> tuple[list[str], Path]:
    template_args = ["--proof-manual-as-template"] if manual_templates else []
    match task:
        case BuiltinExport():
            output = output if output is not None else BUILTIN_PROOFS
            export = builtin_export if builtin_export is not None else BUILTIN_SOURCES
            return [
                str(find_binary("StrategyCheck")),
                "--builtin-strategy-export-dir", export.as_posix(),
                "--builtin-strategy-proof-dir", output.as_posix(),
                "--coq-logic-path", "SimpleC.Verification.BuiltIn",
                "--no-exec-info",
            ] + template_args, output
        case ProgramVC(source):
            executable = find_binary("symexec")
        case StrategyVC(source):
            executable = find_binary("StrategyCheck")
        case _:
            raise TypeError(f"Unknown generation task: {task!r}")
    relative = source.relative_to(SOURCES)
    output = output if output is not None else output_directory(source.parent)
    args = [
        str(executable),
        "--input-file",
        source.as_posix(),
        "--coq-output-dir",
        output.as_posix() + "/",
        "--coq-logic-path",
        logic_path(source.parent),
        "--no-exec-info",
    ]
    args += search_args(source)
    args += EXTRA_ARGS.get(relative.as_posix(), [])
    if output_stem(source) != source.stem:
        args.append("--input-file-name=" + output_stem(source) + source.suffix)
    return args + template_args, output


def is_builtin_snapshot(path: Path) -> bool:
    with path.open(encoding="utf-8") as source:
        return source.readline().startswith("// qcp-builtin: builtin/")


def discover_programs(root: Path = ROOT, directory: Path | None = None) -> list[ProgramVC]:
    """Discover all programs, or only direct children of a SOURCES-relative directory."""
    paths = ((root / SOURCES).rglob("*.c") if directory is None
             else (root / SOURCES / directory).glob("*.c"))
    return [
        ProgramVC(path.relative_to(root))
        for path in sorted(paths, key=lambda path: path.parts)
        if path.relative_to(root / SOURCES).as_posix() not in EXCLUDED
    ]


def discover_strategies(root: Path = ROOT, directory: Path | None = None) -> list[StrategyVC]:
    # Builtins come from the tool, not from their exported snapshots.
    paths = ((root / SOURCES).rglob("*.strategies") if directory is None
             else (root / SOURCES / directory).glob("*.strategies"))
    return [
        StrategyVC(path.relative_to(root))
        for path in sorted(paths, key=lambda path: path.parts)
        if path.relative_to(root / SOURCES).as_posix() not in EXCLUDED
        and not is_builtin_snapshot(path)
    ]


def discover_vcs(root: Path = ROOT, directory: Path | None = None) -> list[ProgramVC | StrategyVC]:
    return [*discover_strategies(root, directory), *discover_programs(root, directory)]


def discover(root: Path = ROOT) -> list[GenerationTask]:
    return [BuiltinExport(), *discover_vcs(root)]


def temporary_outputs(task: GenerationTask, output: Path) -> list[Path]:
    """List only this task's generator staging files, never final outputs."""
    names = (source.stem for source in (ROOT / BUILTIN_SOURCES).glob("*.strategies")
             if is_builtin_snapshot(source)) if isinstance(task, BuiltinExport) else ()
    return [output / (file.source.name + ".sacgen.tmp")
            for file in outputs(task, names) if file.source.suffix == ".v"]
