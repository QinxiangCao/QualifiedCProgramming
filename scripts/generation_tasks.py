"""Generation tasks, input discovery and command construction for QCP examples."""

from __future__ import annotations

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
    "LLM_bench/NOIP/y2020/P7114/P7114.c": [
        "-slp", "QCP_examples/verification/builtin/", "SimpleC.Verification.BuiltIn",
    ],
    "LLM_bench/NOIP/y2020/P7115/P7115.c": [
        "-slp", "QCP_examples/verification/builtin/", "SimpleC.Verification.BuiltIn",
    ],
    "LLM_bench/NOIP/y2020/P7116/P7116.c": [
        "-slp", "QCP_examples/verification/builtin/", "SimpleC.Verification.BuiltIn",
    ],
    "LLM_bench/NOIP/y2024/P11361/P11361.c": [
        "-slp", "QCP_examples/verification/builtin/", "SimpleC.Verification.BuiltIn",
    ],
    "LLM_bench/NOIP/y2024/P11362/P11362.c": [
        "-slp", "QCP_examples/verification/builtin/", "SimpleC.Verification.BuiltIn",
    ],
}

# These strategies depend on a record declared in the consumer, not its header.
STRATEGY_PROGRAM_OWNERS = {
    f"{folder}/eval.strategies": "eval_c_program"
    for folder in ("QCP_demos_human", "QCP_demos_LLM")
}

NOIP_IMPORT_STEMS = {
    # Preserve the lowercase module names of the earlier proof batches.
    "LLM_bench/NOIP/y2005/P1051/P1051.c": "p1051",
    "LLM_bench/NOIP/y2005/P1052/P1052.c": "p1052",
    "LLM_bench/NOIP/y2005/P1053/P1053.c": "p1053",
    "LLM_bench/NOIP/y2009/P1071/P1071.c": "p1071",
    "LLM_bench/NOIP/y2009/P1072/P1072.c": "p1072",
    "LLM_bench/NOIP/y2009/P1074/P1074.c": "p1074",
    "LLM_bench/NOIP/y2011/P1003/P1003.c": "p1003",
    "LLM_bench/NOIP/y2011/P1311/P1311.c": "p1311",
    "LLM_bench/NOIP/y2013/P1966/P1966.c": "p1966",
    "LLM_bench/NOIP/y2013/P1969/P1969.c": "p1969",
    "LLM_bench/NOIP/y2015/P2668/P2668.c": "p2668",
    "LLM_bench/NOIP/y2017/P3951/P3951.c": "p3951",
    "LLM_bench/NOIP/y2017/P3952/P3952.c": "p3952",
    "LLM_bench/NOIP/y2021/P7960/P7960.c": "p7960",
    "LLM_bench/NOIP/y2021/P7961/P7961.c": "p7961",
    "LLM_bench/NOIP/y2023/P9868/P9868.c": "p9868",
    "LLM_bench/NOIP/y2023/P9869/P9869.c": "p9869",
    "LLM_bench/NOIP/y2023/P9870/P9870.c": "p9870",
    "LLM_bench/NOIP/y2025/P14635/P14635.c": "p14635",
    "LLM_bench/NOIP/y2025/P14636/P14636.c": "p14636",
    # Cao Shuyuan NOIP import: retain the supplied proof module stems.
    "LLM_bench/NOIP/y2008/P1057/P1057.c": "ballgame",
    "LLM_bench/NOIP/y2008/P1055/P1055.c": "isbn",
    "LLM_bench/NOIP/y2008/P1149/P1149.c": "matches",
    "LLM_bench/NOIP/y2008/P1006/P1006.c": "notes",
    "LLM_bench/NOIP/y2008/P1056/P1056.c": "seating",
    "LLM_bench/NOIP/y2008/P1125/P1125.c": "monkey",
    "LLM_bench/NOIP/y2008/P1058/P1058.c": "stereogram",
    "LLM_bench/NOIP/y2010/P1179/P1179.c": "digit_statistics",
    "LLM_bench/NOIP/y2010/P1540/P1540.c": "translation",
    "LLM_bench/NOIP/y2010/P1158/P1158.c": "missile",
    "LLM_bench/NOIP/y2010/P1525/P1525.c": "prison",
    "LLM_bench/NOIP/y2010/P1199/P1199.c": "kingdoms",
    "LLM_bench/NOIP/y2010/P1541/P1541.c": "turtle",
    "LLM_bench/NOIP/y2010/P1190/P1190.c": "water_queue",
    "LLM_bench/NOIP/y2010/P1514/P1514.c": "water_city",
    "LLM_bench/NOIP/y2012/P1083/P1083.c": "classroom_borrowing",
    "LLM_bench/NOIP/y2012/P1082/P1082.c": "congruence_equation",
    "LLM_bench/NOIP/y2012/P1077/P1077.c": "flower_arrangement",
    "LLM_bench/NOIP/y2012/P1080/P1080.c": "kings_game",
    "LLM_bench/NOIP/y2012/P1075/P1075.c": "prime_factorization",
    "LLM_bench/NOIP/y2012/P1076/P1076.c": "treasure_hunt",
    "LLM_bench/NOIP/y2012/P1079/P1079.c": "vigenere_cipher",
    "LLM_bench/NOIP/y2014/P2141/P2141.c": "abacus_revision",
    "LLM_bench/NOIP/y2014/P2312/P2312.c": "equation_fast",
    "LLM_bench/NOIP/y2014/P1941/P1941.c": "flappy",
    "LLM_bench/NOIP/y2014/P2118/P2118.c": "ratio_revision",
    "LLM_bench/NOIP/y2014/P1328/P1328.c": "rps",
    "LLM_bench/NOIP/y2014/P2239/P2239.c": "spiral_revision",
    "LLM_bench/NOIP/y2014/P2258/P2258.c": "submatrix_revision",
    "LLM_bench/NOIP/y2014/P2038/P2038.c": "wireless",
    "LLM_bench/NOIP/y2016/P2822/caoshuyuan/P2822.c": "binomial",
    "LLM_bench/NOIP/y2016/P1909/P1909.c": "pencils",
    "LLM_bench/NOIP/y2016/P2827/P2827.c": "worms",
    "LLM_bench/NOIP/y2016/P2058/P2058.c": "harbor",
    "LLM_bench/NOIP/y2016/P2119/P2119.c": "magic",
    "LLM_bench/NOIP/y2016/P2010/P2010.c": "paldates",
    "LLM_bench/NOIP/y2016/P1563/P1563.c": "toy",
    "LLM_bench/NOIP/y2018/P5016/P5016.c": "dragon",
    "LLM_bench/NOIP/y2018/P5020/caoshuyuan/P5020.c": "money",
    "LLM_bench/NOIP/y2018/P5023/P5023.c": "game",
    "LLM_bench/NOIP/y2018/P5019/caoshuyuan/P5019.c": "road",
    "LLM_bench/NOIP/y2018/P5017/P5017.c": "bus",
    "LLM_bench/NOIP/y2018/P5015/P5015.c": "title",
    "LLM_bench/NOIP/y2020/P7115/P7115.c": "ball",
    "LLM_bench/NOIP/y2020/P7114/P7114.c": "stringmatch",
    "LLM_bench/NOIP/y2020/P7116/P7116.c": "walk_compact",
    "LLM_bench/NOIP/y2022/P8866/P8866.c": "meow",
    "LLM_bench/NOIP/y2022/P8865/P8865.c": "plant",
    "LLM_bench/NOIP/y2024/P11361/P11361.c": "edit",
    "LLM_bench/NOIP/y2024/P11362/P11362.c": "assign",
    "LLM_bench/NOIP/y2026/P18117/P18117.c": "bird",
    "LLM_bench/NOIP/y2026/P18116/P18116.c": "brave",
    "LLM_bench/NOIP/y2026/P18115/P18115.c": "chord",
}

ROCQ_EXTRA_ARGS = {
    **{path: ["--input-file-name=" + stem + ".c"] for path, stem in NOIP_IMPORT_STEMS.items()},
    **{path: ["--def-file-name=" + owner] for path, owner in STRATEGY_PROGRAM_OWNERS.items()},
    # The split translation units include CDCL_qcp.c as a header fragment.
    # It must not own the standalone strategy's complete layout.
    "Applications_human/CDCL/CDCL_qcp.strategies": ["--def-file-name=CDCL_qcp_strategy_program"],
    # Keep the established Rocq module names used by the existing proofs.
    "test_code_verify/test_mpz_div_identity.c": ["--input-file-name=di.c"],
    "LLM_bench/NOIP/y2001/P1025/P1025.c": ["--input-file-name=p1025.c"],
    "LLM_bench/NOIP/y2001/P1026/P1026.c": ["--input-file-name=p1026.c"],
    "LLM_bench/NOIP/y2002/P1031/P1031.c": ["--input-file-name=p1031.c"],
}

# family, C source, formal stem, pointer width, generator byte-order option
STDLIB_CASES = [
    ('musl', 'strstr_RL.c', 'strstr_rel', 64, 'big'),
    ('glibc', 'two-way_RL.c', 'two_way_rel', 32, 'big'),
    ('glibc', 'horspool_memmem_RL.c', 'horspool_memmem_rel', 32, 'big'),
    ('glibc', 'available.c', 'available', 32, 'big'),
    ('glibc', 'two-way_dynamic_RL.c', 'two_way_dynamic', 32, 'big'),
    ('glibc', 'horspool_dynamic_RL.c', 'horspool_dynamic', 32, 'big'),
    ('glibc', 'strstr_tw_bridge.c', 'strstr_tw_bridge', 32, 'big'),
    ('glibc', 'strstr_RL.c', 'strstr', 32, 'big'),
    ('glibc', 'strlen_word.c', 'strlen_word', 64, 'little'),
    ('glibc', 'memmove_bytes.c', 'memmove_bytes', 64, 'little'),
    ('glibc', 'memmove_loops.c', 'memmove_loops', 64, 'little'),
    ('glibc', 'memmove.c', 'memmove', 64, 'little'),
]
for family, source, stem, bits, endian in STDLIB_CASES:
    flags = ["--arch", str(bits), "--endian", endian]
    if stem != Path(source).stem:
        flags.append("--input-file-name=" + stem + ".c")
    ROCQ_EXTRA_ARGS[f"stdlib/{family}/{source}"] = flags
ROCQ_EXTRA_ARGS["stdlib/musl/strstr_rel_cleanup.strategies"] = ["--arch", "64", "--endian", "big"]


def is_libc_example(relative: Path) -> bool:
    # Only the public library at stdlib/ is SimpleC.StdLib. The libc case
    # studies have their own proofs and live under SimpleC.EE.stdlib.
    return relative.parts[:2] in {("stdlib", "glibc"), ("stdlib", "musl")}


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


def configured_args(source: Path) -> list[str]:
    name = source.relative_to(SOURCES).as_posix()
    return EXTRA_ARGS.get(name, []) + ROCQ_EXTRA_ARGS.get(name, [])


def configured_value(source: Path, *names: str) -> str | None:
    args = configured_args(source)
    value = None
    for index, arg in enumerate(args):
        if arg in names and index + 1 < len(args):
            value = args[index + 1]
        elif any(arg.startswith(name + "=") for name in names):
            value = arg.split("=", 1)[1]
    return value


def header_owner(source: Path, root: Path = ROOT) -> str | None:
    """Read the same first-64-line Coq Def marker as the Rocq printer."""
    if not (root / source).is_file():
        return None
    text = "\n".join((root / source).read_text(encoding="utf-8").splitlines()[:64])
    marker = re.search(r"(?:/\* |// |/\*@\s*|//@\s*)Coq\s+(?:Layout\s+)?Def\s+([a-zA-Z0-9_]+)", text)
    return marker.group(1) if marker else None


def include_directories(source: Path) -> list[Path]:
    directories = list(source.parents)[: len(source.relative_to(SOURCES).parts) - 1]
    relative = source.relative_to(SOURCES)
    directories += [SOURCES / name for name in LIBRARIES]
    for prefix, names in EXTRA_INCLUDE_DIRS.items():
        if Path(prefix) in relative.parents:
            directories += [SOURCES / name for name in names]
    directories.append(SOURCES)
    return list(OrderedDict.fromkeys(directories))


def included_headers(source: Path, root: Path = ROOT) -> list[Path]:
    """Conservatively inventory optional outputs, leaving C parsing to the tool.

    Conditional includes may over-approximate this set; outputs are optional.
    Unresolved/system includes remain the preprocessor's responsibility.
    """
    seen = {source}
    pending = [source]
    headers = []
    search = include_directories(source)
    while pending:
        current = pending.pop()
        if not (root / current).is_file():
            continue
        text = (root / current).read_text(encoding="utf-8")
        for name in re.findall(r'^\s*#\s*include\s*[<"]([^>"]+)[>"]', text, re.M):
            for directory in [current.parent, *search]:
                candidate = directory / name
                if (root / candidate).is_file():
                    resolved = (root / candidate).resolve()
                    try:
                        candidate = resolved.relative_to(root.resolve())
                    except ValueError:
                        candidate = resolved
                    if candidate not in seen:
                        seen.add(candidate)
                        pending.append(candidate)
                        if candidate.suffix.lower() in {".h", ".c"}:
                            headers.append(candidate)
                    break
    return sorted(headers)


def module_stem(raw: str) -> str:
    stem = re.sub(r"[^a-zA-Z0-9_]", "_", raw)
    prefix = "" if raw and re.match(r"[a-zA-Z_]", raw) else "C_"
    return prefix + (stem or "d")


def header_module_stem(raw: str, extension: str = ".h") -> str:
    """Match the printer's default header owner without shadowing a library."""
    stem = module_stem(raw)
    return stem + ("_c_program" if extension.lower() == ".c" else "_h_program")


def output_stem(source: Path) -> str:
    """Match the native output naming override without changing the input path."""
    override = configured_value(source, "--input-file-name")
    return module_stem(Path(override).stem if override else source.stem)


def definition_outputs(task: ProgramVC | StrategyVC,
                       root: Path = ROOT) -> list[GeneratedFile]:
    """Inventory optional printer outputs in the consumer's logical namespace.

    Marked headers name prebuilt owners, which the printer imports without
    regenerating. Unmarked headers can produce source-scoped definition files.
    Whether a header contains usable types remains the printer's decision.
    """
    source = task.source
    headers = included_headers(source, root)
    names = {header_module_stem(header.stem, header.suffix) for header in headers
             if header_owner(header, root) is None}
    explicit = configured_value(source, "--def-file-name", "--coq-def-file-name")
    stem = output_stem(source)
    own = explicit or stem + "_c_program"
    names.add(own)
    # The printer chooses this only when an actual header type owns own.
    # Include all candidate names: an include can contain no C types at all.
    owners = {header_owner(h, root) or header_module_stem(h.stem, h.suffix) for h in headers}
    if explicit is None and own in owners:
        suffix = 1
        fallback = stem + "_program_def"
        while fallback in owners:
            names.add(fallback)
            suffix += 1
            fallback = stem + f"_program_def_{suffix}"
        names.add(fallback)
    files = []
    for name in sorted(names):
        # Program/layout is Rules-independent; Specs and header derivations
        # live in separate files. All are optional according to native output.
        for suffix in ((".v",) if isinstance(task, StrategyVC) else (".v", "_spec.v")):
            filename = name + suffix
            files.append(GeneratedFile(output_directory(source.parent) / filename,
                                       Path(filename), optional=True))
        if isinstance(task, StrategyVC):
            continue
        filename = name + "_spec_proof.v"
        files.append(GeneratedFile(output_directory(source.parent) / filename,
                                   Path(filename + ".in"), manual=True, optional=True))
    return files


def validate_prebuilt_headers(task: ProgramVC | StrategyVC, generated: Path,
                             root: Path = ROOT) -> None:
    """Check actual imports: inactive includes must not cause false failures.

    A marked header is an import, not permission to generate or overwrite it.
    The printer decides which headers contain types and therefore need owners.
    """
    namespace = logic_path(task.source.parent)
    definitions = {namespace + "." + file.candidate.stem: generated / file.candidate
                   for file in definition_outputs(task, root)}
    suffix = "_strategy_goal.v" if isinstance(task, StrategyVC) else "_goal.v"
    pending = [generated / (output_stem(task.source) + suffix)]
    visited, imported = set(), set()
    while pending:
        path = pending.pop()
        if path in visited or not path.is_file():
            continue
        visited.add(path)
        for line in path.read_text(encoding="utf-8").splitlines():
            match = re.fullmatch(r"\s*(?:From\s+(\S+)\s+)?Require\s+(?:Import|Export)\s+(.+)\.\s*", line)
            if match is None:
                continue
            prefix = match[1] + "." if match[1] else ""
            for name in match[2].split():
                module = prefix + name
                imported.add(module)
                if module in definitions:
                    pending.append(definitions[module])
    for header in included_headers(task.source, root):
        owner = header_owner(header, root)
        if owner is None:
            continue
        module = namespace + "." + owner
        if module not in imported:
            continue
        definition = output_directory(task.source.parent) / (owner + ".v")
        if not (root / definition).is_file() and not (generated / (owner + ".v")).is_file():
            raise FileNotFoundError(
                f"Marked header {header} imports {module}, "
                f"but {definition} is missing. Generate this header with --coq-def-only "
                f"and --def-file-name={owner} in that output directory, using the "
                "consumer's Rules, before generating the consumer."
            )


@dataclass(frozen=True)
class GeneratedFile:
    """A source-tree destination and its path inside a candidate output directory."""

    source: Path
    candidate: Path
    manual: bool = False
    optional: bool = False


def outputs(task: GenerationTask, builtin_names=(), *, root: Path = ROOT) -> list[GeneratedFile]:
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
            suffixes = ("goal", "proof_auto", "goal_check", "proof_manual")
            manual_suffix = "proof_manual"
        case StrategyVC(source):
            suffixes = ("strategy_goal", "strategy_goal_check", "strategy_proof")
            manual_suffix = "strategy_proof"
        case _:
            raise TypeError(f"Unknown generation task: {task!r}")
    return [GeneratedFile(
        output_directory(source.parent) / f"{output_stem(source)}_{suffix}.v",
        Path(f"{output_stem(source)}_{suffix}.v" + (".in" if suffix == manual_suffix else "")),
        manual=suffix == manual_suffix,
    ) for suffix in suffixes] + definition_outputs(task, root)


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
    if relative.parts[:2] == ("verification", "builtin"):
        return ".".join(("SimpleC.Verification.BuiltIn", *relative.parts[2:]))
    if relative.parts and relative.parts[0] in LIBRARIES and not is_libc_example(relative):
        return ".".join((LIBRARIES[relative.parts[0]][1], *relative.parts[1:]))
    return ".".join(("SimpleC", "EE", *relative.parts))


def search_args(source: Path) -> list[str]:
    # Nearest directory first, then ancestors and the shared example library.
    directories = include_directories(source)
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
    if relative.parts[:2] == ("verification", "builtin"):
        return Path("Rocq/Verification/BuiltIn").joinpath(*relative.parts[2:])
    if relative.parts and relative.parts[0] in LIBRARIES and not is_libc_example(relative):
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
    args += configured_args(source)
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
