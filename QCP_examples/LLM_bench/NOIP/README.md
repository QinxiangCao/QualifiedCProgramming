# NOIP examples

The collection follows the repository's source/proof split:

- `QCP_examples/LLM_bench/NOIP/y<year>/<problem>/`: annotated C, local
  headers, and problem statements.
- `Rocq/examples/LLM_bench/NOIP/y<year>/<problem>/`: the case library,
  generated goals, automatic/manual proofs, and goal check.
- Logical prefix: `SimpleC.EE.LLM_bench.NOIP.y<year>.<problem>`.

The `y` prefix makes year directories valid Rocq module identifiers. The
annotated reference C files are now the canonical sources; their executable
code is identical to the former exercise versions. The full case libraries
replace the separate definition-only `lib.v` seeds. P1025, P1026, and P1031
retain their original lowercase Rocq file stems.

Included problems: 2000 (P1004, P1017, P1018), 2001 (P1025, P1026),
2002 (P1031, P1034), 2015 (P2678), 2016 (P2822), and 2018 (P5019, P5020).

From the repository root, build the collection with Dune:

```sh
dune build Rocq/examples/LLM_bench/NOIP
```

On Windows use `./dune.cmd build -j 2 Rocq/examples/LLM_bench/NOIP`.
The collection is also a dependency of the `SimpleC.EE.LLM_bench` umbrella.

This layout migration checks compilation of the imported proof files. Some
upstream proofs contain `Admitted`; successful compilation does not certify
that those proofs are complete. Generation scripts are unchanged.
