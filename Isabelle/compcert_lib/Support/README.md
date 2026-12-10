# CompCert Proof Support

`CompCert_Inv.ML` implements `Coqlib.inv` using registered predicate case rules,
conjunctions, constructors, and equality facts. The three `qcp_*` methods in
`Coqlib.thy` are internal composition helpers, not additional source interfaces.

See the [library README](../README.md) for integer representations and methods.
