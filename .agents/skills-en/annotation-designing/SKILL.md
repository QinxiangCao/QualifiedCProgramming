---
name: annotation-designing
description: Review QCP examples for agreement between problem semantics, backend definitions and C contracts. For controller-assigned annotation attempts, design or repair annotations and loop invariants.
---

# Annotation Design and Authoring

When the handoff backend is `isabelle`, first read [Isabelle backend conventions](../../docs/isabelle-backend-en.md) completely. Its artifact, syntax and tool conventions replace Rocq-specific instructions; ownership and report contracts remain unchanged.

For Isabelle, write `Import Isabelle` and necessary `Printing Isabelle Name`
annotations in the assigned C/header files. Do not create TSV configurations or
manual strategy registries. Preserve executable C, layouts, frozen declarations,
and operation identity; supply actual definitions and proofs in the case library.

For a standalone audit, read [read-only specification review](docs/spec-review.md) and the [checklist](docs/design-and-annotation-checklist.md), then consult the relevant design references. When the user requests review only, deliver findings and evidence. The workflow below applies to controller-assigned annotation attempts.

One annotation owner handles the initial attempt and every retry in the main root.

Work in this order:

    problem statement
      -> natural-language specification
      -> Rocq specification
      -> C function contract
      -> loop invariant
      -> symexec

The natural-language specification, Rocq Spec, and C Ensure state the same output relation. Editorials, algorithm hints, loop state, DP transitions, and data-structure construction do not belong in the top-level specification. Use the C source to identify parameters, object layouts, reads, writes, calls, and return paths in the active configuration, not to infer the correct answer from the implementation.

Before writing a definition, search the current dependencies, canonical case library, and shared libraries. Directly combine existing core predicates without adding synonymous predicates or successive wrappers. When the problem meaning or a cross-function interface needs a name, keep one case predicate and refer to it directly everywhere else. See [the knowledge rules](docs/spec-and-contract-knowledge.md) for types, library interfaces, and the limits on spatial predicates.

Result and progress predicates contain mathematics only, without memory ownership, input restrictions, or implementation-safety ranges. Retain the candidate sets, valid domains, and output formats needed to define the answer. Expand input ranges, element ranges, and overflow conditions in the function contract. Use With for logical values and Require for entry conditions and resources. Ensure connects the final result to the actual return value or output memory and states resource return or transfer separately.

Put one Inv Assert before every loop. It contains only mathematical progress, ranges needed by the next execution step, live resources, and necessary @pre bridges. Use an ordinary Assert only when symbolic execution cannot recover state needed downstream; it may appear before an if, but not before a return or an Inv Assert. Do not use by local, branch control, ordinary Inv, multi-invariants, or call where clauses in a function body.

Keep a user-provided specification unchanged. If it must change, describe the function, reason, edit, and semantic change in agent_output.md and return it to main. Continue in the same attempt after user approval and unfreeze.

## Required Reading

1. Read [the design, authoring, and repair workflow](workflows/annotation-designing.md) in full.
2. Read [the annotation design guide](docs/annotation-design-guide.md), [the QCP C annotation authoring reference](docs/annotation-authoring-reference.md), [the specification and function-contract knowledge rules](docs/spec-and-contract-knowledge.md), and [the checklist](docs/design-and-annotation-checklist.md) in full. The added knowledge rules constrain artifact contents without changing the workflow.
3. For arrays or strings, read [arrays and strings](docs/array-string-guide.md).
4. For pure propositions, finite quantification, or witnesses, read [pure proposition predicates](docs/pure-proposition-predicates.md).
5. When an ordinary Assert is needed, read [ordinary Assert placement](docs/semantic-assert-placement.md).
6. For concrete patterns, read [the concise predicate examples](docs/internal-predicate-examples.md); read only the relevant binary-answer or algorithm-mirror example when needed.
7. When ownership of nested objects, pointers, and pointees needs clarification, or object lifecycle operations change resources, read [C objects and resources](docs/object-and-resource-guide.md).

Follow the workflow's input/write boundaries, commands, retry, and report contracts. Stop writing after the terminal report; main's `finalize-delivery` performs the complete annotation acceptance against current inputs. Repairs keep the same owner. Never edit or prove manual VCs.
