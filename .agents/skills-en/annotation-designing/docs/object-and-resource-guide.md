# C Objects and Resources

Use this guide for nested objects, pointer references, initialization, reclamation, or ownership transfer. It helps select and check existing representations; the workflow and [knowledge rules](spec-and-contract-knowledge.md) still govern write boundaries, available spatial predicates, and commands.

## Objects and Logical Values

Read the objects, fields, byte ranges, and necessary call context actually accessed by the target C in the active configuration before selecting an existing representation. The problem defines the correct result; C defines parameters, layout, accesses, and resource changes. Reading an external function does not make it part of the current verification target.

For each logical component, check whether it serves problem semantics, observable behavior, or representation; whether it must survive across calls; and whether other components already determine it. A cursor, temporary variable, or loop-control state used only by a local proof is not part of the object's abstract state. Follow the knowledge rules for type selection; a C struct does not by itself justify a new Record.

Express mathematical results, pure validity, and spatial ownership separately. Scratch memory excluded from the mathematical specification may still require ownership. Pure propositions and `emp` do not grant load/store permissions.

## Ownership

First classify a pointer as an array/buffer view, a single cell, or an address passed only as a logical value. Use a supported cell resource of the corresponding type for a single output parameter; model the pointer cell at `T **slot` separately from its pointee. A pointer parameter does not automatically require an array. Do not hide a cell-type or permission mismatch behind a length-one array. Merely passing an address does not imply ownership of its pointee; inspect actual dereferences and callee contracts.

Distinguish these cases for memory actually accessed:

- known-owned: the address is owned and the required value or structure is known;
- unknown-owned: the address is owned but its value is hidden or uninitialized;
- not-owned: there is currently no permission for the address.

Owning an unknown value does not permit reading uninitialized memory. Every load/store requires matching spatial resources and the necessary prior state; do not own the same memory twice in one state.

Ownership of a pointer field covers its cell, not its pointee. A physically embedded object must not be owned both by an outer whole-struct assertion and an inner assertion. Divide container links and payload according to existing interfaces. Audit `memset` and `memcpy` over the entire accessed byte range, not just fields with mathematical meaning.

Reuse predicates that express the actual layout and ownership, and restore resources after local accesses using existing rules. Do not create a focus/cursor wrapper for each field operation, a new foundational spatial predicate, or a synonymous representation. When an interface is missing, record the actual object, missing resources, and why existing interfaces do not apply in `agent_output.md`, then follow the existing workflow.

## Initialization and Resource Changes

Initialization starts from resources actually owned; do not assume the runtime invariant already holds at entry. For initialization, normal operations, failure rollback, deletion, and reclamation within the current target, check:

    entry resources
      -> permissions and values required by every load/store
      -> abstract change corresponding to the concrete update
      -> resource return, release, or transfer
      -> exit resources and contents that must be preserved

Pay particular attention to partial initialization and early returns. Released resources cannot be returned or accessed; transferred resources belong only to the recipient. Preserve unchanged resources still covered by this contract rather than dropping them to shorten annotations.

Identify what establishes each exit resource: preservation of an entry resource, writes covering the claimed region, or a checked callee contract. Partial writes to initially uninitialized storage do not establish an initialized whole-buffer `full_shape` or `full`. Tie the written count to the actual counter or return value. Preserve the unwritten region according to its entry state, retaining exact contents when needed. Choose concrete array forms using the [array guide](array-string-guide.md). Apply the same checks to failure paths, global workspace and function-local `static` objects. If a static resource cannot be named, record the actual tool limitation; an external template does not authorize lifting variables or rewriting C.

For synchronization or shared resources, use applicable protocols already supported by the current dependencies. Do not invent tokens or assume that the current case owns another module's complete invariant.

## Notes and Repairs

For simple objects, inspect annotations directly. For more complex objects, briefly list objects, states, corresponding predicates, and resource ownership in the existing `agent_output.md` when useful. Record only conclusions or gaps that affect the design, without copying formal definitions.

After changing a predicate's layout, parameters, or ownership, revisit affected contracts, loops, and calls. When the predicate is already correct and only proof facts are missing, follow the existing annotation/proving responsibilities. Changes to a user specification still follow approval and unfreeze rules.
