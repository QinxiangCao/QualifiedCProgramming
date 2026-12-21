From Stdlib Require Import ZArith Bool String List.
From Corelib Require Import RelationClasses Morphisms.
From Stdlib Require Import Psatz Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.SL.PredModule Require Import PredRulesSig.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string.
Local Open Scope list.
Import CNotation.
Require Export SimpleC.EE.Applications_human.minisat.vec_qcp_runtime_h_program.
Require Export SimpleC.EE.Applications_human.minisat.minisat_qcp_compat_h_program.
Require Export SimpleC.EE.Applications_human.minisat.solver_qcp_internal_h_program.
Require Export SimpleC.EE.Applications_human.minisat.vec_qcp_h_program.
Require Export SimpleC.EE.Applications_human.minisat.solver_qcp_h_program.
Module ProgramArch := Arch32.
#[local] Existing Instance ProgramArch.pointer_model.
Module ProgramEndian := BigEndian.

Module ProgramLayoutFragment <: CTypeLayoutFragmentSig.
  Definition sizeof_struct_type (name : string) : option Z :=
    if String.eqb name "stats_t" then Some 88
    else if String.eqb name "veci_t" then Some 12
    else if String.eqb name "solver_t" then Some 288
    else if String.eqb name "vecp_t" then Some 12
    else if String.eqb name "clause_t" then Some 4
    else None.

  Definition sizeof_union_type (name : string) : option Z :=
    None.

  Definition sizeof_enum_type (name : string) : option Z :=
    None.

  Definition sizeof_alias_type (name : string) : option Z :=
    if String.eqb name "clause" then Some 4
    else if String.eqb name "stats" then Some 88
    else if String.eqb name "solver" then Some 288
    else if String.eqb name "uint64" then Some 8
    else if String.eqb name "lbool" then Some 1
    else if String.eqb name "lit" then Some 4
    else if String.eqb name "bool" then Some 4
    else if String.eqb name "vecp" then Some 12
    else if String.eqb name "veci" then Some 12
    else if String.eqb name "__uint128_t" then Some 16
    else if String.eqb name "__int128_t" then Some 16
    else if String.eqb name "stats_t" then Some 88
    else if String.eqb name "veci_t" then Some 12
    else if String.eqb name "solver_t" then Some 288
    else if String.eqb name "vecp_t" then Some 12
    else if String.eqb name "clause_t" then Some 4
    else None.

  Definition field_type (record_type : c_object_type) (field : string) : option c_object_type :=
    match record_type with
    | COT_base (FET_struct record) =>
        if andb (String.eqb record "stats_t") (String.eqb field "starts") then Some (COT_base (FET_alias "uint64"))
        else if andb (String.eqb record "stats_t") (String.eqb field "decisions") then Some (COT_base (FET_alias "uint64"))
        else if andb (String.eqb record "stats_t") (String.eqb field "propagations") then Some (COT_base (FET_alias "uint64"))
        else if andb (String.eqb record "stats_t") (String.eqb field "inspects") then Some (COT_base (FET_alias "uint64"))
        else if andb (String.eqb record "stats_t") (String.eqb field "conflicts") then Some (COT_base (FET_alias "uint64"))
        else if andb (String.eqb record "stats_t") (String.eqb field "clauses") then Some (COT_base (FET_alias "uint64"))
        else if andb (String.eqb record "stats_t") (String.eqb field "clauses_literals") then Some (COT_base (FET_alias "uint64"))
        else if andb (String.eqb record "stats_t") (String.eqb field "learnts") then Some (COT_base (FET_alias "uint64"))
        else if andb (String.eqb record "stats_t") (String.eqb field "learnts_literals") then Some (COT_base (FET_alias "uint64"))
        else if andb (String.eqb record "stats_t") (String.eqb field "max_literals") then Some (COT_base (FET_alias "uint64"))
        else if andb (String.eqb record "stats_t") (String.eqb field "tot_literals") then Some (COT_base (FET_alias "uint64"))
        else if andb (String.eqb record "veci_t") (String.eqb field "size") then Some (COT_base FET_int)
        else if andb (String.eqb record "veci_t") (String.eqb field "cap") then Some (COT_base FET_int)
        else if andb (String.eqb record "veci_t") (String.eqb field "ptr") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "solver_t") (String.eqb field "size") then Some (COT_base FET_int)
        else if andb (String.eqb record "solver_t") (String.eqb field "cap") then Some (COT_base FET_int)
        else if andb (String.eqb record "solver_t") (String.eqb field "qhead") then Some (COT_base FET_int)
        else if andb (String.eqb record "solver_t") (String.eqb field "qtail") then Some (COT_base FET_int)
        else if andb (String.eqb record "solver_t") (String.eqb field "clauses") then Some (COT_base (FET_struct "vecp_t"))
        else if andb (String.eqb record "solver_t") (String.eqb field "learnts") then Some (COT_base (FET_struct "vecp_t"))
        else if andb (String.eqb record "solver_t") (String.eqb field "var_inc") then Some (COT_base FET_double)
        else if andb (String.eqb record "solver_t") (String.eqb field "var_decay") then Some (COT_base FET_double)
        else if andb (String.eqb record "solver_t") (String.eqb field "cla_inc") then Some (COT_base FET_float)
        else if andb (String.eqb record "solver_t") (String.eqb field "cla_decay") then Some (COT_base FET_float)
        else if andb (String.eqb record "solver_t") (String.eqb field "wlists") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "solver_t") (String.eqb field "activity") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "solver_t") (String.eqb field "assigns") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "solver_t") (String.eqb field "orderpos") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "solver_t") (String.eqb field "reasons") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "solver_t") (String.eqb field "levels") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "solver_t") (String.eqb field "trail") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "solver_t") (String.eqb field "binary") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "solver_t") (String.eqb field "tags") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "solver_t") (String.eqb field "tagged") then Some (COT_base (FET_struct "veci_t"))
        else if andb (String.eqb record "solver_t") (String.eqb field "stack") then Some (COT_base (FET_struct "veci_t"))
        else if andb (String.eqb record "solver_t") (String.eqb field "order") then Some (COT_base (FET_struct "veci_t"))
        else if andb (String.eqb record "solver_t") (String.eqb field "trail_lim") then Some (COT_base (FET_struct "veci_t"))
        else if andb (String.eqb record "solver_t") (String.eqb field "model") then Some (COT_base (FET_struct "veci_t"))
        else if andb (String.eqb record "solver_t") (String.eqb field "root_level") then Some (COT_base FET_int)
        else if andb (String.eqb record "solver_t") (String.eqb field "simpdb_assigns") then Some (COT_base FET_int)
        else if andb (String.eqb record "solver_t") (String.eqb field "simpdb_props") then Some (COT_base FET_int)
        else if andb (String.eqb record "solver_t") (String.eqb field "random_seed") then Some (COT_base FET_double)
        else if andb (String.eqb record "solver_t") (String.eqb field "progress_estimate") then Some (COT_base FET_double)
        else if andb (String.eqb record "solver_t") (String.eqb field "verbosity") then Some (COT_base FET_int)
        else if andb (String.eqb record "solver_t") (String.eqb field "stats") then Some (COT_base (FET_struct "stats_t"))
        else if andb (String.eqb record "vecp_t") (String.eqb field "size") then Some (COT_base FET_int)
        else if andb (String.eqb record "vecp_t") (String.eqb field "cap") then Some (COT_base FET_int)
        else if andb (String.eqb record "vecp_t") (String.eqb field "ptr") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "clause_t") (String.eqb field "size_learnt") then Some (COT_base FET_int)
        else if andb (String.eqb record "clause_t") (String.eqb field "lits") then Some (COT_array (COT_base (FET_alias "lit")) 0)
        else None
    | COT_base (FET_union record) =>
        None
    | COT_base (FET_alias record) =>
        if andb (String.eqb record "clause") (String.eqb field "size_learnt") then Some (COT_base FET_int)
        else if andb (String.eqb record "clause") (String.eqb field "lits") then Some (COT_array (COT_base (FET_alias "lit")) 0)
        else if andb (String.eqb record "stats") (String.eqb field "starts") then Some (COT_base (FET_alias "uint64"))
        else if andb (String.eqb record "stats") (String.eqb field "decisions") then Some (COT_base (FET_alias "uint64"))
        else if andb (String.eqb record "stats") (String.eqb field "propagations") then Some (COT_base (FET_alias "uint64"))
        else if andb (String.eqb record "stats") (String.eqb field "inspects") then Some (COT_base (FET_alias "uint64"))
        else if andb (String.eqb record "stats") (String.eqb field "conflicts") then Some (COT_base (FET_alias "uint64"))
        else if andb (String.eqb record "stats") (String.eqb field "clauses") then Some (COT_base (FET_alias "uint64"))
        else if andb (String.eqb record "stats") (String.eqb field "clauses_literals") then Some (COT_base (FET_alias "uint64"))
        else if andb (String.eqb record "stats") (String.eqb field "learnts") then Some (COT_base (FET_alias "uint64"))
        else if andb (String.eqb record "stats") (String.eqb field "learnts_literals") then Some (COT_base (FET_alias "uint64"))
        else if andb (String.eqb record "stats") (String.eqb field "max_literals") then Some (COT_base (FET_alias "uint64"))
        else if andb (String.eqb record "stats") (String.eqb field "tot_literals") then Some (COT_base (FET_alias "uint64"))
        else if andb (String.eqb record "solver") (String.eqb field "size") then Some (COT_base FET_int)
        else if andb (String.eqb record "solver") (String.eqb field "cap") then Some (COT_base FET_int)
        else if andb (String.eqb record "solver") (String.eqb field "qhead") then Some (COT_base FET_int)
        else if andb (String.eqb record "solver") (String.eqb field "qtail") then Some (COT_base FET_int)
        else if andb (String.eqb record "solver") (String.eqb field "clauses") then Some (COT_base (FET_struct "vecp_t"))
        else if andb (String.eqb record "solver") (String.eqb field "learnts") then Some (COT_base (FET_struct "vecp_t"))
        else if andb (String.eqb record "solver") (String.eqb field "var_inc") then Some (COT_base FET_double)
        else if andb (String.eqb record "solver") (String.eqb field "var_decay") then Some (COT_base FET_double)
        else if andb (String.eqb record "solver") (String.eqb field "cla_inc") then Some (COT_base FET_float)
        else if andb (String.eqb record "solver") (String.eqb field "cla_decay") then Some (COT_base FET_float)
        else if andb (String.eqb record "solver") (String.eqb field "wlists") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "solver") (String.eqb field "activity") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "solver") (String.eqb field "assigns") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "solver") (String.eqb field "orderpos") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "solver") (String.eqb field "reasons") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "solver") (String.eqb field "levels") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "solver") (String.eqb field "trail") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "solver") (String.eqb field "binary") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "solver") (String.eqb field "tags") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "solver") (String.eqb field "tagged") then Some (COT_base (FET_struct "veci_t"))
        else if andb (String.eqb record "solver") (String.eqb field "stack") then Some (COT_base (FET_struct "veci_t"))
        else if andb (String.eqb record "solver") (String.eqb field "order") then Some (COT_base (FET_struct "veci_t"))
        else if andb (String.eqb record "solver") (String.eqb field "trail_lim") then Some (COT_base (FET_struct "veci_t"))
        else if andb (String.eqb record "solver") (String.eqb field "model") then Some (COT_base (FET_struct "veci_t"))
        else if andb (String.eqb record "solver") (String.eqb field "root_level") then Some (COT_base FET_int)
        else if andb (String.eqb record "solver") (String.eqb field "simpdb_assigns") then Some (COT_base FET_int)
        else if andb (String.eqb record "solver") (String.eqb field "simpdb_props") then Some (COT_base FET_int)
        else if andb (String.eqb record "solver") (String.eqb field "random_seed") then Some (COT_base FET_double)
        else if andb (String.eqb record "solver") (String.eqb field "progress_estimate") then Some (COT_base FET_double)
        else if andb (String.eqb record "solver") (String.eqb field "verbosity") then Some (COT_base FET_int)
        else if andb (String.eqb record "solver") (String.eqb field "stats") then Some (COT_base (FET_struct "stats_t"))
        else if andb (String.eqb record "vecp") (String.eqb field "size") then Some (COT_base FET_int)
        else if andb (String.eqb record "vecp") (String.eqb field "cap") then Some (COT_base FET_int)
        else if andb (String.eqb record "vecp") (String.eqb field "ptr") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "veci") (String.eqb field "size") then Some (COT_base FET_int)
        else if andb (String.eqb record "veci") (String.eqb field "cap") then Some (COT_base FET_int)
        else if andb (String.eqb record "veci") (String.eqb field "ptr") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "stats_t") (String.eqb field "starts") then Some (COT_base (FET_alias "uint64"))
        else if andb (String.eqb record "stats_t") (String.eqb field "decisions") then Some (COT_base (FET_alias "uint64"))
        else if andb (String.eqb record "stats_t") (String.eqb field "propagations") then Some (COT_base (FET_alias "uint64"))
        else if andb (String.eqb record "stats_t") (String.eqb field "inspects") then Some (COT_base (FET_alias "uint64"))
        else if andb (String.eqb record "stats_t") (String.eqb field "conflicts") then Some (COT_base (FET_alias "uint64"))
        else if andb (String.eqb record "stats_t") (String.eqb field "clauses") then Some (COT_base (FET_alias "uint64"))
        else if andb (String.eqb record "stats_t") (String.eqb field "clauses_literals") then Some (COT_base (FET_alias "uint64"))
        else if andb (String.eqb record "stats_t") (String.eqb field "learnts") then Some (COT_base (FET_alias "uint64"))
        else if andb (String.eqb record "stats_t") (String.eqb field "learnts_literals") then Some (COT_base (FET_alias "uint64"))
        else if andb (String.eqb record "stats_t") (String.eqb field "max_literals") then Some (COT_base (FET_alias "uint64"))
        else if andb (String.eqb record "stats_t") (String.eqb field "tot_literals") then Some (COT_base (FET_alias "uint64"))
        else if andb (String.eqb record "veci_t") (String.eqb field "size") then Some (COT_base FET_int)
        else if andb (String.eqb record "veci_t") (String.eqb field "cap") then Some (COT_base FET_int)
        else if andb (String.eqb record "veci_t") (String.eqb field "ptr") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "solver_t") (String.eqb field "size") then Some (COT_base FET_int)
        else if andb (String.eqb record "solver_t") (String.eqb field "cap") then Some (COT_base FET_int)
        else if andb (String.eqb record "solver_t") (String.eqb field "qhead") then Some (COT_base FET_int)
        else if andb (String.eqb record "solver_t") (String.eqb field "qtail") then Some (COT_base FET_int)
        else if andb (String.eqb record "solver_t") (String.eqb field "clauses") then Some (COT_base (FET_struct "vecp_t"))
        else if andb (String.eqb record "solver_t") (String.eqb field "learnts") then Some (COT_base (FET_struct "vecp_t"))
        else if andb (String.eqb record "solver_t") (String.eqb field "var_inc") then Some (COT_base FET_double)
        else if andb (String.eqb record "solver_t") (String.eqb field "var_decay") then Some (COT_base FET_double)
        else if andb (String.eqb record "solver_t") (String.eqb field "cla_inc") then Some (COT_base FET_float)
        else if andb (String.eqb record "solver_t") (String.eqb field "cla_decay") then Some (COT_base FET_float)
        else if andb (String.eqb record "solver_t") (String.eqb field "wlists") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "solver_t") (String.eqb field "activity") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "solver_t") (String.eqb field "assigns") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "solver_t") (String.eqb field "orderpos") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "solver_t") (String.eqb field "reasons") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "solver_t") (String.eqb field "levels") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "solver_t") (String.eqb field "trail") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "solver_t") (String.eqb field "binary") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "solver_t") (String.eqb field "tags") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "solver_t") (String.eqb field "tagged") then Some (COT_base (FET_struct "veci_t"))
        else if andb (String.eqb record "solver_t") (String.eqb field "stack") then Some (COT_base (FET_struct "veci_t"))
        else if andb (String.eqb record "solver_t") (String.eqb field "order") then Some (COT_base (FET_struct "veci_t"))
        else if andb (String.eqb record "solver_t") (String.eqb field "trail_lim") then Some (COT_base (FET_struct "veci_t"))
        else if andb (String.eqb record "solver_t") (String.eqb field "model") then Some (COT_base (FET_struct "veci_t"))
        else if andb (String.eqb record "solver_t") (String.eqb field "root_level") then Some (COT_base FET_int)
        else if andb (String.eqb record "solver_t") (String.eqb field "simpdb_assigns") then Some (COT_base FET_int)
        else if andb (String.eqb record "solver_t") (String.eqb field "simpdb_props") then Some (COT_base FET_int)
        else if andb (String.eqb record "solver_t") (String.eqb field "random_seed") then Some (COT_base FET_double)
        else if andb (String.eqb record "solver_t") (String.eqb field "progress_estimate") then Some (COT_base FET_double)
        else if andb (String.eqb record "solver_t") (String.eqb field "verbosity") then Some (COT_base FET_int)
        else if andb (String.eqb record "solver_t") (String.eqb field "stats") then Some (COT_base (FET_struct "stats_t"))
        else if andb (String.eqb record "vecp_t") (String.eqb field "size") then Some (COT_base FET_int)
        else if andb (String.eqb record "vecp_t") (String.eqb field "cap") then Some (COT_base FET_int)
        else if andb (String.eqb record "vecp_t") (String.eqb field "ptr") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "clause_t") (String.eqb field "size_learnt") then Some (COT_base FET_int)
        else if andb (String.eqb record "clause_t") (String.eqb field "lits") then Some (COT_array (COT_base (FET_alias "lit")) 0)
        else None
    | _ => None
    end.

  Definition field_offset (record_type : c_object_type) (field : string) : option Z :=
    match record_type with
    | COT_base (FET_struct record) =>
        if andb (String.eqb record "stats_t") (String.eqb field "starts") then Some 0
        else if andb (String.eqb record "stats_t") (String.eqb field "decisions") then Some 8
        else if andb (String.eqb record "stats_t") (String.eqb field "propagations") then Some 16
        else if andb (String.eqb record "stats_t") (String.eqb field "inspects") then Some 24
        else if andb (String.eqb record "stats_t") (String.eqb field "conflicts") then Some 32
        else if andb (String.eqb record "stats_t") (String.eqb field "clauses") then Some 40
        else if andb (String.eqb record "stats_t") (String.eqb field "clauses_literals") then Some 48
        else if andb (String.eqb record "stats_t") (String.eqb field "learnts") then Some 56
        else if andb (String.eqb record "stats_t") (String.eqb field "learnts_literals") then Some 64
        else if andb (String.eqb record "stats_t") (String.eqb field "max_literals") then Some 72
        else if andb (String.eqb record "stats_t") (String.eqb field "tot_literals") then Some 80
        else if andb (String.eqb record "veci_t") (String.eqb field "size") then Some 0
        else if andb (String.eqb record "veci_t") (String.eqb field "cap") then Some 4
        else if andb (String.eqb record "veci_t") (String.eqb field "ptr") then Some 8
        else if andb (String.eqb record "solver_t") (String.eqb field "size") then Some 0
        else if andb (String.eqb record "solver_t") (String.eqb field "cap") then Some 4
        else if andb (String.eqb record "solver_t") (String.eqb field "qhead") then Some 8
        else if andb (String.eqb record "solver_t") (String.eqb field "qtail") then Some 12
        else if andb (String.eqb record "solver_t") (String.eqb field "clauses") then Some 16
        else if andb (String.eqb record "solver_t") (String.eqb field "learnts") then Some 28
        else if andb (String.eqb record "solver_t") (String.eqb field "var_inc") then Some 40
        else if andb (String.eqb record "solver_t") (String.eqb field "var_decay") then Some 48
        else if andb (String.eqb record "solver_t") (String.eqb field "cla_inc") then Some 56
        else if andb (String.eqb record "solver_t") (String.eqb field "cla_decay") then Some 60
        else if andb (String.eqb record "solver_t") (String.eqb field "wlists") then Some 64
        else if andb (String.eqb record "solver_t") (String.eqb field "activity") then Some 68
        else if andb (String.eqb record "solver_t") (String.eqb field "assigns") then Some 72
        else if andb (String.eqb record "solver_t") (String.eqb field "orderpos") then Some 76
        else if andb (String.eqb record "solver_t") (String.eqb field "reasons") then Some 80
        else if andb (String.eqb record "solver_t") (String.eqb field "levels") then Some 84
        else if andb (String.eqb record "solver_t") (String.eqb field "trail") then Some 88
        else if andb (String.eqb record "solver_t") (String.eqb field "binary") then Some 92
        else if andb (String.eqb record "solver_t") (String.eqb field "tags") then Some 96
        else if andb (String.eqb record "solver_t") (String.eqb field "tagged") then Some 100
        else if andb (String.eqb record "solver_t") (String.eqb field "stack") then Some 112
        else if andb (String.eqb record "solver_t") (String.eqb field "order") then Some 124
        else if andb (String.eqb record "solver_t") (String.eqb field "trail_lim") then Some 136
        else if andb (String.eqb record "solver_t") (String.eqb field "model") then Some 148
        else if andb (String.eqb record "solver_t") (String.eqb field "root_level") then Some 160
        else if andb (String.eqb record "solver_t") (String.eqb field "simpdb_assigns") then Some 164
        else if andb (String.eqb record "solver_t") (String.eqb field "simpdb_props") then Some 168
        else if andb (String.eqb record "solver_t") (String.eqb field "random_seed") then Some 176
        else if andb (String.eqb record "solver_t") (String.eqb field "progress_estimate") then Some 184
        else if andb (String.eqb record "solver_t") (String.eqb field "verbosity") then Some 192
        else if andb (String.eqb record "solver_t") (String.eqb field "stats") then Some 200
        else if andb (String.eqb record "vecp_t") (String.eqb field "size") then Some 0
        else if andb (String.eqb record "vecp_t") (String.eqb field "cap") then Some 4
        else if andb (String.eqb record "vecp_t") (String.eqb field "ptr") then Some 8
        else if andb (String.eqb record "clause_t") (String.eqb field "size_learnt") then Some 0
        else if andb (String.eqb record "clause_t") (String.eqb field "lits") then Some 4
        else None
    | COT_base (FET_union record) =>
        None
    | COT_base (FET_alias record) =>
        if andb (String.eqb record "clause") (String.eqb field "size_learnt") then Some 0
        else if andb (String.eqb record "clause") (String.eqb field "lits") then Some 4
        else if andb (String.eqb record "stats") (String.eqb field "starts") then Some 0
        else if andb (String.eqb record "stats") (String.eqb field "decisions") then Some 8
        else if andb (String.eqb record "stats") (String.eqb field "propagations") then Some 16
        else if andb (String.eqb record "stats") (String.eqb field "inspects") then Some 24
        else if andb (String.eqb record "stats") (String.eqb field "conflicts") then Some 32
        else if andb (String.eqb record "stats") (String.eqb field "clauses") then Some 40
        else if andb (String.eqb record "stats") (String.eqb field "clauses_literals") then Some 48
        else if andb (String.eqb record "stats") (String.eqb field "learnts") then Some 56
        else if andb (String.eqb record "stats") (String.eqb field "learnts_literals") then Some 64
        else if andb (String.eqb record "stats") (String.eqb field "max_literals") then Some 72
        else if andb (String.eqb record "stats") (String.eqb field "tot_literals") then Some 80
        else if andb (String.eqb record "solver") (String.eqb field "size") then Some 0
        else if andb (String.eqb record "solver") (String.eqb field "cap") then Some 4
        else if andb (String.eqb record "solver") (String.eqb field "qhead") then Some 8
        else if andb (String.eqb record "solver") (String.eqb field "qtail") then Some 12
        else if andb (String.eqb record "solver") (String.eqb field "clauses") then Some 16
        else if andb (String.eqb record "solver") (String.eqb field "learnts") then Some 28
        else if andb (String.eqb record "solver") (String.eqb field "var_inc") then Some 40
        else if andb (String.eqb record "solver") (String.eqb field "var_decay") then Some 48
        else if andb (String.eqb record "solver") (String.eqb field "cla_inc") then Some 56
        else if andb (String.eqb record "solver") (String.eqb field "cla_decay") then Some 60
        else if andb (String.eqb record "solver") (String.eqb field "wlists") then Some 64
        else if andb (String.eqb record "solver") (String.eqb field "activity") then Some 68
        else if andb (String.eqb record "solver") (String.eqb field "assigns") then Some 72
        else if andb (String.eqb record "solver") (String.eqb field "orderpos") then Some 76
        else if andb (String.eqb record "solver") (String.eqb field "reasons") then Some 80
        else if andb (String.eqb record "solver") (String.eqb field "levels") then Some 84
        else if andb (String.eqb record "solver") (String.eqb field "trail") then Some 88
        else if andb (String.eqb record "solver") (String.eqb field "binary") then Some 92
        else if andb (String.eqb record "solver") (String.eqb field "tags") then Some 96
        else if andb (String.eqb record "solver") (String.eqb field "tagged") then Some 100
        else if andb (String.eqb record "solver") (String.eqb field "stack") then Some 112
        else if andb (String.eqb record "solver") (String.eqb field "order") then Some 124
        else if andb (String.eqb record "solver") (String.eqb field "trail_lim") then Some 136
        else if andb (String.eqb record "solver") (String.eqb field "model") then Some 148
        else if andb (String.eqb record "solver") (String.eqb field "root_level") then Some 160
        else if andb (String.eqb record "solver") (String.eqb field "simpdb_assigns") then Some 164
        else if andb (String.eqb record "solver") (String.eqb field "simpdb_props") then Some 168
        else if andb (String.eqb record "solver") (String.eqb field "random_seed") then Some 176
        else if andb (String.eqb record "solver") (String.eqb field "progress_estimate") then Some 184
        else if andb (String.eqb record "solver") (String.eqb field "verbosity") then Some 192
        else if andb (String.eqb record "solver") (String.eqb field "stats") then Some 200
        else if andb (String.eqb record "vecp") (String.eqb field "size") then Some 0
        else if andb (String.eqb record "vecp") (String.eqb field "cap") then Some 4
        else if andb (String.eqb record "vecp") (String.eqb field "ptr") then Some 8
        else if andb (String.eqb record "veci") (String.eqb field "size") then Some 0
        else if andb (String.eqb record "veci") (String.eqb field "cap") then Some 4
        else if andb (String.eqb record "veci") (String.eqb field "ptr") then Some 8
        else if andb (String.eqb record "stats_t") (String.eqb field "starts") then Some 0
        else if andb (String.eqb record "stats_t") (String.eqb field "decisions") then Some 8
        else if andb (String.eqb record "stats_t") (String.eqb field "propagations") then Some 16
        else if andb (String.eqb record "stats_t") (String.eqb field "inspects") then Some 24
        else if andb (String.eqb record "stats_t") (String.eqb field "conflicts") then Some 32
        else if andb (String.eqb record "stats_t") (String.eqb field "clauses") then Some 40
        else if andb (String.eqb record "stats_t") (String.eqb field "clauses_literals") then Some 48
        else if andb (String.eqb record "stats_t") (String.eqb field "learnts") then Some 56
        else if andb (String.eqb record "stats_t") (String.eqb field "learnts_literals") then Some 64
        else if andb (String.eqb record "stats_t") (String.eqb field "max_literals") then Some 72
        else if andb (String.eqb record "stats_t") (String.eqb field "tot_literals") then Some 80
        else if andb (String.eqb record "veci_t") (String.eqb field "size") then Some 0
        else if andb (String.eqb record "veci_t") (String.eqb field "cap") then Some 4
        else if andb (String.eqb record "veci_t") (String.eqb field "ptr") then Some 8
        else if andb (String.eqb record "solver_t") (String.eqb field "size") then Some 0
        else if andb (String.eqb record "solver_t") (String.eqb field "cap") then Some 4
        else if andb (String.eqb record "solver_t") (String.eqb field "qhead") then Some 8
        else if andb (String.eqb record "solver_t") (String.eqb field "qtail") then Some 12
        else if andb (String.eqb record "solver_t") (String.eqb field "clauses") then Some 16
        else if andb (String.eqb record "solver_t") (String.eqb field "learnts") then Some 28
        else if andb (String.eqb record "solver_t") (String.eqb field "var_inc") then Some 40
        else if andb (String.eqb record "solver_t") (String.eqb field "var_decay") then Some 48
        else if andb (String.eqb record "solver_t") (String.eqb field "cla_inc") then Some 56
        else if andb (String.eqb record "solver_t") (String.eqb field "cla_decay") then Some 60
        else if andb (String.eqb record "solver_t") (String.eqb field "wlists") then Some 64
        else if andb (String.eqb record "solver_t") (String.eqb field "activity") then Some 68
        else if andb (String.eqb record "solver_t") (String.eqb field "assigns") then Some 72
        else if andb (String.eqb record "solver_t") (String.eqb field "orderpos") then Some 76
        else if andb (String.eqb record "solver_t") (String.eqb field "reasons") then Some 80
        else if andb (String.eqb record "solver_t") (String.eqb field "levels") then Some 84
        else if andb (String.eqb record "solver_t") (String.eqb field "trail") then Some 88
        else if andb (String.eqb record "solver_t") (String.eqb field "binary") then Some 92
        else if andb (String.eqb record "solver_t") (String.eqb field "tags") then Some 96
        else if andb (String.eqb record "solver_t") (String.eqb field "tagged") then Some 100
        else if andb (String.eqb record "solver_t") (String.eqb field "stack") then Some 112
        else if andb (String.eqb record "solver_t") (String.eqb field "order") then Some 124
        else if andb (String.eqb record "solver_t") (String.eqb field "trail_lim") then Some 136
        else if andb (String.eqb record "solver_t") (String.eqb field "model") then Some 148
        else if andb (String.eqb record "solver_t") (String.eqb field "root_level") then Some 160
        else if andb (String.eqb record "solver_t") (String.eqb field "simpdb_assigns") then Some 164
        else if andb (String.eqb record "solver_t") (String.eqb field "simpdb_props") then Some 168
        else if andb (String.eqb record "solver_t") (String.eqb field "random_seed") then Some 176
        else if andb (String.eqb record "solver_t") (String.eqb field "progress_estimate") then Some 184
        else if andb (String.eqb record "solver_t") (String.eqb field "verbosity") then Some 192
        else if andb (String.eqb record "solver_t") (String.eqb field "stats") then Some 200
        else if andb (String.eqb record "vecp_t") (String.eqb field "size") then Some 0
        else if andb (String.eqb record "vecp_t") (String.eqb field "cap") then Some 4
        else if andb (String.eqb record "vecp_t") (String.eqb field "ptr") then Some 8
        else if andb (String.eqb record "clause_t") (String.eqb field "size_learnt") then Some 0
        else if andb (String.eqb record "clause_t") (String.eqb field "lits") then Some 4
        else None
    | _ => None
    end.

End ProgramLayoutFragment.

Definition program_sizeof_struct_type : string -> option Z :=
  sizeof_layout_lookup ProgramLayoutFragment.sizeof_struct_type.

Definition program_sizeof_union_type : string -> option Z :=
  sizeof_layout_lookup ProgramLayoutFragment.sizeof_union_type.

Definition program_sizeof_enum_type : string -> option Z :=
  sizeof_layout_lookup ProgramLayoutFragment.sizeof_enum_type.

Definition program_sizeof_alias_type : string -> option Z :=
  sizeof_layout_lookup ProgramLayoutFragment.sizeof_alias_type.

Parameter program_variable_location : string -> positive.
Definition program_variable_address (x : string) : addr :=
  Z.pos (program_variable_location x).
Parameter program_variable_type : string -> c_object_type.

Definition program_field_type : c_object_type -> string -> option c_object_type :=
  field_type_lookup ProgramLayoutFragment.field_type.

Definition program_field_address : addr -> c_object_type -> string -> option addr :=
  field_address_lookup ProgramLayoutFragment.field_offset.

Definition ProgramCEnv : CEnv := {|
  layout_pointer_bytes := Some ProgramArch.ptr_size_Z;
  sizeof_struct_type := program_sizeof_struct_type;
  sizeof_union_type := program_sizeof_union_type;
  sizeof_enum_type := program_sizeof_enum_type;
  sizeof_alias_type := program_sizeof_alias_type;
  variable_address := program_variable_address;
  variable_type := program_variable_type;
  lookup_field_type := program_field_type;
  lookup_field_address := program_field_address
|}.
#[export] Existing Instance ProgramCEnv | 0.
#[export] Hint Resolve ProgramCEnv : typeclass_instances.

Local Open Scope sac_scope.

Section ProgramLayoutFacts.

Lemma addr_of_LE_var_not_zero : forall x,
  eval_addr_expr (RE_addr_of (LE_var x)) <> 0.
Proof. intros x H; discriminate H. Qed.

Lemma sizeof_struct_stats_t_1503 :
  sizeof_front_end_type (FET_struct "stats_t") = 88.
Proof. reflexivity. Qed.

Lemma sizeof_struct_veci_t_1088 :
  sizeof_front_end_type (FET_struct "veci_t") = 12.
Proof. reflexivity. Qed.

Lemma sizeof_struct_solver_t_519 :
  sizeof_front_end_type (FET_struct "solver_t") = 288.
Proof. reflexivity. Qed.

Lemma sizeof_struct_vecp_t_518 :
  sizeof_front_end_type (FET_struct "vecp_t") = 12.
Proof. reflexivity. Qed.

Lemma sizeof_struct_clause_t_517 :
  sizeof_front_end_type (FET_struct "clause_t") = 4.
Proof. reflexivity. Qed.

Lemma sizeof_alias_clause_1568 :
  sizeof_front_end_type (FET_alias "clause") = 4.
Proof. reflexivity. Qed.

Lemma sizeof_alias_stats_1567 :
  sizeof_front_end_type (FET_alias "stats") = 88.
Proof. reflexivity. Qed.

Lemma sizeof_alias_solver_1393 :
  sizeof_front_end_type (FET_alias "solver") = 288.
Proof. reflexivity. Qed.

Lemma sizeof_alias_uint64_1310 :
  sizeof_front_end_type (FET_alias "uint64") = 8.
Proof. reflexivity. Qed.

Lemma sizeof_alias_lbool_1309 :
  sizeof_front_end_type (FET_alias "lbool") = 1.
Proof. reflexivity. Qed.

Lemma sizeof_alias_lit_1308 :
  sizeof_front_end_type (FET_alias "lit") = 4.
Proof. reflexivity. Qed.

Lemma sizeof_alias_bool_1303 :
  sizeof_front_end_type (FET_alias "bool") = 4.
Proof. reflexivity. Qed.

Lemma sizeof_alias_vecp_1232 :
  sizeof_front_end_type (FET_alias "vecp") = 12.
Proof. reflexivity. Qed.

Lemma sizeof_alias_veci_1127 :
  sizeof_front_end_type (FET_alias "veci") = 12.
Proof. reflexivity. Qed.

Lemma sizeof_alias___uint128_t_420 :
  sizeof_front_end_type (FET_alias "__uint128_t") = 16.
Proof. reflexivity. Qed.

Lemma sizeof_alias___int128_t_419 :
  sizeof_front_end_type (FET_alias "__int128_t") = 16.
Proof. reflexivity. Qed.

Lemma sizeof_alias_struct_tag_stats_t_1503 :
  sizeof_front_end_type (FET_alias "stats_t") = 88.
Proof. reflexivity. Qed.

Lemma sizeof_alias_struct_tag_veci_t_1088 :
  sizeof_front_end_type (FET_alias "veci_t") = 12.
Proof. reflexivity. Qed.

Lemma sizeof_alias_struct_tag_solver_t_519 :
  sizeof_front_end_type (FET_alias "solver_t") = 288.
Proof. reflexivity. Qed.

Lemma sizeof_alias_struct_tag_vecp_t_518 :
  sizeof_front_end_type (FET_alias "vecp_t") = 12.
Proof. reflexivity. Qed.

Lemma sizeof_alias_struct_tag_clause_t_517 :
  sizeof_front_end_type (FET_alias "clause_t") = 4.
Proof. reflexivity. Qed.

Lemma field_address_struct_stats_t_starts_1514 : forall base,
  field_address base (COT_base (FET_struct "stats_t")) "starts" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_stats_t_starts_1514 :
  CNotation.field_type (COT_base (FET_struct "stats_t")) "starts" = COT_base (FET_alias "uint64").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_stats_t_starts_1514 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "stats_t")) "starts")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_stats_t_decisions_1513 : forall base,
  field_address base (COT_base (FET_struct "stats_t")) "decisions" = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_stats_t_decisions_1513 :
  CNotation.field_type (COT_base (FET_struct "stats_t")) "decisions" = COT_base (FET_alias "uint64").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_stats_t_decisions_1513 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "stats_t")) "decisions")) = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_stats_t_propagations_1512 : forall base,
  field_address base (COT_base (FET_struct "stats_t")) "propagations" = base + 16.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_stats_t_propagations_1512 :
  CNotation.field_type (COT_base (FET_struct "stats_t")) "propagations" = COT_base (FET_alias "uint64").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_stats_t_propagations_1512 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "stats_t")) "propagations")) = base + 16.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_stats_t_inspects_1511 : forall base,
  field_address base (COT_base (FET_struct "stats_t")) "inspects" = base + 24.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_stats_t_inspects_1511 :
  CNotation.field_type (COT_base (FET_struct "stats_t")) "inspects" = COT_base (FET_alias "uint64").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_stats_t_inspects_1511 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "stats_t")) "inspects")) = base + 24.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_stats_t_conflicts_1510 : forall base,
  field_address base (COT_base (FET_struct "stats_t")) "conflicts" = base + 32.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_stats_t_conflicts_1510 :
  CNotation.field_type (COT_base (FET_struct "stats_t")) "conflicts" = COT_base (FET_alias "uint64").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_stats_t_conflicts_1510 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "stats_t")) "conflicts")) = base + 32.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_stats_t_clauses_1509 : forall base,
  field_address base (COT_base (FET_struct "stats_t")) "clauses" = base + 40.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_stats_t_clauses_1509 :
  CNotation.field_type (COT_base (FET_struct "stats_t")) "clauses" = COT_base (FET_alias "uint64").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_stats_t_clauses_1509 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "stats_t")) "clauses")) = base + 40.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_stats_t_clauses_literals_1508 : forall base,
  field_address base (COT_base (FET_struct "stats_t")) "clauses_literals" = base + 48.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_stats_t_clauses_literals_1508 :
  CNotation.field_type (COT_base (FET_struct "stats_t")) "clauses_literals" = COT_base (FET_alias "uint64").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_stats_t_clauses_literals_1508 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "stats_t")) "clauses_literals")) = base + 48.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_stats_t_learnts_1507 : forall base,
  field_address base (COT_base (FET_struct "stats_t")) "learnts" = base + 56.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_stats_t_learnts_1507 :
  CNotation.field_type (COT_base (FET_struct "stats_t")) "learnts" = COT_base (FET_alias "uint64").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_stats_t_learnts_1507 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "stats_t")) "learnts")) = base + 56.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_stats_t_learnts_literals_1506 : forall base,
  field_address base (COT_base (FET_struct "stats_t")) "learnts_literals" = base + 64.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_stats_t_learnts_literals_1506 :
  CNotation.field_type (COT_base (FET_struct "stats_t")) "learnts_literals" = COT_base (FET_alias "uint64").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_stats_t_learnts_literals_1506 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "stats_t")) "learnts_literals")) = base + 64.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_stats_t_max_literals_1505 : forall base,
  field_address base (COT_base (FET_struct "stats_t")) "max_literals" = base + 72.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_stats_t_max_literals_1505 :
  CNotation.field_type (COT_base (FET_struct "stats_t")) "max_literals" = COT_base (FET_alias "uint64").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_stats_t_max_literals_1505 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "stats_t")) "max_literals")) = base + 72.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_stats_t_tot_literals_1504 : forall base,
  field_address base (COT_base (FET_struct "stats_t")) "tot_literals" = base + 80.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_stats_t_tot_literals_1504 :
  CNotation.field_type (COT_base (FET_struct "stats_t")) "tot_literals" = COT_base (FET_alias "uint64").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_stats_t_tot_literals_1504 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "stats_t")) "tot_literals")) = base + 80.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_veci_t_size_1091 : forall base,
  field_address base (COT_base (FET_struct "veci_t")) "size" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_veci_t_size_1091 :
  CNotation.field_type (COT_base (FET_struct "veci_t")) "size" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_veci_t_size_1091 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "veci_t")) "size")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_veci_t_cap_1090 : forall base,
  field_address base (COT_base (FET_struct "veci_t")) "cap" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_veci_t_cap_1090 :
  CNotation.field_type (COT_base (FET_struct "veci_t")) "cap" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_veci_t_cap_1090 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "veci_t")) "cap")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_veci_t_ptr_1089 : forall base,
  field_address base (COT_base (FET_struct "veci_t")) "ptr" = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_veci_t_ptr_1089 :
  CNotation.field_type (COT_base (FET_struct "veci_t")) "ptr" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_veci_t_ptr_1089 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "veci_t")) "ptr")) = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_solver_t_size_1599 : forall base,
  field_address base (COT_base (FET_struct "solver_t")) "size" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_solver_t_size_1599 :
  CNotation.field_type (COT_base (FET_struct "solver_t")) "size" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_solver_t_size_1599 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "solver_t")) "size")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_solver_t_cap_1598 : forall base,
  field_address base (COT_base (FET_struct "solver_t")) "cap" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_solver_t_cap_1598 :
  CNotation.field_type (COT_base (FET_struct "solver_t")) "cap" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_solver_t_cap_1598 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "solver_t")) "cap")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_solver_t_qhead_1597 : forall base,
  field_address base (COT_base (FET_struct "solver_t")) "qhead" = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_solver_t_qhead_1597 :
  CNotation.field_type (COT_base (FET_struct "solver_t")) "qhead" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_solver_t_qhead_1597 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "solver_t")) "qhead")) = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_solver_t_qtail_1596 : forall base,
  field_address base (COT_base (FET_struct "solver_t")) "qtail" = base + 12.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_solver_t_qtail_1596 :
  CNotation.field_type (COT_base (FET_struct "solver_t")) "qtail" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_solver_t_qtail_1596 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "solver_t")) "qtail")) = base + 12.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_solver_t_clauses_1595 : forall base,
  field_address base (COT_base (FET_struct "solver_t")) "clauses" = base + 16.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_solver_t_clauses_1595 :
  CNotation.field_type (COT_base (FET_struct "solver_t")) "clauses" = COT_base (FET_struct "vecp_t").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_solver_t_clauses_1595 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "solver_t")) "clauses")) = base + 16.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_solver_t_learnts_1594 : forall base,
  field_address base (COT_base (FET_struct "solver_t")) "learnts" = base + 28.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_solver_t_learnts_1594 :
  CNotation.field_type (COT_base (FET_struct "solver_t")) "learnts" = COT_base (FET_struct "vecp_t").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_solver_t_learnts_1594 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "solver_t")) "learnts")) = base + 28.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_solver_t_var_inc_1593 : forall base,
  field_address base (COT_base (FET_struct "solver_t")) "var_inc" = base + 40.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_solver_t_var_inc_1593 :
  CNotation.field_type (COT_base (FET_struct "solver_t")) "var_inc" = COT_base FET_double.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_solver_t_var_inc_1593 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "solver_t")) "var_inc")) = base + 40.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_solver_t_var_decay_1592 : forall base,
  field_address base (COT_base (FET_struct "solver_t")) "var_decay" = base + 48.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_solver_t_var_decay_1592 :
  CNotation.field_type (COT_base (FET_struct "solver_t")) "var_decay" = COT_base FET_double.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_solver_t_var_decay_1592 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "solver_t")) "var_decay")) = base + 48.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_solver_t_cla_inc_1591 : forall base,
  field_address base (COT_base (FET_struct "solver_t")) "cla_inc" = base + 56.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_solver_t_cla_inc_1591 :
  CNotation.field_type (COT_base (FET_struct "solver_t")) "cla_inc" = COT_base FET_float.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_solver_t_cla_inc_1591 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "solver_t")) "cla_inc")) = base + 56.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_solver_t_cla_decay_1590 : forall base,
  field_address base (COT_base (FET_struct "solver_t")) "cla_decay" = base + 60.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_solver_t_cla_decay_1590 :
  CNotation.field_type (COT_base (FET_struct "solver_t")) "cla_decay" = COT_base FET_float.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_solver_t_cla_decay_1590 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "solver_t")) "cla_decay")) = base + 60.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_solver_t_wlists_1589 : forall base,
  field_address base (COT_base (FET_struct "solver_t")) "wlists" = base + 64.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_solver_t_wlists_1589 :
  CNotation.field_type (COT_base (FET_struct "solver_t")) "wlists" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_solver_t_wlists_1589 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "solver_t")) "wlists")) = base + 64.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_solver_t_activity_1588 : forall base,
  field_address base (COT_base (FET_struct "solver_t")) "activity" = base + 68.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_solver_t_activity_1588 :
  CNotation.field_type (COT_base (FET_struct "solver_t")) "activity" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_solver_t_activity_1588 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "solver_t")) "activity")) = base + 68.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_solver_t_assigns_1587 : forall base,
  field_address base (COT_base (FET_struct "solver_t")) "assigns" = base + 72.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_solver_t_assigns_1587 :
  CNotation.field_type (COT_base (FET_struct "solver_t")) "assigns" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_solver_t_assigns_1587 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "solver_t")) "assigns")) = base + 72.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_solver_t_orderpos_1586 : forall base,
  field_address base (COT_base (FET_struct "solver_t")) "orderpos" = base + 76.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_solver_t_orderpos_1586 :
  CNotation.field_type (COT_base (FET_struct "solver_t")) "orderpos" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_solver_t_orderpos_1586 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "solver_t")) "orderpos")) = base + 76.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_solver_t_reasons_1585 : forall base,
  field_address base (COT_base (FET_struct "solver_t")) "reasons" = base + 80.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_solver_t_reasons_1585 :
  CNotation.field_type (COT_base (FET_struct "solver_t")) "reasons" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_solver_t_reasons_1585 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "solver_t")) "reasons")) = base + 80.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_solver_t_levels_1584 : forall base,
  field_address base (COT_base (FET_struct "solver_t")) "levels" = base + 84.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_solver_t_levels_1584 :
  CNotation.field_type (COT_base (FET_struct "solver_t")) "levels" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_solver_t_levels_1584 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "solver_t")) "levels")) = base + 84.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_solver_t_trail_1583 : forall base,
  field_address base (COT_base (FET_struct "solver_t")) "trail" = base + 88.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_solver_t_trail_1583 :
  CNotation.field_type (COT_base (FET_struct "solver_t")) "trail" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_solver_t_trail_1583 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "solver_t")) "trail")) = base + 88.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_solver_t_binary_1582 : forall base,
  field_address base (COT_base (FET_struct "solver_t")) "binary" = base + 92.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_solver_t_binary_1582 :
  CNotation.field_type (COT_base (FET_struct "solver_t")) "binary" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_solver_t_binary_1582 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "solver_t")) "binary")) = base + 92.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_solver_t_tags_1581 : forall base,
  field_address base (COT_base (FET_struct "solver_t")) "tags" = base + 96.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_solver_t_tags_1581 :
  CNotation.field_type (COT_base (FET_struct "solver_t")) "tags" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_solver_t_tags_1581 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "solver_t")) "tags")) = base + 96.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_solver_t_tagged_1580 : forall base,
  field_address base (COT_base (FET_struct "solver_t")) "tagged" = base + 100.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_solver_t_tagged_1580 :
  CNotation.field_type (COT_base (FET_struct "solver_t")) "tagged" = COT_base (FET_struct "veci_t").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_solver_t_tagged_1580 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "solver_t")) "tagged")) = base + 100.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_solver_t_stack_1579 : forall base,
  field_address base (COT_base (FET_struct "solver_t")) "stack" = base + 112.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_solver_t_stack_1579 :
  CNotation.field_type (COT_base (FET_struct "solver_t")) "stack" = COT_base (FET_struct "veci_t").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_solver_t_stack_1579 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "solver_t")) "stack")) = base + 112.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_solver_t_order_1578 : forall base,
  field_address base (COT_base (FET_struct "solver_t")) "order" = base + 124.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_solver_t_order_1578 :
  CNotation.field_type (COT_base (FET_struct "solver_t")) "order" = COT_base (FET_struct "veci_t").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_solver_t_order_1578 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "solver_t")) "order")) = base + 124.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_solver_t_trail_lim_1577 : forall base,
  field_address base (COT_base (FET_struct "solver_t")) "trail_lim" = base + 136.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_solver_t_trail_lim_1577 :
  CNotation.field_type (COT_base (FET_struct "solver_t")) "trail_lim" = COT_base (FET_struct "veci_t").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_solver_t_trail_lim_1577 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "solver_t")) "trail_lim")) = base + 136.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_solver_t_model_1576 : forall base,
  field_address base (COT_base (FET_struct "solver_t")) "model" = base + 148.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_solver_t_model_1576 :
  CNotation.field_type (COT_base (FET_struct "solver_t")) "model" = COT_base (FET_struct "veci_t").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_solver_t_model_1576 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "solver_t")) "model")) = base + 148.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_solver_t_root_level_1575 : forall base,
  field_address base (COT_base (FET_struct "solver_t")) "root_level" = base + 160.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_solver_t_root_level_1575 :
  CNotation.field_type (COT_base (FET_struct "solver_t")) "root_level" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_solver_t_root_level_1575 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "solver_t")) "root_level")) = base + 160.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_solver_t_simpdb_assigns_1574 : forall base,
  field_address base (COT_base (FET_struct "solver_t")) "simpdb_assigns" = base + 164.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_solver_t_simpdb_assigns_1574 :
  CNotation.field_type (COT_base (FET_struct "solver_t")) "simpdb_assigns" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_solver_t_simpdb_assigns_1574 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "solver_t")) "simpdb_assigns")) = base + 164.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_solver_t_simpdb_props_1573 : forall base,
  field_address base (COT_base (FET_struct "solver_t")) "simpdb_props" = base + 168.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_solver_t_simpdb_props_1573 :
  CNotation.field_type (COT_base (FET_struct "solver_t")) "simpdb_props" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_solver_t_simpdb_props_1573 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "solver_t")) "simpdb_props")) = base + 168.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_solver_t_random_seed_1572 : forall base,
  field_address base (COT_base (FET_struct "solver_t")) "random_seed" = base + 176.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_solver_t_random_seed_1572 :
  CNotation.field_type (COT_base (FET_struct "solver_t")) "random_seed" = COT_base FET_double.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_solver_t_random_seed_1572 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "solver_t")) "random_seed")) = base + 176.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_solver_t_progress_estimate_1571 : forall base,
  field_address base (COT_base (FET_struct "solver_t")) "progress_estimate" = base + 184.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_solver_t_progress_estimate_1571 :
  CNotation.field_type (COT_base (FET_struct "solver_t")) "progress_estimate" = COT_base FET_double.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_solver_t_progress_estimate_1571 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "solver_t")) "progress_estimate")) = base + 184.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_solver_t_verbosity_1570 : forall base,
  field_address base (COT_base (FET_struct "solver_t")) "verbosity" = base + 192.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_solver_t_verbosity_1570 :
  CNotation.field_type (COT_base (FET_struct "solver_t")) "verbosity" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_solver_t_verbosity_1570 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "solver_t")) "verbosity")) = base + 192.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_solver_t_stats_1569 : forall base,
  field_address base (COT_base (FET_struct "solver_t")) "stats" = base + 200.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_solver_t_stats_1569 :
  CNotation.field_type (COT_base (FET_struct "solver_t")) "stats" = COT_base (FET_struct "stats_t").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_solver_t_stats_1569 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "solver_t")) "stats")) = base + 200.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_vecp_t_size_1196 : forall base,
  field_address base (COT_base (FET_struct "vecp_t")) "size" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_vecp_t_size_1196 :
  CNotation.field_type (COT_base (FET_struct "vecp_t")) "size" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_vecp_t_size_1196 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "vecp_t")) "size")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_vecp_t_cap_1195 : forall base,
  field_address base (COT_base (FET_struct "vecp_t")) "cap" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_vecp_t_cap_1195 :
  CNotation.field_type (COT_base (FET_struct "vecp_t")) "cap" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_vecp_t_cap_1195 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "vecp_t")) "cap")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_vecp_t_ptr_1194 : forall base,
  field_address base (COT_base (FET_struct "vecp_t")) "ptr" = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_vecp_t_ptr_1194 :
  CNotation.field_type (COT_base (FET_struct "vecp_t")) "ptr" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_vecp_t_ptr_1194 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "vecp_t")) "ptr")) = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_clause_t_size_learnt_1693 : forall base,
  field_address base (COT_base (FET_struct "clause_t")) "size_learnt" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_clause_t_size_learnt_1693 :
  CNotation.field_type (COT_base (FET_struct "clause_t")) "size_learnt" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_clause_t_size_learnt_1693 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "clause_t")) "size_learnt")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_clause_t_lits_1692 : forall base,
  field_address base (COT_base (FET_struct "clause_t")) "lits" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_clause_t_lits_1692 :
  CNotation.field_type (COT_base (FET_struct "clause_t")) "lits" = COT_array (COT_base (FET_alias "lit")) 0.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_clause_t_lits_1692 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "clause_t")) "lits")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_clause_size_learnt_1568_1693 : forall base,
  field_address base (COT_base (FET_alias "clause")) "size_learnt" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_clause_size_learnt_1568_1693 :
  CNotation.field_type (COT_base (FET_alias "clause")) "size_learnt" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_clause_size_learnt_1568_1693 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "clause")) "size_learnt")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_clause_lits_1568_1692 : forall base,
  field_address base (COT_base (FET_alias "clause")) "lits" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_clause_lits_1568_1692 :
  CNotation.field_type (COT_base (FET_alias "clause")) "lits" = COT_array (COT_base (FET_alias "lit")) 0.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_clause_lits_1568_1692 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "clause")) "lits")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_stats_starts_1567_1514 : forall base,
  field_address base (COT_base (FET_alias "stats")) "starts" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_stats_starts_1567_1514 :
  CNotation.field_type (COT_base (FET_alias "stats")) "starts" = COT_base (FET_alias "uint64").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_stats_starts_1567_1514 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "stats")) "starts")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_stats_decisions_1567_1513 : forall base,
  field_address base (COT_base (FET_alias "stats")) "decisions" = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_stats_decisions_1567_1513 :
  CNotation.field_type (COT_base (FET_alias "stats")) "decisions" = COT_base (FET_alias "uint64").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_stats_decisions_1567_1513 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "stats")) "decisions")) = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_stats_propagations_1567_1512 : forall base,
  field_address base (COT_base (FET_alias "stats")) "propagations" = base + 16.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_stats_propagations_1567_1512 :
  CNotation.field_type (COT_base (FET_alias "stats")) "propagations" = COT_base (FET_alias "uint64").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_stats_propagations_1567_1512 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "stats")) "propagations")) = base + 16.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_stats_inspects_1567_1511 : forall base,
  field_address base (COT_base (FET_alias "stats")) "inspects" = base + 24.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_stats_inspects_1567_1511 :
  CNotation.field_type (COT_base (FET_alias "stats")) "inspects" = COT_base (FET_alias "uint64").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_stats_inspects_1567_1511 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "stats")) "inspects")) = base + 24.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_stats_conflicts_1567_1510 : forall base,
  field_address base (COT_base (FET_alias "stats")) "conflicts" = base + 32.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_stats_conflicts_1567_1510 :
  CNotation.field_type (COT_base (FET_alias "stats")) "conflicts" = COT_base (FET_alias "uint64").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_stats_conflicts_1567_1510 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "stats")) "conflicts")) = base + 32.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_stats_clauses_1567_1509 : forall base,
  field_address base (COT_base (FET_alias "stats")) "clauses" = base + 40.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_stats_clauses_1567_1509 :
  CNotation.field_type (COT_base (FET_alias "stats")) "clauses" = COT_base (FET_alias "uint64").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_stats_clauses_1567_1509 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "stats")) "clauses")) = base + 40.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_stats_clauses_literals_1567_1508 : forall base,
  field_address base (COT_base (FET_alias "stats")) "clauses_literals" = base + 48.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_stats_clauses_literals_1567_1508 :
  CNotation.field_type (COT_base (FET_alias "stats")) "clauses_literals" = COT_base (FET_alias "uint64").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_stats_clauses_literals_1567_1508 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "stats")) "clauses_literals")) = base + 48.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_stats_learnts_1567_1507 : forall base,
  field_address base (COT_base (FET_alias "stats")) "learnts" = base + 56.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_stats_learnts_1567_1507 :
  CNotation.field_type (COT_base (FET_alias "stats")) "learnts" = COT_base (FET_alias "uint64").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_stats_learnts_1567_1507 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "stats")) "learnts")) = base + 56.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_stats_learnts_literals_1567_1506 : forall base,
  field_address base (COT_base (FET_alias "stats")) "learnts_literals" = base + 64.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_stats_learnts_literals_1567_1506 :
  CNotation.field_type (COT_base (FET_alias "stats")) "learnts_literals" = COT_base (FET_alias "uint64").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_stats_learnts_literals_1567_1506 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "stats")) "learnts_literals")) = base + 64.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_stats_max_literals_1567_1505 : forall base,
  field_address base (COT_base (FET_alias "stats")) "max_literals" = base + 72.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_stats_max_literals_1567_1505 :
  CNotation.field_type (COT_base (FET_alias "stats")) "max_literals" = COT_base (FET_alias "uint64").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_stats_max_literals_1567_1505 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "stats")) "max_literals")) = base + 72.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_stats_tot_literals_1567_1504 : forall base,
  field_address base (COT_base (FET_alias "stats")) "tot_literals" = base + 80.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_stats_tot_literals_1567_1504 :
  CNotation.field_type (COT_base (FET_alias "stats")) "tot_literals" = COT_base (FET_alias "uint64").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_stats_tot_literals_1567_1504 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "stats")) "tot_literals")) = base + 80.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_solver_size_1393_1599 : forall base,
  field_address base (COT_base (FET_alias "solver")) "size" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_solver_size_1393_1599 :
  CNotation.field_type (COT_base (FET_alias "solver")) "size" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_solver_size_1393_1599 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver")) "size")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_solver_cap_1393_1598 : forall base,
  field_address base (COT_base (FET_alias "solver")) "cap" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_solver_cap_1393_1598 :
  CNotation.field_type (COT_base (FET_alias "solver")) "cap" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_solver_cap_1393_1598 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver")) "cap")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_solver_qhead_1393_1597 : forall base,
  field_address base (COT_base (FET_alias "solver")) "qhead" = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_solver_qhead_1393_1597 :
  CNotation.field_type (COT_base (FET_alias "solver")) "qhead" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_solver_qhead_1393_1597 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver")) "qhead")) = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_solver_qtail_1393_1596 : forall base,
  field_address base (COT_base (FET_alias "solver")) "qtail" = base + 12.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_solver_qtail_1393_1596 :
  CNotation.field_type (COT_base (FET_alias "solver")) "qtail" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_solver_qtail_1393_1596 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver")) "qtail")) = base + 12.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_solver_clauses_1393_1595 : forall base,
  field_address base (COT_base (FET_alias "solver")) "clauses" = base + 16.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_solver_clauses_1393_1595 :
  CNotation.field_type (COT_base (FET_alias "solver")) "clauses" = COT_base (FET_struct "vecp_t").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_solver_clauses_1393_1595 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver")) "clauses")) = base + 16.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_solver_learnts_1393_1594 : forall base,
  field_address base (COT_base (FET_alias "solver")) "learnts" = base + 28.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_solver_learnts_1393_1594 :
  CNotation.field_type (COT_base (FET_alias "solver")) "learnts" = COT_base (FET_struct "vecp_t").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_solver_learnts_1393_1594 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver")) "learnts")) = base + 28.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_solver_var_inc_1393_1593 : forall base,
  field_address base (COT_base (FET_alias "solver")) "var_inc" = base + 40.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_solver_var_inc_1393_1593 :
  CNotation.field_type (COT_base (FET_alias "solver")) "var_inc" = COT_base FET_double.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_solver_var_inc_1393_1593 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver")) "var_inc")) = base + 40.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_solver_var_decay_1393_1592 : forall base,
  field_address base (COT_base (FET_alias "solver")) "var_decay" = base + 48.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_solver_var_decay_1393_1592 :
  CNotation.field_type (COT_base (FET_alias "solver")) "var_decay" = COT_base FET_double.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_solver_var_decay_1393_1592 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver")) "var_decay")) = base + 48.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_solver_cla_inc_1393_1591 : forall base,
  field_address base (COT_base (FET_alias "solver")) "cla_inc" = base + 56.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_solver_cla_inc_1393_1591 :
  CNotation.field_type (COT_base (FET_alias "solver")) "cla_inc" = COT_base FET_float.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_solver_cla_inc_1393_1591 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver")) "cla_inc")) = base + 56.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_solver_cla_decay_1393_1590 : forall base,
  field_address base (COT_base (FET_alias "solver")) "cla_decay" = base + 60.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_solver_cla_decay_1393_1590 :
  CNotation.field_type (COT_base (FET_alias "solver")) "cla_decay" = COT_base FET_float.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_solver_cla_decay_1393_1590 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver")) "cla_decay")) = base + 60.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_solver_wlists_1393_1589 : forall base,
  field_address base (COT_base (FET_alias "solver")) "wlists" = base + 64.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_solver_wlists_1393_1589 :
  CNotation.field_type (COT_base (FET_alias "solver")) "wlists" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_solver_wlists_1393_1589 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver")) "wlists")) = base + 64.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_solver_activity_1393_1588 : forall base,
  field_address base (COT_base (FET_alias "solver")) "activity" = base + 68.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_solver_activity_1393_1588 :
  CNotation.field_type (COT_base (FET_alias "solver")) "activity" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_solver_activity_1393_1588 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver")) "activity")) = base + 68.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_solver_assigns_1393_1587 : forall base,
  field_address base (COT_base (FET_alias "solver")) "assigns" = base + 72.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_solver_assigns_1393_1587 :
  CNotation.field_type (COT_base (FET_alias "solver")) "assigns" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_solver_assigns_1393_1587 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver")) "assigns")) = base + 72.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_solver_orderpos_1393_1586 : forall base,
  field_address base (COT_base (FET_alias "solver")) "orderpos" = base + 76.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_solver_orderpos_1393_1586 :
  CNotation.field_type (COT_base (FET_alias "solver")) "orderpos" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_solver_orderpos_1393_1586 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver")) "orderpos")) = base + 76.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_solver_reasons_1393_1585 : forall base,
  field_address base (COT_base (FET_alias "solver")) "reasons" = base + 80.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_solver_reasons_1393_1585 :
  CNotation.field_type (COT_base (FET_alias "solver")) "reasons" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_solver_reasons_1393_1585 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver")) "reasons")) = base + 80.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_solver_levels_1393_1584 : forall base,
  field_address base (COT_base (FET_alias "solver")) "levels" = base + 84.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_solver_levels_1393_1584 :
  CNotation.field_type (COT_base (FET_alias "solver")) "levels" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_solver_levels_1393_1584 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver")) "levels")) = base + 84.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_solver_trail_1393_1583 : forall base,
  field_address base (COT_base (FET_alias "solver")) "trail" = base + 88.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_solver_trail_1393_1583 :
  CNotation.field_type (COT_base (FET_alias "solver")) "trail" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_solver_trail_1393_1583 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver")) "trail")) = base + 88.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_solver_binary_1393_1582 : forall base,
  field_address base (COT_base (FET_alias "solver")) "binary" = base + 92.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_solver_binary_1393_1582 :
  CNotation.field_type (COT_base (FET_alias "solver")) "binary" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_solver_binary_1393_1582 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver")) "binary")) = base + 92.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_solver_tags_1393_1581 : forall base,
  field_address base (COT_base (FET_alias "solver")) "tags" = base + 96.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_solver_tags_1393_1581 :
  CNotation.field_type (COT_base (FET_alias "solver")) "tags" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_solver_tags_1393_1581 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver")) "tags")) = base + 96.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_solver_tagged_1393_1580 : forall base,
  field_address base (COT_base (FET_alias "solver")) "tagged" = base + 100.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_solver_tagged_1393_1580 :
  CNotation.field_type (COT_base (FET_alias "solver")) "tagged" = COT_base (FET_struct "veci_t").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_solver_tagged_1393_1580 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver")) "tagged")) = base + 100.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_solver_stack_1393_1579 : forall base,
  field_address base (COT_base (FET_alias "solver")) "stack" = base + 112.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_solver_stack_1393_1579 :
  CNotation.field_type (COT_base (FET_alias "solver")) "stack" = COT_base (FET_struct "veci_t").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_solver_stack_1393_1579 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver")) "stack")) = base + 112.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_solver_order_1393_1578 : forall base,
  field_address base (COT_base (FET_alias "solver")) "order" = base + 124.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_solver_order_1393_1578 :
  CNotation.field_type (COT_base (FET_alias "solver")) "order" = COT_base (FET_struct "veci_t").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_solver_order_1393_1578 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver")) "order")) = base + 124.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_solver_trail_lim_1393_1577 : forall base,
  field_address base (COT_base (FET_alias "solver")) "trail_lim" = base + 136.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_solver_trail_lim_1393_1577 :
  CNotation.field_type (COT_base (FET_alias "solver")) "trail_lim" = COT_base (FET_struct "veci_t").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_solver_trail_lim_1393_1577 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver")) "trail_lim")) = base + 136.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_solver_model_1393_1576 : forall base,
  field_address base (COT_base (FET_alias "solver")) "model" = base + 148.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_solver_model_1393_1576 :
  CNotation.field_type (COT_base (FET_alias "solver")) "model" = COT_base (FET_struct "veci_t").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_solver_model_1393_1576 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver")) "model")) = base + 148.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_solver_root_level_1393_1575 : forall base,
  field_address base (COT_base (FET_alias "solver")) "root_level" = base + 160.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_solver_root_level_1393_1575 :
  CNotation.field_type (COT_base (FET_alias "solver")) "root_level" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_solver_root_level_1393_1575 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver")) "root_level")) = base + 160.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_solver_simpdb_assigns_1393_1574 : forall base,
  field_address base (COT_base (FET_alias "solver")) "simpdb_assigns" = base + 164.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_solver_simpdb_assigns_1393_1574 :
  CNotation.field_type (COT_base (FET_alias "solver")) "simpdb_assigns" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_solver_simpdb_assigns_1393_1574 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver")) "simpdb_assigns")) = base + 164.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_solver_simpdb_props_1393_1573 : forall base,
  field_address base (COT_base (FET_alias "solver")) "simpdb_props" = base + 168.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_solver_simpdb_props_1393_1573 :
  CNotation.field_type (COT_base (FET_alias "solver")) "simpdb_props" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_solver_simpdb_props_1393_1573 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver")) "simpdb_props")) = base + 168.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_solver_random_seed_1393_1572 : forall base,
  field_address base (COT_base (FET_alias "solver")) "random_seed" = base + 176.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_solver_random_seed_1393_1572 :
  CNotation.field_type (COT_base (FET_alias "solver")) "random_seed" = COT_base FET_double.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_solver_random_seed_1393_1572 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver")) "random_seed")) = base + 176.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_solver_progress_estimate_1393_1571 : forall base,
  field_address base (COT_base (FET_alias "solver")) "progress_estimate" = base + 184.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_solver_progress_estimate_1393_1571 :
  CNotation.field_type (COT_base (FET_alias "solver")) "progress_estimate" = COT_base FET_double.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_solver_progress_estimate_1393_1571 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver")) "progress_estimate")) = base + 184.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_solver_verbosity_1393_1570 : forall base,
  field_address base (COT_base (FET_alias "solver")) "verbosity" = base + 192.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_solver_verbosity_1393_1570 :
  CNotation.field_type (COT_base (FET_alias "solver")) "verbosity" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_solver_verbosity_1393_1570 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver")) "verbosity")) = base + 192.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_solver_stats_1393_1569 : forall base,
  field_address base (COT_base (FET_alias "solver")) "stats" = base + 200.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_solver_stats_1393_1569 :
  CNotation.field_type (COT_base (FET_alias "solver")) "stats" = COT_base (FET_struct "stats_t").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_solver_stats_1393_1569 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver")) "stats")) = base + 200.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_vecp_size_1232_1196 : forall base,
  field_address base (COT_base (FET_alias "vecp")) "size" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_vecp_size_1232_1196 :
  CNotation.field_type (COT_base (FET_alias "vecp")) "size" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_vecp_size_1232_1196 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "vecp")) "size")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_vecp_cap_1232_1195 : forall base,
  field_address base (COT_base (FET_alias "vecp")) "cap" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_vecp_cap_1232_1195 :
  CNotation.field_type (COT_base (FET_alias "vecp")) "cap" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_vecp_cap_1232_1195 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "vecp")) "cap")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_vecp_ptr_1232_1194 : forall base,
  field_address base (COT_base (FET_alias "vecp")) "ptr" = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_vecp_ptr_1232_1194 :
  CNotation.field_type (COT_base (FET_alias "vecp")) "ptr" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_vecp_ptr_1232_1194 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "vecp")) "ptr")) = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_veci_size_1127_1091 : forall base,
  field_address base (COT_base (FET_alias "veci")) "size" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_veci_size_1127_1091 :
  CNotation.field_type (COT_base (FET_alias "veci")) "size" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_veci_size_1127_1091 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "veci")) "size")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_veci_cap_1127_1090 : forall base,
  field_address base (COT_base (FET_alias "veci")) "cap" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_veci_cap_1127_1090 :
  CNotation.field_type (COT_base (FET_alias "veci")) "cap" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_veci_cap_1127_1090 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "veci")) "cap")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_veci_ptr_1127_1089 : forall base,
  field_address base (COT_base (FET_alias "veci")) "ptr" = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_veci_ptr_1127_1089 :
  CNotation.field_type (COT_base (FET_alias "veci")) "ptr" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_veci_ptr_1127_1089 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "veci")) "ptr")) = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_stats_t_starts_1503_1514 : forall base,
  field_address base (COT_base (FET_alias "stats_t")) "starts" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_stats_t_starts_1503_1514 :
  CNotation.field_type (COT_base (FET_alias "stats_t")) "starts" = COT_base (FET_alias "uint64").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_stats_t_starts_1503_1514 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "stats_t")) "starts")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_stats_t_decisions_1503_1513 : forall base,
  field_address base (COT_base (FET_alias "stats_t")) "decisions" = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_stats_t_decisions_1503_1513 :
  CNotation.field_type (COT_base (FET_alias "stats_t")) "decisions" = COT_base (FET_alias "uint64").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_stats_t_decisions_1503_1513 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "stats_t")) "decisions")) = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_stats_t_propagations_1503_1512 : forall base,
  field_address base (COT_base (FET_alias "stats_t")) "propagations" = base + 16.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_stats_t_propagations_1503_1512 :
  CNotation.field_type (COT_base (FET_alias "stats_t")) "propagations" = COT_base (FET_alias "uint64").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_stats_t_propagations_1503_1512 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "stats_t")) "propagations")) = base + 16.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_stats_t_inspects_1503_1511 : forall base,
  field_address base (COT_base (FET_alias "stats_t")) "inspects" = base + 24.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_stats_t_inspects_1503_1511 :
  CNotation.field_type (COT_base (FET_alias "stats_t")) "inspects" = COT_base (FET_alias "uint64").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_stats_t_inspects_1503_1511 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "stats_t")) "inspects")) = base + 24.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_stats_t_conflicts_1503_1510 : forall base,
  field_address base (COT_base (FET_alias "stats_t")) "conflicts" = base + 32.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_stats_t_conflicts_1503_1510 :
  CNotation.field_type (COT_base (FET_alias "stats_t")) "conflicts" = COT_base (FET_alias "uint64").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_stats_t_conflicts_1503_1510 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "stats_t")) "conflicts")) = base + 32.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_stats_t_clauses_1503_1509 : forall base,
  field_address base (COT_base (FET_alias "stats_t")) "clauses" = base + 40.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_stats_t_clauses_1503_1509 :
  CNotation.field_type (COT_base (FET_alias "stats_t")) "clauses" = COT_base (FET_alias "uint64").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_stats_t_clauses_1503_1509 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "stats_t")) "clauses")) = base + 40.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_stats_t_clauses_literals_1503_1508 : forall base,
  field_address base (COT_base (FET_alias "stats_t")) "clauses_literals" = base + 48.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_stats_t_clauses_literals_1503_1508 :
  CNotation.field_type (COT_base (FET_alias "stats_t")) "clauses_literals" = COT_base (FET_alias "uint64").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_stats_t_clauses_literals_1503_1508 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "stats_t")) "clauses_literals")) = base + 48.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_stats_t_learnts_1503_1507 : forall base,
  field_address base (COT_base (FET_alias "stats_t")) "learnts" = base + 56.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_stats_t_learnts_1503_1507 :
  CNotation.field_type (COT_base (FET_alias "stats_t")) "learnts" = COT_base (FET_alias "uint64").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_stats_t_learnts_1503_1507 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "stats_t")) "learnts")) = base + 56.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_stats_t_learnts_literals_1503_1506 : forall base,
  field_address base (COT_base (FET_alias "stats_t")) "learnts_literals" = base + 64.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_stats_t_learnts_literals_1503_1506 :
  CNotation.field_type (COT_base (FET_alias "stats_t")) "learnts_literals" = COT_base (FET_alias "uint64").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_stats_t_learnts_literals_1503_1506 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "stats_t")) "learnts_literals")) = base + 64.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_stats_t_max_literals_1503_1505 : forall base,
  field_address base (COT_base (FET_alias "stats_t")) "max_literals" = base + 72.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_stats_t_max_literals_1503_1505 :
  CNotation.field_type (COT_base (FET_alias "stats_t")) "max_literals" = COT_base (FET_alias "uint64").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_stats_t_max_literals_1503_1505 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "stats_t")) "max_literals")) = base + 72.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_stats_t_tot_literals_1503_1504 : forall base,
  field_address base (COT_base (FET_alias "stats_t")) "tot_literals" = base + 80.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_stats_t_tot_literals_1503_1504 :
  CNotation.field_type (COT_base (FET_alias "stats_t")) "tot_literals" = COT_base (FET_alias "uint64").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_stats_t_tot_literals_1503_1504 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "stats_t")) "tot_literals")) = base + 80.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_veci_t_size_1088_1091 : forall base,
  field_address base (COT_base (FET_alias "veci_t")) "size" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_veci_t_size_1088_1091 :
  CNotation.field_type (COT_base (FET_alias "veci_t")) "size" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_veci_t_size_1088_1091 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "veci_t")) "size")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_veci_t_cap_1088_1090 : forall base,
  field_address base (COT_base (FET_alias "veci_t")) "cap" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_veci_t_cap_1088_1090 :
  CNotation.field_type (COT_base (FET_alias "veci_t")) "cap" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_veci_t_cap_1088_1090 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "veci_t")) "cap")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_veci_t_ptr_1088_1089 : forall base,
  field_address base (COT_base (FET_alias "veci_t")) "ptr" = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_veci_t_ptr_1088_1089 :
  CNotation.field_type (COT_base (FET_alias "veci_t")) "ptr" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_veci_t_ptr_1088_1089 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "veci_t")) "ptr")) = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_solver_t_size_519_1599 : forall base,
  field_address base (COT_base (FET_alias "solver_t")) "size" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_solver_t_size_519_1599 :
  CNotation.field_type (COT_base (FET_alias "solver_t")) "size" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_solver_t_size_519_1599 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver_t")) "size")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_solver_t_cap_519_1598 : forall base,
  field_address base (COT_base (FET_alias "solver_t")) "cap" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_solver_t_cap_519_1598 :
  CNotation.field_type (COT_base (FET_alias "solver_t")) "cap" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_solver_t_cap_519_1598 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver_t")) "cap")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_solver_t_qhead_519_1597 : forall base,
  field_address base (COT_base (FET_alias "solver_t")) "qhead" = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_solver_t_qhead_519_1597 :
  CNotation.field_type (COT_base (FET_alias "solver_t")) "qhead" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_solver_t_qhead_519_1597 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver_t")) "qhead")) = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_solver_t_qtail_519_1596 : forall base,
  field_address base (COT_base (FET_alias "solver_t")) "qtail" = base + 12.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_solver_t_qtail_519_1596 :
  CNotation.field_type (COT_base (FET_alias "solver_t")) "qtail" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_solver_t_qtail_519_1596 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver_t")) "qtail")) = base + 12.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_solver_t_clauses_519_1595 : forall base,
  field_address base (COT_base (FET_alias "solver_t")) "clauses" = base + 16.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_solver_t_clauses_519_1595 :
  CNotation.field_type (COT_base (FET_alias "solver_t")) "clauses" = COT_base (FET_struct "vecp_t").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_solver_t_clauses_519_1595 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver_t")) "clauses")) = base + 16.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_solver_t_learnts_519_1594 : forall base,
  field_address base (COT_base (FET_alias "solver_t")) "learnts" = base + 28.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_solver_t_learnts_519_1594 :
  CNotation.field_type (COT_base (FET_alias "solver_t")) "learnts" = COT_base (FET_struct "vecp_t").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_solver_t_learnts_519_1594 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver_t")) "learnts")) = base + 28.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_solver_t_var_inc_519_1593 : forall base,
  field_address base (COT_base (FET_alias "solver_t")) "var_inc" = base + 40.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_solver_t_var_inc_519_1593 :
  CNotation.field_type (COT_base (FET_alias "solver_t")) "var_inc" = COT_base FET_double.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_solver_t_var_inc_519_1593 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver_t")) "var_inc")) = base + 40.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_solver_t_var_decay_519_1592 : forall base,
  field_address base (COT_base (FET_alias "solver_t")) "var_decay" = base + 48.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_solver_t_var_decay_519_1592 :
  CNotation.field_type (COT_base (FET_alias "solver_t")) "var_decay" = COT_base FET_double.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_solver_t_var_decay_519_1592 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver_t")) "var_decay")) = base + 48.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_solver_t_cla_inc_519_1591 : forall base,
  field_address base (COT_base (FET_alias "solver_t")) "cla_inc" = base + 56.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_solver_t_cla_inc_519_1591 :
  CNotation.field_type (COT_base (FET_alias "solver_t")) "cla_inc" = COT_base FET_float.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_solver_t_cla_inc_519_1591 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver_t")) "cla_inc")) = base + 56.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_solver_t_cla_decay_519_1590 : forall base,
  field_address base (COT_base (FET_alias "solver_t")) "cla_decay" = base + 60.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_solver_t_cla_decay_519_1590 :
  CNotation.field_type (COT_base (FET_alias "solver_t")) "cla_decay" = COT_base FET_float.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_solver_t_cla_decay_519_1590 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver_t")) "cla_decay")) = base + 60.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_solver_t_wlists_519_1589 : forall base,
  field_address base (COT_base (FET_alias "solver_t")) "wlists" = base + 64.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_solver_t_wlists_519_1589 :
  CNotation.field_type (COT_base (FET_alias "solver_t")) "wlists" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_solver_t_wlists_519_1589 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver_t")) "wlists")) = base + 64.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_solver_t_activity_519_1588 : forall base,
  field_address base (COT_base (FET_alias "solver_t")) "activity" = base + 68.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_solver_t_activity_519_1588 :
  CNotation.field_type (COT_base (FET_alias "solver_t")) "activity" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_solver_t_activity_519_1588 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver_t")) "activity")) = base + 68.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_solver_t_assigns_519_1587 : forall base,
  field_address base (COT_base (FET_alias "solver_t")) "assigns" = base + 72.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_solver_t_assigns_519_1587 :
  CNotation.field_type (COT_base (FET_alias "solver_t")) "assigns" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_solver_t_assigns_519_1587 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver_t")) "assigns")) = base + 72.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_solver_t_orderpos_519_1586 : forall base,
  field_address base (COT_base (FET_alias "solver_t")) "orderpos" = base + 76.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_solver_t_orderpos_519_1586 :
  CNotation.field_type (COT_base (FET_alias "solver_t")) "orderpos" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_solver_t_orderpos_519_1586 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver_t")) "orderpos")) = base + 76.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_solver_t_reasons_519_1585 : forall base,
  field_address base (COT_base (FET_alias "solver_t")) "reasons" = base + 80.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_solver_t_reasons_519_1585 :
  CNotation.field_type (COT_base (FET_alias "solver_t")) "reasons" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_solver_t_reasons_519_1585 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver_t")) "reasons")) = base + 80.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_solver_t_levels_519_1584 : forall base,
  field_address base (COT_base (FET_alias "solver_t")) "levels" = base + 84.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_solver_t_levels_519_1584 :
  CNotation.field_type (COT_base (FET_alias "solver_t")) "levels" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_solver_t_levels_519_1584 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver_t")) "levels")) = base + 84.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_solver_t_trail_519_1583 : forall base,
  field_address base (COT_base (FET_alias "solver_t")) "trail" = base + 88.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_solver_t_trail_519_1583 :
  CNotation.field_type (COT_base (FET_alias "solver_t")) "trail" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_solver_t_trail_519_1583 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver_t")) "trail")) = base + 88.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_solver_t_binary_519_1582 : forall base,
  field_address base (COT_base (FET_alias "solver_t")) "binary" = base + 92.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_solver_t_binary_519_1582 :
  CNotation.field_type (COT_base (FET_alias "solver_t")) "binary" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_solver_t_binary_519_1582 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver_t")) "binary")) = base + 92.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_solver_t_tags_519_1581 : forall base,
  field_address base (COT_base (FET_alias "solver_t")) "tags" = base + 96.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_solver_t_tags_519_1581 :
  CNotation.field_type (COT_base (FET_alias "solver_t")) "tags" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_solver_t_tags_519_1581 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver_t")) "tags")) = base + 96.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_solver_t_tagged_519_1580 : forall base,
  field_address base (COT_base (FET_alias "solver_t")) "tagged" = base + 100.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_solver_t_tagged_519_1580 :
  CNotation.field_type (COT_base (FET_alias "solver_t")) "tagged" = COT_base (FET_struct "veci_t").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_solver_t_tagged_519_1580 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver_t")) "tagged")) = base + 100.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_solver_t_stack_519_1579 : forall base,
  field_address base (COT_base (FET_alias "solver_t")) "stack" = base + 112.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_solver_t_stack_519_1579 :
  CNotation.field_type (COT_base (FET_alias "solver_t")) "stack" = COT_base (FET_struct "veci_t").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_solver_t_stack_519_1579 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver_t")) "stack")) = base + 112.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_solver_t_order_519_1578 : forall base,
  field_address base (COT_base (FET_alias "solver_t")) "order" = base + 124.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_solver_t_order_519_1578 :
  CNotation.field_type (COT_base (FET_alias "solver_t")) "order" = COT_base (FET_struct "veci_t").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_solver_t_order_519_1578 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver_t")) "order")) = base + 124.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_solver_t_trail_lim_519_1577 : forall base,
  field_address base (COT_base (FET_alias "solver_t")) "trail_lim" = base + 136.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_solver_t_trail_lim_519_1577 :
  CNotation.field_type (COT_base (FET_alias "solver_t")) "trail_lim" = COT_base (FET_struct "veci_t").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_solver_t_trail_lim_519_1577 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver_t")) "trail_lim")) = base + 136.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_solver_t_model_519_1576 : forall base,
  field_address base (COT_base (FET_alias "solver_t")) "model" = base + 148.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_solver_t_model_519_1576 :
  CNotation.field_type (COT_base (FET_alias "solver_t")) "model" = COT_base (FET_struct "veci_t").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_solver_t_model_519_1576 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver_t")) "model")) = base + 148.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_solver_t_root_level_519_1575 : forall base,
  field_address base (COT_base (FET_alias "solver_t")) "root_level" = base + 160.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_solver_t_root_level_519_1575 :
  CNotation.field_type (COT_base (FET_alias "solver_t")) "root_level" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_solver_t_root_level_519_1575 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver_t")) "root_level")) = base + 160.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_solver_t_simpdb_assigns_519_1574 : forall base,
  field_address base (COT_base (FET_alias "solver_t")) "simpdb_assigns" = base + 164.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_solver_t_simpdb_assigns_519_1574 :
  CNotation.field_type (COT_base (FET_alias "solver_t")) "simpdb_assigns" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_solver_t_simpdb_assigns_519_1574 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver_t")) "simpdb_assigns")) = base + 164.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_solver_t_simpdb_props_519_1573 : forall base,
  field_address base (COT_base (FET_alias "solver_t")) "simpdb_props" = base + 168.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_solver_t_simpdb_props_519_1573 :
  CNotation.field_type (COT_base (FET_alias "solver_t")) "simpdb_props" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_solver_t_simpdb_props_519_1573 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver_t")) "simpdb_props")) = base + 168.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_solver_t_random_seed_519_1572 : forall base,
  field_address base (COT_base (FET_alias "solver_t")) "random_seed" = base + 176.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_solver_t_random_seed_519_1572 :
  CNotation.field_type (COT_base (FET_alias "solver_t")) "random_seed" = COT_base FET_double.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_solver_t_random_seed_519_1572 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver_t")) "random_seed")) = base + 176.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_solver_t_progress_estimate_519_1571 : forall base,
  field_address base (COT_base (FET_alias "solver_t")) "progress_estimate" = base + 184.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_solver_t_progress_estimate_519_1571 :
  CNotation.field_type (COT_base (FET_alias "solver_t")) "progress_estimate" = COT_base FET_double.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_solver_t_progress_estimate_519_1571 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver_t")) "progress_estimate")) = base + 184.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_solver_t_verbosity_519_1570 : forall base,
  field_address base (COT_base (FET_alias "solver_t")) "verbosity" = base + 192.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_solver_t_verbosity_519_1570 :
  CNotation.field_type (COT_base (FET_alias "solver_t")) "verbosity" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_solver_t_verbosity_519_1570 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver_t")) "verbosity")) = base + 192.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_solver_t_stats_519_1569 : forall base,
  field_address base (COT_base (FET_alias "solver_t")) "stats" = base + 200.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_solver_t_stats_519_1569 :
  CNotation.field_type (COT_base (FET_alias "solver_t")) "stats" = COT_base (FET_struct "stats_t").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_solver_t_stats_519_1569 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver_t")) "stats")) = base + 200.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_vecp_t_size_518_1196 : forall base,
  field_address base (COT_base (FET_alias "vecp_t")) "size" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_vecp_t_size_518_1196 :
  CNotation.field_type (COT_base (FET_alias "vecp_t")) "size" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_vecp_t_size_518_1196 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "vecp_t")) "size")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_vecp_t_cap_518_1195 : forall base,
  field_address base (COT_base (FET_alias "vecp_t")) "cap" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_vecp_t_cap_518_1195 :
  CNotation.field_type (COT_base (FET_alias "vecp_t")) "cap" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_vecp_t_cap_518_1195 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "vecp_t")) "cap")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_vecp_t_ptr_518_1194 : forall base,
  field_address base (COT_base (FET_alias "vecp_t")) "ptr" = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_vecp_t_ptr_518_1194 :
  CNotation.field_type (COT_base (FET_alias "vecp_t")) "ptr" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_vecp_t_ptr_518_1194 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "vecp_t")) "ptr")) = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_clause_t_size_learnt_517_1693 : forall base,
  field_address base (COT_base (FET_alias "clause_t")) "size_learnt" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_clause_t_size_learnt_517_1693 :
  CNotation.field_type (COT_base (FET_alias "clause_t")) "size_learnt" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_clause_t_size_learnt_517_1693 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "clause_t")) "size_learnt")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_clause_t_lits_517_1692 : forall base,
  field_address base (COT_base (FET_alias "clause_t")) "lits" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_clause_t_lits_517_1692 :
  CNotation.field_type (COT_base (FET_alias "clause_t")) "lits" = COT_array (COT_base (FET_alias "lit")) 0.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_clause_t_lits_517_1692 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "clause_t")) "lits")) = base + 4.
Proof. intros; reflexivity. Qed.

End ProgramLayoutFacts.

#[export] Instance program_RecordLayoutstats_t : @RecordLayoutstats_t ProgramCEnv ProgramArch.pointer_model.
Proof. constructor; try (intros; reflexivity); typeclasses eauto. Qed.

#[export] Instance program_RecordLayoutveci_t : @RecordLayoutveci_t ProgramCEnv ProgramArch.pointer_model.
Proof. constructor; try (intros; reflexivity); typeclasses eauto. Qed.

#[export] Instance program_RecordLayoutvecp_t : @RecordLayoutvecp_t ProgramCEnv ProgramArch.pointer_model.
Proof. constructor; try (intros; reflexivity); typeclasses eauto. Qed.

#[export] Instance program_RecordLayoutsolver_t : @RecordLayoutsolver_t ProgramCEnv ProgramArch.pointer_model.
Proof. constructor; try (intros; reflexivity); typeclasses eauto. Defined.

#[export] Instance program_RecordLayoutclause_t : @RecordLayoutclause_t ProgramCEnv ProgramArch.pointer_model.
Proof. constructor; try (intros; reflexivity); typeclasses eauto. Qed.


Module RecordPredicates (Rules : CStoreRulesSig ProgramArch ProgramEndian).
Import Rules.
Module RecordArrays.
  Include ArrayLibSig ProgramArch ProgramEndian Rules Rules Rules.
End RecordArrays.
Import RecordArrays.
Module Export HeaderPredicates0 := SimpleC.EE.Applications_human.minisat.vec_qcp_runtime_h_program.RecordPredicates(Rules).
Module Export HeaderPredicates1 := SimpleC.EE.Applications_human.minisat.minisat_qcp_compat_h_program.RecordPredicates(Rules).
Module Export HeaderPredicates2 := SimpleC.EE.Applications_human.minisat.solver_qcp_internal_h_program.RecordPredicates(Rules).
Module Export HeaderPredicates3 := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program.RecordPredicates(Rules).
Module Export HeaderPredicates4 := SimpleC.EE.Applications_human.minisat.solver_qcp_h_program.RecordPredicates(Rules).
End RecordPredicates.
