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
Require Export SimpleC.EE.Applications_human.minisat.vec_qcp_h_program.
Require Export SimpleC.EE.Applications_human.minisat.solver_qcp_h_program.
Module ProgramArch := Arch32.
#[local] Existing Instance ProgramArch.pointer_model.
Module ProgramEndian := BigEndian.

Module ProgramLayoutFragment <: CTypeLayoutFragmentSig.
  Definition sizeof_struct_type (name : string) : option Z :=
    if String.eqb name "clause_t" then Some 4
    else if String.eqb name "solver_t" then Some 288
    else if String.eqb name "stats_t" then Some 88
    else if String.eqb name "vecp_t" then Some 12
    else if String.eqb name "veci_t" then Some 12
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
    else if String.eqb name "clause_t" then Some 4
    else if String.eqb name "solver_t" then Some 288
    else if String.eqb name "stats_t" then Some 88
    else if String.eqb name "vecp_t" then Some 12
    else if String.eqb name "veci_t" then Some 12
    else None.

  Definition field_type (record_type : c_object_type) (field : string) : option c_object_type :=
    match record_type with
    | COT_base (FET_struct record) =>
        if andb (String.eqb record "clause_t") (String.eqb field "size_learnt") then Some (COT_base FET_int)
        else if andb (String.eqb record "clause_t") (String.eqb field "lits") then Some (COT_array (COT_base (FET_alias "lit")) 0)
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
        else if andb (String.eqb record "vecp_t") (String.eqb field "size") then Some (COT_base FET_int)
        else if andb (String.eqb record "vecp_t") (String.eqb field "cap") then Some (COT_base FET_int)
        else if andb (String.eqb record "vecp_t") (String.eqb field "ptr") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "veci_t") (String.eqb field "size") then Some (COT_base FET_int)
        else if andb (String.eqb record "veci_t") (String.eqb field "cap") then Some (COT_base FET_int)
        else if andb (String.eqb record "veci_t") (String.eqb field "ptr") then Some (COT_base FET_ptr)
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
        else if andb (String.eqb record "clause_t") (String.eqb field "size_learnt") then Some (COT_base FET_int)
        else if andb (String.eqb record "clause_t") (String.eqb field "lits") then Some (COT_array (COT_base (FET_alias "lit")) 0)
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
        else if andb (String.eqb record "vecp_t") (String.eqb field "size") then Some (COT_base FET_int)
        else if andb (String.eqb record "vecp_t") (String.eqb field "cap") then Some (COT_base FET_int)
        else if andb (String.eqb record "vecp_t") (String.eqb field "ptr") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "veci_t") (String.eqb field "size") then Some (COT_base FET_int)
        else if andb (String.eqb record "veci_t") (String.eqb field "cap") then Some (COT_base FET_int)
        else if andb (String.eqb record "veci_t") (String.eqb field "ptr") then Some (COT_base FET_ptr)
        else None
    | _ => None
    end.

  Definition field_offset (record_type : c_object_type) (field : string) : option Z :=
    match record_type with
    | COT_base (FET_struct record) =>
        if andb (String.eqb record "clause_t") (String.eqb field "size_learnt") then Some 0
        else if andb (String.eqb record "clause_t") (String.eqb field "lits") then Some 4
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
        else if andb (String.eqb record "vecp_t") (String.eqb field "size") then Some 0
        else if andb (String.eqb record "vecp_t") (String.eqb field "cap") then Some 4
        else if andb (String.eqb record "vecp_t") (String.eqb field "ptr") then Some 8
        else if andb (String.eqb record "veci_t") (String.eqb field "size") then Some 0
        else if andb (String.eqb record "veci_t") (String.eqb field "cap") then Some 4
        else if andb (String.eqb record "veci_t") (String.eqb field "ptr") then Some 8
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
        else if andb (String.eqb record "clause_t") (String.eqb field "size_learnt") then Some 0
        else if andb (String.eqb record "clause_t") (String.eqb field "lits") then Some 4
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
        else if andb (String.eqb record "vecp_t") (String.eqb field "size") then Some 0
        else if andb (String.eqb record "vecp_t") (String.eqb field "cap") then Some 4
        else if andb (String.eqb record "vecp_t") (String.eqb field "ptr") then Some 8
        else if andb (String.eqb record "veci_t") (String.eqb field "size") then Some 0
        else if andb (String.eqb record "veci_t") (String.eqb field "cap") then Some 4
        else if andb (String.eqb record "veci_t") (String.eqb field "ptr") then Some 8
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
#[local] Existing Instance ProgramCEnv | 0.
#[local] Hint Resolve ProgramCEnv : typeclass_instances.

Local Open Scope sac_scope.

Section ProgramLayoutFacts.

Lemma addr_of_LE_var_not_zero : forall x,
  eval_addr_expr (RE_addr_of (LE_var x)) <> 0.
Proof. intros x H; discriminate H. Qed.

Lemma sizeof_struct_clause_t_1 :
  sizeof_front_end_type (FET_struct "clause_t") = 4.
Proof. reflexivity. Qed.

Lemma sizeof_struct_solver_t_2 :
  sizeof_front_end_type (FET_struct "solver_t") = 288.
Proof. reflexivity. Qed.

Lemma sizeof_struct_stats_t_1 :
  sizeof_front_end_type (FET_struct "stats_t") = 88.
Proof. reflexivity. Qed.

Lemma sizeof_struct_vecp_t_2 :
  sizeof_front_end_type (FET_struct "vecp_t") = 12.
Proof. reflexivity. Qed.

Lemma sizeof_struct_veci_t_1 :
  sizeof_front_end_type (FET_struct "veci_t") = 12.
Proof. reflexivity. Qed.

Lemma sizeof_alias_clause_7 :
  sizeof_front_end_type (FET_alias "clause") = 4.
Proof. reflexivity. Qed.

Lemma sizeof_alias_stats_6 :
  sizeof_front_end_type (FET_alias "stats") = 88.
Proof. reflexivity. Qed.

Lemma sizeof_alias_solver_5 :
  sizeof_front_end_type (FET_alias "solver") = 288.
Proof. reflexivity. Qed.

Lemma sizeof_alias_uint64_4 :
  sizeof_front_end_type (FET_alias "uint64") = 8.
Proof. reflexivity. Qed.

Lemma sizeof_alias_lbool_3 :
  sizeof_front_end_type (FET_alias "lbool") = 1.
Proof. reflexivity. Qed.

Lemma sizeof_alias_lit_2 :
  sizeof_front_end_type (FET_alias "lit") = 4.
Proof. reflexivity. Qed.

Lemma sizeof_alias_bool_1 :
  sizeof_front_end_type (FET_alias "bool") = 4.
Proof. reflexivity. Qed.

Lemma sizeof_alias_vecp_2 :
  sizeof_front_end_type (FET_alias "vecp") = 12.
Proof. reflexivity. Qed.

Lemma sizeof_alias_veci_1 :
  sizeof_front_end_type (FET_alias "veci") = 12.
Proof. reflexivity. Qed.

Lemma sizeof_alias_struct_tag_clause_t_1 :
  sizeof_front_end_type (FET_alias "clause_t") = 4.
Proof. reflexivity. Qed.

Lemma sizeof_alias_struct_tag_solver_t_2 :
  sizeof_front_end_type (FET_alias "solver_t") = 288.
Proof. reflexivity. Qed.

Lemma sizeof_alias_struct_tag_stats_t_1 :
  sizeof_front_end_type (FET_alias "stats_t") = 88.
Proof. reflexivity. Qed.

Lemma sizeof_alias_struct_tag_vecp_t_2 :
  sizeof_front_end_type (FET_alias "vecp_t") = 12.
Proof. reflexivity. Qed.

Lemma sizeof_alias_struct_tag_veci_t_1 :
  sizeof_front_end_type (FET_alias "veci_t") = 12.
Proof. reflexivity. Qed.

Lemma field_address_struct_clause_t_size_learnt_1 : forall base,
  field_address base (COT_base (FET_struct "clause_t")) "size_learnt" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_clause_t_size_learnt_1 :
  CNotation.field_type (COT_base (FET_struct "clause_t")) "size_learnt" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_clause_t_size_learnt_1 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "clause_t")) "size_learnt")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_clause_t_lits_2 : forall base,
  field_address base (COT_base (FET_struct "clause_t")) "lits" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_clause_t_lits_2 :
  CNotation.field_type (COT_base (FET_struct "clause_t")) "lits" = COT_array (COT_base (FET_alias "lit")) 0.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_clause_t_lits_2 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "clause_t")) "lits")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_solver_t_size_1 : forall base,
  field_address base (COT_base (FET_struct "solver_t")) "size" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_solver_t_size_1 :
  CNotation.field_type (COT_base (FET_struct "solver_t")) "size" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_solver_t_size_1 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "solver_t")) "size")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_solver_t_cap_2 : forall base,
  field_address base (COT_base (FET_struct "solver_t")) "cap" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_solver_t_cap_2 :
  CNotation.field_type (COT_base (FET_struct "solver_t")) "cap" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_solver_t_cap_2 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "solver_t")) "cap")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_solver_t_qhead_3 : forall base,
  field_address base (COT_base (FET_struct "solver_t")) "qhead" = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_solver_t_qhead_3 :
  CNotation.field_type (COT_base (FET_struct "solver_t")) "qhead" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_solver_t_qhead_3 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "solver_t")) "qhead")) = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_solver_t_qtail_4 : forall base,
  field_address base (COT_base (FET_struct "solver_t")) "qtail" = base + 12.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_solver_t_qtail_4 :
  CNotation.field_type (COT_base (FET_struct "solver_t")) "qtail" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_solver_t_qtail_4 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "solver_t")) "qtail")) = base + 12.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_solver_t_clauses_5 : forall base,
  field_address base (COT_base (FET_struct "solver_t")) "clauses" = base + 16.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_solver_t_clauses_5 :
  CNotation.field_type (COT_base (FET_struct "solver_t")) "clauses" = COT_base (FET_struct "vecp_t").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_solver_t_clauses_5 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "solver_t")) "clauses")) = base + 16.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_solver_t_learnts_6 : forall base,
  field_address base (COT_base (FET_struct "solver_t")) "learnts" = base + 28.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_solver_t_learnts_6 :
  CNotation.field_type (COT_base (FET_struct "solver_t")) "learnts" = COT_base (FET_struct "vecp_t").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_solver_t_learnts_6 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "solver_t")) "learnts")) = base + 28.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_solver_t_var_inc_7 : forall base,
  field_address base (COT_base (FET_struct "solver_t")) "var_inc" = base + 40.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_solver_t_var_inc_7 :
  CNotation.field_type (COT_base (FET_struct "solver_t")) "var_inc" = COT_base FET_double.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_solver_t_var_inc_7 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "solver_t")) "var_inc")) = base + 40.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_solver_t_var_decay_8 : forall base,
  field_address base (COT_base (FET_struct "solver_t")) "var_decay" = base + 48.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_solver_t_var_decay_8 :
  CNotation.field_type (COT_base (FET_struct "solver_t")) "var_decay" = COT_base FET_double.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_solver_t_var_decay_8 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "solver_t")) "var_decay")) = base + 48.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_solver_t_cla_inc_9 : forall base,
  field_address base (COT_base (FET_struct "solver_t")) "cla_inc" = base + 56.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_solver_t_cla_inc_9 :
  CNotation.field_type (COT_base (FET_struct "solver_t")) "cla_inc" = COT_base FET_float.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_solver_t_cla_inc_9 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "solver_t")) "cla_inc")) = base + 56.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_solver_t_cla_decay_10 : forall base,
  field_address base (COT_base (FET_struct "solver_t")) "cla_decay" = base + 60.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_solver_t_cla_decay_10 :
  CNotation.field_type (COT_base (FET_struct "solver_t")) "cla_decay" = COT_base FET_float.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_solver_t_cla_decay_10 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "solver_t")) "cla_decay")) = base + 60.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_solver_t_wlists_11 : forall base,
  field_address base (COT_base (FET_struct "solver_t")) "wlists" = base + 64.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_solver_t_wlists_11 :
  CNotation.field_type (COT_base (FET_struct "solver_t")) "wlists" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_solver_t_wlists_11 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "solver_t")) "wlists")) = base + 64.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_solver_t_activity_12 : forall base,
  field_address base (COT_base (FET_struct "solver_t")) "activity" = base + 68.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_solver_t_activity_12 :
  CNotation.field_type (COT_base (FET_struct "solver_t")) "activity" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_solver_t_activity_12 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "solver_t")) "activity")) = base + 68.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_solver_t_assigns_13 : forall base,
  field_address base (COT_base (FET_struct "solver_t")) "assigns" = base + 72.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_solver_t_assigns_13 :
  CNotation.field_type (COT_base (FET_struct "solver_t")) "assigns" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_solver_t_assigns_13 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "solver_t")) "assigns")) = base + 72.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_solver_t_orderpos_14 : forall base,
  field_address base (COT_base (FET_struct "solver_t")) "orderpos" = base + 76.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_solver_t_orderpos_14 :
  CNotation.field_type (COT_base (FET_struct "solver_t")) "orderpos" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_solver_t_orderpos_14 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "solver_t")) "orderpos")) = base + 76.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_solver_t_reasons_15 : forall base,
  field_address base (COT_base (FET_struct "solver_t")) "reasons" = base + 80.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_solver_t_reasons_15 :
  CNotation.field_type (COT_base (FET_struct "solver_t")) "reasons" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_solver_t_reasons_15 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "solver_t")) "reasons")) = base + 80.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_solver_t_levels_16 : forall base,
  field_address base (COT_base (FET_struct "solver_t")) "levels" = base + 84.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_solver_t_levels_16 :
  CNotation.field_type (COT_base (FET_struct "solver_t")) "levels" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_solver_t_levels_16 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "solver_t")) "levels")) = base + 84.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_solver_t_trail_17 : forall base,
  field_address base (COT_base (FET_struct "solver_t")) "trail" = base + 88.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_solver_t_trail_17 :
  CNotation.field_type (COT_base (FET_struct "solver_t")) "trail" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_solver_t_trail_17 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "solver_t")) "trail")) = base + 88.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_solver_t_binary_18 : forall base,
  field_address base (COT_base (FET_struct "solver_t")) "binary" = base + 92.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_solver_t_binary_18 :
  CNotation.field_type (COT_base (FET_struct "solver_t")) "binary" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_solver_t_binary_18 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "solver_t")) "binary")) = base + 92.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_solver_t_tags_19 : forall base,
  field_address base (COT_base (FET_struct "solver_t")) "tags" = base + 96.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_solver_t_tags_19 :
  CNotation.field_type (COT_base (FET_struct "solver_t")) "tags" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_solver_t_tags_19 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "solver_t")) "tags")) = base + 96.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_solver_t_tagged_20 : forall base,
  field_address base (COT_base (FET_struct "solver_t")) "tagged" = base + 100.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_solver_t_tagged_20 :
  CNotation.field_type (COT_base (FET_struct "solver_t")) "tagged" = COT_base (FET_struct "veci_t").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_solver_t_tagged_20 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "solver_t")) "tagged")) = base + 100.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_solver_t_stack_21 : forall base,
  field_address base (COT_base (FET_struct "solver_t")) "stack" = base + 112.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_solver_t_stack_21 :
  CNotation.field_type (COT_base (FET_struct "solver_t")) "stack" = COT_base (FET_struct "veci_t").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_solver_t_stack_21 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "solver_t")) "stack")) = base + 112.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_solver_t_order_22 : forall base,
  field_address base (COT_base (FET_struct "solver_t")) "order" = base + 124.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_solver_t_order_22 :
  CNotation.field_type (COT_base (FET_struct "solver_t")) "order" = COT_base (FET_struct "veci_t").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_solver_t_order_22 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "solver_t")) "order")) = base + 124.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_solver_t_trail_lim_23 : forall base,
  field_address base (COT_base (FET_struct "solver_t")) "trail_lim" = base + 136.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_solver_t_trail_lim_23 :
  CNotation.field_type (COT_base (FET_struct "solver_t")) "trail_lim" = COT_base (FET_struct "veci_t").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_solver_t_trail_lim_23 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "solver_t")) "trail_lim")) = base + 136.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_solver_t_model_24 : forall base,
  field_address base (COT_base (FET_struct "solver_t")) "model" = base + 148.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_solver_t_model_24 :
  CNotation.field_type (COT_base (FET_struct "solver_t")) "model" = COT_base (FET_struct "veci_t").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_solver_t_model_24 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "solver_t")) "model")) = base + 148.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_solver_t_root_level_25 : forall base,
  field_address base (COT_base (FET_struct "solver_t")) "root_level" = base + 160.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_solver_t_root_level_25 :
  CNotation.field_type (COT_base (FET_struct "solver_t")) "root_level" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_solver_t_root_level_25 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "solver_t")) "root_level")) = base + 160.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_solver_t_simpdb_assigns_26 : forall base,
  field_address base (COT_base (FET_struct "solver_t")) "simpdb_assigns" = base + 164.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_solver_t_simpdb_assigns_26 :
  CNotation.field_type (COT_base (FET_struct "solver_t")) "simpdb_assigns" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_solver_t_simpdb_assigns_26 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "solver_t")) "simpdb_assigns")) = base + 164.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_solver_t_simpdb_props_27 : forall base,
  field_address base (COT_base (FET_struct "solver_t")) "simpdb_props" = base + 168.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_solver_t_simpdb_props_27 :
  CNotation.field_type (COT_base (FET_struct "solver_t")) "simpdb_props" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_solver_t_simpdb_props_27 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "solver_t")) "simpdb_props")) = base + 168.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_solver_t_random_seed_28 : forall base,
  field_address base (COT_base (FET_struct "solver_t")) "random_seed" = base + 176.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_solver_t_random_seed_28 :
  CNotation.field_type (COT_base (FET_struct "solver_t")) "random_seed" = COT_base FET_double.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_solver_t_random_seed_28 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "solver_t")) "random_seed")) = base + 176.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_solver_t_progress_estimate_29 : forall base,
  field_address base (COT_base (FET_struct "solver_t")) "progress_estimate" = base + 184.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_solver_t_progress_estimate_29 :
  CNotation.field_type (COT_base (FET_struct "solver_t")) "progress_estimate" = COT_base FET_double.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_solver_t_progress_estimate_29 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "solver_t")) "progress_estimate")) = base + 184.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_solver_t_verbosity_30 : forall base,
  field_address base (COT_base (FET_struct "solver_t")) "verbosity" = base + 192.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_solver_t_verbosity_30 :
  CNotation.field_type (COT_base (FET_struct "solver_t")) "verbosity" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_solver_t_verbosity_30 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "solver_t")) "verbosity")) = base + 192.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_solver_t_stats_31 : forall base,
  field_address base (COT_base (FET_struct "solver_t")) "stats" = base + 200.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_solver_t_stats_31 :
  CNotation.field_type (COT_base (FET_struct "solver_t")) "stats" = COT_base (FET_struct "stats_t").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_solver_t_stats_31 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "solver_t")) "stats")) = base + 200.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_stats_t_starts_1 : forall base,
  field_address base (COT_base (FET_struct "stats_t")) "starts" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_stats_t_starts_1 :
  CNotation.field_type (COT_base (FET_struct "stats_t")) "starts" = COT_base (FET_alias "uint64").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_stats_t_starts_1 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "stats_t")) "starts")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_stats_t_decisions_2 : forall base,
  field_address base (COT_base (FET_struct "stats_t")) "decisions" = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_stats_t_decisions_2 :
  CNotation.field_type (COT_base (FET_struct "stats_t")) "decisions" = COT_base (FET_alias "uint64").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_stats_t_decisions_2 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "stats_t")) "decisions")) = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_stats_t_propagations_3 : forall base,
  field_address base (COT_base (FET_struct "stats_t")) "propagations" = base + 16.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_stats_t_propagations_3 :
  CNotation.field_type (COT_base (FET_struct "stats_t")) "propagations" = COT_base (FET_alias "uint64").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_stats_t_propagations_3 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "stats_t")) "propagations")) = base + 16.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_stats_t_inspects_4 : forall base,
  field_address base (COT_base (FET_struct "stats_t")) "inspects" = base + 24.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_stats_t_inspects_4 :
  CNotation.field_type (COT_base (FET_struct "stats_t")) "inspects" = COT_base (FET_alias "uint64").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_stats_t_inspects_4 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "stats_t")) "inspects")) = base + 24.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_stats_t_conflicts_5 : forall base,
  field_address base (COT_base (FET_struct "stats_t")) "conflicts" = base + 32.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_stats_t_conflicts_5 :
  CNotation.field_type (COT_base (FET_struct "stats_t")) "conflicts" = COT_base (FET_alias "uint64").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_stats_t_conflicts_5 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "stats_t")) "conflicts")) = base + 32.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_stats_t_clauses_6 : forall base,
  field_address base (COT_base (FET_struct "stats_t")) "clauses" = base + 40.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_stats_t_clauses_6 :
  CNotation.field_type (COT_base (FET_struct "stats_t")) "clauses" = COT_base (FET_alias "uint64").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_stats_t_clauses_6 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "stats_t")) "clauses")) = base + 40.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_stats_t_clauses_literals_7 : forall base,
  field_address base (COT_base (FET_struct "stats_t")) "clauses_literals" = base + 48.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_stats_t_clauses_literals_7 :
  CNotation.field_type (COT_base (FET_struct "stats_t")) "clauses_literals" = COT_base (FET_alias "uint64").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_stats_t_clauses_literals_7 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "stats_t")) "clauses_literals")) = base + 48.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_stats_t_learnts_8 : forall base,
  field_address base (COT_base (FET_struct "stats_t")) "learnts" = base + 56.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_stats_t_learnts_8 :
  CNotation.field_type (COT_base (FET_struct "stats_t")) "learnts" = COT_base (FET_alias "uint64").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_stats_t_learnts_8 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "stats_t")) "learnts")) = base + 56.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_stats_t_learnts_literals_9 : forall base,
  field_address base (COT_base (FET_struct "stats_t")) "learnts_literals" = base + 64.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_stats_t_learnts_literals_9 :
  CNotation.field_type (COT_base (FET_struct "stats_t")) "learnts_literals" = COT_base (FET_alias "uint64").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_stats_t_learnts_literals_9 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "stats_t")) "learnts_literals")) = base + 64.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_stats_t_max_literals_10 : forall base,
  field_address base (COT_base (FET_struct "stats_t")) "max_literals" = base + 72.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_stats_t_max_literals_10 :
  CNotation.field_type (COT_base (FET_struct "stats_t")) "max_literals" = COT_base (FET_alias "uint64").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_stats_t_max_literals_10 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "stats_t")) "max_literals")) = base + 72.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_stats_t_tot_literals_11 : forall base,
  field_address base (COT_base (FET_struct "stats_t")) "tot_literals" = base + 80.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_stats_t_tot_literals_11 :
  CNotation.field_type (COT_base (FET_struct "stats_t")) "tot_literals" = COT_base (FET_alias "uint64").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_stats_t_tot_literals_11 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "stats_t")) "tot_literals")) = base + 80.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_vecp_t_size_1 : forall base,
  field_address base (COT_base (FET_struct "vecp_t")) "size" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_vecp_t_size_1 :
  CNotation.field_type (COT_base (FET_struct "vecp_t")) "size" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_vecp_t_size_1 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "vecp_t")) "size")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_vecp_t_cap_2 : forall base,
  field_address base (COT_base (FET_struct "vecp_t")) "cap" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_vecp_t_cap_2 :
  CNotation.field_type (COT_base (FET_struct "vecp_t")) "cap" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_vecp_t_cap_2 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "vecp_t")) "cap")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_vecp_t_ptr_3 : forall base,
  field_address base (COT_base (FET_struct "vecp_t")) "ptr" = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_vecp_t_ptr_3 :
  CNotation.field_type (COT_base (FET_struct "vecp_t")) "ptr" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_vecp_t_ptr_3 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "vecp_t")) "ptr")) = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_veci_t_size_1 : forall base,
  field_address base (COT_base (FET_struct "veci_t")) "size" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_veci_t_size_1 :
  CNotation.field_type (COT_base (FET_struct "veci_t")) "size" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_veci_t_size_1 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "veci_t")) "size")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_veci_t_cap_2 : forall base,
  field_address base (COT_base (FET_struct "veci_t")) "cap" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_veci_t_cap_2 :
  CNotation.field_type (COT_base (FET_struct "veci_t")) "cap" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_veci_t_cap_2 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "veci_t")) "cap")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_veci_t_ptr_3 : forall base,
  field_address base (COT_base (FET_struct "veci_t")) "ptr" = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_veci_t_ptr_3 :
  CNotation.field_type (COT_base (FET_struct "veci_t")) "ptr" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_veci_t_ptr_3 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "veci_t")) "ptr")) = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_clause_size_learnt_7_1 : forall base,
  field_address base (COT_base (FET_alias "clause")) "size_learnt" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_clause_size_learnt_7_1 :
  CNotation.field_type (COT_base (FET_alias "clause")) "size_learnt" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_clause_size_learnt_7_1 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "clause")) "size_learnt")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_clause_lits_7_2 : forall base,
  field_address base (COT_base (FET_alias "clause")) "lits" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_clause_lits_7_2 :
  CNotation.field_type (COT_base (FET_alias "clause")) "lits" = COT_array (COT_base (FET_alias "lit")) 0.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_clause_lits_7_2 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "clause")) "lits")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_stats_starts_6_1 : forall base,
  field_address base (COT_base (FET_alias "stats")) "starts" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_stats_starts_6_1 :
  CNotation.field_type (COT_base (FET_alias "stats")) "starts" = COT_base (FET_alias "uint64").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_stats_starts_6_1 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "stats")) "starts")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_stats_decisions_6_2 : forall base,
  field_address base (COT_base (FET_alias "stats")) "decisions" = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_stats_decisions_6_2 :
  CNotation.field_type (COT_base (FET_alias "stats")) "decisions" = COT_base (FET_alias "uint64").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_stats_decisions_6_2 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "stats")) "decisions")) = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_stats_propagations_6_3 : forall base,
  field_address base (COT_base (FET_alias "stats")) "propagations" = base + 16.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_stats_propagations_6_3 :
  CNotation.field_type (COT_base (FET_alias "stats")) "propagations" = COT_base (FET_alias "uint64").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_stats_propagations_6_3 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "stats")) "propagations")) = base + 16.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_stats_inspects_6_4 : forall base,
  field_address base (COT_base (FET_alias "stats")) "inspects" = base + 24.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_stats_inspects_6_4 :
  CNotation.field_type (COT_base (FET_alias "stats")) "inspects" = COT_base (FET_alias "uint64").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_stats_inspects_6_4 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "stats")) "inspects")) = base + 24.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_stats_conflicts_6_5 : forall base,
  field_address base (COT_base (FET_alias "stats")) "conflicts" = base + 32.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_stats_conflicts_6_5 :
  CNotation.field_type (COT_base (FET_alias "stats")) "conflicts" = COT_base (FET_alias "uint64").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_stats_conflicts_6_5 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "stats")) "conflicts")) = base + 32.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_stats_clauses_6_6 : forall base,
  field_address base (COT_base (FET_alias "stats")) "clauses" = base + 40.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_stats_clauses_6_6 :
  CNotation.field_type (COT_base (FET_alias "stats")) "clauses" = COT_base (FET_alias "uint64").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_stats_clauses_6_6 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "stats")) "clauses")) = base + 40.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_stats_clauses_literals_6_7 : forall base,
  field_address base (COT_base (FET_alias "stats")) "clauses_literals" = base + 48.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_stats_clauses_literals_6_7 :
  CNotation.field_type (COT_base (FET_alias "stats")) "clauses_literals" = COT_base (FET_alias "uint64").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_stats_clauses_literals_6_7 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "stats")) "clauses_literals")) = base + 48.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_stats_learnts_6_8 : forall base,
  field_address base (COT_base (FET_alias "stats")) "learnts" = base + 56.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_stats_learnts_6_8 :
  CNotation.field_type (COT_base (FET_alias "stats")) "learnts" = COT_base (FET_alias "uint64").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_stats_learnts_6_8 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "stats")) "learnts")) = base + 56.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_stats_learnts_literals_6_9 : forall base,
  field_address base (COT_base (FET_alias "stats")) "learnts_literals" = base + 64.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_stats_learnts_literals_6_9 :
  CNotation.field_type (COT_base (FET_alias "stats")) "learnts_literals" = COT_base (FET_alias "uint64").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_stats_learnts_literals_6_9 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "stats")) "learnts_literals")) = base + 64.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_stats_max_literals_6_10 : forall base,
  field_address base (COT_base (FET_alias "stats")) "max_literals" = base + 72.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_stats_max_literals_6_10 :
  CNotation.field_type (COT_base (FET_alias "stats")) "max_literals" = COT_base (FET_alias "uint64").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_stats_max_literals_6_10 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "stats")) "max_literals")) = base + 72.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_stats_tot_literals_6_11 : forall base,
  field_address base (COT_base (FET_alias "stats")) "tot_literals" = base + 80.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_stats_tot_literals_6_11 :
  CNotation.field_type (COT_base (FET_alias "stats")) "tot_literals" = COT_base (FET_alias "uint64").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_stats_tot_literals_6_11 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "stats")) "tot_literals")) = base + 80.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_solver_size_5_1 : forall base,
  field_address base (COT_base (FET_alias "solver")) "size" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_solver_size_5_1 :
  CNotation.field_type (COT_base (FET_alias "solver")) "size" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_solver_size_5_1 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver")) "size")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_solver_cap_5_2 : forall base,
  field_address base (COT_base (FET_alias "solver")) "cap" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_solver_cap_5_2 :
  CNotation.field_type (COT_base (FET_alias "solver")) "cap" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_solver_cap_5_2 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver")) "cap")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_solver_qhead_5_3 : forall base,
  field_address base (COT_base (FET_alias "solver")) "qhead" = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_solver_qhead_5_3 :
  CNotation.field_type (COT_base (FET_alias "solver")) "qhead" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_solver_qhead_5_3 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver")) "qhead")) = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_solver_qtail_5_4 : forall base,
  field_address base (COT_base (FET_alias "solver")) "qtail" = base + 12.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_solver_qtail_5_4 :
  CNotation.field_type (COT_base (FET_alias "solver")) "qtail" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_solver_qtail_5_4 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver")) "qtail")) = base + 12.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_solver_clauses_5_5 : forall base,
  field_address base (COT_base (FET_alias "solver")) "clauses" = base + 16.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_solver_clauses_5_5 :
  CNotation.field_type (COT_base (FET_alias "solver")) "clauses" = COT_base (FET_struct "vecp_t").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_solver_clauses_5_5 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver")) "clauses")) = base + 16.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_solver_learnts_5_6 : forall base,
  field_address base (COT_base (FET_alias "solver")) "learnts" = base + 28.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_solver_learnts_5_6 :
  CNotation.field_type (COT_base (FET_alias "solver")) "learnts" = COT_base (FET_struct "vecp_t").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_solver_learnts_5_6 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver")) "learnts")) = base + 28.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_solver_var_inc_5_7 : forall base,
  field_address base (COT_base (FET_alias "solver")) "var_inc" = base + 40.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_solver_var_inc_5_7 :
  CNotation.field_type (COT_base (FET_alias "solver")) "var_inc" = COT_base FET_double.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_solver_var_inc_5_7 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver")) "var_inc")) = base + 40.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_solver_var_decay_5_8 : forall base,
  field_address base (COT_base (FET_alias "solver")) "var_decay" = base + 48.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_solver_var_decay_5_8 :
  CNotation.field_type (COT_base (FET_alias "solver")) "var_decay" = COT_base FET_double.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_solver_var_decay_5_8 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver")) "var_decay")) = base + 48.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_solver_cla_inc_5_9 : forall base,
  field_address base (COT_base (FET_alias "solver")) "cla_inc" = base + 56.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_solver_cla_inc_5_9 :
  CNotation.field_type (COT_base (FET_alias "solver")) "cla_inc" = COT_base FET_float.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_solver_cla_inc_5_9 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver")) "cla_inc")) = base + 56.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_solver_cla_decay_5_10 : forall base,
  field_address base (COT_base (FET_alias "solver")) "cla_decay" = base + 60.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_solver_cla_decay_5_10 :
  CNotation.field_type (COT_base (FET_alias "solver")) "cla_decay" = COT_base FET_float.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_solver_cla_decay_5_10 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver")) "cla_decay")) = base + 60.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_solver_wlists_5_11 : forall base,
  field_address base (COT_base (FET_alias "solver")) "wlists" = base + 64.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_solver_wlists_5_11 :
  CNotation.field_type (COT_base (FET_alias "solver")) "wlists" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_solver_wlists_5_11 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver")) "wlists")) = base + 64.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_solver_activity_5_12 : forall base,
  field_address base (COT_base (FET_alias "solver")) "activity" = base + 68.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_solver_activity_5_12 :
  CNotation.field_type (COT_base (FET_alias "solver")) "activity" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_solver_activity_5_12 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver")) "activity")) = base + 68.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_solver_assigns_5_13 : forall base,
  field_address base (COT_base (FET_alias "solver")) "assigns" = base + 72.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_solver_assigns_5_13 :
  CNotation.field_type (COT_base (FET_alias "solver")) "assigns" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_solver_assigns_5_13 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver")) "assigns")) = base + 72.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_solver_orderpos_5_14 : forall base,
  field_address base (COT_base (FET_alias "solver")) "orderpos" = base + 76.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_solver_orderpos_5_14 :
  CNotation.field_type (COT_base (FET_alias "solver")) "orderpos" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_solver_orderpos_5_14 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver")) "orderpos")) = base + 76.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_solver_reasons_5_15 : forall base,
  field_address base (COT_base (FET_alias "solver")) "reasons" = base + 80.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_solver_reasons_5_15 :
  CNotation.field_type (COT_base (FET_alias "solver")) "reasons" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_solver_reasons_5_15 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver")) "reasons")) = base + 80.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_solver_levels_5_16 : forall base,
  field_address base (COT_base (FET_alias "solver")) "levels" = base + 84.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_solver_levels_5_16 :
  CNotation.field_type (COT_base (FET_alias "solver")) "levels" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_solver_levels_5_16 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver")) "levels")) = base + 84.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_solver_trail_5_17 : forall base,
  field_address base (COT_base (FET_alias "solver")) "trail" = base + 88.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_solver_trail_5_17 :
  CNotation.field_type (COT_base (FET_alias "solver")) "trail" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_solver_trail_5_17 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver")) "trail")) = base + 88.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_solver_binary_5_18 : forall base,
  field_address base (COT_base (FET_alias "solver")) "binary" = base + 92.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_solver_binary_5_18 :
  CNotation.field_type (COT_base (FET_alias "solver")) "binary" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_solver_binary_5_18 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver")) "binary")) = base + 92.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_solver_tags_5_19 : forall base,
  field_address base (COT_base (FET_alias "solver")) "tags" = base + 96.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_solver_tags_5_19 :
  CNotation.field_type (COT_base (FET_alias "solver")) "tags" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_solver_tags_5_19 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver")) "tags")) = base + 96.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_solver_tagged_5_20 : forall base,
  field_address base (COT_base (FET_alias "solver")) "tagged" = base + 100.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_solver_tagged_5_20 :
  CNotation.field_type (COT_base (FET_alias "solver")) "tagged" = COT_base (FET_struct "veci_t").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_solver_tagged_5_20 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver")) "tagged")) = base + 100.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_solver_stack_5_21 : forall base,
  field_address base (COT_base (FET_alias "solver")) "stack" = base + 112.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_solver_stack_5_21 :
  CNotation.field_type (COT_base (FET_alias "solver")) "stack" = COT_base (FET_struct "veci_t").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_solver_stack_5_21 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver")) "stack")) = base + 112.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_solver_order_5_22 : forall base,
  field_address base (COT_base (FET_alias "solver")) "order" = base + 124.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_solver_order_5_22 :
  CNotation.field_type (COT_base (FET_alias "solver")) "order" = COT_base (FET_struct "veci_t").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_solver_order_5_22 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver")) "order")) = base + 124.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_solver_trail_lim_5_23 : forall base,
  field_address base (COT_base (FET_alias "solver")) "trail_lim" = base + 136.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_solver_trail_lim_5_23 :
  CNotation.field_type (COT_base (FET_alias "solver")) "trail_lim" = COT_base (FET_struct "veci_t").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_solver_trail_lim_5_23 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver")) "trail_lim")) = base + 136.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_solver_model_5_24 : forall base,
  field_address base (COT_base (FET_alias "solver")) "model" = base + 148.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_solver_model_5_24 :
  CNotation.field_type (COT_base (FET_alias "solver")) "model" = COT_base (FET_struct "veci_t").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_solver_model_5_24 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver")) "model")) = base + 148.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_solver_root_level_5_25 : forall base,
  field_address base (COT_base (FET_alias "solver")) "root_level" = base + 160.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_solver_root_level_5_25 :
  CNotation.field_type (COT_base (FET_alias "solver")) "root_level" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_solver_root_level_5_25 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver")) "root_level")) = base + 160.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_solver_simpdb_assigns_5_26 : forall base,
  field_address base (COT_base (FET_alias "solver")) "simpdb_assigns" = base + 164.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_solver_simpdb_assigns_5_26 :
  CNotation.field_type (COT_base (FET_alias "solver")) "simpdb_assigns" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_solver_simpdb_assigns_5_26 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver")) "simpdb_assigns")) = base + 164.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_solver_simpdb_props_5_27 : forall base,
  field_address base (COT_base (FET_alias "solver")) "simpdb_props" = base + 168.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_solver_simpdb_props_5_27 :
  CNotation.field_type (COT_base (FET_alias "solver")) "simpdb_props" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_solver_simpdb_props_5_27 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver")) "simpdb_props")) = base + 168.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_solver_random_seed_5_28 : forall base,
  field_address base (COT_base (FET_alias "solver")) "random_seed" = base + 176.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_solver_random_seed_5_28 :
  CNotation.field_type (COT_base (FET_alias "solver")) "random_seed" = COT_base FET_double.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_solver_random_seed_5_28 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver")) "random_seed")) = base + 176.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_solver_progress_estimate_5_29 : forall base,
  field_address base (COT_base (FET_alias "solver")) "progress_estimate" = base + 184.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_solver_progress_estimate_5_29 :
  CNotation.field_type (COT_base (FET_alias "solver")) "progress_estimate" = COT_base FET_double.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_solver_progress_estimate_5_29 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver")) "progress_estimate")) = base + 184.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_solver_verbosity_5_30 : forall base,
  field_address base (COT_base (FET_alias "solver")) "verbosity" = base + 192.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_solver_verbosity_5_30 :
  CNotation.field_type (COT_base (FET_alias "solver")) "verbosity" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_solver_verbosity_5_30 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver")) "verbosity")) = base + 192.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_solver_stats_5_31 : forall base,
  field_address base (COT_base (FET_alias "solver")) "stats" = base + 200.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_solver_stats_5_31 :
  CNotation.field_type (COT_base (FET_alias "solver")) "stats" = COT_base (FET_struct "stats_t").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_solver_stats_5_31 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver")) "stats")) = base + 200.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_vecp_size_2_1 : forall base,
  field_address base (COT_base (FET_alias "vecp")) "size" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_vecp_size_2_1 :
  CNotation.field_type (COT_base (FET_alias "vecp")) "size" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_vecp_size_2_1 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "vecp")) "size")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_vecp_cap_2_2 : forall base,
  field_address base (COT_base (FET_alias "vecp")) "cap" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_vecp_cap_2_2 :
  CNotation.field_type (COT_base (FET_alias "vecp")) "cap" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_vecp_cap_2_2 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "vecp")) "cap")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_vecp_ptr_2_3 : forall base,
  field_address base (COT_base (FET_alias "vecp")) "ptr" = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_vecp_ptr_2_3 :
  CNotation.field_type (COT_base (FET_alias "vecp")) "ptr" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_vecp_ptr_2_3 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "vecp")) "ptr")) = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_veci_size_1_1 : forall base,
  field_address base (COT_base (FET_alias "veci")) "size" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_veci_size_1_1 :
  CNotation.field_type (COT_base (FET_alias "veci")) "size" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_veci_size_1_1 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "veci")) "size")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_veci_cap_1_2 : forall base,
  field_address base (COT_base (FET_alias "veci")) "cap" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_veci_cap_1_2 :
  CNotation.field_type (COT_base (FET_alias "veci")) "cap" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_veci_cap_1_2 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "veci")) "cap")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_veci_ptr_1_3 : forall base,
  field_address base (COT_base (FET_alias "veci")) "ptr" = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_veci_ptr_1_3 :
  CNotation.field_type (COT_base (FET_alias "veci")) "ptr" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_veci_ptr_1_3 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "veci")) "ptr")) = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_clause_t_size_learnt_1_1 : forall base,
  field_address base (COT_base (FET_alias "clause_t")) "size_learnt" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_clause_t_size_learnt_1_1 :
  CNotation.field_type (COT_base (FET_alias "clause_t")) "size_learnt" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_clause_t_size_learnt_1_1 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "clause_t")) "size_learnt")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_clause_t_lits_1_2 : forall base,
  field_address base (COT_base (FET_alias "clause_t")) "lits" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_clause_t_lits_1_2 :
  CNotation.field_type (COT_base (FET_alias "clause_t")) "lits" = COT_array (COT_base (FET_alias "lit")) 0.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_clause_t_lits_1_2 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "clause_t")) "lits")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_solver_t_size_2_1 : forall base,
  field_address base (COT_base (FET_alias "solver_t")) "size" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_solver_t_size_2_1 :
  CNotation.field_type (COT_base (FET_alias "solver_t")) "size" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_solver_t_size_2_1 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver_t")) "size")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_solver_t_cap_2_2 : forall base,
  field_address base (COT_base (FET_alias "solver_t")) "cap" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_solver_t_cap_2_2 :
  CNotation.field_type (COT_base (FET_alias "solver_t")) "cap" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_solver_t_cap_2_2 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver_t")) "cap")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_solver_t_qhead_2_3 : forall base,
  field_address base (COT_base (FET_alias "solver_t")) "qhead" = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_solver_t_qhead_2_3 :
  CNotation.field_type (COT_base (FET_alias "solver_t")) "qhead" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_solver_t_qhead_2_3 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver_t")) "qhead")) = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_solver_t_qtail_2_4 : forall base,
  field_address base (COT_base (FET_alias "solver_t")) "qtail" = base + 12.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_solver_t_qtail_2_4 :
  CNotation.field_type (COT_base (FET_alias "solver_t")) "qtail" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_solver_t_qtail_2_4 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver_t")) "qtail")) = base + 12.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_solver_t_clauses_2_5 : forall base,
  field_address base (COT_base (FET_alias "solver_t")) "clauses" = base + 16.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_solver_t_clauses_2_5 :
  CNotation.field_type (COT_base (FET_alias "solver_t")) "clauses" = COT_base (FET_struct "vecp_t").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_solver_t_clauses_2_5 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver_t")) "clauses")) = base + 16.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_solver_t_learnts_2_6 : forall base,
  field_address base (COT_base (FET_alias "solver_t")) "learnts" = base + 28.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_solver_t_learnts_2_6 :
  CNotation.field_type (COT_base (FET_alias "solver_t")) "learnts" = COT_base (FET_struct "vecp_t").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_solver_t_learnts_2_6 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver_t")) "learnts")) = base + 28.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_solver_t_var_inc_2_7 : forall base,
  field_address base (COT_base (FET_alias "solver_t")) "var_inc" = base + 40.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_solver_t_var_inc_2_7 :
  CNotation.field_type (COT_base (FET_alias "solver_t")) "var_inc" = COT_base FET_double.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_solver_t_var_inc_2_7 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver_t")) "var_inc")) = base + 40.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_solver_t_var_decay_2_8 : forall base,
  field_address base (COT_base (FET_alias "solver_t")) "var_decay" = base + 48.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_solver_t_var_decay_2_8 :
  CNotation.field_type (COT_base (FET_alias "solver_t")) "var_decay" = COT_base FET_double.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_solver_t_var_decay_2_8 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver_t")) "var_decay")) = base + 48.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_solver_t_cla_inc_2_9 : forall base,
  field_address base (COT_base (FET_alias "solver_t")) "cla_inc" = base + 56.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_solver_t_cla_inc_2_9 :
  CNotation.field_type (COT_base (FET_alias "solver_t")) "cla_inc" = COT_base FET_float.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_solver_t_cla_inc_2_9 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver_t")) "cla_inc")) = base + 56.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_solver_t_cla_decay_2_10 : forall base,
  field_address base (COT_base (FET_alias "solver_t")) "cla_decay" = base + 60.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_solver_t_cla_decay_2_10 :
  CNotation.field_type (COT_base (FET_alias "solver_t")) "cla_decay" = COT_base FET_float.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_solver_t_cla_decay_2_10 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver_t")) "cla_decay")) = base + 60.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_solver_t_wlists_2_11 : forall base,
  field_address base (COT_base (FET_alias "solver_t")) "wlists" = base + 64.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_solver_t_wlists_2_11 :
  CNotation.field_type (COT_base (FET_alias "solver_t")) "wlists" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_solver_t_wlists_2_11 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver_t")) "wlists")) = base + 64.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_solver_t_activity_2_12 : forall base,
  field_address base (COT_base (FET_alias "solver_t")) "activity" = base + 68.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_solver_t_activity_2_12 :
  CNotation.field_type (COT_base (FET_alias "solver_t")) "activity" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_solver_t_activity_2_12 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver_t")) "activity")) = base + 68.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_solver_t_assigns_2_13 : forall base,
  field_address base (COT_base (FET_alias "solver_t")) "assigns" = base + 72.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_solver_t_assigns_2_13 :
  CNotation.field_type (COT_base (FET_alias "solver_t")) "assigns" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_solver_t_assigns_2_13 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver_t")) "assigns")) = base + 72.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_solver_t_orderpos_2_14 : forall base,
  field_address base (COT_base (FET_alias "solver_t")) "orderpos" = base + 76.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_solver_t_orderpos_2_14 :
  CNotation.field_type (COT_base (FET_alias "solver_t")) "orderpos" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_solver_t_orderpos_2_14 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver_t")) "orderpos")) = base + 76.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_solver_t_reasons_2_15 : forall base,
  field_address base (COT_base (FET_alias "solver_t")) "reasons" = base + 80.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_solver_t_reasons_2_15 :
  CNotation.field_type (COT_base (FET_alias "solver_t")) "reasons" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_solver_t_reasons_2_15 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver_t")) "reasons")) = base + 80.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_solver_t_levels_2_16 : forall base,
  field_address base (COT_base (FET_alias "solver_t")) "levels" = base + 84.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_solver_t_levels_2_16 :
  CNotation.field_type (COT_base (FET_alias "solver_t")) "levels" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_solver_t_levels_2_16 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver_t")) "levels")) = base + 84.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_solver_t_trail_2_17 : forall base,
  field_address base (COT_base (FET_alias "solver_t")) "trail" = base + 88.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_solver_t_trail_2_17 :
  CNotation.field_type (COT_base (FET_alias "solver_t")) "trail" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_solver_t_trail_2_17 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver_t")) "trail")) = base + 88.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_solver_t_binary_2_18 : forall base,
  field_address base (COT_base (FET_alias "solver_t")) "binary" = base + 92.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_solver_t_binary_2_18 :
  CNotation.field_type (COT_base (FET_alias "solver_t")) "binary" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_solver_t_binary_2_18 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver_t")) "binary")) = base + 92.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_solver_t_tags_2_19 : forall base,
  field_address base (COT_base (FET_alias "solver_t")) "tags" = base + 96.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_solver_t_tags_2_19 :
  CNotation.field_type (COT_base (FET_alias "solver_t")) "tags" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_solver_t_tags_2_19 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver_t")) "tags")) = base + 96.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_solver_t_tagged_2_20 : forall base,
  field_address base (COT_base (FET_alias "solver_t")) "tagged" = base + 100.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_solver_t_tagged_2_20 :
  CNotation.field_type (COT_base (FET_alias "solver_t")) "tagged" = COT_base (FET_struct "veci_t").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_solver_t_tagged_2_20 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver_t")) "tagged")) = base + 100.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_solver_t_stack_2_21 : forall base,
  field_address base (COT_base (FET_alias "solver_t")) "stack" = base + 112.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_solver_t_stack_2_21 :
  CNotation.field_type (COT_base (FET_alias "solver_t")) "stack" = COT_base (FET_struct "veci_t").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_solver_t_stack_2_21 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver_t")) "stack")) = base + 112.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_solver_t_order_2_22 : forall base,
  field_address base (COT_base (FET_alias "solver_t")) "order" = base + 124.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_solver_t_order_2_22 :
  CNotation.field_type (COT_base (FET_alias "solver_t")) "order" = COT_base (FET_struct "veci_t").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_solver_t_order_2_22 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver_t")) "order")) = base + 124.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_solver_t_trail_lim_2_23 : forall base,
  field_address base (COT_base (FET_alias "solver_t")) "trail_lim" = base + 136.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_solver_t_trail_lim_2_23 :
  CNotation.field_type (COT_base (FET_alias "solver_t")) "trail_lim" = COT_base (FET_struct "veci_t").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_solver_t_trail_lim_2_23 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver_t")) "trail_lim")) = base + 136.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_solver_t_model_2_24 : forall base,
  field_address base (COT_base (FET_alias "solver_t")) "model" = base + 148.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_solver_t_model_2_24 :
  CNotation.field_type (COT_base (FET_alias "solver_t")) "model" = COT_base (FET_struct "veci_t").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_solver_t_model_2_24 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver_t")) "model")) = base + 148.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_solver_t_root_level_2_25 : forall base,
  field_address base (COT_base (FET_alias "solver_t")) "root_level" = base + 160.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_solver_t_root_level_2_25 :
  CNotation.field_type (COT_base (FET_alias "solver_t")) "root_level" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_solver_t_root_level_2_25 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver_t")) "root_level")) = base + 160.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_solver_t_simpdb_assigns_2_26 : forall base,
  field_address base (COT_base (FET_alias "solver_t")) "simpdb_assigns" = base + 164.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_solver_t_simpdb_assigns_2_26 :
  CNotation.field_type (COT_base (FET_alias "solver_t")) "simpdb_assigns" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_solver_t_simpdb_assigns_2_26 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver_t")) "simpdb_assigns")) = base + 164.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_solver_t_simpdb_props_2_27 : forall base,
  field_address base (COT_base (FET_alias "solver_t")) "simpdb_props" = base + 168.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_solver_t_simpdb_props_2_27 :
  CNotation.field_type (COT_base (FET_alias "solver_t")) "simpdb_props" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_solver_t_simpdb_props_2_27 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver_t")) "simpdb_props")) = base + 168.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_solver_t_random_seed_2_28 : forall base,
  field_address base (COT_base (FET_alias "solver_t")) "random_seed" = base + 176.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_solver_t_random_seed_2_28 :
  CNotation.field_type (COT_base (FET_alias "solver_t")) "random_seed" = COT_base FET_double.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_solver_t_random_seed_2_28 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver_t")) "random_seed")) = base + 176.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_solver_t_progress_estimate_2_29 : forall base,
  field_address base (COT_base (FET_alias "solver_t")) "progress_estimate" = base + 184.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_solver_t_progress_estimate_2_29 :
  CNotation.field_type (COT_base (FET_alias "solver_t")) "progress_estimate" = COT_base FET_double.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_solver_t_progress_estimate_2_29 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver_t")) "progress_estimate")) = base + 184.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_solver_t_verbosity_2_30 : forall base,
  field_address base (COT_base (FET_alias "solver_t")) "verbosity" = base + 192.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_solver_t_verbosity_2_30 :
  CNotation.field_type (COT_base (FET_alias "solver_t")) "verbosity" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_solver_t_verbosity_2_30 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver_t")) "verbosity")) = base + 192.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_solver_t_stats_2_31 : forall base,
  field_address base (COT_base (FET_alias "solver_t")) "stats" = base + 200.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_solver_t_stats_2_31 :
  CNotation.field_type (COT_base (FET_alias "solver_t")) "stats" = COT_base (FET_struct "stats_t").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_solver_t_stats_2_31 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solver_t")) "stats")) = base + 200.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_stats_t_starts_1_1 : forall base,
  field_address base (COT_base (FET_alias "stats_t")) "starts" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_stats_t_starts_1_1 :
  CNotation.field_type (COT_base (FET_alias "stats_t")) "starts" = COT_base (FET_alias "uint64").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_stats_t_starts_1_1 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "stats_t")) "starts")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_stats_t_decisions_1_2 : forall base,
  field_address base (COT_base (FET_alias "stats_t")) "decisions" = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_stats_t_decisions_1_2 :
  CNotation.field_type (COT_base (FET_alias "stats_t")) "decisions" = COT_base (FET_alias "uint64").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_stats_t_decisions_1_2 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "stats_t")) "decisions")) = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_stats_t_propagations_1_3 : forall base,
  field_address base (COT_base (FET_alias "stats_t")) "propagations" = base + 16.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_stats_t_propagations_1_3 :
  CNotation.field_type (COT_base (FET_alias "stats_t")) "propagations" = COT_base (FET_alias "uint64").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_stats_t_propagations_1_3 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "stats_t")) "propagations")) = base + 16.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_stats_t_inspects_1_4 : forall base,
  field_address base (COT_base (FET_alias "stats_t")) "inspects" = base + 24.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_stats_t_inspects_1_4 :
  CNotation.field_type (COT_base (FET_alias "stats_t")) "inspects" = COT_base (FET_alias "uint64").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_stats_t_inspects_1_4 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "stats_t")) "inspects")) = base + 24.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_stats_t_conflicts_1_5 : forall base,
  field_address base (COT_base (FET_alias "stats_t")) "conflicts" = base + 32.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_stats_t_conflicts_1_5 :
  CNotation.field_type (COT_base (FET_alias "stats_t")) "conflicts" = COT_base (FET_alias "uint64").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_stats_t_conflicts_1_5 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "stats_t")) "conflicts")) = base + 32.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_stats_t_clauses_1_6 : forall base,
  field_address base (COT_base (FET_alias "stats_t")) "clauses" = base + 40.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_stats_t_clauses_1_6 :
  CNotation.field_type (COT_base (FET_alias "stats_t")) "clauses" = COT_base (FET_alias "uint64").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_stats_t_clauses_1_6 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "stats_t")) "clauses")) = base + 40.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_stats_t_clauses_literals_1_7 : forall base,
  field_address base (COT_base (FET_alias "stats_t")) "clauses_literals" = base + 48.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_stats_t_clauses_literals_1_7 :
  CNotation.field_type (COT_base (FET_alias "stats_t")) "clauses_literals" = COT_base (FET_alias "uint64").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_stats_t_clauses_literals_1_7 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "stats_t")) "clauses_literals")) = base + 48.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_stats_t_learnts_1_8 : forall base,
  field_address base (COT_base (FET_alias "stats_t")) "learnts" = base + 56.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_stats_t_learnts_1_8 :
  CNotation.field_type (COT_base (FET_alias "stats_t")) "learnts" = COT_base (FET_alias "uint64").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_stats_t_learnts_1_8 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "stats_t")) "learnts")) = base + 56.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_stats_t_learnts_literals_1_9 : forall base,
  field_address base (COT_base (FET_alias "stats_t")) "learnts_literals" = base + 64.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_stats_t_learnts_literals_1_9 :
  CNotation.field_type (COT_base (FET_alias "stats_t")) "learnts_literals" = COT_base (FET_alias "uint64").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_stats_t_learnts_literals_1_9 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "stats_t")) "learnts_literals")) = base + 64.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_stats_t_max_literals_1_10 : forall base,
  field_address base (COT_base (FET_alias "stats_t")) "max_literals" = base + 72.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_stats_t_max_literals_1_10 :
  CNotation.field_type (COT_base (FET_alias "stats_t")) "max_literals" = COT_base (FET_alias "uint64").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_stats_t_max_literals_1_10 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "stats_t")) "max_literals")) = base + 72.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_stats_t_tot_literals_1_11 : forall base,
  field_address base (COT_base (FET_alias "stats_t")) "tot_literals" = base + 80.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_stats_t_tot_literals_1_11 :
  CNotation.field_type (COT_base (FET_alias "stats_t")) "tot_literals" = COT_base (FET_alias "uint64").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_stats_t_tot_literals_1_11 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "stats_t")) "tot_literals")) = base + 80.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_vecp_t_size_2_1 : forall base,
  field_address base (COT_base (FET_alias "vecp_t")) "size" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_vecp_t_size_2_1 :
  CNotation.field_type (COT_base (FET_alias "vecp_t")) "size" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_vecp_t_size_2_1 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "vecp_t")) "size")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_vecp_t_cap_2_2 : forall base,
  field_address base (COT_base (FET_alias "vecp_t")) "cap" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_vecp_t_cap_2_2 :
  CNotation.field_type (COT_base (FET_alias "vecp_t")) "cap" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_vecp_t_cap_2_2 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "vecp_t")) "cap")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_vecp_t_ptr_2_3 : forall base,
  field_address base (COT_base (FET_alias "vecp_t")) "ptr" = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_vecp_t_ptr_2_3 :
  CNotation.field_type (COT_base (FET_alias "vecp_t")) "ptr" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_vecp_t_ptr_2_3 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "vecp_t")) "ptr")) = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_veci_t_size_1_1 : forall base,
  field_address base (COT_base (FET_alias "veci_t")) "size" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_veci_t_size_1_1 :
  CNotation.field_type (COT_base (FET_alias "veci_t")) "size" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_veci_t_size_1_1 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "veci_t")) "size")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_veci_t_cap_1_2 : forall base,
  field_address base (COT_base (FET_alias "veci_t")) "cap" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_veci_t_cap_1_2 :
  CNotation.field_type (COT_base (FET_alias "veci_t")) "cap" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_veci_t_cap_1_2 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "veci_t")) "cap")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_veci_t_ptr_1_3 : forall base,
  field_address base (COT_base (FET_alias "veci_t")) "ptr" = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_veci_t_ptr_1_3 :
  CNotation.field_type (COT_base (FET_alias "veci_t")) "ptr" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_veci_t_ptr_1_3 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "veci_t")) "ptr")) = base + 8.
Proof. intros; reflexivity. Qed.

End ProgramLayoutFacts.

Class RecordLayoutclause_t `{CEnv} {arch : PointerModel} : Prop := {
  RecordLayoutclause_t_sizeof : sizeof_front_end_type_opt (FET_struct "clause_t") = Some 4;
  RecordLayoutclause_t_type_size_learnt : field_type_opt (COT_base (FET_struct "clause_t")) "size_learnt" = Some (COT_base FET_int);
  RecordLayoutclause_t_address_size_learnt : forall x, field_address_opt x (COT_base (FET_struct "clause_t")) "size_learnt" = Some (x + 0);
  RecordLayoutclause_t_type_lits : field_type_opt (COT_base (FET_struct "clause_t")) "lits" = Some (COT_array (COT_base (FET_alias "lit")) 0);
  RecordLayoutclause_t_address_lits : forall x, field_address_opt x (COT_base (FET_struct "clause_t")) "lits" = Some (x + 4)
}.

Section RecordLayoutclause_tFacts.
Context {recordCEnv : CEnv} {arch : PointerModel} {recordLayout : @RecordLayoutclause_t recordCEnv arch}.
Lemma record_eval_addr_expr_struct_clause_t_size_learnt (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "clause_t")) "size_learnt")) = x + 0.
Proof.
  change (field_address x (COT_base (FET_struct "clause_t")) "size_learnt" = x + 0).
  unfold field_address. rewrite (@RecordLayoutclause_t_address_size_learnt recordCEnv arch recordLayout x). reflexivity.
Qed.

Lemma record_eval_addr_expr_struct_clause_t_lits (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "clause_t")) "lits")) = x + 4.
Proof.
  change (field_address x (COT_base (FET_struct "clause_t")) "lits" = x + 4).
  unfold field_address. rewrite (@RecordLayoutclause_t_address_lits recordCEnv arch recordLayout x). reflexivity.
Qed.

End RecordLayoutclause_tFacts.

#[export] Instance program_RecordLayoutclause_t : @RecordLayoutclause_t ProgramCEnv ProgramArch.pointer_model.
Proof. constructor; try (intros; reflexivity); typeclasses eauto. Qed.

#[export] Instance program_RecordLayoutvecp_t : @RecordLayoutvecp_t ProgramCEnv ProgramArch.pointer_model.
Proof. constructor; try (intros; reflexivity); typeclasses eauto. Qed.

#[export] Instance program_RecordLayoutveci_t : @RecordLayoutveci_t ProgramCEnv ProgramArch.pointer_model.
Proof. constructor; try (intros; reflexivity); typeclasses eauto. Qed.

#[export] Instance program_RecordLayoutstats_t : @RecordLayoutstats_t ProgramCEnv ProgramArch.pointer_model.
Proof. constructor; try (intros; reflexivity); typeclasses eauto. Qed.

#[export] Instance program_RecordLayoutsolver_t : @RecordLayoutsolver_t ProgramCEnv ProgramArch.pointer_model.
Proof. constructor; try (intros; reflexivity); typeclasses eauto. Defined.


Module RecordPredicates (Rules : CStoreRulesSig ProgramArch ProgramEndian).
Import Rules.
Module RecordArrays.
  Include ArrayLibSig ProgramArch ProgramEndian Rules Rules Rules.
End RecordArrays.
Import RecordArrays.
Module Export HeaderPredicates0 := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program.RecordPredicates(Rules).
Module Export HeaderPredicates1 := SimpleC.EE.Applications_human.minisat.solver_qcp_h_program.RecordPredicates(Rules).
End RecordPredicates.
