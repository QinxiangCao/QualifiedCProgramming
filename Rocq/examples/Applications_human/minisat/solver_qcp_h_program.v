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
Module ProgramArch := Arch32.
#[local] Existing Instance ProgramArch.pointer_model.
Module ProgramEndian := BigEndian.

Module ProgramLayoutFragment <: CTypeLayoutFragmentSig.
  Definition sizeof_struct_type (name : string) : option Z :=
    if String.eqb name "solver_t" then Some 288
    else if String.eqb name "stats_t" then Some 88
    else if String.eqb name "vecp_t" then Some 12
    else if String.eqb name "veci_t" then Some 12
    else None.

  Definition sizeof_union_type (name : string) : option Z :=
    None.

  Definition sizeof_enum_type (name : string) : option Z :=
    None.

  Definition sizeof_alias_type (name : string) : option Z :=
    if String.eqb name "stats" then Some 88
    else if String.eqb name "solver" then Some 288
    else if String.eqb name "uint64" then Some 8
    else if String.eqb name "lbool" then Some 1
    else if String.eqb name "lit" then Some 4
    else if String.eqb name "bool" then Some 4
    else if String.eqb name "vecp" then Some 12
    else if String.eqb name "veci" then Some 12
    else if String.eqb name "solver_t" then Some 288
    else if String.eqb name "stats_t" then Some 88
    else if String.eqb name "vecp_t" then Some 12
    else if String.eqb name "veci_t" then Some 12
    else None.

  Definition field_type (record_type : c_object_type) (field : string) : option c_object_type :=
    match record_type with
    | COT_base (FET_struct record) =>
        if andb (String.eqb record "solver_t") (String.eqb field "size") then Some (COT_base FET_int)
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
        if andb (String.eqb record "stats") (String.eqb field "starts") then Some (COT_base (FET_alias "uint64"))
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
        if andb (String.eqb record "solver_t") (String.eqb field "size") then Some 0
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
        if andb (String.eqb record "stats") (String.eqb field "starts") then Some 0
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

#[export] Instance program_RecordLayoutvecp_t : @RecordLayoutvecp_t ProgramCEnv ProgramArch.pointer_model.
Proof. constructor; try (intros; reflexivity); typeclasses eauto. Qed.

#[export] Instance program_RecordLayoutveci_t : @RecordLayoutveci_t ProgramCEnv ProgramArch.pointer_model.
Proof. constructor; try (intros; reflexivity); typeclasses eauto. Qed.

Class RecordLayoutstats_t `{CEnv} {arch : PointerModel} : Prop := {
  RecordLayoutstats_t_sizeof : sizeof_front_end_type_opt (FET_struct "stats_t") = Some 88;
  RecordLayoutstats_t_type_starts : field_type_opt (COT_base (FET_struct "stats_t")) "starts" = Some (COT_base (FET_alias "uint64"));
  RecordLayoutstats_t_address_starts : forall x, field_address_opt x (COT_base (FET_struct "stats_t")) "starts" = Some (x + 0);
  RecordLayoutstats_t_type_decisions : field_type_opt (COT_base (FET_struct "stats_t")) "decisions" = Some (COT_base (FET_alias "uint64"));
  RecordLayoutstats_t_address_decisions : forall x, field_address_opt x (COT_base (FET_struct "stats_t")) "decisions" = Some (x + 8);
  RecordLayoutstats_t_type_propagations : field_type_opt (COT_base (FET_struct "stats_t")) "propagations" = Some (COT_base (FET_alias "uint64"));
  RecordLayoutstats_t_address_propagations : forall x, field_address_opt x (COT_base (FET_struct "stats_t")) "propagations" = Some (x + 16);
  RecordLayoutstats_t_type_inspects : field_type_opt (COT_base (FET_struct "stats_t")) "inspects" = Some (COT_base (FET_alias "uint64"));
  RecordLayoutstats_t_address_inspects : forall x, field_address_opt x (COT_base (FET_struct "stats_t")) "inspects" = Some (x + 24);
  RecordLayoutstats_t_type_conflicts : field_type_opt (COT_base (FET_struct "stats_t")) "conflicts" = Some (COT_base (FET_alias "uint64"));
  RecordLayoutstats_t_address_conflicts : forall x, field_address_opt x (COT_base (FET_struct "stats_t")) "conflicts" = Some (x + 32);
  RecordLayoutstats_t_type_clauses : field_type_opt (COT_base (FET_struct "stats_t")) "clauses" = Some (COT_base (FET_alias "uint64"));
  RecordLayoutstats_t_address_clauses : forall x, field_address_opt x (COT_base (FET_struct "stats_t")) "clauses" = Some (x + 40);
  RecordLayoutstats_t_type_clauses_literals : field_type_opt (COT_base (FET_struct "stats_t")) "clauses_literals" = Some (COT_base (FET_alias "uint64"));
  RecordLayoutstats_t_address_clauses_literals : forall x, field_address_opt x (COT_base (FET_struct "stats_t")) "clauses_literals" = Some (x + 48);
  RecordLayoutstats_t_type_learnts : field_type_opt (COT_base (FET_struct "stats_t")) "learnts" = Some (COT_base (FET_alias "uint64"));
  RecordLayoutstats_t_address_learnts : forall x, field_address_opt x (COT_base (FET_struct "stats_t")) "learnts" = Some (x + 56);
  RecordLayoutstats_t_type_learnts_literals : field_type_opt (COT_base (FET_struct "stats_t")) "learnts_literals" = Some (COT_base (FET_alias "uint64"));
  RecordLayoutstats_t_address_learnts_literals : forall x, field_address_opt x (COT_base (FET_struct "stats_t")) "learnts_literals" = Some (x + 64);
  RecordLayoutstats_t_type_max_literals : field_type_opt (COT_base (FET_struct "stats_t")) "max_literals" = Some (COT_base (FET_alias "uint64"));
  RecordLayoutstats_t_address_max_literals : forall x, field_address_opt x (COT_base (FET_struct "stats_t")) "max_literals" = Some (x + 72);
  RecordLayoutstats_t_type_tot_literals : field_type_opt (COT_base (FET_struct "stats_t")) "tot_literals" = Some (COT_base (FET_alias "uint64"));
  RecordLayoutstats_t_address_tot_literals : forall x, field_address_opt x (COT_base (FET_struct "stats_t")) "tot_literals" = Some (x + 80)
}.

Section RecordLayoutstats_tFacts.
Context {recordCEnv : CEnv} {arch : PointerModel} {recordLayout : @RecordLayoutstats_t recordCEnv arch}.
Lemma record_eval_addr_expr_struct_stats_t_starts (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "stats_t")) "starts")) = x + 0.
Proof.
  change (field_address x (COT_base (FET_struct "stats_t")) "starts" = x + 0).
  unfold field_address. rewrite (@RecordLayoutstats_t_address_starts recordCEnv arch recordLayout x). reflexivity.
Qed.

Lemma record_eval_addr_expr_struct_stats_t_decisions (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "stats_t")) "decisions")) = x + 8.
Proof.
  change (field_address x (COT_base (FET_struct "stats_t")) "decisions" = x + 8).
  unfold field_address. rewrite (@RecordLayoutstats_t_address_decisions recordCEnv arch recordLayout x). reflexivity.
Qed.

Lemma record_eval_addr_expr_struct_stats_t_propagations (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "stats_t")) "propagations")) = x + 16.
Proof.
  change (field_address x (COT_base (FET_struct "stats_t")) "propagations" = x + 16).
  unfold field_address. rewrite (@RecordLayoutstats_t_address_propagations recordCEnv arch recordLayout x). reflexivity.
Qed.

Lemma record_eval_addr_expr_struct_stats_t_inspects (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "stats_t")) "inspects")) = x + 24.
Proof.
  change (field_address x (COT_base (FET_struct "stats_t")) "inspects" = x + 24).
  unfold field_address. rewrite (@RecordLayoutstats_t_address_inspects recordCEnv arch recordLayout x). reflexivity.
Qed.

Lemma record_eval_addr_expr_struct_stats_t_conflicts (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "stats_t")) "conflicts")) = x + 32.
Proof.
  change (field_address x (COT_base (FET_struct "stats_t")) "conflicts" = x + 32).
  unfold field_address. rewrite (@RecordLayoutstats_t_address_conflicts recordCEnv arch recordLayout x). reflexivity.
Qed.

Lemma record_eval_addr_expr_struct_stats_t_clauses (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "stats_t")) "clauses")) = x + 40.
Proof.
  change (field_address x (COT_base (FET_struct "stats_t")) "clauses" = x + 40).
  unfold field_address. rewrite (@RecordLayoutstats_t_address_clauses recordCEnv arch recordLayout x). reflexivity.
Qed.

Lemma record_eval_addr_expr_struct_stats_t_clauses_literals (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "stats_t")) "clauses_literals")) = x + 48.
Proof.
  change (field_address x (COT_base (FET_struct "stats_t")) "clauses_literals" = x + 48).
  unfold field_address. rewrite (@RecordLayoutstats_t_address_clauses_literals recordCEnv arch recordLayout x). reflexivity.
Qed.

Lemma record_eval_addr_expr_struct_stats_t_learnts (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "stats_t")) "learnts")) = x + 56.
Proof.
  change (field_address x (COT_base (FET_struct "stats_t")) "learnts" = x + 56).
  unfold field_address. rewrite (@RecordLayoutstats_t_address_learnts recordCEnv arch recordLayout x). reflexivity.
Qed.

Lemma record_eval_addr_expr_struct_stats_t_learnts_literals (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "stats_t")) "learnts_literals")) = x + 64.
Proof.
  change (field_address x (COT_base (FET_struct "stats_t")) "learnts_literals" = x + 64).
  unfold field_address. rewrite (@RecordLayoutstats_t_address_learnts_literals recordCEnv arch recordLayout x). reflexivity.
Qed.

Lemma record_eval_addr_expr_struct_stats_t_max_literals (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "stats_t")) "max_literals")) = x + 72.
Proof.
  change (field_address x (COT_base (FET_struct "stats_t")) "max_literals" = x + 72).
  unfold field_address. rewrite (@RecordLayoutstats_t_address_max_literals recordCEnv arch recordLayout x). reflexivity.
Qed.

Lemma record_eval_addr_expr_struct_stats_t_tot_literals (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "stats_t")) "tot_literals")) = x + 80.
Proof.
  change (field_address x (COT_base (FET_struct "stats_t")) "tot_literals" = x + 80).
  unfold field_address. rewrite (@RecordLayoutstats_t_address_tot_literals recordCEnv arch recordLayout x). reflexivity.
Qed.

End RecordLayoutstats_tFacts.

Record Recordstats_t : Type := make_record_stats_t {
  stats_t_starts : Z;
  stats_t_decisions : Z;
  stats_t_propagations : Z;
  stats_t_inspects : Z;
  stats_t_conflicts : Z;
  stats_t_clauses : Z;
  stats_t_clauses_literals : Z;
  stats_t_learnts : Z;
  stats_t_learnts_literals : Z;
  stats_t_max_literals : Z;
  stats_t_tot_literals : Z
}.

Definition zero_record_stats_t : Recordstats_t :=
  make_record_stats_t 0 0 0 0 0 0 0 0 0 0 0.

#[export] Instance program_RecordLayoutstats_t : @RecordLayoutstats_t ProgramCEnv ProgramArch.pointer_model.
Proof. constructor; try (intros; reflexivity); typeclasses eauto. Qed.

Class RecordLayoutsolver_t `{CEnv} {arch : PointerModel} : Prop := {
  RecordLayoutsolver_t_sizeof : sizeof_front_end_type_opt (FET_struct "solver_t") = Some 288;
  RecordLayoutsolver_t_type_size : field_type_opt (COT_base (FET_struct "solver_t")) "size" = Some (COT_base FET_int);
  RecordLayoutsolver_t_address_size : forall x, field_address_opt x (COT_base (FET_struct "solver_t")) "size" = Some (x + 0);
  RecordLayoutsolver_t_type_cap : field_type_opt (COT_base (FET_struct "solver_t")) "cap" = Some (COT_base FET_int);
  RecordLayoutsolver_t_address_cap : forall x, field_address_opt x (COT_base (FET_struct "solver_t")) "cap" = Some (x + 4);
  RecordLayoutsolver_t_type_qhead : field_type_opt (COT_base (FET_struct "solver_t")) "qhead" = Some (COT_base FET_int);
  RecordLayoutsolver_t_address_qhead : forall x, field_address_opt x (COT_base (FET_struct "solver_t")) "qhead" = Some (x + 8);
  RecordLayoutsolver_t_type_qtail : field_type_opt (COT_base (FET_struct "solver_t")) "qtail" = Some (COT_base FET_int);
  RecordLayoutsolver_t_address_qtail : forall x, field_address_opt x (COT_base (FET_struct "solver_t")) "qtail" = Some (x + 12);
  RecordLayoutsolver_t_type_clauses : field_type_opt (COT_base (FET_struct "solver_t")) "clauses" = Some (COT_base (FET_struct "vecp_t"));
  RecordLayoutsolver_t_address_clauses : forall x, field_address_opt x (COT_base (FET_struct "solver_t")) "clauses" = Some (x + 16);
  RecordLayoutsolver_t_type_learnts : field_type_opt (COT_base (FET_struct "solver_t")) "learnts" = Some (COT_base (FET_struct "vecp_t"));
  RecordLayoutsolver_t_address_learnts : forall x, field_address_opt x (COT_base (FET_struct "solver_t")) "learnts" = Some (x + 28);
  RecordLayoutsolver_t_type_var_inc : field_type_opt (COT_base (FET_struct "solver_t")) "var_inc" = Some (COT_base FET_double);
  RecordLayoutsolver_t_address_var_inc : forall x, field_address_opt x (COT_base (FET_struct "solver_t")) "var_inc" = Some (x + 40);
  RecordLayoutsolver_t_type_var_decay : field_type_opt (COT_base (FET_struct "solver_t")) "var_decay" = Some (COT_base FET_double);
  RecordLayoutsolver_t_address_var_decay : forall x, field_address_opt x (COT_base (FET_struct "solver_t")) "var_decay" = Some (x + 48);
  RecordLayoutsolver_t_type_cla_inc : field_type_opt (COT_base (FET_struct "solver_t")) "cla_inc" = Some (COT_base FET_float);
  RecordLayoutsolver_t_address_cla_inc : forall x, field_address_opt x (COT_base (FET_struct "solver_t")) "cla_inc" = Some (x + 56);
  RecordLayoutsolver_t_type_cla_decay : field_type_opt (COT_base (FET_struct "solver_t")) "cla_decay" = Some (COT_base FET_float);
  RecordLayoutsolver_t_address_cla_decay : forall x, field_address_opt x (COT_base (FET_struct "solver_t")) "cla_decay" = Some (x + 60);
  RecordLayoutsolver_t_type_wlists : field_type_opt (COT_base (FET_struct "solver_t")) "wlists" = Some (COT_base FET_ptr);
  RecordLayoutsolver_t_address_wlists : forall x, field_address_opt x (COT_base (FET_struct "solver_t")) "wlists" = Some (x + 64);
  RecordLayoutsolver_t_type_activity : field_type_opt (COT_base (FET_struct "solver_t")) "activity" = Some (COT_base FET_ptr);
  RecordLayoutsolver_t_address_activity : forall x, field_address_opt x (COT_base (FET_struct "solver_t")) "activity" = Some (x + 68);
  RecordLayoutsolver_t_type_assigns : field_type_opt (COT_base (FET_struct "solver_t")) "assigns" = Some (COT_base FET_ptr);
  RecordLayoutsolver_t_address_assigns : forall x, field_address_opt x (COT_base (FET_struct "solver_t")) "assigns" = Some (x + 72);
  RecordLayoutsolver_t_type_orderpos : field_type_opt (COT_base (FET_struct "solver_t")) "orderpos" = Some (COT_base FET_ptr);
  RecordLayoutsolver_t_address_orderpos : forall x, field_address_opt x (COT_base (FET_struct "solver_t")) "orderpos" = Some (x + 76);
  RecordLayoutsolver_t_type_reasons : field_type_opt (COT_base (FET_struct "solver_t")) "reasons" = Some (COT_base FET_ptr);
  RecordLayoutsolver_t_address_reasons : forall x, field_address_opt x (COT_base (FET_struct "solver_t")) "reasons" = Some (x + 80);
  RecordLayoutsolver_t_type_levels : field_type_opt (COT_base (FET_struct "solver_t")) "levels" = Some (COT_base FET_ptr);
  RecordLayoutsolver_t_address_levels : forall x, field_address_opt x (COT_base (FET_struct "solver_t")) "levels" = Some (x + 84);
  RecordLayoutsolver_t_type_trail : field_type_opt (COT_base (FET_struct "solver_t")) "trail" = Some (COT_base FET_ptr);
  RecordLayoutsolver_t_address_trail : forall x, field_address_opt x (COT_base (FET_struct "solver_t")) "trail" = Some (x + 88);
  RecordLayoutsolver_t_type_binary : field_type_opt (COT_base (FET_struct "solver_t")) "binary" = Some (COT_base FET_ptr);
  RecordLayoutsolver_t_address_binary : forall x, field_address_opt x (COT_base (FET_struct "solver_t")) "binary" = Some (x + 92);
  RecordLayoutsolver_t_type_tags : field_type_opt (COT_base (FET_struct "solver_t")) "tags" = Some (COT_base FET_ptr);
  RecordLayoutsolver_t_address_tags : forall x, field_address_opt x (COT_base (FET_struct "solver_t")) "tags" = Some (x + 96);
  RecordLayoutsolver_t_type_tagged : field_type_opt (COT_base (FET_struct "solver_t")) "tagged" = Some (COT_base (FET_struct "veci_t"));
  RecordLayoutsolver_t_address_tagged : forall x, field_address_opt x (COT_base (FET_struct "solver_t")) "tagged" = Some (x + 100);
  RecordLayoutsolver_t_type_stack : field_type_opt (COT_base (FET_struct "solver_t")) "stack" = Some (COT_base (FET_struct "veci_t"));
  RecordLayoutsolver_t_address_stack : forall x, field_address_opt x (COT_base (FET_struct "solver_t")) "stack" = Some (x + 112);
  RecordLayoutsolver_t_type_order : field_type_opt (COT_base (FET_struct "solver_t")) "order" = Some (COT_base (FET_struct "veci_t"));
  RecordLayoutsolver_t_address_order : forall x, field_address_opt x (COT_base (FET_struct "solver_t")) "order" = Some (x + 124);
  RecordLayoutsolver_t_type_trail_lim : field_type_opt (COT_base (FET_struct "solver_t")) "trail_lim" = Some (COT_base (FET_struct "veci_t"));
  RecordLayoutsolver_t_address_trail_lim : forall x, field_address_opt x (COT_base (FET_struct "solver_t")) "trail_lim" = Some (x + 136);
  RecordLayoutsolver_t_type_model : field_type_opt (COT_base (FET_struct "solver_t")) "model" = Some (COT_base (FET_struct "veci_t"));
  RecordLayoutsolver_t_address_model : forall x, field_address_opt x (COT_base (FET_struct "solver_t")) "model" = Some (x + 148);
  RecordLayoutsolver_t_type_root_level : field_type_opt (COT_base (FET_struct "solver_t")) "root_level" = Some (COT_base FET_int);
  RecordLayoutsolver_t_address_root_level : forall x, field_address_opt x (COT_base (FET_struct "solver_t")) "root_level" = Some (x + 160);
  RecordLayoutsolver_t_type_simpdb_assigns : field_type_opt (COT_base (FET_struct "solver_t")) "simpdb_assigns" = Some (COT_base FET_int);
  RecordLayoutsolver_t_address_simpdb_assigns : forall x, field_address_opt x (COT_base (FET_struct "solver_t")) "simpdb_assigns" = Some (x + 164);
  RecordLayoutsolver_t_type_simpdb_props : field_type_opt (COT_base (FET_struct "solver_t")) "simpdb_props" = Some (COT_base FET_int);
  RecordLayoutsolver_t_address_simpdb_props : forall x, field_address_opt x (COT_base (FET_struct "solver_t")) "simpdb_props" = Some (x + 168);
  RecordLayoutsolver_t_type_random_seed : field_type_opt (COT_base (FET_struct "solver_t")) "random_seed" = Some (COT_base FET_double);
  RecordLayoutsolver_t_address_random_seed : forall x, field_address_opt x (COT_base (FET_struct "solver_t")) "random_seed" = Some (x + 176);
  RecordLayoutsolver_t_type_progress_estimate : field_type_opt (COT_base (FET_struct "solver_t")) "progress_estimate" = Some (COT_base FET_double);
  RecordLayoutsolver_t_address_progress_estimate : forall x, field_address_opt x (COT_base (FET_struct "solver_t")) "progress_estimate" = Some (x + 184);
  RecordLayoutsolver_t_type_verbosity : field_type_opt (COT_base (FET_struct "solver_t")) "verbosity" = Some (COT_base FET_int);
  RecordLayoutsolver_t_address_verbosity : forall x, field_address_opt x (COT_base (FET_struct "solver_t")) "verbosity" = Some (x + 192);
  RecordLayoutsolver_t_type_stats : field_type_opt (COT_base (FET_struct "solver_t")) "stats" = Some (COT_base (FET_struct "stats_t"));
  RecordLayoutsolver_t_address_stats : forall x, field_address_opt x (COT_base (FET_struct "solver_t")) "stats" = Some (x + 200);
  RecordLayoutsolver_t_dep_RecordLayoutvecp_t : RecordLayoutvecp_t;
  RecordLayoutsolver_t_dep_RecordLayoutveci_t : RecordLayoutveci_t;
  RecordLayoutsolver_t_dep_RecordLayoutstats_t : RecordLayoutstats_t
}.

#[export] Existing Instance RecordLayoutsolver_t_dep_RecordLayoutvecp_t.
#[export] Existing Instance RecordLayoutsolver_t_dep_RecordLayoutveci_t.
#[export] Existing Instance RecordLayoutsolver_t_dep_RecordLayoutstats_t.
Section RecordLayoutsolver_tFacts.
Context {recordCEnv : CEnv} {arch : PointerModel} {recordLayout : @RecordLayoutsolver_t recordCEnv arch}.
Lemma record_eval_addr_expr_struct_solver_t_size (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "solver_t")) "size")) = x + 0.
Proof.
  change (field_address x (COT_base (FET_struct "solver_t")) "size" = x + 0).
  unfold field_address. rewrite (@RecordLayoutsolver_t_address_size recordCEnv arch recordLayout x). reflexivity.
Qed.

Lemma record_eval_addr_expr_struct_solver_t_cap (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "solver_t")) "cap")) = x + 4.
Proof.
  change (field_address x (COT_base (FET_struct "solver_t")) "cap" = x + 4).
  unfold field_address. rewrite (@RecordLayoutsolver_t_address_cap recordCEnv arch recordLayout x). reflexivity.
Qed.

Lemma record_eval_addr_expr_struct_solver_t_qhead (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "solver_t")) "qhead")) = x + 8.
Proof.
  change (field_address x (COT_base (FET_struct "solver_t")) "qhead" = x + 8).
  unfold field_address. rewrite (@RecordLayoutsolver_t_address_qhead recordCEnv arch recordLayout x). reflexivity.
Qed.

Lemma record_eval_addr_expr_struct_solver_t_qtail (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "solver_t")) "qtail")) = x + 12.
Proof.
  change (field_address x (COT_base (FET_struct "solver_t")) "qtail" = x + 12).
  unfold field_address. rewrite (@RecordLayoutsolver_t_address_qtail recordCEnv arch recordLayout x). reflexivity.
Qed.

Lemma record_eval_addr_expr_struct_solver_t_clauses (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "solver_t")) "clauses")) = x + 16.
Proof.
  change (field_address x (COT_base (FET_struct "solver_t")) "clauses" = x + 16).
  unfold field_address. rewrite (@RecordLayoutsolver_t_address_clauses recordCEnv arch recordLayout x). reflexivity.
Qed.

Lemma record_eval_addr_expr_struct_solver_t_learnts (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "solver_t")) "learnts")) = x + 28.
Proof.
  change (field_address x (COT_base (FET_struct "solver_t")) "learnts" = x + 28).
  unfold field_address. rewrite (@RecordLayoutsolver_t_address_learnts recordCEnv arch recordLayout x). reflexivity.
Qed.

Lemma record_eval_addr_expr_struct_solver_t_var_inc (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "solver_t")) "var_inc")) = x + 40.
Proof.
  change (field_address x (COT_base (FET_struct "solver_t")) "var_inc" = x + 40).
  unfold field_address. rewrite (@RecordLayoutsolver_t_address_var_inc recordCEnv arch recordLayout x). reflexivity.
Qed.

Lemma record_eval_addr_expr_struct_solver_t_var_decay (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "solver_t")) "var_decay")) = x + 48.
Proof.
  change (field_address x (COT_base (FET_struct "solver_t")) "var_decay" = x + 48).
  unfold field_address. rewrite (@RecordLayoutsolver_t_address_var_decay recordCEnv arch recordLayout x). reflexivity.
Qed.

Lemma record_eval_addr_expr_struct_solver_t_cla_inc (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "solver_t")) "cla_inc")) = x + 56.
Proof.
  change (field_address x (COT_base (FET_struct "solver_t")) "cla_inc" = x + 56).
  unfold field_address. rewrite (@RecordLayoutsolver_t_address_cla_inc recordCEnv arch recordLayout x). reflexivity.
Qed.

Lemma record_eval_addr_expr_struct_solver_t_cla_decay (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "solver_t")) "cla_decay")) = x + 60.
Proof.
  change (field_address x (COT_base (FET_struct "solver_t")) "cla_decay" = x + 60).
  unfold field_address. rewrite (@RecordLayoutsolver_t_address_cla_decay recordCEnv arch recordLayout x). reflexivity.
Qed.

Lemma record_eval_addr_expr_struct_solver_t_wlists (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "solver_t")) "wlists")) = x + 64.
Proof.
  change (field_address x (COT_base (FET_struct "solver_t")) "wlists" = x + 64).
  unfold field_address. rewrite (@RecordLayoutsolver_t_address_wlists recordCEnv arch recordLayout x). reflexivity.
Qed.

Lemma record_eval_addr_expr_struct_solver_t_activity (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "solver_t")) "activity")) = x + 68.
Proof.
  change (field_address x (COT_base (FET_struct "solver_t")) "activity" = x + 68).
  unfold field_address. rewrite (@RecordLayoutsolver_t_address_activity recordCEnv arch recordLayout x). reflexivity.
Qed.

Lemma record_eval_addr_expr_struct_solver_t_assigns (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "solver_t")) "assigns")) = x + 72.
Proof.
  change (field_address x (COT_base (FET_struct "solver_t")) "assigns" = x + 72).
  unfold field_address. rewrite (@RecordLayoutsolver_t_address_assigns recordCEnv arch recordLayout x). reflexivity.
Qed.

Lemma record_eval_addr_expr_struct_solver_t_orderpos (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "solver_t")) "orderpos")) = x + 76.
Proof.
  change (field_address x (COT_base (FET_struct "solver_t")) "orderpos" = x + 76).
  unfold field_address. rewrite (@RecordLayoutsolver_t_address_orderpos recordCEnv arch recordLayout x). reflexivity.
Qed.

Lemma record_eval_addr_expr_struct_solver_t_reasons (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "solver_t")) "reasons")) = x + 80.
Proof.
  change (field_address x (COT_base (FET_struct "solver_t")) "reasons" = x + 80).
  unfold field_address. rewrite (@RecordLayoutsolver_t_address_reasons recordCEnv arch recordLayout x). reflexivity.
Qed.

Lemma record_eval_addr_expr_struct_solver_t_levels (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "solver_t")) "levels")) = x + 84.
Proof.
  change (field_address x (COT_base (FET_struct "solver_t")) "levels" = x + 84).
  unfold field_address. rewrite (@RecordLayoutsolver_t_address_levels recordCEnv arch recordLayout x). reflexivity.
Qed.

Lemma record_eval_addr_expr_struct_solver_t_trail (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "solver_t")) "trail")) = x + 88.
Proof.
  change (field_address x (COT_base (FET_struct "solver_t")) "trail" = x + 88).
  unfold field_address. rewrite (@RecordLayoutsolver_t_address_trail recordCEnv arch recordLayout x). reflexivity.
Qed.

Lemma record_eval_addr_expr_struct_solver_t_binary (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "solver_t")) "binary")) = x + 92.
Proof.
  change (field_address x (COT_base (FET_struct "solver_t")) "binary" = x + 92).
  unfold field_address. rewrite (@RecordLayoutsolver_t_address_binary recordCEnv arch recordLayout x). reflexivity.
Qed.

Lemma record_eval_addr_expr_struct_solver_t_tags (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "solver_t")) "tags")) = x + 96.
Proof.
  change (field_address x (COT_base (FET_struct "solver_t")) "tags" = x + 96).
  unfold field_address. rewrite (@RecordLayoutsolver_t_address_tags recordCEnv arch recordLayout x). reflexivity.
Qed.

Lemma record_eval_addr_expr_struct_solver_t_tagged (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "solver_t")) "tagged")) = x + 100.
Proof.
  change (field_address x (COT_base (FET_struct "solver_t")) "tagged" = x + 100).
  unfold field_address. rewrite (@RecordLayoutsolver_t_address_tagged recordCEnv arch recordLayout x). reflexivity.
Qed.

Lemma record_eval_addr_expr_struct_solver_t_stack (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "solver_t")) "stack")) = x + 112.
Proof.
  change (field_address x (COT_base (FET_struct "solver_t")) "stack" = x + 112).
  unfold field_address. rewrite (@RecordLayoutsolver_t_address_stack recordCEnv arch recordLayout x). reflexivity.
Qed.

Lemma record_eval_addr_expr_struct_solver_t_order (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "solver_t")) "order")) = x + 124.
Proof.
  change (field_address x (COT_base (FET_struct "solver_t")) "order" = x + 124).
  unfold field_address. rewrite (@RecordLayoutsolver_t_address_order recordCEnv arch recordLayout x). reflexivity.
Qed.

Lemma record_eval_addr_expr_struct_solver_t_trail_lim (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "solver_t")) "trail_lim")) = x + 136.
Proof.
  change (field_address x (COT_base (FET_struct "solver_t")) "trail_lim" = x + 136).
  unfold field_address. rewrite (@RecordLayoutsolver_t_address_trail_lim recordCEnv arch recordLayout x). reflexivity.
Qed.

Lemma record_eval_addr_expr_struct_solver_t_model (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "solver_t")) "model")) = x + 148.
Proof.
  change (field_address x (COT_base (FET_struct "solver_t")) "model" = x + 148).
  unfold field_address. rewrite (@RecordLayoutsolver_t_address_model recordCEnv arch recordLayout x). reflexivity.
Qed.

Lemma record_eval_addr_expr_struct_solver_t_root_level (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "solver_t")) "root_level")) = x + 160.
Proof.
  change (field_address x (COT_base (FET_struct "solver_t")) "root_level" = x + 160).
  unfold field_address. rewrite (@RecordLayoutsolver_t_address_root_level recordCEnv arch recordLayout x). reflexivity.
Qed.

Lemma record_eval_addr_expr_struct_solver_t_simpdb_assigns (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "solver_t")) "simpdb_assigns")) = x + 164.
Proof.
  change (field_address x (COT_base (FET_struct "solver_t")) "simpdb_assigns" = x + 164).
  unfold field_address. rewrite (@RecordLayoutsolver_t_address_simpdb_assigns recordCEnv arch recordLayout x). reflexivity.
Qed.

Lemma record_eval_addr_expr_struct_solver_t_simpdb_props (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "solver_t")) "simpdb_props")) = x + 168.
Proof.
  change (field_address x (COT_base (FET_struct "solver_t")) "simpdb_props" = x + 168).
  unfold field_address. rewrite (@RecordLayoutsolver_t_address_simpdb_props recordCEnv arch recordLayout x). reflexivity.
Qed.

Lemma record_eval_addr_expr_struct_solver_t_random_seed (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "solver_t")) "random_seed")) = x + 176.
Proof.
  change (field_address x (COT_base (FET_struct "solver_t")) "random_seed" = x + 176).
  unfold field_address. rewrite (@RecordLayoutsolver_t_address_random_seed recordCEnv arch recordLayout x). reflexivity.
Qed.

Lemma record_eval_addr_expr_struct_solver_t_progress_estimate (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "solver_t")) "progress_estimate")) = x + 184.
Proof.
  change (field_address x (COT_base (FET_struct "solver_t")) "progress_estimate" = x + 184).
  unfold field_address. rewrite (@RecordLayoutsolver_t_address_progress_estimate recordCEnv arch recordLayout x). reflexivity.
Qed.

Lemma record_eval_addr_expr_struct_solver_t_verbosity (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "solver_t")) "verbosity")) = x + 192.
Proof.
  change (field_address x (COT_base (FET_struct "solver_t")) "verbosity" = x + 192).
  unfold field_address. rewrite (@RecordLayoutsolver_t_address_verbosity recordCEnv arch recordLayout x). reflexivity.
Qed.

Lemma record_eval_addr_expr_struct_solver_t_stats (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "solver_t")) "stats")) = x + 200.
Proof.
  change (field_address x (COT_base (FET_struct "solver_t")) "stats" = x + 200).
  unfold field_address. rewrite (@RecordLayoutsolver_t_address_stats recordCEnv arch recordLayout x). reflexivity.
Qed.

End RecordLayoutsolver_tFacts.

Record Recordsolver_t : Type := make_record_solver_t {
  solver_t_size : Z;
  solver_t_cap : Z;
  solver_t_qhead : Z;
  solver_t_qtail : Z;
  solver_t_clauses : Recordvecp_t;
  solver_t_learnts : Recordvecp_t;
  solver_t_var_inc : fp64;
  solver_t_var_decay : fp64;
  solver_t_cla_inc : fp32;
  solver_t_cla_decay : fp32;
  solver_t_wlists : Z;
  solver_t_activity : Z;
  solver_t_assigns : Z;
  solver_t_orderpos : Z;
  solver_t_reasons : Z;
  solver_t_levels : Z;
  solver_t_trail : Z;
  solver_t_binary : Z;
  solver_t_tags : Z;
  solver_t_tagged : Recordveci_t;
  solver_t_stack : Recordveci_t;
  solver_t_order : Recordveci_t;
  solver_t_trail_lim : Recordveci_t;
  solver_t_model : Recordveci_t;
  solver_t_root_level : Z;
  solver_t_simpdb_assigns : Z;
  solver_t_simpdb_props : Z;
  solver_t_random_seed : fp64;
  solver_t_progress_estimate : fp64;
  solver_t_verbosity : Z;
  solver_t_stats : Recordstats_t
}.

Definition zero_record_solver_t : Recordsolver_t :=
  make_record_solver_t 0 0 0 0 (zero_record_vecp_t) (zero_record_vecp_t) (fp64_of_bits 0) (fp64_of_bits 0) (fp32_of_bits 0) (fp32_of_bits 0) 0 0 0 0 0 0 0 0 0 (zero_record_veci_t) (zero_record_veci_t) (zero_record_veci_t) (zero_record_veci_t) (zero_record_veci_t) 0 0 0 (fp64_of_bits 0) (fp64_of_bits 0) 0 (zero_record_stats_t).

#[export] Instance program_RecordLayoutsolver_t : @RecordLayoutsolver_t ProgramCEnv ProgramArch.pointer_model.
Proof. constructor; try (intros; reflexivity); typeclasses eauto. Defined.

#[export] Instance : Inhabited Recordsolver_t :=
  {| inhabitant := zero_record_solver_t |}.

#[export] Instance : Inhabited Recordstats_t :=
  {| inhabitant := zero_record_stats_t |}.


Module RecordPredicates (Rules : CStoreRulesSig ProgramArch ProgramEndian).
Import Rules.
Module RecordArrays.
  Include ArrayLibSig ProgramArch ProgramEndian Rules Rules Rules.
End RecordArrays.
Import RecordArrays.
Module Export HeaderPredicates0 := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program.RecordPredicates(Rules).
Section stats_tPredicates.
Context {recordCEnv : CEnv}.
Existing Instance recordCEnv.
Context {recordLayout : @RecordLayoutstats_t recordCEnv ProgramArch.pointer_model}.
Existing Instance recordLayout.

Definition StructPaddingstats_t (x : Z) : Assertion :=
  emp.

Lemma StructPaddingstats_t_to_align : forall x,
  StructPaddingstats_t x |-- store_align_n 0.
Proof.
  intros. unfold StructPaddingstats_t.
  unfold store_align_n. Exists nil.
  simpl. entailer!. constructor.
Qed.

Definition StructPredstats_t (x : Z) (v : Recordstats_t) : Assertion :=
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "stats_t")) "starts"))) # UInt64  |-> v.(stats_t_starts)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "stats_t")) "decisions"))) # UInt64  |-> v.(stats_t_decisions)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "stats_t")) "propagations"))) # UInt64  |-> v.(stats_t_propagations)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "stats_t")) "inspects"))) # UInt64  |-> v.(stats_t_inspects)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "stats_t")) "conflicts"))) # UInt64  |-> v.(stats_t_conflicts)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "stats_t")) "clauses"))) # UInt64  |-> v.(stats_t_clauses)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "stats_t")) "clauses_literals"))) # UInt64  |-> v.(stats_t_clauses_literals)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "stats_t")) "learnts"))) # UInt64  |-> v.(stats_t_learnts)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "stats_t")) "learnts_literals"))) # UInt64  |-> v.(stats_t_learnts_literals)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "stats_t")) "max_literals"))) # UInt64  |-> v.(stats_t_max_literals)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "stats_t")) "tot_literals"))) # UInt64  |-> v.(stats_t_tot_literals)) **
  (StructPaddingstats_t x).

Definition UndefStructPredstats_t (x : Z) : Assertion :=
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "stats_t")) "starts"))) # UInt64  |->_) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "stats_t")) "decisions"))) # UInt64  |->_) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "stats_t")) "propagations"))) # UInt64  |->_) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "stats_t")) "inspects"))) # UInt64  |->_) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "stats_t")) "conflicts"))) # UInt64  |->_) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "stats_t")) "clauses"))) # UInt64  |->_) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "stats_t")) "clauses_literals"))) # UInt64  |->_) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "stats_t")) "learnts"))) # UInt64  |->_) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "stats_t")) "learnts_literals"))) # UInt64  |->_) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "stats_t")) "max_literals"))) # UInt64  |->_) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "stats_t")) "tot_literals"))) # UInt64  |->_) **
  (StructPaddingstats_t x).

Lemma store_Predstats_t_to_undef : forall x v,
  StructPredstats_t x v |-- UndefStructPredstats_t x.
Proof.
  intros.
  unfold StructPredstats_t, UndefStructPredstats_t.
  sep_apply store_uint64_undef_store_uint64.
  sep_apply store_uint64_undef_store_uint64.
  sep_apply store_uint64_undef_store_uint64.
  sep_apply store_uint64_undef_store_uint64.
  sep_apply store_uint64_undef_store_uint64.
  sep_apply store_uint64_undef_store_uint64.
  sep_apply store_uint64_undef_store_uint64.
  sep_apply store_uint64_undef_store_uint64.
  sep_apply store_uint64_undef_store_uint64.
  sep_apply store_uint64_undef_store_uint64.
  sep_apply store_uint64_undef_store_uint64.
  cancel.
Qed.

Lemma undefstore_Predstats_t_to_align : forall x,
  UndefStructPredstats_t x |-- store_align_n 88.
Proof.
  intros.
  unfold UndefStructPredstats_t.
  sep_apply undef_store_uint64_align4.
  sep_apply store_align4_to_store_align.
  sep_apply undef_store_uint64_align4.
  sep_apply store_align4_to_store_align.
  sep_apply undef_store_uint64_align4.
  sep_apply store_align4_to_store_align.
  sep_apply undef_store_uint64_align4.
  sep_apply store_align4_to_store_align.
  sep_apply undef_store_uint64_align4.
  sep_apply store_align4_to_store_align.
  sep_apply undef_store_uint64_align4.
  sep_apply store_align4_to_store_align.
  sep_apply undef_store_uint64_align4.
  sep_apply store_align4_to_store_align.
  sep_apply undef_store_uint64_align4.
  sep_apply store_align4_to_store_align.
  sep_apply undef_store_uint64_align4.
  sep_apply store_align4_to_store_align.
  sep_apply undef_store_uint64_align4.
  sep_apply store_align4_to_store_align.
  sep_apply undef_store_uint64_align4.
  sep_apply store_align4_to_store_align.
  unfold StructPaddingstats_t.
  elim_emp.
  eapply derivable1_trans with
    (y := store_align_chunks (4 * 2) (cons (4 * 2) (cons (4 * 2) (cons (4 * 2) (cons (4 * 2) (cons (4 * 2) (cons (4 * 2) (cons (4 * 2) (cons (4 * 2) (cons (4 * 2) (cons (4 * 2) (nil)))))))))))).
  - repeat unfold store_align_chunks.
try rewrite sizeof_uint64; try rewrite sizeof_uint64; try rewrite sizeof_uint64; try rewrite sizeof_uint64; try rewrite sizeof_uint64; try rewrite sizeof_uint64; try rewrite sizeof_uint64; try rewrite sizeof_uint64; try rewrite sizeof_uint64; try rewrite sizeof_uint64; try rewrite sizeof_uint64;     cancel.
  - eapply derivable1_trans.
    + apply store_align_chunks_merge.
    + replace (store_align_chunks_size (4 * 2) (cons (4 * 2) (cons (4 * 2) (cons (4 * 2) (cons (4 * 2) (cons (4 * 2) (cons (4 * 2) (cons (4 * 2) (cons (4 * 2) (cons (4 * 2) (cons (4 * 2) (nil)))))))))))) with 88 by (simpl store_align_chunks_size; try rewrite sizeof_uint64; try rewrite sizeof_uint64; try rewrite sizeof_uint64; try rewrite sizeof_uint64; try rewrite sizeof_uint64; try rewrite sizeof_uint64; try rewrite sizeof_uint64; try rewrite sizeof_uint64; try rewrite sizeof_uint64; try rewrite sizeof_uint64; try rewrite sizeof_uint64; lia).
      entailer!.
Qed.

Lemma store_Predstats_t_to_align : forall x v,
  StructPredstats_t x v |-- store_align_n 88.
Proof.
  intros.
  sep_apply store_Predstats_t_to_undef.
  sep_apply undefstore_Predstats_t_to_align.
  cancel.
Qed.

End stats_tPredicates.

Module StoreStructstats_tAsElement.
  Definition A := Recordstats_t.
  Definition sizeA := 88.
  Section GenericCell.
  Context {recordCEnv : CEnv}.
  Existing Instance recordCEnv.
  Context {recordLayout : @RecordLayoutstats_t recordCEnv ProgramArch.pointer_model}.
  Definition cell : addr -> Recordstats_t -> Assertion :=
    StructPredstats_t.
  Definition undef_cell : addr -> Assertion :=
    UndefStructPredstats_t.

  Lemma cell_to_undef : forall x a,
    cell x a |-- undef_cell x.
  Proof.
    intros.
    unfold cell, undef_cell.
    sep_apply store_Predstats_t_to_undef.
    cancel.
  Qed.

  Lemma cell_to_align : forall x a, cell x a |-- store_align_n sizeA.
  Proof.
    intros.
    unfold cell, sizeA.
    sep_apply store_Predstats_t_to_align.
    cancel.
  Qed.

  Lemma undef_cell_to_align : forall x, undef_cell x |-- store_align_n sizeA.
  Proof.
    intros.
    unfold undef_cell, sizeA.
    sep_apply undefstore_Predstats_t_to_align.
    cancel.
  Qed.

  Lemma sizeA_valid : 0 < sizeA < Int.max_unsigned.
  Proof.
    unfold sizeA.
    replace Int.max_unsigned with 4294967295 by reflexivity.
    lia.
  Qed.

  End GenericCell.
End StoreStructstats_tAsElement.

Lemma StoreStructstats_tAsElement_sizeA_eq : StoreStructstats_tAsElement.sizeA = 88.
Proof.
  unfold StoreStructstats_tAsElement.sizeA.
try rewrite sizeof_uint64; try rewrite sizeof_uint64; try rewrite sizeof_uint64; try rewrite sizeof_uint64; try rewrite sizeof_uint64; try rewrite sizeof_uint64; try rewrite sizeof_uint64; try rewrite sizeof_uint64; try rewrite sizeof_uint64; try rewrite sizeof_uint64; try rewrite sizeof_uint64;   lia.
Qed.

Module Structstats_tArray.
  Import StoreStructstats_tAsElement.
  Section GenericArray.
  Context {recordCEnv : CEnv}.
  Existing Instance recordCEnv.
  Context {recordLayout : @RecordLayoutstats_t recordCEnv ProgramArch.pointer_model}.
  Definition cell_laws : @GenericRecordArray.CellLaws A sizeA
    StoreStructstats_tAsElement.cell StoreStructstats_tAsElement.undef_cell :=
    {| GenericRecordArray.laws_cell_to_undef := StoreStructstats_tAsElement.cell_to_undef;
       GenericRecordArray.laws_cell_to_align := StoreStructstats_tAsElement.cell_to_align;
       GenericRecordArray.laws_undef_cell_to_align := StoreStructstats_tAsElement.undef_cell_to_align |}.
  Definition index_addr := @GenericRecordArray.index_addr sizeA.
  Definition at_ := @GenericRecordArray.at_ A sizeA StoreStructstats_tAsElement.cell.
  Definition undef_at := @GenericRecordArray.undef_at sizeA StoreStructstats_tAsElement.undef_cell.
  Definition mixed_at := @GenericRecordArray.mixed_at A sizeA StoreStructstats_tAsElement.cell StoreStructstats_tAsElement.undef_cell.
  Definition seg := @GenericRecordArray.seg A sizeA StoreStructstats_tAsElement.cell.
  Definition missing_i := @GenericRecordArray.missing_i A sizeA StoreStructstats_tAsElement.cell.
  Definition full := @GenericRecordArray.full A sizeA StoreStructstats_tAsElement.cell.
  Definition undef_seg := @GenericRecordArray.undef_seg sizeA StoreStructstats_tAsElement.undef_cell.
  Definition undef_missing_i := @GenericRecordArray.undef_missing_i sizeA StoreStructstats_tAsElement.undef_cell.
  Definition undef_full := @GenericRecordArray.undef_full sizeA StoreStructstats_tAsElement.undef_cell.
  Definition seg_shape := @GenericRecordArray.seg_shape A sizeA StoreStructstats_tAsElement.cell.
  Definition missing_i_shape := @GenericRecordArray.missing_i_shape A sizeA StoreStructstats_tAsElement.cell.
  Definition full_shape := @GenericRecordArray.full_shape A sizeA StoreStructstats_tAsElement.cell.
  Definition mixed_seg := @GenericRecordArray.mixed_seg A sizeA StoreStructstats_tAsElement.cell StoreStructstats_tAsElement.undef_cell.
  Definition mixed_missing_i := @GenericRecordArray.mixed_missing_i A sizeA StoreStructstats_tAsElement.cell StoreStructstats_tAsElement.undef_cell.
  Definition mixed_full := @GenericRecordArray.mixed_full A sizeA StoreStructstats_tAsElement.cell StoreStructstats_tAsElement.undef_cell.
  Lemma at_addr : forall base i a,
  at_ base i a --||-- StructPredstats_t (base + i * sizeA) a.
  Proof. exact (@GenericRecordArray.at_addr A sizeA StoreStructstats_tAsElement.cell). Qed.
  Lemma undef_at_addr : forall base i,
  undef_at base i --||-- UndefStructPredstats_t (base + i * sizeA).
  Proof. exact (@GenericRecordArray.undef_at_addr sizeA StoreStructstats_tAsElement.undef_cell). Qed.
  Lemma at_zero : forall base a,
  at_ base 0 a --||-- StructPredstats_t base a.
  Proof. exact (@GenericRecordArray.at_zero A sizeA StoreStructstats_tAsElement.cell). Qed.
  Lemma undef_at_zero : forall base,
  undef_at base 0 --||-- UndefStructPredstats_t base.
  Proof. exact (@GenericRecordArray.undef_at_zero sizeA StoreStructstats_tAsElement.undef_cell). Qed.
  Lemma mixed_at_to_undef_at : forall x lo a,
  mixed_at x lo a |-- UndefStructPredstats_t (x + lo * sizeA).
  Proof. exact (@GenericRecordArray.mixed_at_to_undef_at A sizeA StoreStructstats_tAsElement.cell StoreStructstats_tAsElement.undef_cell cell_laws). Qed.
  Lemma at_shift : forall base n i a,
  at_ (base + n * sizeA) i a --||-- at_ base (n + i) a.
  Proof. exact (@GenericRecordArray.at_shift A sizeA StoreStructstats_tAsElement.cell). Qed.
  Lemma undef_at_shift : forall base n i,
  undef_at (base + n * sizeA) i --||-- undef_at base (n + i).
  Proof. exact (@GenericRecordArray.undef_at_shift sizeA StoreStructstats_tAsElement.undef_cell). Qed.
  Lemma mixed_at_shift : forall x n lo a,
  mixed_at (x + n * sizeA) lo a --||-- mixed_at x (lo + n) a.
  Proof. exact (@GenericRecordArray.mixed_at_shift A sizeA StoreStructstats_tAsElement.cell StoreStructstats_tAsElement.undef_cell). Qed.
  Lemma seg_length : forall x lo hi (l : list A),
  seg x lo hi l |-- “ Z.of_nat (length l) = hi - lo ”.
  Proof. exact (@GenericRecordArray.seg_length A sizeA StoreStructstats_tAsElement.cell). Qed.
  Lemma seg_Zlength : forall x lo hi (l : list A),
  seg x lo hi l |-- “ Zlength l = hi - lo ”.
  Proof. exact (@GenericRecordArray.seg_Zlength A sizeA StoreStructstats_tAsElement.cell). Qed.
  Lemma seg_nil : forall x lo (l : list A),
  seg x lo lo l |-- “ l = nil ” && emp.
  Proof. exact (@GenericRecordArray.seg_nil A sizeA StoreStructstats_tAsElement.cell). Qed.
  Lemma seg_single : forall x lo a,
  StructPredstats_t (x + lo * sizeA) a |-- seg x lo (lo + 1) (a :: nil).
  Proof. exact (@GenericRecordArray.seg_single A sizeA StoreStructstats_tAsElement.cell). Qed.
  Lemma mixed_seg_single : forall x lo a,
  mixed_at x lo a |-- mixed_seg x lo (lo + 1) (a :: nil).
  Proof. exact (@GenericRecordArray.mixed_seg_single A sizeA StoreStructstats_tAsElement.cell StoreStructstats_tAsElement.undef_cell). Qed.
  Lemma undef_seg_single : forall x lo,
  UndefStructPredstats_t (x + lo * sizeA) |-- undef_seg x lo (lo + 1).
  Proof. exact (@GenericRecordArray.undef_seg_single sizeA StoreStructstats_tAsElement.undef_cell). Qed.
  Lemma seg_shape_single : forall x lo a,
  StructPredstats_t (x + lo * sizeA) a |-- seg_shape x lo (lo + 1).
  Proof. exact (@GenericRecordArray.seg_shape_single A sizeA StoreStructstats_tAsElement.cell). Qed.
  Lemma full_length : forall x n (l : list A),
  full x n l |-- “ Z.of_nat (length l) = n ”.
  Proof. exact (@GenericRecordArray.full_length A sizeA StoreStructstats_tAsElement.cell). Qed.
  Lemma full_Zlength : forall x n (l : list A),
  full x n l |-- “ Zlength l = n ”.
  Proof. exact (@GenericRecordArray.full_Zlength A sizeA StoreStructstats_tAsElement.cell). Qed.
  Lemma mixed_seg_length : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- “ Z.of_nat (length l) = hi - lo ”.
  Proof. exact (@GenericRecordArray.mixed_seg_length A sizeA StoreStructstats_tAsElement.cell StoreStructstats_tAsElement.undef_cell). Qed.
  Lemma mixed_seg_Zlength : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- “ Zlength l = hi - lo ”.
  Proof. exact (@GenericRecordArray.mixed_seg_Zlength A sizeA StoreStructstats_tAsElement.cell StoreStructstats_tAsElement.undef_cell). Qed.
  Lemma mixed_seg_nil : forall x lo (l : list (option A)),
  mixed_seg x lo lo l |-- “ l = nil ” && emp.
  Proof. exact (@GenericRecordArray.mixed_seg_nil A sizeA StoreStructstats_tAsElement.cell StoreStructstats_tAsElement.undef_cell). Qed.
  Lemma mixed_full_length : forall x n (l : list (option A)),
  mixed_full x n l |-- “ Z.of_nat (length l) = n ”.
  Proof. exact (@GenericRecordArray.mixed_full_length A sizeA StoreStructstats_tAsElement.cell StoreStructstats_tAsElement.undef_cell). Qed.
  Lemma mixed_full_Zlength : forall x n (l : list (option A)),
  mixed_full x n l |-- “ Zlength l = n ”.
  Proof. exact (@GenericRecordArray.mixed_full_Zlength A sizeA StoreStructstats_tAsElement.cell StoreStructstats_tAsElement.undef_cell). Qed.
  Lemma mixed_missing_i_length : forall x i lo hi (l : list (option A)),
  mixed_missing_i x i lo hi l |-- “ Z.of_nat (length l) = hi - lo ”.
  Proof. exact (@GenericRecordArray.mixed_missing_i_length A sizeA StoreStructstats_tAsElement.cell StoreStructstats_tAsElement.undef_cell). Qed.
  Lemma mixed_missing_i_Zlength : forall x i lo hi (l : list (option A)),
  mixed_missing_i x i lo hi l |-- “ Zlength l = hi - lo ”.
  Proof. exact (@GenericRecordArray.mixed_missing_i_Zlength A sizeA StoreStructstats_tAsElement.cell StoreStructstats_tAsElement.undef_cell). Qed.
  Lemma missing_i_length : forall x i lo hi (l : list A),
  missing_i x i lo hi l |-- “ Z.of_nat (length l) = hi - lo ”.
  Proof. exact (@GenericRecordArray.missing_i_length A sizeA StoreStructstats_tAsElement.cell). Qed.
  Lemma missing_i_Zlength : forall x i lo hi (l : list A),
  missing_i x i lo hi l |-- “ Zlength l = hi - lo ”.
  Proof. exact (@GenericRecordArray.missing_i_Zlength A sizeA StoreStructstats_tAsElement.cell). Qed.
  Lemma seg_valid : forall x lo hi l,
  seg x lo hi l |-- “ lo <= hi ”.
  Proof. exact (@GenericRecordArray.seg_valid A sizeA StoreStructstats_tAsElement.cell). Qed.
  Lemma mixed_seg_valid : forall x lo hi l,
  mixed_seg x lo hi l |-- “ lo <= hi ”.
  Proof. exact (@GenericRecordArray.mixed_seg_valid A sizeA StoreStructstats_tAsElement.cell StoreStructstats_tAsElement.undef_cell). Qed.
  Lemma undef_seg_valid : forall x lo hi,
  undef_seg x lo hi |-- “ lo <= hi ”.
  Proof. exact (@GenericRecordArray.undef_seg_valid sizeA StoreStructstats_tAsElement.undef_cell). Qed.
  Lemma seg_shape_valid : forall x lo hi,
  seg_shape x lo hi |-- “ lo <= hi ”.
  Proof. exact (@GenericRecordArray.seg_shape_valid A sizeA StoreStructstats_tAsElement.cell). Qed.
  Lemma seg_empty : forall x lo hi,
  seg x lo hi nil --||-- “ hi = lo ” && emp.
  Proof. exact (@GenericRecordArray.seg_empty A sizeA StoreStructstats_tAsElement.cell). Qed.
  Lemma mixed_seg_empty : forall x lo hi,
  mixed_seg x lo hi nil --||-- “ hi = lo ” && emp.
  Proof. exact (@GenericRecordArray.mixed_seg_empty A sizeA StoreStructstats_tAsElement.cell StoreStructstats_tAsElement.undef_cell). Qed.
  Lemma undef_seg_empty : forall x lo,
  undef_seg x lo lo --||-- emp.
  Proof. exact (@GenericRecordArray.undef_seg_empty sizeA StoreStructstats_tAsElement.undef_cell). Qed.
  Lemma seg_shape_empty : forall x lo,
  seg_shape x lo lo --||-- emp.
  Proof. exact (@GenericRecordArray.seg_shape_empty A sizeA StoreStructstats_tAsElement.cell). Qed.
  Lemma seg_unfold : forall x lo hi (l : list A) a,
  seg x lo hi (a :: l) --||-- StructPredstats_t (x + lo * sizeA) a ** seg x (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.seg_unfold A sizeA StoreStructstats_tAsElement.cell). Qed.
  Lemma mixed_seg_unfold : forall x lo hi (l : list (option A)) a,
  mixed_seg x lo hi (a :: l) --||-- mixed_at x lo a ** mixed_seg x (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.mixed_seg_unfold A sizeA StoreStructstats_tAsElement.cell StoreStructstats_tAsElement.undef_cell). Qed.
  Lemma undef_seg_unfold : forall x lo hi,
  lo < hi ->
  undef_seg x lo hi --||-- UndefStructPredstats_t (x + lo * sizeA) ** undef_seg x (lo + 1) hi.
  Proof. exact (@GenericRecordArray.undef_seg_unfold sizeA StoreStructstats_tAsElement.undef_cell). Qed.
  Lemma seg_shape_unfold : forall x lo hi,
  lo < hi ->
  seg_shape x lo hi --||-- EX a, StructPredstats_t (x + lo * sizeA) a ** seg_shape x (lo + 1) hi.
  Proof. exact (@GenericRecordArray.seg_shape_unfold A sizeA StoreStructstats_tAsElement.cell). Qed.
  Lemma missing_i_empty : forall x i lo hi,
  missing_i x i lo hi nil --||-- “ False ” .
  Proof. exact (@GenericRecordArray.missing_i_empty A sizeA StoreStructstats_tAsElement.cell). Qed.
  Lemma mixed_missing_i_empty : forall x i lo hi,
  mixed_missing_i x i lo hi nil --||-- “ False ”.
  Proof. exact (@GenericRecordArray.mixed_missing_i_empty A sizeA StoreStructstats_tAsElement.cell StoreStructstats_tAsElement.undef_cell). Qed.
  Lemma undef_missing_i_empty : forall x i lo,
  undef_missing_i x i lo lo |-- “ False ” .
  Proof. exact (@GenericRecordArray.undef_missing_i_empty sizeA StoreStructstats_tAsElement.undef_cell). Qed.
  Lemma missing_i_shape_empty : forall x i lo,
  missing_i_shape x i lo lo --||-- “ False ” .
  Proof. exact (@GenericRecordArray.missing_i_shape_empty A sizeA StoreStructstats_tAsElement.cell). Qed.
  Lemma missing_i_unfold : forall x i lo hi (l : list A) a,
  missing_i x i lo hi (a :: l) --||--
   “ i = lo ” && seg x (lo + 1) hi l ||
   “ i > lo ” && StructPredstats_t (x + lo * sizeA) a ** missing_i x i (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.missing_i_unfold A sizeA StoreStructstats_tAsElement.cell). Qed.
  Lemma mixed_missing_i_unfold : forall x i lo hi (l : list (option A)) a,
  mixed_missing_i x i lo hi (a :: l) --||--
   “ i = lo ” && mixed_seg x (lo + 1) hi l ||
   “ i > lo ” && mixed_at x lo a ** mixed_missing_i x i (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.mixed_missing_i_unfold A sizeA StoreStructstats_tAsElement.cell StoreStructstats_tAsElement.undef_cell). Qed.
  Lemma undef_missing_i_unfold : forall x i lo hi,
  lo < hi ->
  undef_missing_i x i lo hi --||--
   “ i = lo ” && undef_seg x (lo + 1) hi ||
   “ i > lo ” && UndefStructPredstats_t (x + lo * sizeA) ** undef_missing_i x i (lo + 1) hi.
  Proof. exact (@GenericRecordArray.undef_missing_i_unfold sizeA StoreStructstats_tAsElement.undef_cell). Qed.
  Lemma missing_i_shape_unfold : forall x i lo hi,
  lo < hi ->
  missing_i_shape x i lo hi --||--
   “ i = lo ” && seg_shape x (lo + 1) hi ||
   “ i > lo ” && (EX a, StructPredstats_t (x + lo * sizeA) a) ** missing_i_shape x i (lo + 1) hi.
  Proof. exact (@GenericRecordArray.missing_i_shape_unfold A sizeA StoreStructstats_tAsElement.cell). Qed.
  Lemma full_empty : forall x n,
  full x n nil --||-- “ n = 0 ” && emp.
  Proof. exact (@GenericRecordArray.full_empty A sizeA StoreStructstats_tAsElement.cell). Qed.
  Lemma mixed_full_empty : forall x n,
  mixed_full x n nil --||-- “ n = 0 ” && emp.
  Proof. exact (@GenericRecordArray.mixed_full_empty A sizeA StoreStructstats_tAsElement.cell StoreStructstats_tAsElement.undef_cell). Qed.
  Lemma undef_full_empty : forall x,
  undef_full x 0 --||-- emp.
  Proof. exact (@GenericRecordArray.undef_full_empty sizeA StoreStructstats_tAsElement.undef_cell). Qed.
  Lemma full_shape_empty : forall x,
  full_shape x 0 --||-- emp.
  Proof. exact (@GenericRecordArray.full_shape_empty A sizeA StoreStructstats_tAsElement.cell). Qed.
  Lemma full_unfold : forall x n (l : list A) a,
  full x n (a :: l) --||-- StructPredstats_t x a ** seg x 1 n l.
  Proof. exact (@GenericRecordArray.full_unfold A sizeA StoreStructstats_tAsElement.cell). Qed.
  Lemma mixed_full_unfold : forall x n (l : list (option A)) a,
  mixed_full x n (a :: l) --||-- mixed_at x 0 a ** mixed_seg x 1 n l.
  Proof. exact (@GenericRecordArray.mixed_full_unfold A sizeA StoreStructstats_tAsElement.cell StoreStructstats_tAsElement.undef_cell). Qed.
  Lemma undef_full_unfold : forall x n (l : list A),
  n >= 0 ->
  undef_full x (n + 1) --||-- UndefStructPredstats_t x ** undef_seg x 1 (n + 1).
  Proof. exact (@GenericRecordArray.undef_full_unfold A sizeA StoreStructstats_tAsElement.undef_cell). Qed.
  Lemma full_shape_unfold : forall x n (l : list A),
  n >= 0 ->
  full_shape x (n + 1) --||-- EX a, StructPredstats_t x a ** seg_shape x 1 (n + 1).
  Proof. exact (@GenericRecordArray.full_shape_unfold A sizeA StoreStructstats_tAsElement.cell). Qed.
  Lemma full_to_seg : forall x n (l : list A),
  full x n l |-- seg x 0 n l.
  Proof. exact (@GenericRecordArray.full_to_seg A sizeA StoreStructstats_tAsElement.cell). Qed.
  Lemma undef_full_to_undef_seg : forall x n,
  undef_full x n |-- undef_seg x 0 n.
  Proof. exact (@GenericRecordArray.undef_full_to_undef_seg sizeA StoreStructstats_tAsElement.undef_cell). Qed.
  Lemma full_shape_to_seg_shape : forall x n,
  full_shape x n |-- seg_shape x 0 n.
  Proof. exact (@GenericRecordArray.full_shape_to_seg_shape A sizeA StoreStructstats_tAsElement.cell). Qed.
  Lemma mixed_full_to_mixed_seg : forall x n (l : list (option A)),
  mixed_full x n l |-- mixed_seg x 0 n l.
  Proof. exact (@GenericRecordArray.mixed_full_to_mixed_seg A sizeA StoreStructstats_tAsElement.cell StoreStructstats_tAsElement.undef_cell). Qed.
  Lemma seg_to_mixed_seg : forall x lo hi (l : list A),
  seg x lo hi l |-- mixed_seg x lo hi (map (@Some A) l).
  Proof. exact (@GenericRecordArray.seg_to_mixed_seg A sizeA StoreStructstats_tAsElement.cell StoreStructstats_tAsElement.undef_cell). Qed.
  Lemma full_to_mixed_seg : forall x n (l : list A),
  full x n l |-- mixed_seg x 0 n (map (@Some A) l).
  Proof. exact (@GenericRecordArray.full_to_mixed_seg A sizeA StoreStructstats_tAsElement.cell StoreStructstats_tAsElement.undef_cell). Qed.
  Lemma mixed_seg_to_seg : forall x lo hi (l : list A),
  mixed_seg x lo hi (map (@Some A) l) |-- seg x lo hi l.
  Proof. exact (@GenericRecordArray.mixed_seg_to_seg A sizeA StoreStructstats_tAsElement.cell StoreStructstats_tAsElement.undef_cell). Qed.
  Lemma missing_i_to_mixed_missing_i : forall x i lo hi (l : list A),
  missing_i x i lo hi l |-- mixed_missing_i x i lo hi (map (@Some A) l).
  Proof. exact (@GenericRecordArray.missing_i_to_mixed_missing_i A sizeA StoreStructstats_tAsElement.cell StoreStructstats_tAsElement.undef_cell). Qed.
  Lemma mixed_missing_i_to_missing_i : forall x i lo hi (l : list A),
  mixed_missing_i x i lo hi (map (@Some A) l) |-- missing_i x i lo hi l.
  Proof. exact (@GenericRecordArray.mixed_missing_i_to_missing_i A sizeA StoreStructstats_tAsElement.cell StoreStructstats_tAsElement.undef_cell). Qed.
  Lemma undef_seg_to_mixed_seg : forall x lo hi,
  undef_seg x lo hi |-- mixed_seg x lo hi (repeat None (Z.to_nat (hi - lo))).
  Proof. exact (@GenericRecordArray.undef_seg_to_mixed_seg A sizeA StoreStructstats_tAsElement.cell StoreStructstats_tAsElement.undef_cell). Qed.
  Lemma undef_full_to_mixed_seg : forall x n,
  undef_full x n |-- mixed_seg x 0 n (repeat None (Z.to_nat n)).
  Proof. exact (@GenericRecordArray.undef_full_to_mixed_seg A sizeA StoreStructstats_tAsElement.cell StoreStructstats_tAsElement.undef_cell). Qed.
  Lemma seg_shift : forall x lo mid hi (l : list A),
  seg x (lo + mid) (lo + hi) l --||-- seg (x + lo * sizeA) mid hi l.
  Proof. exact (@GenericRecordArray.seg_shift A sizeA StoreStructstats_tAsElement.cell). Qed.
  Lemma mixed_seg_shift : forall x lo mid hi (l : list (option A)),
  mixed_seg x (lo + mid) (lo + hi) l --||-- mixed_seg (x + lo * sizeA) mid hi l.
  Proof. exact (@GenericRecordArray.mixed_seg_shift A sizeA StoreStructstats_tAsElement.cell StoreStructstats_tAsElement.undef_cell). Qed.
  Lemma seg_0_shift : forall x lo hi (l : list A),
  seg x lo hi l --||-- seg (x + lo * sizeA) 0 (hi - lo) l.
  Proof. exact (@GenericRecordArray.seg_0_shift A sizeA StoreStructstats_tAsElement.cell). Qed.
  Lemma mixed_seg_0_shift : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l --||-- mixed_seg (x + lo * sizeA) 0 (hi - lo) l.
  Proof. exact (@GenericRecordArray.mixed_seg_0_shift A sizeA StoreStructstats_tAsElement.cell StoreStructstats_tAsElement.undef_cell). Qed.
  Lemma undef_seg_shift : forall x lo mid hi,
  undef_seg x (lo + mid) (lo + hi) --||-- undef_seg (x + lo * sizeA) mid hi.
  Proof. exact (@GenericRecordArray.undef_seg_shift sizeA StoreStructstats_tAsElement.undef_cell). Qed.
  Lemma undef_seg_0_shift : forall x lo hi,
  undef_seg x lo hi --||-- undef_seg (x + lo * sizeA) 0 (hi - lo).
  Proof. exact (@GenericRecordArray.undef_seg_0_shift sizeA StoreStructstats_tAsElement.undef_cell). Qed.
  Lemma seg_shape_shift : forall x lo mid hi,
  seg_shape x (lo + mid) (lo + hi) --||-- seg_shape (x + lo * sizeA) mid hi.
  Proof. exact (@GenericRecordArray.seg_shape_shift A sizeA StoreStructstats_tAsElement.cell). Qed.
  Lemma seg_shape_0_shift : forall x lo hi,
  seg_shape x lo hi --||-- seg_shape (x + lo * sizeA) 0 (hi - lo).
  Proof. exact (@GenericRecordArray.seg_shape_0_shift A sizeA StoreStructstats_tAsElement.cell). Qed.
  Lemma seg_to_full : forall x lo hi (l : list A),
  seg x lo hi l |-- full (x + lo * sizeA) (hi -
  lo) l.
  Proof. exact (@GenericRecordArray.seg_to_full A sizeA StoreStructstats_tAsElement.cell). Qed.
  Lemma mixed_seg_to_mixed_full : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- mixed_full (x + lo * sizeA) (hi - lo) l.
  Proof. exact (@GenericRecordArray.mixed_seg_to_mixed_full A sizeA StoreStructstats_tAsElement.cell StoreStructstats_tAsElement.undef_cell). Qed.
  Lemma mixed_full_to_full : forall x n (l : list A),
  mixed_full x n (map (@Some A) l) |-- full x n l.
  Proof. exact (@GenericRecordArray.mixed_full_to_full A sizeA StoreStructstats_tAsElement.cell StoreStructstats_tAsElement.undef_cell). Qed.
  Lemma full_to_mixed_full : forall x n (l : list A),
  full x n l |-- mixed_full x n (map (@Some A) l).
  Proof. exact (@GenericRecordArray.full_to_mixed_full A sizeA StoreStructstats_tAsElement.cell StoreStructstats_tAsElement.undef_cell). Qed.
  Lemma undef_full_to_mixed_full : forall x n,
  undef_full x n |-- mixed_full x n (repeat None (Z.to_nat n)).
  Proof. exact (@GenericRecordArray.undef_full_to_mixed_full A sizeA StoreStructstats_tAsElement.cell StoreStructstats_tAsElement.undef_cell). Qed.
  Lemma seg_to_undef_seg : forall x lo hi (l : list A),
  seg x lo hi l |-- undef_seg x lo hi.
  Proof. exact (@GenericRecordArray.seg_to_undef_seg A sizeA StoreStructstats_tAsElement.cell StoreStructstats_tAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_seg_to_undef_seg : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- undef_seg x lo hi.
  Proof. exact (@GenericRecordArray.mixed_seg_to_undef_seg A sizeA StoreStructstats_tAsElement.cell StoreStructstats_tAsElement.undef_cell cell_laws). Qed.
  Lemma seg_to_seg_shape : forall x lo hi (l : list A),
  seg x lo hi l |-- seg_shape x lo hi.
  Proof. exact (@GenericRecordArray.seg_to_seg_shape A sizeA StoreStructstats_tAsElement.cell). Qed.
  Lemma undef_seg_to_undef_full : forall x lo hi,
  undef_seg x lo hi |-- undef_full (x + lo * sizeA) (hi - lo).
  Proof. exact (@GenericRecordArray.undef_seg_to_undef_full sizeA StoreStructstats_tAsElement.undef_cell). Qed.
  Lemma seg_shape_to_full_shape : forall x lo hi,
  seg_shape x lo hi |-- full_shape (x + lo * sizeA) (hi - lo).
  Proof. exact (@GenericRecordArray.seg_shape_to_full_shape A sizeA StoreStructstats_tAsElement.cell). Qed.
  Lemma missing_i_to_seg_head : forall x lo hi a (l : list A),
  missing_i x lo lo hi (a :: l) |-- seg x (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.missing_i_to_seg_head A sizeA StoreStructstats_tAsElement.cell). Qed.
  Lemma mixed_missing_i_to_mixed_seg_head : forall x lo hi a (l : list (option A)),
  mixed_missing_i x lo lo hi (a :: l) |-- mixed_seg x (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.mixed_missing_i_to_mixed_seg_head A sizeA StoreStructstats_tAsElement.cell StoreStructstats_tAsElement.undef_cell). Qed.
  Lemma undef_missing_i_to_undef_seg_head : forall x lo hi,
  lo < hi ->
  undef_missing_i x lo lo hi |-- undef_seg x (lo + 1) hi.
  Proof. exact (@GenericRecordArray.undef_missing_i_to_undef_seg_head sizeA StoreStructstats_tAsElement.undef_cell). Qed.
  Lemma missing_i_shape_to_seg_shape_head : forall x lo hi,
  lo < hi ->
  missing_i_shape x lo lo hi |-- seg_shape x (lo + 1) hi.
  Proof. exact (@GenericRecordArray.missing_i_shape_to_seg_shape_head A sizeA StoreStructstats_tAsElement.cell). Qed.
  Lemma missing_i_to_seg_tail : forall x lo hi a (l : list A),
  missing_i x (hi - 1) lo hi (l ++ a :: nil) |-- seg x lo (hi - 1) l.
  Proof. exact (@GenericRecordArray.missing_i_to_seg_tail A sizeA StoreStructstats_tAsElement.cell). Qed.
  Lemma mixed_missing_i_to_mixed_seg_tail : forall x lo hi a (l : list (option A)),
  mixed_missing_i x (hi - 1) lo hi (l ++ a :: nil) |-- mixed_seg x lo (hi - 1) l.
  Proof. exact (@GenericRecordArray.mixed_missing_i_to_mixed_seg_tail A sizeA StoreStructstats_tAsElement.cell StoreStructstats_tAsElement.undef_cell). Qed.
  Lemma undef_missing_i_to_undef_seg_tail : forall x lo hi,
  lo < hi -> 
  undef_missing_i x (hi - 1) lo hi |-- undef_seg x lo (hi - 1).
  Proof. exact (@GenericRecordArray.undef_missing_i_to_undef_seg_tail sizeA StoreStructstats_tAsElement.undef_cell). Qed.
  Lemma missing_i_shape_to_seg_shape_tail : forall x lo hi,
  lo < hi -> 
  missing_i_shape x (hi - 1) lo hi |-- seg_shape x lo (hi - 1).
  Proof. exact (@GenericRecordArray.missing_i_shape_to_seg_shape_tail A sizeA StoreStructstats_tAsElement.cell). Qed.
  Lemma missing_i_to_undef_missing_i : forall x i lo hi (l : list A),
  missing_i x i lo hi l |-- undef_missing_i x i lo hi.
  Proof. exact (@GenericRecordArray.missing_i_to_undef_missing_i A sizeA StoreStructstats_tAsElement.cell StoreStructstats_tAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_missing_i_to_undef_missing_i : forall x i lo hi (l : list (option A)),
  mixed_missing_i x i lo hi l |-- undef_missing_i x i lo hi.
  Proof. exact (@GenericRecordArray.mixed_missing_i_to_undef_missing_i A sizeA StoreStructstats_tAsElement.cell StoreStructstats_tAsElement.undef_cell cell_laws). Qed.
  Lemma undef_missing_i_to_mixed_missing_i : forall x i lo hi,
  undef_missing_i x i lo hi |-- mixed_missing_i x i lo hi (repeat None (Z.to_nat (hi - lo))).
  Proof. exact (@GenericRecordArray.undef_missing_i_to_mixed_missing_i A sizeA StoreStructstats_tAsElement.cell StoreStructstats_tAsElement.undef_cell). Qed.
  Lemma missing_i_to_missing_i_shape : forall x i lo hi (l : list A),
  missing_i x i lo hi l |-- missing_i_shape x i lo hi.
  Proof. exact (@GenericRecordArray.missing_i_to_missing_i_shape A sizeA StoreStructstats_tAsElement.cell). Qed.
  Lemma full_to_undef_full : forall x n (l : list A),
  full x n l |-- undef_full x n.
  Proof. exact (@GenericRecordArray.full_to_undef_full A sizeA StoreStructstats_tAsElement.cell StoreStructstats_tAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_seg_to_undef_full : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- undef_full (x + lo * sizeA) (hi - lo).
  Proof. exact (@GenericRecordArray.mixed_seg_to_undef_full A sizeA StoreStructstats_tAsElement.cell StoreStructstats_tAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_full_to_undef_seg : forall x n (l : list (option A)),
  mixed_full x n l |-- undef_seg x 0 n.
  Proof. exact (@GenericRecordArray.mixed_full_to_undef_seg A sizeA StoreStructstats_tAsElement.cell StoreStructstats_tAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_full_to_undef_full : forall x n (l : list (option A)),
  mixed_full x n l |-- undef_full x n.
  Proof. exact (@GenericRecordArray.mixed_full_to_undef_full A sizeA StoreStructstats_tAsElement.cell StoreStructstats_tAsElement.undef_cell cell_laws). Qed.
  Lemma full_to_full_shape : forall x n (l : list A),
  full x n l |-- full_shape x n.
  Proof. exact (@GenericRecordArray.full_to_full_shape A sizeA StoreStructstats_tAsElement.cell). Qed.
  Lemma seg_shape_to_seg : forall x lo hi,
  seg_shape x lo hi |-- EX l : list A,
    “ Zlength l = hi - lo ” && seg x lo hi l.
  Proof. exact (@GenericRecordArray.seg_shape_to_seg A sizeA StoreStructstats_tAsElement.cell). Qed.
  Lemma full_shape_to_full : forall x n,
  full_shape x n |-- EX l : list A,
    “ Zlength l = n ” && full x n l.
  Proof. exact (@GenericRecordArray.full_shape_to_full A sizeA StoreStructstats_tAsElement.cell). Qed.
  Lemma seg_split_to_missing_i : forall x lo n m (l : list A) a,
  lo <= n < m ->
  seg x lo m l |-- StructPredstats_t (x + n * sizeA) (Znth (n - lo) l a) ** missing_i x n lo m l.
  Proof. exact (@GenericRecordArray.seg_split_to_missing_i A sizeA StoreStructstats_tAsElement.cell). Qed.
  Lemma full_split_to_missing_i : forall x n m (l : list A) a,
  0 <= n < m ->
  full x m l |-- StructPredstats_t (x + n * sizeA) (Znth n l a) ** missing_i x n 0 m l.
  Proof. exact (@GenericRecordArray.full_split_to_missing_i A sizeA StoreStructstats_tAsElement.cell). Qed.
  Lemma mixed_seg_split_to_mixed_missing_i : forall x lo n m (l : list (option A)) a,
  lo <= n < m ->
  mixed_seg x lo m l |-- mixed_at x n (Znth (n - lo) l a) ** mixed_missing_i x n lo m l.
  Proof. exact (@GenericRecordArray.mixed_seg_split_to_mixed_missing_i A sizeA StoreStructstats_tAsElement.cell StoreStructstats_tAsElement.undef_cell). Qed.
  Lemma mixed_full_split_to_mixed_missing_i : forall x n m (l : list (option A)) a,
  0 <= n < m ->
  mixed_full x m l |-- mixed_at x n (Znth n l a) ** mixed_missing_i x n 0 m l.
  Proof. exact (@GenericRecordArray.mixed_full_split_to_mixed_missing_i A sizeA StoreStructstats_tAsElement.cell StoreStructstats_tAsElement.undef_cell). Qed.
  Lemma missing_i_merge_to_seg : forall x lo n m a (l: list A),
  lo <= n < m ->
  StructPredstats_t (x + n * sizeA) a ** missing_i x n lo m l |-- seg x lo m (replace_Znth (n - lo) a l).
  Proof. exact (@GenericRecordArray.missing_i_merge_to_seg A sizeA StoreStructstats_tAsElement.cell). Qed.
  Lemma missing_i_merge_to_full : forall x n m a (l: list A),
  0 <= n < m ->
  StructPredstats_t (x + n * sizeA) a ** missing_i x n 0 m l |-- full x m (replace_Znth n a l).
  Proof. exact (@GenericRecordArray.missing_i_merge_to_full A sizeA StoreStructstats_tAsElement.cell). Qed.
  Lemma mixed_missing_i_merge_to_mixed_seg : forall x lo n m a (l: list (option A)),
  lo <= n < m ->
  mixed_at x n a ** mixed_missing_i x n lo m l |-- mixed_seg x lo m (replace_Znth (n - lo) a l).
  Proof. exact (@GenericRecordArray.mixed_missing_i_merge_to_mixed_seg A sizeA StoreStructstats_tAsElement.cell StoreStructstats_tAsElement.undef_cell). Qed.
  Lemma mixed_missing_i_merge_to_mixed_full : forall x n m a (l: list (option A)),
  0 <= n < m ->
  mixed_at x n a ** mixed_missing_i x n 0 m l |-- mixed_full x m (replace_Znth n a l).
  Proof. exact (@GenericRecordArray.mixed_missing_i_merge_to_mixed_full A sizeA StoreStructstats_tAsElement.cell StoreStructstats_tAsElement.undef_cell). Qed.
  Lemma undef_seg_split_to_undef_missing_i : forall x lo n m,
  lo <= n < m ->
  undef_seg x lo m |-- UndefStructPredstats_t (x + n * sizeA) ** undef_missing_i x n lo m.
  Proof. exact (@GenericRecordArray.undef_seg_split_to_undef_missing_i sizeA StoreStructstats_tAsElement.undef_cell). Qed.
  Lemma undef_full_split_to_undef_missing_i : forall x n m,
  0 <= n < m ->
  undef_full x m |-- UndefStructPredstats_t (x + n * sizeA) ** undef_missing_i x n 0 m.
  Proof. exact (@GenericRecordArray.undef_full_split_to_undef_missing_i sizeA StoreStructstats_tAsElement.undef_cell). Qed.
  Lemma undef_missing_i_merge_to_undef_seg : forall x lo n m,
  lo <= n < m ->
  UndefStructPredstats_t (x + n * sizeA) ** undef_missing_i x n lo m |-- undef_seg x lo m.
  Proof. exact (@GenericRecordArray.undef_missing_i_merge_to_undef_seg sizeA StoreStructstats_tAsElement.undef_cell). Qed.
  Lemma undef_missing_i_merge_to_undef_full : forall x n m,
  0 <= n < m ->
  UndefStructPredstats_t (x + n * sizeA) ** undef_missing_i x n 0 m |-- undef_full x m.
  Proof. exact (@GenericRecordArray.undef_missing_i_merge_to_undef_full sizeA StoreStructstats_tAsElement.undef_cell). Qed.
  Lemma mixed_seg_split_to_undef_missing_i : forall x lo n m (l : list (option A)),
  lo <= n < m ->
  mixed_seg x lo m l |-- UndefStructPredstats_t (x + n * sizeA) ** undef_missing_i x n lo m.
  Proof. exact (@GenericRecordArray.mixed_seg_split_to_undef_missing_i A sizeA StoreStructstats_tAsElement.cell StoreStructstats_tAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_full_split_to_undef_missing_i : forall x n m (l : list (option A)),
  0 <= n < m ->
  mixed_full x m l |-- UndefStructPredstats_t (x + n * sizeA) ** undef_missing_i x n 0 m.
  Proof. exact (@GenericRecordArray.mixed_full_split_to_undef_missing_i A sizeA StoreStructstats_tAsElement.cell StoreStructstats_tAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_missing_i_merge_to_undef_seg : forall x lo n m a (l: list (option A)),
  lo <= n < m ->
  mixed_at x n a ** mixed_missing_i x n lo m l |-- undef_seg x lo m.
  Proof. exact (@GenericRecordArray.mixed_missing_i_merge_to_undef_seg A sizeA StoreStructstats_tAsElement.cell StoreStructstats_tAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_missing_i_merge_to_undef_full : forall x n m a (l: list (option A)),
  0 <= n < m ->
  mixed_at x n a ** mixed_missing_i x n 0 m l |-- undef_full x m.
  Proof. exact (@GenericRecordArray.mixed_missing_i_merge_to_undef_full A sizeA StoreStructstats_tAsElement.cell StoreStructstats_tAsElement.undef_cell cell_laws). Qed.
  Lemma seg_shape_split_to_missing_i_shape : forall x lo n m,
  lo <= n < m ->
  seg_shape x lo m |-- EX a, StructPredstats_t (x + n * sizeA) a ** missing_i_shape x n lo m.
  Proof. exact (@GenericRecordArray.seg_shape_split_to_missing_i_shape A sizeA StoreStructstats_tAsElement.cell). Qed.
  Lemma full_shape_split_to_missing_i_shape : forall x n m,
  0 <= n < m ->
  full_shape x m |-- EX a, StructPredstats_t (x + n * sizeA) a ** missing_i_shape x n 0 m.
  Proof. exact (@GenericRecordArray.full_shape_split_to_missing_i_shape A sizeA StoreStructstats_tAsElement.cell). Qed.
  Lemma missing_i_shape_merge_to_seg_shape : forall x lo n m a,
  lo <= n < m ->
  StructPredstats_t (x + n * sizeA) a ** missing_i_shape x n lo m |-- seg_shape x lo m.
  Proof. exact (@GenericRecordArray.missing_i_shape_merge_to_seg_shape A sizeA StoreStructstats_tAsElement.cell). Qed.
  Lemma missing_i_shape_merge_to_full_shape : forall x n m a,
  0 <= n < m ->
  StructPredstats_t (x + n * sizeA) a ** missing_i_shape x n 0 m |-- full_shape x m.
  Proof. exact (@GenericRecordArray.missing_i_shape_merge_to_full_shape A sizeA StoreStructstats_tAsElement.cell). Qed.
  Lemma seg_split_to_seg : forall x lo mid hi (l : list A),
  lo <= mid <= hi ->
  seg x lo hi l |-- seg x lo mid (sublist 0 (mid - lo) l) ** seg x mid hi (sublist (mid - lo) (hi - lo) l).
  Proof. exact (@GenericRecordArray.seg_split_to_seg A sizeA StoreStructstats_tAsElement.cell). Qed.
  Lemma undef_seg_split_to_undef_seg : forall x lo mid hi,
  lo <= mid <= hi ->
  undef_seg x lo hi |-- undef_seg x lo mid ** undef_seg x mid hi.
  Proof. exact (@GenericRecordArray.undef_seg_split_to_undef_seg sizeA StoreStructstats_tAsElement.undef_cell). Qed.
  Lemma seg_shape_split_to_seg_shape : forall x lo mid hi,
  lo <= mid <= hi ->
  seg_shape x lo hi |-- seg_shape x lo mid ** seg_shape x mid hi.
  Proof. exact (@GenericRecordArray.seg_shape_split_to_seg_shape A sizeA StoreStructstats_tAsElement.cell). Qed.
  Lemma mixed_seg_split_to_mixed_seg : forall x lo mid hi (l : list (option A)),
  lo <= mid <= hi ->
  mixed_seg x lo hi l |--
  mixed_seg x lo mid (sublist 0 (mid - lo) l) ** mixed_seg x mid hi (sublist (mid - lo) (hi - lo) l).
  Proof. exact (@GenericRecordArray.mixed_seg_split_to_mixed_seg A sizeA StoreStructstats_tAsElement.cell StoreStructstats_tAsElement.undef_cell). Qed.
  Lemma full_split_to_seg : forall x n m (l : list A),
  0 <= n <= m ->
  full x m l |--
  seg x 0 n (sublist 0 n l) ** seg x n m (sublist n m l).
  Proof. exact (@GenericRecordArray.full_split_to_seg A sizeA StoreStructstats_tAsElement.cell). Qed.
  Lemma mixed_full_split_to_mixed_seg : forall x n m (l : list (option A)),
  0 <= n <= m ->
  mixed_full x m l |--
  mixed_seg x 0 n (sublist 0 n l) ** mixed_seg x n m (sublist n m l).
  Proof. exact (@GenericRecordArray.mixed_full_split_to_mixed_seg A sizeA StoreStructstats_tAsElement.cell StoreStructstats_tAsElement.undef_cell). Qed.
  Lemma full_split_to_full : forall x n m (l : list A),
  0 <= n <= m ->
  full x m l |--
  full x n (sublist 0 n l) ** full (x + n * sizeA) (m - n) (sublist n m l).
  Proof. exact (@GenericRecordArray.full_split_to_full A sizeA StoreStructstats_tAsElement.cell). Qed.
  Lemma mixed_full_split_to_mixed_full : forall x n m (l : list (option A)),
  0 <= n <= m ->
  mixed_full x m l |--
  mixed_full x n (sublist 0 n l) ** mixed_full (x + n * sizeA) (m - n) (sublist n m l).
  Proof. exact (@GenericRecordArray.mixed_full_split_to_mixed_full A sizeA StoreStructstats_tAsElement.cell StoreStructstats_tAsElement.undef_cell). Qed.
  Lemma undef_full_split_to_undef_seg : forall x n m,
  0 <= n <= m ->
  undef_full x m |--
  undef_seg x 0 n ** undef_seg x n m.
  Proof. exact (@GenericRecordArray.undef_full_split_to_undef_seg sizeA StoreStructstats_tAsElement.undef_cell). Qed.
  Lemma undef_full_split_to_undef_full : forall x n m,
  0 <= n <= m ->
  undef_full x m |--
  undef_full x n ** undef_full (x + n * sizeA) (m - n).
  Proof. exact (@GenericRecordArray.undef_full_split_to_undef_full sizeA StoreStructstats_tAsElement.undef_cell). Qed.
  Lemma full_shape_split_to_seg_shape : forall x n m,
  0 <= n <= m ->
  full_shape x m |--
  seg_shape x 0 n ** seg_shape x n m.
  Proof. exact (@GenericRecordArray.full_shape_split_to_seg_shape A sizeA StoreStructstats_tAsElement.cell). Qed.
  Lemma full_shape_split_to_full_shape : forall x n m,
  0 <= n <= m ->
  full_shape x m |--
  full_shape x n ** full_shape (x + n * sizeA) (m - n).
  Proof. exact (@GenericRecordArray.full_shape_split_to_full_shape A sizeA StoreStructstats_tAsElement.cell). Qed.
  Lemma seg_merge_to_seg : forall x lo mid hi (l1 l2 : list A),
  lo <= mid <= hi ->
  seg x lo mid l1 ** seg x mid hi l2 |-- seg x lo hi (l1 ++ l2).
  Proof. exact (@GenericRecordArray.seg_merge_to_seg A sizeA StoreStructstats_tAsElement.cell). Qed.
  Lemma mixed_seg_merge_to_mixed_seg : forall x lo mid hi (l1 l2 : list (option A)),
  lo <= mid <= hi ->
  mixed_seg x lo mid l1 ** mixed_seg x mid hi l2 |-- mixed_seg x lo hi (l1 ++ l2).
  Proof. exact (@GenericRecordArray.mixed_seg_merge_to_mixed_seg A sizeA StoreStructstats_tAsElement.cell StoreStructstats_tAsElement.undef_cell). Qed.
  Lemma undef_seg_merge_to_undef_seg : forall x lo mid hi,
  lo <= mid <= hi ->
  undef_seg x lo mid ** undef_seg x mid hi |-- undef_seg x lo hi.
  Proof. exact (@GenericRecordArray.undef_seg_merge_to_undef_seg sizeA StoreStructstats_tAsElement.undef_cell). Qed.
  Lemma seg_shape_merge_to_seg_shape : forall x lo mid hi,
  lo <= mid <= hi ->
  seg_shape x lo mid ** seg_shape x mid hi |-- seg_shape x lo hi.
  Proof. exact (@GenericRecordArray.seg_shape_merge_to_seg_shape A sizeA StoreStructstats_tAsElement.cell). Qed.
  Lemma seg_merge_to_full : forall x lo mid hi (l1 l2 : list A),
  lo <= mid <= hi ->
  seg x lo mid l1 ** seg x mid hi l2 |-- full (x + lo * sizeA) (hi - lo) (l1 ++ l2).
  Proof. exact (@GenericRecordArray.seg_merge_to_full A sizeA StoreStructstats_tAsElement.cell). Qed.
  Lemma mixed_seg_merge_to_mixed_full : forall x lo mid hi (l1 l2 : list (option A)),
  lo <= mid <= hi ->
  mixed_seg x lo mid l1 ** mixed_seg x mid hi l2 |-- mixed_full (x + lo * sizeA) (hi - lo) (l1 ++ l2).
  Proof. exact (@GenericRecordArray.mixed_seg_merge_to_mixed_full A sizeA StoreStructstats_tAsElement.cell StoreStructstats_tAsElement.undef_cell). Qed.
  Lemma full_merge_to_full : forall x n m (l1 l2 : list A),
  0 <= n <= m ->
  full x n l1 ** full (x + n * sizeA) (m - n) l2 |-- full x m (l1 ++ l2).
  Proof. exact (@GenericRecordArray.full_merge_to_full A sizeA StoreStructstats_tAsElement.cell). Qed.
  Lemma full_snoc : forall x n (l : list A) a,
  0 <= n -> Zlength l = n ->
  full x n l ** StructPredstats_t (x + n * sizeA) a |-- full x (n + 1) (l ++ a :: nil).
  Proof. exact (@GenericRecordArray.full_snoc A sizeA StoreStructstats_tAsElement.cell). Qed.
  Lemma missing_i_replace_same : forall x i lo hi (l : list A) a,
  lo <= i < hi -> Zlength l = hi - lo ->
  missing_i x i lo hi l |--
  missing_i x i lo hi (replace_Znth (i - lo) a l).
  Proof. exact (@GenericRecordArray.missing_i_replace_same A sizeA StoreStructstats_tAsElement.cell). Qed.
  Lemma mixed_full_merge_to_mixed_full : forall x n m (l1 l2 : list (option A)),
  0 <= n <= m ->
  mixed_full x n l1 ** mixed_full (x + n * sizeA) (m - n) l2 |-- mixed_full x m (l1 ++ l2).
  Proof. exact (@GenericRecordArray.mixed_full_merge_to_mixed_full A sizeA StoreStructstats_tAsElement.cell StoreStructstats_tAsElement.undef_cell). Qed.
  Lemma undef_seg_merge_to_undef_full : forall x lo mid hi,
  lo <= mid <= hi ->
  undef_seg x lo mid ** undef_seg x mid hi |-- undef_full (x + lo * sizeA) (hi - lo).
  Proof. exact (@GenericRecordArray.undef_seg_merge_to_undef_full sizeA StoreStructstats_tAsElement.undef_cell). Qed.
  Lemma undef_full_merge_to_undef_full : forall x n m,
  0 <= n <= m ->
  undef_full x n ** undef_full (x + n * sizeA) (m - n) |-- undef_full x m.
  Proof. exact (@GenericRecordArray.undef_full_merge_to_undef_full sizeA StoreStructstats_tAsElement.undef_cell). Qed.
  Lemma seg_shape_merge_to_full_shape : forall x lo mid hi,
  lo <= mid <= hi ->
  seg_shape x lo mid ** seg_shape x mid hi |-- full_shape (x + lo * sizeA) (hi - lo).
  Proof. exact (@GenericRecordArray.seg_shape_merge_to_full_shape A sizeA StoreStructstats_tAsElement.cell). Qed.
  Lemma full_shape_merge_to_full_shape : forall x n m,
  0 <= n <= m ->
  full_shape x n ** full_shape (x + n * sizeA) (m - n) |-- full_shape x m.
  Proof. exact (@GenericRecordArray.full_shape_merge_to_full_shape A sizeA StoreStructstats_tAsElement.cell). Qed.
  Lemma seg_shape_to_undef_seg : forall x lo hi,
  seg_shape x lo hi |-- undef_seg x lo hi.
  Proof. exact (@GenericRecordArray.seg_shape_to_undef_seg A sizeA StoreStructstats_tAsElement.cell StoreStructstats_tAsElement.undef_cell cell_laws). Qed.
  Lemma full_shape_to_undef_full : forall x n,
  full_shape x n |-- undef_full x n.
  Proof. exact (@GenericRecordArray.full_shape_to_undef_full A sizeA StoreStructstats_tAsElement.cell StoreStructstats_tAsElement.undef_cell cell_laws). Qed.
  Lemma undef_seg_to_align : forall x lo hi,
  undef_seg x lo hi |-- store_align_n ((hi - lo) * sizeA).
  Proof. exact (@GenericRecordArray.undef_seg_to_align A sizeA StoreStructstats_tAsElement.cell StoreStructstats_tAsElement.undef_cell cell_laws). Qed.
  Lemma seg_to_align : forall x lo hi (l : list A),
  seg x lo hi l |-- store_align_n ((hi - lo) * sizeA) .
  Proof. exact (@GenericRecordArray.seg_to_align A sizeA StoreStructstats_tAsElement.cell StoreStructstats_tAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_seg_to_align : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- store_align_n ((hi - lo) * sizeA).
  Proof. exact (@GenericRecordArray.mixed_seg_to_align A sizeA StoreStructstats_tAsElement.cell StoreStructstats_tAsElement.undef_cell cell_laws). Qed.
  Lemma seg_shape_to_align : forall x lo hi,
  seg_shape x lo hi |-- store_align_n ((hi - lo) * sizeA).
  Proof. exact (@GenericRecordArray.seg_shape_to_align A sizeA StoreStructstats_tAsElement.cell StoreStructstats_tAsElement.undef_cell cell_laws). Qed.
  Lemma full_to_align : forall x n (l : list A),
  full x n l |-- store_align_n (n * sizeA).
  Proof. exact (@GenericRecordArray.full_to_align A sizeA StoreStructstats_tAsElement.cell StoreStructstats_tAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_full_to_align : forall x n (l : list (option A)),
  mixed_full x n l |-- store_align_n (n * sizeA).
  Proof. exact (@GenericRecordArray.mixed_full_to_align A sizeA StoreStructstats_tAsElement.cell StoreStructstats_tAsElement.undef_cell cell_laws). Qed.
  Lemma undef_full_to_align : forall x n,
  undef_full x n |-- store_align_n (n * sizeA).
  Proof. exact (@GenericRecordArray.undef_full_to_align A sizeA StoreStructstats_tAsElement.cell StoreStructstats_tAsElement.undef_cell cell_laws). Qed.
  Lemma full_shape_to_align : forall x n,
  full_shape x n |-- store_align_n (n * sizeA).
  Proof. exact (@GenericRecordArray.full_shape_to_align A sizeA StoreStructstats_tAsElement.cell StoreStructstats_tAsElement.undef_cell cell_laws). Qed.
  Lemma undef_full_valid : forall x n,
  undef_full x n |-- “ 0 <= n ”.
  Proof. exact (@GenericRecordArray.undef_full_valid sizeA StoreStructstats_tAsElement.undef_cell). Qed.
  Lemma full_shape_valid : forall x n,
  full_shape x n |-- “ 0 <= n ”.
  Proof. exact (@GenericRecordArray.full_shape_valid A sizeA StoreStructstats_tAsElement.cell). Qed.
  Lemma seg_length_range : forall x lo hi (l : list A),
  seg x lo hi l |-- “ 0 <= (hi - lo) * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.seg_length_range A sizeA StoreStructstats_tAsElement.cell StoreStructstats_tAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_seg_length_range : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- “ 0 <= (hi - lo) * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.mixed_seg_length_range A sizeA StoreStructstats_tAsElement.cell StoreStructstats_tAsElement.undef_cell cell_laws). Qed.
  Lemma undef_seg_length_range : forall x lo hi,
  undef_seg x lo hi |-- “ 0 <= (hi - lo) * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.undef_seg_length_range A sizeA StoreStructstats_tAsElement.cell StoreStructstats_tAsElement.undef_cell cell_laws). Qed.
  Lemma seg_shape_length_range : forall x lo hi,
  seg_shape x lo hi |-- “ 0 <= (hi - lo) * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.seg_shape_length_range A sizeA StoreStructstats_tAsElement.cell StoreStructstats_tAsElement.undef_cell cell_laws). Qed.
  Lemma full_length_range : forall x n (l : list A),
  full x n l |-- “ 0 <= n * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.full_length_range A sizeA StoreStructstats_tAsElement.cell StoreStructstats_tAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_full_length_range : forall x n (l : list (option A)),
  mixed_full x n l |-- “ 0 <= n * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.mixed_full_length_range A sizeA StoreStructstats_tAsElement.cell StoreStructstats_tAsElement.undef_cell cell_laws). Qed.
  Lemma undef_full_length_range : forall x n,
  undef_full x n |-- “ 0 <= n * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.undef_full_length_range A sizeA StoreStructstats_tAsElement.cell StoreStructstats_tAsElement.undef_cell cell_laws). Qed.
  Lemma full_shape_length_range : forall x n,
  full_shape x n |-- “ 0 <= n * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.full_shape_length_range A sizeA StoreStructstats_tAsElement.cell StoreStructstats_tAsElement.undef_cell cell_laws). Qed.
  End GenericArray.
Ltac ArraySimplify :=
  repeat progress (
    match goal with
      | |- context [seg ?x ?lo ?hi nil] => rewrite (seg_empty x lo hi)
      | |- context [mixed_seg ?x ?lo ?hi nil] => rewrite (mixed_seg_empty x lo hi)
      | |- context [undef_seg ?x ?lo ?lo] => rewrite (undef_seg_empty x lo)
      | |- context [seg_shape ?x ?lo ?lo] => rewrite (seg_shape_empty x lo)
      | |- context [seg ?x ?lo ?hi (?a :: ?l)] => rewrite (seg_unfold x lo hi l a)
      | |- context [mixed_seg ?x ?lo ?hi (?a :: ?l)] => rewrite (mixed_seg_unfold x lo hi l a)
      | |- context [missing_i ?x ?i ?lo ?hi nil] => rewrite (missing_i_empty x i lo hi)
      | |- context [mixed_missing_i ?x ?i ?lo ?hi nil] => rewrite (mixed_missing_i_empty x i lo hi)
      | |- context [undef_missing_i ?x ?i ?lo ?lo] => rewrite (undef_missing_i_empty x i lo)
      | |- context [missing_i_shape ?x ?i ?lo ?lo] => rewrite (missing_i_shape_empty x i lo)
      | |- context [missing_i ?x ?i ?lo ?hi (?a :: ?l)] => rewrite (missing_i_unfold x i lo hi l a)
      | |- context [mixed_missing_i ?x ?i ?lo ?hi (?a :: ?l)] => rewrite (mixed_missing_i_unfold x i lo hi l a)
      | |- context [full ?x ?n nil] => rewrite (full_empty x n)
      | |- context [mixed_full ?x ?n nil] => rewrite (mixed_full_empty x n)
      | |- context [undef_full ?x 0] => rewrite (undef_full_empty x)
      | |- context [full_shape ?x 0] => rewrite (full_shape_empty x)
      | |- context [full ?x ?n (?a :: ?l)] => rewrite (full_unfold x n l a)
      | |- context [mixed_full ?x ?n (?a :: ?l)] => rewrite (mixed_full_unfold x n l a)
      | |- context [undef_full ?x (?n + 1)] => rewrite (undef_full_unfold x n)
      | |- context [full_shape ?x (?n + 1)] => rewrite (full_shape_unfold x n)
    end).
End Structstats_tArray.

Section stats_tByteProofs.
Context {recordCEnv : CEnv}.
Existing Instance recordCEnv.
Context {recordLayout : @RecordLayoutstats_t recordCEnv ProgramArch.pointer_model}.
Existing Instance recordLayout.

Lemma undefstore_Predstats_t_to_uchar_full : forall x,
  UndefStructPredstats_t x |-- UCharArray.undef_full x 88.
Proof.
  intros. unfold UndefStructPredstats_t, StructPaddingstats_t.
  sep_apply union_undef_uint64_to_uchar_full.
  sep_apply union_undef_uint64_to_uchar_full.
  sep_apply union_undef_uint64_to_uchar_full.
  sep_apply union_undef_uint64_to_uchar_full.
  sep_apply union_undef_uint64_to_uchar_full.
  sep_apply union_undef_uint64_to_uchar_full.
  sep_apply union_undef_uint64_to_uchar_full.
  sep_apply union_undef_uint64_to_uchar_full.
  sep_apply union_undef_uint64_to_uchar_full.
  sep_apply union_undef_uint64_to_uchar_full.
  sep_apply union_undef_uint64_to_uchar_full.
  try rewrite sizeof_uint64; try rewrite sizeof_uint64; try rewrite sizeof_uint64; try rewrite sizeof_uint64; try rewrite sizeof_uint64; try rewrite sizeof_uint64; try rewrite sizeof_uint64; try rewrite sizeof_uint64; try rewrite sizeof_uint64; try rewrite sizeof_uint64; try rewrite sizeof_uint64; 
  try rewrite record_eval_addr_expr_struct_stats_t_starts; try rewrite record_eval_addr_expr_struct_stats_t_decisions; try rewrite record_eval_addr_expr_struct_stats_t_propagations; try rewrite record_eval_addr_expr_struct_stats_t_inspects; try rewrite record_eval_addr_expr_struct_stats_t_conflicts; try rewrite record_eval_addr_expr_struct_stats_t_clauses; try rewrite record_eval_addr_expr_struct_stats_t_clauses_literals; try rewrite record_eval_addr_expr_struct_stats_t_learnts; try rewrite record_eval_addr_expr_struct_stats_t_learnts_literals; try rewrite record_eval_addr_expr_struct_stats_t_max_literals; try rewrite record_eval_addr_expr_struct_stats_t_tot_literals; try lia.
  eapply derivable1_trans with (y := union_uchar_chunks x (cons 8 (cons 8 (cons 8 (cons 8 (cons 8 (cons 8 (cons 8 (cons 8 (cons 8 (cons 8 (cons 8 (nil))))))))))))).
  - cbn [union_uchar_chunks].
    try rewrite UCharArray.undef_full_empty.
    try replace (x + 0) with x by lia.
    try replace ((x + 8)) with (x + 8) by lia.
    try replace (((x + 8) + 8)) with (x + 16) by lia.
    try replace (((x + 16) + 8)) with (x + 24) by lia.
    try replace (((x + 24) + 8)) with (x + 32) by lia.
    try replace (((x + 32) + 8)) with (x + 40) by lia.
    try replace (((x + 40) + 8)) with (x + 48) by lia.
    try replace (((x + 48) + 8)) with (x + 56) by lia.
    try replace (((x + 56) + 8)) with (x + 64) by lia.
    try replace (((x + 64) + 8)) with (x + 72) by lia.
    try replace (((x + 72) + 8)) with (x + 80) by lia.
    cancel; entailer!.
  - eapply derivable1_trans.
    + apply union_uchar_chunks_to_full. repeat constructor; lia.
    + cbn [union_uchar_chunks_size]. entailer!.
Qed.

Lemma uchar_full_to_undefstore_Predstats_t : forall x,
  aligned 8 x ->
  UCharArray.undef_full x 88 |-- UndefStructPredstats_t x.
Proof.
  intros x Hx.
  eapply derivable1_trans with (y := union_uchar_chunks x (cons 8 (cons 8 (cons 8 (cons 8 (cons 8 (cons 8 (cons 8 (cons 8 (cons 8 (cons 8 (cons 8 (nil))))))))))))).
  - cbn [union_uchar_chunks_size].
    apply (union_uchar_full_to_chunks x (cons 8 (cons 8 (cons 8 (cons 8 (cons 8 (cons 8 (cons 8 (cons 8 (cons 8 (cons 8 (cons 8 (nil))))))))))))). repeat constructor; lia.
  - unfold UndefStructPredstats_t, StructPaddingstats_t. cbn [union_uchar_chunks].
    try rewrite UCharArray.undef_full_empty.
    try rewrite record_eval_addr_expr_struct_stats_t_starts; try rewrite record_eval_addr_expr_struct_stats_t_decisions; try rewrite record_eval_addr_expr_struct_stats_t_propagations; try rewrite record_eval_addr_expr_struct_stats_t_inspects; try rewrite record_eval_addr_expr_struct_stats_t_conflicts; try rewrite record_eval_addr_expr_struct_stats_t_clauses; try rewrite record_eval_addr_expr_struct_stats_t_clauses_literals; try rewrite record_eval_addr_expr_struct_stats_t_learnts; try rewrite record_eval_addr_expr_struct_stats_t_learnts_literals; try rewrite record_eval_addr_expr_struct_stats_t_max_literals; try rewrite record_eval_addr_expr_struct_stats_t_tot_literals; try lia.
    try replace (x + 0) with x by lia.
    try replace ((x + 8)) with (x + 8) by lia.
    try replace (((x + 8) + 8)) with (x + 16) by lia.
    try replace (((x + 16) + 8)) with (x + 24) by lia.
    try replace (((x + 24) + 8)) with (x + 32) by lia.
    try replace (((x + 32) + 8)) with (x + 40) by lia.
    try replace (((x + 40) + 8)) with (x + 48) by lia.
    try replace (((x + 48) + 8)) with (x + 56) by lia.
    try replace (((x + 56) + 8)) with (x + 64) by lia.
    try replace (((x + 64) + 8)) with (x + 72) by lia.
    try replace (((x + 72) + 8)) with (x + 80) by lia.
  sep_apply (union_uchar_full_to_undef_uint64 (x) ltac:(apply (union_aligned_weaken 8 8 x); [lia | lia | reflexivity | assumption])).
  sep_apply (union_uchar_full_to_undef_uint64 (x + 8) ltac:(apply (union_aligned_add_stride 8 x 8); [lia | apply (union_aligned_weaken 8 8 x); [lia | lia | reflexivity | assumption] | reflexivity])).
  sep_apply (union_uchar_full_to_undef_uint64 (x + 16) ltac:(apply (union_aligned_add_stride 8 x 16); [lia | apply (union_aligned_weaken 8 8 x); [lia | lia | reflexivity | assumption] | reflexivity])).
  sep_apply (union_uchar_full_to_undef_uint64 (x + 24) ltac:(apply (union_aligned_add_stride 8 x 24); [lia | apply (union_aligned_weaken 8 8 x); [lia | lia | reflexivity | assumption] | reflexivity])).
  sep_apply (union_uchar_full_to_undef_uint64 (x + 32) ltac:(apply (union_aligned_add_stride 8 x 32); [lia | apply (union_aligned_weaken 8 8 x); [lia | lia | reflexivity | assumption] | reflexivity])).
  sep_apply (union_uchar_full_to_undef_uint64 (x + 40) ltac:(apply (union_aligned_add_stride 8 x 40); [lia | apply (union_aligned_weaken 8 8 x); [lia | lia | reflexivity | assumption] | reflexivity])).
  sep_apply (union_uchar_full_to_undef_uint64 (x + 48) ltac:(apply (union_aligned_add_stride 8 x 48); [lia | apply (union_aligned_weaken 8 8 x); [lia | lia | reflexivity | assumption] | reflexivity])).
  sep_apply (union_uchar_full_to_undef_uint64 (x + 56) ltac:(apply (union_aligned_add_stride 8 x 56); [lia | apply (union_aligned_weaken 8 8 x); [lia | lia | reflexivity | assumption] | reflexivity])).
  sep_apply (union_uchar_full_to_undef_uint64 (x + 64) ltac:(apply (union_aligned_add_stride 8 x 64); [lia | apply (union_aligned_weaken 8 8 x); [lia | lia | reflexivity | assumption] | reflexivity])).
  sep_apply (union_uchar_full_to_undef_uint64 (x + 72) ltac:(apply (union_aligned_add_stride 8 x 72); [lia | apply (union_aligned_weaken 8 8 x); [lia | lia | reflexivity | assumption] | reflexivity])).
  sep_apply (union_uchar_full_to_undef_uint64 (x + 80) ltac:(apply (union_aligned_add_stride 8 x 80); [lia | apply (union_aligned_weaken 8 8 x); [lia | lia | reflexivity | assumption] | reflexivity])).
    cbn. cancel; entailer!.
Qed.

End stats_tByteProofs.

Section solver_tPredicates.
Context {recordCEnv : CEnv}.
Existing Instance recordCEnv.
Context {recordLayout : @RecordLayoutsolver_t recordCEnv ProgramArch.pointer_model}.
Existing Instance recordLayout.

Definition StructPaddingsolver_t (x : Z) : Assertion :=
  (UCharArray.undef_full (x + 172) 4)
  ** (UCharArray.undef_full (x + 196) 4)
.

Lemma StructPaddingsolver_t_to_align : forall x,
  StructPaddingsolver_t x |-- store_align_n 8.
Proof.
  intros. unfold StructPaddingsolver_t.
  sep_apply UCharArray.undef_full_to_align.
  try rewrite sizeof_uchar.
  replace (4 * 1) with 4 by lia.
  sep_apply UCharArray.undef_full_to_align.
  try rewrite sizeof_uchar.
  replace (4 * 1) with 4 by lia.
  sep_apply (store_align_merge 4 4).
  change (store_align_n 8 |-- store_align_n 8).
  entailer!.
Qed.

Definition StructPredsolver_t (x : Z) (v : Recordsolver_t) : Assertion :=
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "solver_t")) "size"))) # Int  |-> v.(solver_t_size)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "solver_t")) "cap"))) # Int  |-> v.(solver_t_cap)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "solver_t")) "qhead"))) # Int  |-> v.(solver_t_qhead)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "solver_t")) "qtail"))) # Int  |-> v.(solver_t_qtail)) **
  (StructPredvecp_t (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "solver_t")) "clauses"))) v.(solver_t_clauses)) **
  (StructPredvecp_t (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "solver_t")) "learnts"))) v.(solver_t_learnts)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "solver_t")) "var_inc"))) # Double  |-> v.(solver_t_var_inc)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "solver_t")) "var_decay"))) # Double  |-> v.(solver_t_var_decay)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "solver_t")) "cla_inc"))) # Float  |-> v.(solver_t_cla_inc)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "solver_t")) "cla_decay"))) # Float  |-> v.(solver_t_cla_decay)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "solver_t")) "wlists"))) # Ptr  |-> v.(solver_t_wlists)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "solver_t")) "activity"))) # Ptr  |-> v.(solver_t_activity)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "solver_t")) "assigns"))) # Ptr  |-> v.(solver_t_assigns)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "solver_t")) "orderpos"))) # Ptr  |-> v.(solver_t_orderpos)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "solver_t")) "reasons"))) # Ptr  |-> v.(solver_t_reasons)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "solver_t")) "levels"))) # Ptr  |-> v.(solver_t_levels)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "solver_t")) "trail"))) # Ptr  |-> v.(solver_t_trail)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "solver_t")) "binary"))) # Ptr  |-> v.(solver_t_binary)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "solver_t")) "tags"))) # Ptr  |-> v.(solver_t_tags)) **
  (StructPredveci_t (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "solver_t")) "tagged"))) v.(solver_t_tagged)) **
  (StructPredveci_t (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "solver_t")) "stack"))) v.(solver_t_stack)) **
  (StructPredveci_t (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "solver_t")) "order"))) v.(solver_t_order)) **
  (StructPredveci_t (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "solver_t")) "trail_lim"))) v.(solver_t_trail_lim)) **
  (StructPredveci_t (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "solver_t")) "model"))) v.(solver_t_model)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "solver_t")) "root_level"))) # Int  |-> v.(solver_t_root_level)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "solver_t")) "simpdb_assigns"))) # Int  |-> v.(solver_t_simpdb_assigns)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "solver_t")) "simpdb_props"))) # Int  |-> v.(solver_t_simpdb_props)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "solver_t")) "random_seed"))) # Double  |-> v.(solver_t_random_seed)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "solver_t")) "progress_estimate"))) # Double  |-> v.(solver_t_progress_estimate)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "solver_t")) "verbosity"))) # Int  |-> v.(solver_t_verbosity)) **
  (StructPredstats_t (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "solver_t")) "stats"))) v.(solver_t_stats)) **
  (StructPaddingsolver_t x).

Definition UndefStructPredsolver_t (x : Z) : Assertion :=
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "solver_t")) "size"))) # Int  |->_) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "solver_t")) "cap"))) # Int  |->_) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "solver_t")) "qhead"))) # Int  |->_) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "solver_t")) "qtail"))) # Int  |->_) **
  (UndefStructPredvecp_t (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "solver_t")) "clauses")))) **
  (UndefStructPredvecp_t (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "solver_t")) "learnts")))) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "solver_t")) "var_inc"))) # Double  |->_) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "solver_t")) "var_decay"))) # Double  |->_) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "solver_t")) "cla_inc"))) # Float  |->_) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "solver_t")) "cla_decay"))) # Float  |->_) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "solver_t")) "wlists"))) # Ptr  |->_) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "solver_t")) "activity"))) # Ptr  |->_) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "solver_t")) "assigns"))) # Ptr  |->_) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "solver_t")) "orderpos"))) # Ptr  |->_) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "solver_t")) "reasons"))) # Ptr  |->_) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "solver_t")) "levels"))) # Ptr  |->_) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "solver_t")) "trail"))) # Ptr  |->_) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "solver_t")) "binary"))) # Ptr  |->_) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "solver_t")) "tags"))) # Ptr  |->_) **
  (UndefStructPredveci_t (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "solver_t")) "tagged")))) **
  (UndefStructPredveci_t (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "solver_t")) "stack")))) **
  (UndefStructPredveci_t (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "solver_t")) "order")))) **
  (UndefStructPredveci_t (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "solver_t")) "trail_lim")))) **
  (UndefStructPredveci_t (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "solver_t")) "model")))) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "solver_t")) "root_level"))) # Int  |->_) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "solver_t")) "simpdb_assigns"))) # Int  |->_) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "solver_t")) "simpdb_props"))) # Int  |->_) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "solver_t")) "random_seed"))) # Double  |->_) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "solver_t")) "progress_estimate"))) # Double  |->_) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "solver_t")) "verbosity"))) # Int  |->_) **
  (UndefStructPredstats_t (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "solver_t")) "stats")))) **
  (StructPaddingsolver_t x).

Lemma store_Predsolver_t_to_undef : forall x v,
  StructPredsolver_t x v |-- UndefStructPredsolver_t x.
Proof.
  intros.
  unfold StructPredsolver_t, UndefStructPredsolver_t.
  sep_apply store_int_undef_store_int.
  sep_apply store_int_undef_store_int.
  sep_apply store_int_undef_store_int.
  sep_apply store_int_undef_store_int.
  sep_apply store_Predvecp_t_to_undef.
  sep_apply store_Predvecp_t_to_undef.
  sep_apply store_double_undef_store_double.
  sep_apply store_double_undef_store_double.
  sep_apply store_float_undef_store_float.
  sep_apply store_float_undef_store_float.
  sep_apply store_ptr_undef_store_ptr.
  sep_apply store_ptr_undef_store_ptr.
  sep_apply store_ptr_undef_store_ptr.
  sep_apply store_ptr_undef_store_ptr.
  sep_apply store_ptr_undef_store_ptr.
  sep_apply store_ptr_undef_store_ptr.
  sep_apply store_ptr_undef_store_ptr.
  sep_apply store_ptr_undef_store_ptr.
  sep_apply store_ptr_undef_store_ptr.
  sep_apply store_Predveci_t_to_undef.
  sep_apply store_Predveci_t_to_undef.
  sep_apply store_Predveci_t_to_undef.
  sep_apply store_Predveci_t_to_undef.
  sep_apply store_Predveci_t_to_undef.
  sep_apply store_int_undef_store_int.
  sep_apply store_int_undef_store_int.
  sep_apply store_int_undef_store_int.
  sep_apply store_double_undef_store_double.
  sep_apply store_double_undef_store_double.
  sep_apply store_int_undef_store_int.
  sep_apply store_Predstats_t_to_undef.
  cancel.
Qed.

Lemma undefstore_Predsolver_t_to_align : forall x,
  UndefStructPredsolver_t x |-- store_align_n 288.
Proof.
  intros.
  unfold UndefStructPredsolver_t.
  sep_apply undef_store_int_align4.
  sep_apply store_align4_to_store_align.
  sep_apply undef_store_int_align4.
  sep_apply store_align4_to_store_align.
  sep_apply undef_store_int_align4.
  sep_apply store_align4_to_store_align.
  sep_apply undef_store_int_align4.
  sep_apply store_align4_to_store_align.
  sep_apply undefstore_Predvecp_t_to_align.
  sep_apply undefstore_Predvecp_t_to_align.
  sep_apply undef_store_double_align4.
  sep_apply store_align4_to_store_align.
  sep_apply undef_store_double_align4.
  sep_apply store_align4_to_store_align.
  sep_apply undef_store_float_align4.
  sep_apply store_align4_to_store_align.
  sep_apply undef_store_float_align4.
  sep_apply store_align4_to_store_align.
  sep_apply undef_store_ptr_align.
  sep_apply undef_store_ptr_align.
  sep_apply undef_store_ptr_align.
  sep_apply undef_store_ptr_align.
  sep_apply undef_store_ptr_align.
  sep_apply undef_store_ptr_align.
  sep_apply undef_store_ptr_align.
  sep_apply undef_store_ptr_align.
  sep_apply undef_store_ptr_align.
  sep_apply undefstore_Predveci_t_to_align.
  sep_apply undefstore_Predveci_t_to_align.
  sep_apply undefstore_Predveci_t_to_align.
  sep_apply undefstore_Predveci_t_to_align.
  sep_apply undefstore_Predveci_t_to_align.
  sep_apply undef_store_int_align4.
  sep_apply store_align4_to_store_align.
  sep_apply undef_store_int_align4.
  sep_apply store_align4_to_store_align.
  sep_apply undef_store_int_align4.
  sep_apply store_align4_to_store_align.
  sep_apply undef_store_double_align4.
  sep_apply store_align4_to_store_align.
  sep_apply undef_store_double_align4.
  sep_apply store_align4_to_store_align.
  sep_apply undef_store_int_align4.
  sep_apply store_align4_to_store_align.
  sep_apply undefstore_Predstats_t_to_align.
  sep_apply StructPaddingsolver_t_to_align.
  elim_emp.
  eapply derivable1_trans with
    (y := store_align_chunks (8) (cons (88) (cons (4 * 1) (cons (4 * 2) (cons (4 * 2) (cons (4 * 1) (cons (4 * 1) (cons (4 * 1) (cons (12) (cons (12) (cons (12) (cons (12) (cons (12) (cons (ptr_size_Z) (cons (ptr_size_Z) (cons (ptr_size_Z) (cons (ptr_size_Z) (cons (ptr_size_Z) (cons (ptr_size_Z) (cons (ptr_size_Z) (cons (ptr_size_Z) (cons (ptr_size_Z) (cons (4 * 1) (cons (4 * 1) (cons (4 * 2) (cons (4 * 2) (cons (12) (cons (12) (cons (4 * 1) (cons (4 * 1) (cons (4 * 1) (cons (4 * 1) (nil))))))))))))))))))))))))))))))))).
  - repeat unfold store_align_chunks.
try rewrite sizeof_int; try rewrite sizeof_int; try rewrite sizeof_int; try rewrite sizeof_int; try rewrite StoreStructvecp_tAsElement_sizeA_eq; try rewrite sizeof_int; try rewrite sizeof_int; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite StoreStructvecp_tAsElement_sizeA_eq; try rewrite sizeof_int; try rewrite sizeof_int; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite sizeof_double; try rewrite sizeof_double; try rewrite sizeof_float; try rewrite sizeof_float; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite StoreStructveci_tAsElement_sizeA_eq; try rewrite sizeof_int; try rewrite sizeof_int; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite StoreStructveci_tAsElement_sizeA_eq; try rewrite sizeof_int; try rewrite sizeof_int; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite StoreStructveci_tAsElement_sizeA_eq; try rewrite sizeof_int; try rewrite sizeof_int; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite StoreStructveci_tAsElement_sizeA_eq; try rewrite sizeof_int; try rewrite sizeof_int; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite StoreStructveci_tAsElement_sizeA_eq; try rewrite sizeof_int; try rewrite sizeof_int; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite sizeof_int; try rewrite sizeof_int; try rewrite sizeof_int; try rewrite sizeof_double; try rewrite sizeof_double; try rewrite sizeof_int; try rewrite StoreStructstats_tAsElement_sizeA_eq; try rewrite sizeof_uint64; try rewrite sizeof_uint64; try rewrite sizeof_uint64; try rewrite sizeof_uint64; try rewrite sizeof_uint64; try rewrite sizeof_uint64; try rewrite sizeof_uint64; try rewrite sizeof_uint64; try rewrite sizeof_uint64; try rewrite sizeof_uint64; try rewrite sizeof_uint64;     cancel.
  - eapply derivable1_trans.
    + apply store_align_chunks_merge.
    + replace (store_align_chunks_size (8) (cons (88) (cons (4 * 1) (cons (4 * 2) (cons (4 * 2) (cons (4 * 1) (cons (4 * 1) (cons (4 * 1) (cons (12) (cons (12) (cons (12) (cons (12) (cons (12) (cons (ptr_size_Z) (cons (ptr_size_Z) (cons (ptr_size_Z) (cons (ptr_size_Z) (cons (ptr_size_Z) (cons (ptr_size_Z) (cons (ptr_size_Z) (cons (ptr_size_Z) (cons (ptr_size_Z) (cons (4 * 1) (cons (4 * 1) (cons (4 * 2) (cons (4 * 2) (cons (12) (cons (12) (cons (4 * 1) (cons (4 * 1) (cons (4 * 1) (cons (4 * 1) (nil))))))))))))))))))))))))))))))))) with 288 by (simpl store_align_chunks_size; try rewrite sizeof_int; try rewrite sizeof_int; try rewrite sizeof_int; try rewrite sizeof_int; try rewrite StoreStructvecp_tAsElement_sizeA_eq; try rewrite sizeof_int; try rewrite sizeof_int; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite StoreStructvecp_tAsElement_sizeA_eq; try rewrite sizeof_int; try rewrite sizeof_int; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite sizeof_double; try rewrite sizeof_double; try rewrite sizeof_float; try rewrite sizeof_float; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite StoreStructveci_tAsElement_sizeA_eq; try rewrite sizeof_int; try rewrite sizeof_int; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite StoreStructveci_tAsElement_sizeA_eq; try rewrite sizeof_int; try rewrite sizeof_int; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite StoreStructveci_tAsElement_sizeA_eq; try rewrite sizeof_int; try rewrite sizeof_int; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite StoreStructveci_tAsElement_sizeA_eq; try rewrite sizeof_int; try rewrite sizeof_int; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite StoreStructveci_tAsElement_sizeA_eq; try rewrite sizeof_int; try rewrite sizeof_int; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite sizeof_int; try rewrite sizeof_int; try rewrite sizeof_int; try rewrite sizeof_double; try rewrite sizeof_double; try rewrite sizeof_int; try rewrite StoreStructstats_tAsElement_sizeA_eq; try rewrite sizeof_uint64; try rewrite sizeof_uint64; try rewrite sizeof_uint64; try rewrite sizeof_uint64; try rewrite sizeof_uint64; try rewrite sizeof_uint64; try rewrite sizeof_uint64; try rewrite sizeof_uint64; try rewrite sizeof_uint64; try rewrite sizeof_uint64; try rewrite sizeof_uint64; lia).
      entailer!.
Qed.

Lemma store_Predsolver_t_to_align : forall x v,
  StructPredsolver_t x v |-- store_align_n 288.
Proof.
  intros.
  sep_apply store_Predsolver_t_to_undef.
  sep_apply undefstore_Predsolver_t_to_align.
  cancel.
Qed.

End solver_tPredicates.

Module StoreStructsolver_tAsElement.
  Definition A := Recordsolver_t.
  Definition sizeA := 288.
  Section GenericCell.
  Context {recordCEnv : CEnv}.
  Existing Instance recordCEnv.
  Context {recordLayout : @RecordLayoutsolver_t recordCEnv ProgramArch.pointer_model}.
  Definition cell : addr -> Recordsolver_t -> Assertion :=
    StructPredsolver_t.
  Definition undef_cell : addr -> Assertion :=
    UndefStructPredsolver_t.

  Lemma cell_to_undef : forall x a,
    cell x a |-- undef_cell x.
  Proof.
    intros.
    unfold cell, undef_cell.
    sep_apply store_Predsolver_t_to_undef.
    cancel.
  Qed.

  Lemma cell_to_align : forall x a, cell x a |-- store_align_n sizeA.
  Proof.
    intros.
    unfold cell, sizeA.
    sep_apply store_Predsolver_t_to_align.
    cancel.
  Qed.

  Lemma undef_cell_to_align : forall x, undef_cell x |-- store_align_n sizeA.
  Proof.
    intros.
    unfold undef_cell, sizeA.
    sep_apply undefstore_Predsolver_t_to_align.
    cancel.
  Qed.

  Lemma sizeA_valid : 0 < sizeA < Int.max_unsigned.
  Proof.
    unfold sizeA.
    replace Int.max_unsigned with 4294967295 by reflexivity.
    lia.
  Qed.

  End GenericCell.
End StoreStructsolver_tAsElement.

Lemma StoreStructsolver_tAsElement_sizeA_eq : StoreStructsolver_tAsElement.sizeA = 288.
Proof.
  unfold StoreStructsolver_tAsElement.sizeA.
try rewrite sizeof_int; try rewrite sizeof_int; try rewrite sizeof_int; try rewrite sizeof_int; try rewrite StoreStructvecp_tAsElement_sizeA_eq; try rewrite sizeof_int; try rewrite sizeof_int; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite StoreStructvecp_tAsElement_sizeA_eq; try rewrite sizeof_int; try rewrite sizeof_int; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite sizeof_double; try rewrite sizeof_double; try rewrite sizeof_float; try rewrite sizeof_float; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite StoreStructveci_tAsElement_sizeA_eq; try rewrite sizeof_int; try rewrite sizeof_int; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite StoreStructveci_tAsElement_sizeA_eq; try rewrite sizeof_int; try rewrite sizeof_int; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite StoreStructveci_tAsElement_sizeA_eq; try rewrite sizeof_int; try rewrite sizeof_int; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite StoreStructveci_tAsElement_sizeA_eq; try rewrite sizeof_int; try rewrite sizeof_int; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite StoreStructveci_tAsElement_sizeA_eq; try rewrite sizeof_int; try rewrite sizeof_int; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite sizeof_int; try rewrite sizeof_int; try rewrite sizeof_int; try rewrite sizeof_double; try rewrite sizeof_double; try rewrite sizeof_int; try rewrite StoreStructstats_tAsElement_sizeA_eq; try rewrite sizeof_uint64; try rewrite sizeof_uint64; try rewrite sizeof_uint64; try rewrite sizeof_uint64; try rewrite sizeof_uint64; try rewrite sizeof_uint64; try rewrite sizeof_uint64; try rewrite sizeof_uint64; try rewrite sizeof_uint64; try rewrite sizeof_uint64; try rewrite sizeof_uint64;   lia.
Qed.

Module Structsolver_tArray.
  Import StoreStructsolver_tAsElement.
  Section GenericArray.
  Context {recordCEnv : CEnv}.
  Existing Instance recordCEnv.
  Context {recordLayout : @RecordLayoutsolver_t recordCEnv ProgramArch.pointer_model}.
  Definition cell_laws : @GenericRecordArray.CellLaws A sizeA
    StoreStructsolver_tAsElement.cell StoreStructsolver_tAsElement.undef_cell :=
    {| GenericRecordArray.laws_cell_to_undef := StoreStructsolver_tAsElement.cell_to_undef;
       GenericRecordArray.laws_cell_to_align := StoreStructsolver_tAsElement.cell_to_align;
       GenericRecordArray.laws_undef_cell_to_align := StoreStructsolver_tAsElement.undef_cell_to_align |}.
  Definition index_addr := @GenericRecordArray.index_addr sizeA.
  Definition at_ := @GenericRecordArray.at_ A sizeA StoreStructsolver_tAsElement.cell.
  Definition undef_at := @GenericRecordArray.undef_at sizeA StoreStructsolver_tAsElement.undef_cell.
  Definition mixed_at := @GenericRecordArray.mixed_at A sizeA StoreStructsolver_tAsElement.cell StoreStructsolver_tAsElement.undef_cell.
  Definition seg := @GenericRecordArray.seg A sizeA StoreStructsolver_tAsElement.cell.
  Definition missing_i := @GenericRecordArray.missing_i A sizeA StoreStructsolver_tAsElement.cell.
  Definition full := @GenericRecordArray.full A sizeA StoreStructsolver_tAsElement.cell.
  Definition undef_seg := @GenericRecordArray.undef_seg sizeA StoreStructsolver_tAsElement.undef_cell.
  Definition undef_missing_i := @GenericRecordArray.undef_missing_i sizeA StoreStructsolver_tAsElement.undef_cell.
  Definition undef_full := @GenericRecordArray.undef_full sizeA StoreStructsolver_tAsElement.undef_cell.
  Definition seg_shape := @GenericRecordArray.seg_shape A sizeA StoreStructsolver_tAsElement.cell.
  Definition missing_i_shape := @GenericRecordArray.missing_i_shape A sizeA StoreStructsolver_tAsElement.cell.
  Definition full_shape := @GenericRecordArray.full_shape A sizeA StoreStructsolver_tAsElement.cell.
  Definition mixed_seg := @GenericRecordArray.mixed_seg A sizeA StoreStructsolver_tAsElement.cell StoreStructsolver_tAsElement.undef_cell.
  Definition mixed_missing_i := @GenericRecordArray.mixed_missing_i A sizeA StoreStructsolver_tAsElement.cell StoreStructsolver_tAsElement.undef_cell.
  Definition mixed_full := @GenericRecordArray.mixed_full A sizeA StoreStructsolver_tAsElement.cell StoreStructsolver_tAsElement.undef_cell.
  Lemma at_addr : forall base i a,
  at_ base i a --||-- StructPredsolver_t (base + i * sizeA) a.
  Proof. exact (@GenericRecordArray.at_addr A sizeA StoreStructsolver_tAsElement.cell). Qed.
  Lemma undef_at_addr : forall base i,
  undef_at base i --||-- UndefStructPredsolver_t (base + i * sizeA).
  Proof. exact (@GenericRecordArray.undef_at_addr sizeA StoreStructsolver_tAsElement.undef_cell). Qed.
  Lemma at_zero : forall base a,
  at_ base 0 a --||-- StructPredsolver_t base a.
  Proof. exact (@GenericRecordArray.at_zero A sizeA StoreStructsolver_tAsElement.cell). Qed.
  Lemma undef_at_zero : forall base,
  undef_at base 0 --||-- UndefStructPredsolver_t base.
  Proof. exact (@GenericRecordArray.undef_at_zero sizeA StoreStructsolver_tAsElement.undef_cell). Qed.
  Lemma mixed_at_to_undef_at : forall x lo a,
  mixed_at x lo a |-- UndefStructPredsolver_t (x + lo * sizeA).
  Proof. exact (@GenericRecordArray.mixed_at_to_undef_at A sizeA StoreStructsolver_tAsElement.cell StoreStructsolver_tAsElement.undef_cell cell_laws). Qed.
  Lemma at_shift : forall base n i a,
  at_ (base + n * sizeA) i a --||-- at_ base (n + i) a.
  Proof. exact (@GenericRecordArray.at_shift A sizeA StoreStructsolver_tAsElement.cell). Qed.
  Lemma undef_at_shift : forall base n i,
  undef_at (base + n * sizeA) i --||-- undef_at base (n + i).
  Proof. exact (@GenericRecordArray.undef_at_shift sizeA StoreStructsolver_tAsElement.undef_cell). Qed.
  Lemma mixed_at_shift : forall x n lo a,
  mixed_at (x + n * sizeA) lo a --||-- mixed_at x (lo + n) a.
  Proof. exact (@GenericRecordArray.mixed_at_shift A sizeA StoreStructsolver_tAsElement.cell StoreStructsolver_tAsElement.undef_cell). Qed.
  Lemma seg_length : forall x lo hi (l : list A),
  seg x lo hi l |-- “ Z.of_nat (length l) = hi - lo ”.
  Proof. exact (@GenericRecordArray.seg_length A sizeA StoreStructsolver_tAsElement.cell). Qed.
  Lemma seg_Zlength : forall x lo hi (l : list A),
  seg x lo hi l |-- “ Zlength l = hi - lo ”.
  Proof. exact (@GenericRecordArray.seg_Zlength A sizeA StoreStructsolver_tAsElement.cell). Qed.
  Lemma seg_nil : forall x lo (l : list A),
  seg x lo lo l |-- “ l = nil ” && emp.
  Proof. exact (@GenericRecordArray.seg_nil A sizeA StoreStructsolver_tAsElement.cell). Qed.
  Lemma seg_single : forall x lo a,
  StructPredsolver_t (x + lo * sizeA) a |-- seg x lo (lo + 1) (a :: nil).
  Proof. exact (@GenericRecordArray.seg_single A sizeA StoreStructsolver_tAsElement.cell). Qed.
  Lemma mixed_seg_single : forall x lo a,
  mixed_at x lo a |-- mixed_seg x lo (lo + 1) (a :: nil).
  Proof. exact (@GenericRecordArray.mixed_seg_single A sizeA StoreStructsolver_tAsElement.cell StoreStructsolver_tAsElement.undef_cell). Qed.
  Lemma undef_seg_single : forall x lo,
  UndefStructPredsolver_t (x + lo * sizeA) |-- undef_seg x lo (lo + 1).
  Proof. exact (@GenericRecordArray.undef_seg_single sizeA StoreStructsolver_tAsElement.undef_cell). Qed.
  Lemma seg_shape_single : forall x lo a,
  StructPredsolver_t (x + lo * sizeA) a |-- seg_shape x lo (lo + 1).
  Proof. exact (@GenericRecordArray.seg_shape_single A sizeA StoreStructsolver_tAsElement.cell). Qed.
  Lemma full_length : forall x n (l : list A),
  full x n l |-- “ Z.of_nat (length l) = n ”.
  Proof. exact (@GenericRecordArray.full_length A sizeA StoreStructsolver_tAsElement.cell). Qed.
  Lemma full_Zlength : forall x n (l : list A),
  full x n l |-- “ Zlength l = n ”.
  Proof. exact (@GenericRecordArray.full_Zlength A sizeA StoreStructsolver_tAsElement.cell). Qed.
  Lemma mixed_seg_length : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- “ Z.of_nat (length l) = hi - lo ”.
  Proof. exact (@GenericRecordArray.mixed_seg_length A sizeA StoreStructsolver_tAsElement.cell StoreStructsolver_tAsElement.undef_cell). Qed.
  Lemma mixed_seg_Zlength : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- “ Zlength l = hi - lo ”.
  Proof. exact (@GenericRecordArray.mixed_seg_Zlength A sizeA StoreStructsolver_tAsElement.cell StoreStructsolver_tAsElement.undef_cell). Qed.
  Lemma mixed_seg_nil : forall x lo (l : list (option A)),
  mixed_seg x lo lo l |-- “ l = nil ” && emp.
  Proof. exact (@GenericRecordArray.mixed_seg_nil A sizeA StoreStructsolver_tAsElement.cell StoreStructsolver_tAsElement.undef_cell). Qed.
  Lemma mixed_full_length : forall x n (l : list (option A)),
  mixed_full x n l |-- “ Z.of_nat (length l) = n ”.
  Proof. exact (@GenericRecordArray.mixed_full_length A sizeA StoreStructsolver_tAsElement.cell StoreStructsolver_tAsElement.undef_cell). Qed.
  Lemma mixed_full_Zlength : forall x n (l : list (option A)),
  mixed_full x n l |-- “ Zlength l = n ”.
  Proof. exact (@GenericRecordArray.mixed_full_Zlength A sizeA StoreStructsolver_tAsElement.cell StoreStructsolver_tAsElement.undef_cell). Qed.
  Lemma mixed_missing_i_length : forall x i lo hi (l : list (option A)),
  mixed_missing_i x i lo hi l |-- “ Z.of_nat (length l) = hi - lo ”.
  Proof. exact (@GenericRecordArray.mixed_missing_i_length A sizeA StoreStructsolver_tAsElement.cell StoreStructsolver_tAsElement.undef_cell). Qed.
  Lemma mixed_missing_i_Zlength : forall x i lo hi (l : list (option A)),
  mixed_missing_i x i lo hi l |-- “ Zlength l = hi - lo ”.
  Proof. exact (@GenericRecordArray.mixed_missing_i_Zlength A sizeA StoreStructsolver_tAsElement.cell StoreStructsolver_tAsElement.undef_cell). Qed.
  Lemma missing_i_length : forall x i lo hi (l : list A),
  missing_i x i lo hi l |-- “ Z.of_nat (length l) = hi - lo ”.
  Proof. exact (@GenericRecordArray.missing_i_length A sizeA StoreStructsolver_tAsElement.cell). Qed.
  Lemma missing_i_Zlength : forall x i lo hi (l : list A),
  missing_i x i lo hi l |-- “ Zlength l = hi - lo ”.
  Proof. exact (@GenericRecordArray.missing_i_Zlength A sizeA StoreStructsolver_tAsElement.cell). Qed.
  Lemma seg_valid : forall x lo hi l,
  seg x lo hi l |-- “ lo <= hi ”.
  Proof. exact (@GenericRecordArray.seg_valid A sizeA StoreStructsolver_tAsElement.cell). Qed.
  Lemma mixed_seg_valid : forall x lo hi l,
  mixed_seg x lo hi l |-- “ lo <= hi ”.
  Proof. exact (@GenericRecordArray.mixed_seg_valid A sizeA StoreStructsolver_tAsElement.cell StoreStructsolver_tAsElement.undef_cell). Qed.
  Lemma undef_seg_valid : forall x lo hi,
  undef_seg x lo hi |-- “ lo <= hi ”.
  Proof. exact (@GenericRecordArray.undef_seg_valid sizeA StoreStructsolver_tAsElement.undef_cell). Qed.
  Lemma seg_shape_valid : forall x lo hi,
  seg_shape x lo hi |-- “ lo <= hi ”.
  Proof. exact (@GenericRecordArray.seg_shape_valid A sizeA StoreStructsolver_tAsElement.cell). Qed.
  Lemma seg_empty : forall x lo hi,
  seg x lo hi nil --||-- “ hi = lo ” && emp.
  Proof. exact (@GenericRecordArray.seg_empty A sizeA StoreStructsolver_tAsElement.cell). Qed.
  Lemma mixed_seg_empty : forall x lo hi,
  mixed_seg x lo hi nil --||-- “ hi = lo ” && emp.
  Proof. exact (@GenericRecordArray.mixed_seg_empty A sizeA StoreStructsolver_tAsElement.cell StoreStructsolver_tAsElement.undef_cell). Qed.
  Lemma undef_seg_empty : forall x lo,
  undef_seg x lo lo --||-- emp.
  Proof. exact (@GenericRecordArray.undef_seg_empty sizeA StoreStructsolver_tAsElement.undef_cell). Qed.
  Lemma seg_shape_empty : forall x lo,
  seg_shape x lo lo --||-- emp.
  Proof. exact (@GenericRecordArray.seg_shape_empty A sizeA StoreStructsolver_tAsElement.cell). Qed.
  Lemma seg_unfold : forall x lo hi (l : list A) a,
  seg x lo hi (a :: l) --||-- StructPredsolver_t (x + lo * sizeA) a ** seg x (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.seg_unfold A sizeA StoreStructsolver_tAsElement.cell). Qed.
  Lemma mixed_seg_unfold : forall x lo hi (l : list (option A)) a,
  mixed_seg x lo hi (a :: l) --||-- mixed_at x lo a ** mixed_seg x (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.mixed_seg_unfold A sizeA StoreStructsolver_tAsElement.cell StoreStructsolver_tAsElement.undef_cell). Qed.
  Lemma undef_seg_unfold : forall x lo hi,
  lo < hi ->
  undef_seg x lo hi --||-- UndefStructPredsolver_t (x + lo * sizeA) ** undef_seg x (lo + 1) hi.
  Proof. exact (@GenericRecordArray.undef_seg_unfold sizeA StoreStructsolver_tAsElement.undef_cell). Qed.
  Lemma seg_shape_unfold : forall x lo hi,
  lo < hi ->
  seg_shape x lo hi --||-- EX a, StructPredsolver_t (x + lo * sizeA) a ** seg_shape x (lo + 1) hi.
  Proof. exact (@GenericRecordArray.seg_shape_unfold A sizeA StoreStructsolver_tAsElement.cell). Qed.
  Lemma missing_i_empty : forall x i lo hi,
  missing_i x i lo hi nil --||-- “ False ” .
  Proof. exact (@GenericRecordArray.missing_i_empty A sizeA StoreStructsolver_tAsElement.cell). Qed.
  Lemma mixed_missing_i_empty : forall x i lo hi,
  mixed_missing_i x i lo hi nil --||-- “ False ”.
  Proof. exact (@GenericRecordArray.mixed_missing_i_empty A sizeA StoreStructsolver_tAsElement.cell StoreStructsolver_tAsElement.undef_cell). Qed.
  Lemma undef_missing_i_empty : forall x i lo,
  undef_missing_i x i lo lo |-- “ False ” .
  Proof. exact (@GenericRecordArray.undef_missing_i_empty sizeA StoreStructsolver_tAsElement.undef_cell). Qed.
  Lemma missing_i_shape_empty : forall x i lo,
  missing_i_shape x i lo lo --||-- “ False ” .
  Proof. exact (@GenericRecordArray.missing_i_shape_empty A sizeA StoreStructsolver_tAsElement.cell). Qed.
  Lemma missing_i_unfold : forall x i lo hi (l : list A) a,
  missing_i x i lo hi (a :: l) --||--
   “ i = lo ” && seg x (lo + 1) hi l ||
   “ i > lo ” && StructPredsolver_t (x + lo * sizeA) a ** missing_i x i (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.missing_i_unfold A sizeA StoreStructsolver_tAsElement.cell). Qed.
  Lemma mixed_missing_i_unfold : forall x i lo hi (l : list (option A)) a,
  mixed_missing_i x i lo hi (a :: l) --||--
   “ i = lo ” && mixed_seg x (lo + 1) hi l ||
   “ i > lo ” && mixed_at x lo a ** mixed_missing_i x i (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.mixed_missing_i_unfold A sizeA StoreStructsolver_tAsElement.cell StoreStructsolver_tAsElement.undef_cell). Qed.
  Lemma undef_missing_i_unfold : forall x i lo hi,
  lo < hi ->
  undef_missing_i x i lo hi --||--
   “ i = lo ” && undef_seg x (lo + 1) hi ||
   “ i > lo ” && UndefStructPredsolver_t (x + lo * sizeA) ** undef_missing_i x i (lo + 1) hi.
  Proof. exact (@GenericRecordArray.undef_missing_i_unfold sizeA StoreStructsolver_tAsElement.undef_cell). Qed.
  Lemma missing_i_shape_unfold : forall x i lo hi,
  lo < hi ->
  missing_i_shape x i lo hi --||--
   “ i = lo ” && seg_shape x (lo + 1) hi ||
   “ i > lo ” && (EX a, StructPredsolver_t (x + lo * sizeA) a) ** missing_i_shape x i (lo + 1) hi.
  Proof. exact (@GenericRecordArray.missing_i_shape_unfold A sizeA StoreStructsolver_tAsElement.cell). Qed.
  Lemma full_empty : forall x n,
  full x n nil --||-- “ n = 0 ” && emp.
  Proof. exact (@GenericRecordArray.full_empty A sizeA StoreStructsolver_tAsElement.cell). Qed.
  Lemma mixed_full_empty : forall x n,
  mixed_full x n nil --||-- “ n = 0 ” && emp.
  Proof. exact (@GenericRecordArray.mixed_full_empty A sizeA StoreStructsolver_tAsElement.cell StoreStructsolver_tAsElement.undef_cell). Qed.
  Lemma undef_full_empty : forall x,
  undef_full x 0 --||-- emp.
  Proof. exact (@GenericRecordArray.undef_full_empty sizeA StoreStructsolver_tAsElement.undef_cell). Qed.
  Lemma full_shape_empty : forall x,
  full_shape x 0 --||-- emp.
  Proof. exact (@GenericRecordArray.full_shape_empty A sizeA StoreStructsolver_tAsElement.cell). Qed.
  Lemma full_unfold : forall x n (l : list A) a,
  full x n (a :: l) --||-- StructPredsolver_t x a ** seg x 1 n l.
  Proof. exact (@GenericRecordArray.full_unfold A sizeA StoreStructsolver_tAsElement.cell). Qed.
  Lemma mixed_full_unfold : forall x n (l : list (option A)) a,
  mixed_full x n (a :: l) --||-- mixed_at x 0 a ** mixed_seg x 1 n l.
  Proof. exact (@GenericRecordArray.mixed_full_unfold A sizeA StoreStructsolver_tAsElement.cell StoreStructsolver_tAsElement.undef_cell). Qed.
  Lemma undef_full_unfold : forall x n (l : list A),
  n >= 0 ->
  undef_full x (n + 1) --||-- UndefStructPredsolver_t x ** undef_seg x 1 (n + 1).
  Proof. exact (@GenericRecordArray.undef_full_unfold A sizeA StoreStructsolver_tAsElement.undef_cell). Qed.
  Lemma full_shape_unfold : forall x n (l : list A),
  n >= 0 ->
  full_shape x (n + 1) --||-- EX a, StructPredsolver_t x a ** seg_shape x 1 (n + 1).
  Proof. exact (@GenericRecordArray.full_shape_unfold A sizeA StoreStructsolver_tAsElement.cell). Qed.
  Lemma full_to_seg : forall x n (l : list A),
  full x n l |-- seg x 0 n l.
  Proof. exact (@GenericRecordArray.full_to_seg A sizeA StoreStructsolver_tAsElement.cell). Qed.
  Lemma undef_full_to_undef_seg : forall x n,
  undef_full x n |-- undef_seg x 0 n.
  Proof. exact (@GenericRecordArray.undef_full_to_undef_seg sizeA StoreStructsolver_tAsElement.undef_cell). Qed.
  Lemma full_shape_to_seg_shape : forall x n,
  full_shape x n |-- seg_shape x 0 n.
  Proof. exact (@GenericRecordArray.full_shape_to_seg_shape A sizeA StoreStructsolver_tAsElement.cell). Qed.
  Lemma mixed_full_to_mixed_seg : forall x n (l : list (option A)),
  mixed_full x n l |-- mixed_seg x 0 n l.
  Proof. exact (@GenericRecordArray.mixed_full_to_mixed_seg A sizeA StoreStructsolver_tAsElement.cell StoreStructsolver_tAsElement.undef_cell). Qed.
  Lemma seg_to_mixed_seg : forall x lo hi (l : list A),
  seg x lo hi l |-- mixed_seg x lo hi (map (@Some A) l).
  Proof. exact (@GenericRecordArray.seg_to_mixed_seg A sizeA StoreStructsolver_tAsElement.cell StoreStructsolver_tAsElement.undef_cell). Qed.
  Lemma full_to_mixed_seg : forall x n (l : list A),
  full x n l |-- mixed_seg x 0 n (map (@Some A) l).
  Proof. exact (@GenericRecordArray.full_to_mixed_seg A sizeA StoreStructsolver_tAsElement.cell StoreStructsolver_tAsElement.undef_cell). Qed.
  Lemma mixed_seg_to_seg : forall x lo hi (l : list A),
  mixed_seg x lo hi (map (@Some A) l) |-- seg x lo hi l.
  Proof. exact (@GenericRecordArray.mixed_seg_to_seg A sizeA StoreStructsolver_tAsElement.cell StoreStructsolver_tAsElement.undef_cell). Qed.
  Lemma missing_i_to_mixed_missing_i : forall x i lo hi (l : list A),
  missing_i x i lo hi l |-- mixed_missing_i x i lo hi (map (@Some A) l).
  Proof. exact (@GenericRecordArray.missing_i_to_mixed_missing_i A sizeA StoreStructsolver_tAsElement.cell StoreStructsolver_tAsElement.undef_cell). Qed.
  Lemma mixed_missing_i_to_missing_i : forall x i lo hi (l : list A),
  mixed_missing_i x i lo hi (map (@Some A) l) |-- missing_i x i lo hi l.
  Proof. exact (@GenericRecordArray.mixed_missing_i_to_missing_i A sizeA StoreStructsolver_tAsElement.cell StoreStructsolver_tAsElement.undef_cell). Qed.
  Lemma undef_seg_to_mixed_seg : forall x lo hi,
  undef_seg x lo hi |-- mixed_seg x lo hi (repeat None (Z.to_nat (hi - lo))).
  Proof. exact (@GenericRecordArray.undef_seg_to_mixed_seg A sizeA StoreStructsolver_tAsElement.cell StoreStructsolver_tAsElement.undef_cell). Qed.
  Lemma undef_full_to_mixed_seg : forall x n,
  undef_full x n |-- mixed_seg x 0 n (repeat None (Z.to_nat n)).
  Proof. exact (@GenericRecordArray.undef_full_to_mixed_seg A sizeA StoreStructsolver_tAsElement.cell StoreStructsolver_tAsElement.undef_cell). Qed.
  Lemma seg_shift : forall x lo mid hi (l : list A),
  seg x (lo + mid) (lo + hi) l --||-- seg (x + lo * sizeA) mid hi l.
  Proof. exact (@GenericRecordArray.seg_shift A sizeA StoreStructsolver_tAsElement.cell). Qed.
  Lemma mixed_seg_shift : forall x lo mid hi (l : list (option A)),
  mixed_seg x (lo + mid) (lo + hi) l --||-- mixed_seg (x + lo * sizeA) mid hi l.
  Proof. exact (@GenericRecordArray.mixed_seg_shift A sizeA StoreStructsolver_tAsElement.cell StoreStructsolver_tAsElement.undef_cell). Qed.
  Lemma seg_0_shift : forall x lo hi (l : list A),
  seg x lo hi l --||-- seg (x + lo * sizeA) 0 (hi - lo) l.
  Proof. exact (@GenericRecordArray.seg_0_shift A sizeA StoreStructsolver_tAsElement.cell). Qed.
  Lemma mixed_seg_0_shift : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l --||-- mixed_seg (x + lo * sizeA) 0 (hi - lo) l.
  Proof. exact (@GenericRecordArray.mixed_seg_0_shift A sizeA StoreStructsolver_tAsElement.cell StoreStructsolver_tAsElement.undef_cell). Qed.
  Lemma undef_seg_shift : forall x lo mid hi,
  undef_seg x (lo + mid) (lo + hi) --||-- undef_seg (x + lo * sizeA) mid hi.
  Proof. exact (@GenericRecordArray.undef_seg_shift sizeA StoreStructsolver_tAsElement.undef_cell). Qed.
  Lemma undef_seg_0_shift : forall x lo hi,
  undef_seg x lo hi --||-- undef_seg (x + lo * sizeA) 0 (hi - lo).
  Proof. exact (@GenericRecordArray.undef_seg_0_shift sizeA StoreStructsolver_tAsElement.undef_cell). Qed.
  Lemma seg_shape_shift : forall x lo mid hi,
  seg_shape x (lo + mid) (lo + hi) --||-- seg_shape (x + lo * sizeA) mid hi.
  Proof. exact (@GenericRecordArray.seg_shape_shift A sizeA StoreStructsolver_tAsElement.cell). Qed.
  Lemma seg_shape_0_shift : forall x lo hi,
  seg_shape x lo hi --||-- seg_shape (x + lo * sizeA) 0 (hi - lo).
  Proof. exact (@GenericRecordArray.seg_shape_0_shift A sizeA StoreStructsolver_tAsElement.cell). Qed.
  Lemma seg_to_full : forall x lo hi (l : list A),
  seg x lo hi l |-- full (x + lo * sizeA) (hi -
  lo) l.
  Proof. exact (@GenericRecordArray.seg_to_full A sizeA StoreStructsolver_tAsElement.cell). Qed.
  Lemma mixed_seg_to_mixed_full : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- mixed_full (x + lo * sizeA) (hi - lo) l.
  Proof. exact (@GenericRecordArray.mixed_seg_to_mixed_full A sizeA StoreStructsolver_tAsElement.cell StoreStructsolver_tAsElement.undef_cell). Qed.
  Lemma mixed_full_to_full : forall x n (l : list A),
  mixed_full x n (map (@Some A) l) |-- full x n l.
  Proof. exact (@GenericRecordArray.mixed_full_to_full A sizeA StoreStructsolver_tAsElement.cell StoreStructsolver_tAsElement.undef_cell). Qed.
  Lemma full_to_mixed_full : forall x n (l : list A),
  full x n l |-- mixed_full x n (map (@Some A) l).
  Proof. exact (@GenericRecordArray.full_to_mixed_full A sizeA StoreStructsolver_tAsElement.cell StoreStructsolver_tAsElement.undef_cell). Qed.
  Lemma undef_full_to_mixed_full : forall x n,
  undef_full x n |-- mixed_full x n (repeat None (Z.to_nat n)).
  Proof. exact (@GenericRecordArray.undef_full_to_mixed_full A sizeA StoreStructsolver_tAsElement.cell StoreStructsolver_tAsElement.undef_cell). Qed.
  Lemma seg_to_undef_seg : forall x lo hi (l : list A),
  seg x lo hi l |-- undef_seg x lo hi.
  Proof. exact (@GenericRecordArray.seg_to_undef_seg A sizeA StoreStructsolver_tAsElement.cell StoreStructsolver_tAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_seg_to_undef_seg : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- undef_seg x lo hi.
  Proof. exact (@GenericRecordArray.mixed_seg_to_undef_seg A sizeA StoreStructsolver_tAsElement.cell StoreStructsolver_tAsElement.undef_cell cell_laws). Qed.
  Lemma seg_to_seg_shape : forall x lo hi (l : list A),
  seg x lo hi l |-- seg_shape x lo hi.
  Proof. exact (@GenericRecordArray.seg_to_seg_shape A sizeA StoreStructsolver_tAsElement.cell). Qed.
  Lemma undef_seg_to_undef_full : forall x lo hi,
  undef_seg x lo hi |-- undef_full (x + lo * sizeA) (hi - lo).
  Proof. exact (@GenericRecordArray.undef_seg_to_undef_full sizeA StoreStructsolver_tAsElement.undef_cell). Qed.
  Lemma seg_shape_to_full_shape : forall x lo hi,
  seg_shape x lo hi |-- full_shape (x + lo * sizeA) (hi - lo).
  Proof. exact (@GenericRecordArray.seg_shape_to_full_shape A sizeA StoreStructsolver_tAsElement.cell). Qed.
  Lemma missing_i_to_seg_head : forall x lo hi a (l : list A),
  missing_i x lo lo hi (a :: l) |-- seg x (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.missing_i_to_seg_head A sizeA StoreStructsolver_tAsElement.cell). Qed.
  Lemma mixed_missing_i_to_mixed_seg_head : forall x lo hi a (l : list (option A)),
  mixed_missing_i x lo lo hi (a :: l) |-- mixed_seg x (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.mixed_missing_i_to_mixed_seg_head A sizeA StoreStructsolver_tAsElement.cell StoreStructsolver_tAsElement.undef_cell). Qed.
  Lemma undef_missing_i_to_undef_seg_head : forall x lo hi,
  lo < hi ->
  undef_missing_i x lo lo hi |-- undef_seg x (lo + 1) hi.
  Proof. exact (@GenericRecordArray.undef_missing_i_to_undef_seg_head sizeA StoreStructsolver_tAsElement.undef_cell). Qed.
  Lemma missing_i_shape_to_seg_shape_head : forall x lo hi,
  lo < hi ->
  missing_i_shape x lo lo hi |-- seg_shape x (lo + 1) hi.
  Proof. exact (@GenericRecordArray.missing_i_shape_to_seg_shape_head A sizeA StoreStructsolver_tAsElement.cell). Qed.
  Lemma missing_i_to_seg_tail : forall x lo hi a (l : list A),
  missing_i x (hi - 1) lo hi (l ++ a :: nil) |-- seg x lo (hi - 1) l.
  Proof. exact (@GenericRecordArray.missing_i_to_seg_tail A sizeA StoreStructsolver_tAsElement.cell). Qed.
  Lemma mixed_missing_i_to_mixed_seg_tail : forall x lo hi a (l : list (option A)),
  mixed_missing_i x (hi - 1) lo hi (l ++ a :: nil) |-- mixed_seg x lo (hi - 1) l.
  Proof. exact (@GenericRecordArray.mixed_missing_i_to_mixed_seg_tail A sizeA StoreStructsolver_tAsElement.cell StoreStructsolver_tAsElement.undef_cell). Qed.
  Lemma undef_missing_i_to_undef_seg_tail : forall x lo hi,
  lo < hi -> 
  undef_missing_i x (hi - 1) lo hi |-- undef_seg x lo (hi - 1).
  Proof. exact (@GenericRecordArray.undef_missing_i_to_undef_seg_tail sizeA StoreStructsolver_tAsElement.undef_cell). Qed.
  Lemma missing_i_shape_to_seg_shape_tail : forall x lo hi,
  lo < hi -> 
  missing_i_shape x (hi - 1) lo hi |-- seg_shape x lo (hi - 1).
  Proof. exact (@GenericRecordArray.missing_i_shape_to_seg_shape_tail A sizeA StoreStructsolver_tAsElement.cell). Qed.
  Lemma missing_i_to_undef_missing_i : forall x i lo hi (l : list A),
  missing_i x i lo hi l |-- undef_missing_i x i lo hi.
  Proof. exact (@GenericRecordArray.missing_i_to_undef_missing_i A sizeA StoreStructsolver_tAsElement.cell StoreStructsolver_tAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_missing_i_to_undef_missing_i : forall x i lo hi (l : list (option A)),
  mixed_missing_i x i lo hi l |-- undef_missing_i x i lo hi.
  Proof. exact (@GenericRecordArray.mixed_missing_i_to_undef_missing_i A sizeA StoreStructsolver_tAsElement.cell StoreStructsolver_tAsElement.undef_cell cell_laws). Qed.
  Lemma undef_missing_i_to_mixed_missing_i : forall x i lo hi,
  undef_missing_i x i lo hi |-- mixed_missing_i x i lo hi (repeat None (Z.to_nat (hi - lo))).
  Proof. exact (@GenericRecordArray.undef_missing_i_to_mixed_missing_i A sizeA StoreStructsolver_tAsElement.cell StoreStructsolver_tAsElement.undef_cell). Qed.
  Lemma missing_i_to_missing_i_shape : forall x i lo hi (l : list A),
  missing_i x i lo hi l |-- missing_i_shape x i lo hi.
  Proof. exact (@GenericRecordArray.missing_i_to_missing_i_shape A sizeA StoreStructsolver_tAsElement.cell). Qed.
  Lemma full_to_undef_full : forall x n (l : list A),
  full x n l |-- undef_full x n.
  Proof. exact (@GenericRecordArray.full_to_undef_full A sizeA StoreStructsolver_tAsElement.cell StoreStructsolver_tAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_seg_to_undef_full : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- undef_full (x + lo * sizeA) (hi - lo).
  Proof. exact (@GenericRecordArray.mixed_seg_to_undef_full A sizeA StoreStructsolver_tAsElement.cell StoreStructsolver_tAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_full_to_undef_seg : forall x n (l : list (option A)),
  mixed_full x n l |-- undef_seg x 0 n.
  Proof. exact (@GenericRecordArray.mixed_full_to_undef_seg A sizeA StoreStructsolver_tAsElement.cell StoreStructsolver_tAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_full_to_undef_full : forall x n (l : list (option A)),
  mixed_full x n l |-- undef_full x n.
  Proof. exact (@GenericRecordArray.mixed_full_to_undef_full A sizeA StoreStructsolver_tAsElement.cell StoreStructsolver_tAsElement.undef_cell cell_laws). Qed.
  Lemma full_to_full_shape : forall x n (l : list A),
  full x n l |-- full_shape x n.
  Proof. exact (@GenericRecordArray.full_to_full_shape A sizeA StoreStructsolver_tAsElement.cell). Qed.
  Lemma seg_shape_to_seg : forall x lo hi,
  seg_shape x lo hi |-- EX l : list A,
    “ Zlength l = hi - lo ” && seg x lo hi l.
  Proof. exact (@GenericRecordArray.seg_shape_to_seg A sizeA StoreStructsolver_tAsElement.cell). Qed.
  Lemma full_shape_to_full : forall x n,
  full_shape x n |-- EX l : list A,
    “ Zlength l = n ” && full x n l.
  Proof. exact (@GenericRecordArray.full_shape_to_full A sizeA StoreStructsolver_tAsElement.cell). Qed.
  Lemma seg_split_to_missing_i : forall x lo n m (l : list A) a,
  lo <= n < m ->
  seg x lo m l |-- StructPredsolver_t (x + n * sizeA) (Znth (n - lo) l a) ** missing_i x n lo m l.
  Proof. exact (@GenericRecordArray.seg_split_to_missing_i A sizeA StoreStructsolver_tAsElement.cell). Qed.
  Lemma full_split_to_missing_i : forall x n m (l : list A) a,
  0 <= n < m ->
  full x m l |-- StructPredsolver_t (x + n * sizeA) (Znth n l a) ** missing_i x n 0 m l.
  Proof. exact (@GenericRecordArray.full_split_to_missing_i A sizeA StoreStructsolver_tAsElement.cell). Qed.
  Lemma mixed_seg_split_to_mixed_missing_i : forall x lo n m (l : list (option A)) a,
  lo <= n < m ->
  mixed_seg x lo m l |-- mixed_at x n (Znth (n - lo) l a) ** mixed_missing_i x n lo m l.
  Proof. exact (@GenericRecordArray.mixed_seg_split_to_mixed_missing_i A sizeA StoreStructsolver_tAsElement.cell StoreStructsolver_tAsElement.undef_cell). Qed.
  Lemma mixed_full_split_to_mixed_missing_i : forall x n m (l : list (option A)) a,
  0 <= n < m ->
  mixed_full x m l |-- mixed_at x n (Znth n l a) ** mixed_missing_i x n 0 m l.
  Proof. exact (@GenericRecordArray.mixed_full_split_to_mixed_missing_i A sizeA StoreStructsolver_tAsElement.cell StoreStructsolver_tAsElement.undef_cell). Qed.
  Lemma missing_i_merge_to_seg : forall x lo n m a (l: list A),
  lo <= n < m ->
  StructPredsolver_t (x + n * sizeA) a ** missing_i x n lo m l |-- seg x lo m (replace_Znth (n - lo) a l).
  Proof. exact (@GenericRecordArray.missing_i_merge_to_seg A sizeA StoreStructsolver_tAsElement.cell). Qed.
  Lemma missing_i_merge_to_full : forall x n m a (l: list A),
  0 <= n < m ->
  StructPredsolver_t (x + n * sizeA) a ** missing_i x n 0 m l |-- full x m (replace_Znth n a l).
  Proof. exact (@GenericRecordArray.missing_i_merge_to_full A sizeA StoreStructsolver_tAsElement.cell). Qed.
  Lemma mixed_missing_i_merge_to_mixed_seg : forall x lo n m a (l: list (option A)),
  lo <= n < m ->
  mixed_at x n a ** mixed_missing_i x n lo m l |-- mixed_seg x lo m (replace_Znth (n - lo) a l).
  Proof. exact (@GenericRecordArray.mixed_missing_i_merge_to_mixed_seg A sizeA StoreStructsolver_tAsElement.cell StoreStructsolver_tAsElement.undef_cell). Qed.
  Lemma mixed_missing_i_merge_to_mixed_full : forall x n m a (l: list (option A)),
  0 <= n < m ->
  mixed_at x n a ** mixed_missing_i x n 0 m l |-- mixed_full x m (replace_Znth n a l).
  Proof. exact (@GenericRecordArray.mixed_missing_i_merge_to_mixed_full A sizeA StoreStructsolver_tAsElement.cell StoreStructsolver_tAsElement.undef_cell). Qed.
  Lemma undef_seg_split_to_undef_missing_i : forall x lo n m,
  lo <= n < m ->
  undef_seg x lo m |-- UndefStructPredsolver_t (x + n * sizeA) ** undef_missing_i x n lo m.
  Proof. exact (@GenericRecordArray.undef_seg_split_to_undef_missing_i sizeA StoreStructsolver_tAsElement.undef_cell). Qed.
  Lemma undef_full_split_to_undef_missing_i : forall x n m,
  0 <= n < m ->
  undef_full x m |-- UndefStructPredsolver_t (x + n * sizeA) ** undef_missing_i x n 0 m.
  Proof. exact (@GenericRecordArray.undef_full_split_to_undef_missing_i sizeA StoreStructsolver_tAsElement.undef_cell). Qed.
  Lemma undef_missing_i_merge_to_undef_seg : forall x lo n m,
  lo <= n < m ->
  UndefStructPredsolver_t (x + n * sizeA) ** undef_missing_i x n lo m |-- undef_seg x lo m.
  Proof. exact (@GenericRecordArray.undef_missing_i_merge_to_undef_seg sizeA StoreStructsolver_tAsElement.undef_cell). Qed.
  Lemma undef_missing_i_merge_to_undef_full : forall x n m,
  0 <= n < m ->
  UndefStructPredsolver_t (x + n * sizeA) ** undef_missing_i x n 0 m |-- undef_full x m.
  Proof. exact (@GenericRecordArray.undef_missing_i_merge_to_undef_full sizeA StoreStructsolver_tAsElement.undef_cell). Qed.
  Lemma mixed_seg_split_to_undef_missing_i : forall x lo n m (l : list (option A)),
  lo <= n < m ->
  mixed_seg x lo m l |-- UndefStructPredsolver_t (x + n * sizeA) ** undef_missing_i x n lo m.
  Proof. exact (@GenericRecordArray.mixed_seg_split_to_undef_missing_i A sizeA StoreStructsolver_tAsElement.cell StoreStructsolver_tAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_full_split_to_undef_missing_i : forall x n m (l : list (option A)),
  0 <= n < m ->
  mixed_full x m l |-- UndefStructPredsolver_t (x + n * sizeA) ** undef_missing_i x n 0 m.
  Proof. exact (@GenericRecordArray.mixed_full_split_to_undef_missing_i A sizeA StoreStructsolver_tAsElement.cell StoreStructsolver_tAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_missing_i_merge_to_undef_seg : forall x lo n m a (l: list (option A)),
  lo <= n < m ->
  mixed_at x n a ** mixed_missing_i x n lo m l |-- undef_seg x lo m.
  Proof. exact (@GenericRecordArray.mixed_missing_i_merge_to_undef_seg A sizeA StoreStructsolver_tAsElement.cell StoreStructsolver_tAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_missing_i_merge_to_undef_full : forall x n m a (l: list (option A)),
  0 <= n < m ->
  mixed_at x n a ** mixed_missing_i x n 0 m l |-- undef_full x m.
  Proof. exact (@GenericRecordArray.mixed_missing_i_merge_to_undef_full A sizeA StoreStructsolver_tAsElement.cell StoreStructsolver_tAsElement.undef_cell cell_laws). Qed.
  Lemma seg_shape_split_to_missing_i_shape : forall x lo n m,
  lo <= n < m ->
  seg_shape x lo m |-- EX a, StructPredsolver_t (x + n * sizeA) a ** missing_i_shape x n lo m.
  Proof. exact (@GenericRecordArray.seg_shape_split_to_missing_i_shape A sizeA StoreStructsolver_tAsElement.cell). Qed.
  Lemma full_shape_split_to_missing_i_shape : forall x n m,
  0 <= n < m ->
  full_shape x m |-- EX a, StructPredsolver_t (x + n * sizeA) a ** missing_i_shape x n 0 m.
  Proof. exact (@GenericRecordArray.full_shape_split_to_missing_i_shape A sizeA StoreStructsolver_tAsElement.cell). Qed.
  Lemma missing_i_shape_merge_to_seg_shape : forall x lo n m a,
  lo <= n < m ->
  StructPredsolver_t (x + n * sizeA) a ** missing_i_shape x n lo m |-- seg_shape x lo m.
  Proof. exact (@GenericRecordArray.missing_i_shape_merge_to_seg_shape A sizeA StoreStructsolver_tAsElement.cell). Qed.
  Lemma missing_i_shape_merge_to_full_shape : forall x n m a,
  0 <= n < m ->
  StructPredsolver_t (x + n * sizeA) a ** missing_i_shape x n 0 m |-- full_shape x m.
  Proof. exact (@GenericRecordArray.missing_i_shape_merge_to_full_shape A sizeA StoreStructsolver_tAsElement.cell). Qed.
  Lemma seg_split_to_seg : forall x lo mid hi (l : list A),
  lo <= mid <= hi ->
  seg x lo hi l |-- seg x lo mid (sublist 0 (mid - lo) l) ** seg x mid hi (sublist (mid - lo) (hi - lo) l).
  Proof. exact (@GenericRecordArray.seg_split_to_seg A sizeA StoreStructsolver_tAsElement.cell). Qed.
  Lemma undef_seg_split_to_undef_seg : forall x lo mid hi,
  lo <= mid <= hi ->
  undef_seg x lo hi |-- undef_seg x lo mid ** undef_seg x mid hi.
  Proof. exact (@GenericRecordArray.undef_seg_split_to_undef_seg sizeA StoreStructsolver_tAsElement.undef_cell). Qed.
  Lemma seg_shape_split_to_seg_shape : forall x lo mid hi,
  lo <= mid <= hi ->
  seg_shape x lo hi |-- seg_shape x lo mid ** seg_shape x mid hi.
  Proof. exact (@GenericRecordArray.seg_shape_split_to_seg_shape A sizeA StoreStructsolver_tAsElement.cell). Qed.
  Lemma mixed_seg_split_to_mixed_seg : forall x lo mid hi (l : list (option A)),
  lo <= mid <= hi ->
  mixed_seg x lo hi l |--
  mixed_seg x lo mid (sublist 0 (mid - lo) l) ** mixed_seg x mid hi (sublist (mid - lo) (hi - lo) l).
  Proof. exact (@GenericRecordArray.mixed_seg_split_to_mixed_seg A sizeA StoreStructsolver_tAsElement.cell StoreStructsolver_tAsElement.undef_cell). Qed.
  Lemma full_split_to_seg : forall x n m (l : list A),
  0 <= n <= m ->
  full x m l |--
  seg x 0 n (sublist 0 n l) ** seg x n m (sublist n m l).
  Proof. exact (@GenericRecordArray.full_split_to_seg A sizeA StoreStructsolver_tAsElement.cell). Qed.
  Lemma mixed_full_split_to_mixed_seg : forall x n m (l : list (option A)),
  0 <= n <= m ->
  mixed_full x m l |--
  mixed_seg x 0 n (sublist 0 n l) ** mixed_seg x n m (sublist n m l).
  Proof. exact (@GenericRecordArray.mixed_full_split_to_mixed_seg A sizeA StoreStructsolver_tAsElement.cell StoreStructsolver_tAsElement.undef_cell). Qed.
  Lemma full_split_to_full : forall x n m (l : list A),
  0 <= n <= m ->
  full x m l |--
  full x n (sublist 0 n l) ** full (x + n * sizeA) (m - n) (sublist n m l).
  Proof. exact (@GenericRecordArray.full_split_to_full A sizeA StoreStructsolver_tAsElement.cell). Qed.
  Lemma mixed_full_split_to_mixed_full : forall x n m (l : list (option A)),
  0 <= n <= m ->
  mixed_full x m l |--
  mixed_full x n (sublist 0 n l) ** mixed_full (x + n * sizeA) (m - n) (sublist n m l).
  Proof. exact (@GenericRecordArray.mixed_full_split_to_mixed_full A sizeA StoreStructsolver_tAsElement.cell StoreStructsolver_tAsElement.undef_cell). Qed.
  Lemma undef_full_split_to_undef_seg : forall x n m,
  0 <= n <= m ->
  undef_full x m |--
  undef_seg x 0 n ** undef_seg x n m.
  Proof. exact (@GenericRecordArray.undef_full_split_to_undef_seg sizeA StoreStructsolver_tAsElement.undef_cell). Qed.
  Lemma undef_full_split_to_undef_full : forall x n m,
  0 <= n <= m ->
  undef_full x m |--
  undef_full x n ** undef_full (x + n * sizeA) (m - n).
  Proof. exact (@GenericRecordArray.undef_full_split_to_undef_full sizeA StoreStructsolver_tAsElement.undef_cell). Qed.
  Lemma full_shape_split_to_seg_shape : forall x n m,
  0 <= n <= m ->
  full_shape x m |--
  seg_shape x 0 n ** seg_shape x n m.
  Proof. exact (@GenericRecordArray.full_shape_split_to_seg_shape A sizeA StoreStructsolver_tAsElement.cell). Qed.
  Lemma full_shape_split_to_full_shape : forall x n m,
  0 <= n <= m ->
  full_shape x m |--
  full_shape x n ** full_shape (x + n * sizeA) (m - n).
  Proof. exact (@GenericRecordArray.full_shape_split_to_full_shape A sizeA StoreStructsolver_tAsElement.cell). Qed.
  Lemma seg_merge_to_seg : forall x lo mid hi (l1 l2 : list A),
  lo <= mid <= hi ->
  seg x lo mid l1 ** seg x mid hi l2 |-- seg x lo hi (l1 ++ l2).
  Proof. exact (@GenericRecordArray.seg_merge_to_seg A sizeA StoreStructsolver_tAsElement.cell). Qed.
  Lemma mixed_seg_merge_to_mixed_seg : forall x lo mid hi (l1 l2 : list (option A)),
  lo <= mid <= hi ->
  mixed_seg x lo mid l1 ** mixed_seg x mid hi l2 |-- mixed_seg x lo hi (l1 ++ l2).
  Proof. exact (@GenericRecordArray.mixed_seg_merge_to_mixed_seg A sizeA StoreStructsolver_tAsElement.cell StoreStructsolver_tAsElement.undef_cell). Qed.
  Lemma undef_seg_merge_to_undef_seg : forall x lo mid hi,
  lo <= mid <= hi ->
  undef_seg x lo mid ** undef_seg x mid hi |-- undef_seg x lo hi.
  Proof. exact (@GenericRecordArray.undef_seg_merge_to_undef_seg sizeA StoreStructsolver_tAsElement.undef_cell). Qed.
  Lemma seg_shape_merge_to_seg_shape : forall x lo mid hi,
  lo <= mid <= hi ->
  seg_shape x lo mid ** seg_shape x mid hi |-- seg_shape x lo hi.
  Proof. exact (@GenericRecordArray.seg_shape_merge_to_seg_shape A sizeA StoreStructsolver_tAsElement.cell). Qed.
  Lemma seg_merge_to_full : forall x lo mid hi (l1 l2 : list A),
  lo <= mid <= hi ->
  seg x lo mid l1 ** seg x mid hi l2 |-- full (x + lo * sizeA) (hi - lo) (l1 ++ l2).
  Proof. exact (@GenericRecordArray.seg_merge_to_full A sizeA StoreStructsolver_tAsElement.cell). Qed.
  Lemma mixed_seg_merge_to_mixed_full : forall x lo mid hi (l1 l2 : list (option A)),
  lo <= mid <= hi ->
  mixed_seg x lo mid l1 ** mixed_seg x mid hi l2 |-- mixed_full (x + lo * sizeA) (hi - lo) (l1 ++ l2).
  Proof. exact (@GenericRecordArray.mixed_seg_merge_to_mixed_full A sizeA StoreStructsolver_tAsElement.cell StoreStructsolver_tAsElement.undef_cell). Qed.
  Lemma full_merge_to_full : forall x n m (l1 l2 : list A),
  0 <= n <= m ->
  full x n l1 ** full (x + n * sizeA) (m - n) l2 |-- full x m (l1 ++ l2).
  Proof. exact (@GenericRecordArray.full_merge_to_full A sizeA StoreStructsolver_tAsElement.cell). Qed.
  Lemma full_snoc : forall x n (l : list A) a,
  0 <= n -> Zlength l = n ->
  full x n l ** StructPredsolver_t (x + n * sizeA) a |-- full x (n + 1) (l ++ a :: nil).
  Proof. exact (@GenericRecordArray.full_snoc A sizeA StoreStructsolver_tAsElement.cell). Qed.
  Lemma missing_i_replace_same : forall x i lo hi (l : list A) a,
  lo <= i < hi -> Zlength l = hi - lo ->
  missing_i x i lo hi l |--
  missing_i x i lo hi (replace_Znth (i - lo) a l).
  Proof. exact (@GenericRecordArray.missing_i_replace_same A sizeA StoreStructsolver_tAsElement.cell). Qed.
  Lemma mixed_full_merge_to_mixed_full : forall x n m (l1 l2 : list (option A)),
  0 <= n <= m ->
  mixed_full x n l1 ** mixed_full (x + n * sizeA) (m - n) l2 |-- mixed_full x m (l1 ++ l2).
  Proof. exact (@GenericRecordArray.mixed_full_merge_to_mixed_full A sizeA StoreStructsolver_tAsElement.cell StoreStructsolver_tAsElement.undef_cell). Qed.
  Lemma undef_seg_merge_to_undef_full : forall x lo mid hi,
  lo <= mid <= hi ->
  undef_seg x lo mid ** undef_seg x mid hi |-- undef_full (x + lo * sizeA) (hi - lo).
  Proof. exact (@GenericRecordArray.undef_seg_merge_to_undef_full sizeA StoreStructsolver_tAsElement.undef_cell). Qed.
  Lemma undef_full_merge_to_undef_full : forall x n m,
  0 <= n <= m ->
  undef_full x n ** undef_full (x + n * sizeA) (m - n) |-- undef_full x m.
  Proof. exact (@GenericRecordArray.undef_full_merge_to_undef_full sizeA StoreStructsolver_tAsElement.undef_cell). Qed.
  Lemma seg_shape_merge_to_full_shape : forall x lo mid hi,
  lo <= mid <= hi ->
  seg_shape x lo mid ** seg_shape x mid hi |-- full_shape (x + lo * sizeA) (hi - lo).
  Proof. exact (@GenericRecordArray.seg_shape_merge_to_full_shape A sizeA StoreStructsolver_tAsElement.cell). Qed.
  Lemma full_shape_merge_to_full_shape : forall x n m,
  0 <= n <= m ->
  full_shape x n ** full_shape (x + n * sizeA) (m - n) |-- full_shape x m.
  Proof. exact (@GenericRecordArray.full_shape_merge_to_full_shape A sizeA StoreStructsolver_tAsElement.cell). Qed.
  Lemma seg_shape_to_undef_seg : forall x lo hi,
  seg_shape x lo hi |-- undef_seg x lo hi.
  Proof. exact (@GenericRecordArray.seg_shape_to_undef_seg A sizeA StoreStructsolver_tAsElement.cell StoreStructsolver_tAsElement.undef_cell cell_laws). Qed.
  Lemma full_shape_to_undef_full : forall x n,
  full_shape x n |-- undef_full x n.
  Proof. exact (@GenericRecordArray.full_shape_to_undef_full A sizeA StoreStructsolver_tAsElement.cell StoreStructsolver_tAsElement.undef_cell cell_laws). Qed.
  Lemma undef_seg_to_align : forall x lo hi,
  undef_seg x lo hi |-- store_align_n ((hi - lo) * sizeA).
  Proof. exact (@GenericRecordArray.undef_seg_to_align A sizeA StoreStructsolver_tAsElement.cell StoreStructsolver_tAsElement.undef_cell cell_laws). Qed.
  Lemma seg_to_align : forall x lo hi (l : list A),
  seg x lo hi l |-- store_align_n ((hi - lo) * sizeA) .
  Proof. exact (@GenericRecordArray.seg_to_align A sizeA StoreStructsolver_tAsElement.cell StoreStructsolver_tAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_seg_to_align : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- store_align_n ((hi - lo) * sizeA).
  Proof. exact (@GenericRecordArray.mixed_seg_to_align A sizeA StoreStructsolver_tAsElement.cell StoreStructsolver_tAsElement.undef_cell cell_laws). Qed.
  Lemma seg_shape_to_align : forall x lo hi,
  seg_shape x lo hi |-- store_align_n ((hi - lo) * sizeA).
  Proof. exact (@GenericRecordArray.seg_shape_to_align A sizeA StoreStructsolver_tAsElement.cell StoreStructsolver_tAsElement.undef_cell cell_laws). Qed.
  Lemma full_to_align : forall x n (l : list A),
  full x n l |-- store_align_n (n * sizeA).
  Proof. exact (@GenericRecordArray.full_to_align A sizeA StoreStructsolver_tAsElement.cell StoreStructsolver_tAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_full_to_align : forall x n (l : list (option A)),
  mixed_full x n l |-- store_align_n (n * sizeA).
  Proof. exact (@GenericRecordArray.mixed_full_to_align A sizeA StoreStructsolver_tAsElement.cell StoreStructsolver_tAsElement.undef_cell cell_laws). Qed.
  Lemma undef_full_to_align : forall x n,
  undef_full x n |-- store_align_n (n * sizeA).
  Proof. exact (@GenericRecordArray.undef_full_to_align A sizeA StoreStructsolver_tAsElement.cell StoreStructsolver_tAsElement.undef_cell cell_laws). Qed.
  Lemma full_shape_to_align : forall x n,
  full_shape x n |-- store_align_n (n * sizeA).
  Proof. exact (@GenericRecordArray.full_shape_to_align A sizeA StoreStructsolver_tAsElement.cell StoreStructsolver_tAsElement.undef_cell cell_laws). Qed.
  Lemma undef_full_valid : forall x n,
  undef_full x n |-- “ 0 <= n ”.
  Proof. exact (@GenericRecordArray.undef_full_valid sizeA StoreStructsolver_tAsElement.undef_cell). Qed.
  Lemma full_shape_valid : forall x n,
  full_shape x n |-- “ 0 <= n ”.
  Proof. exact (@GenericRecordArray.full_shape_valid A sizeA StoreStructsolver_tAsElement.cell). Qed.
  Lemma seg_length_range : forall x lo hi (l : list A),
  seg x lo hi l |-- “ 0 <= (hi - lo) * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.seg_length_range A sizeA StoreStructsolver_tAsElement.cell StoreStructsolver_tAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_seg_length_range : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- “ 0 <= (hi - lo) * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.mixed_seg_length_range A sizeA StoreStructsolver_tAsElement.cell StoreStructsolver_tAsElement.undef_cell cell_laws). Qed.
  Lemma undef_seg_length_range : forall x lo hi,
  undef_seg x lo hi |-- “ 0 <= (hi - lo) * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.undef_seg_length_range A sizeA StoreStructsolver_tAsElement.cell StoreStructsolver_tAsElement.undef_cell cell_laws). Qed.
  Lemma seg_shape_length_range : forall x lo hi,
  seg_shape x lo hi |-- “ 0 <= (hi - lo) * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.seg_shape_length_range A sizeA StoreStructsolver_tAsElement.cell StoreStructsolver_tAsElement.undef_cell cell_laws). Qed.
  Lemma full_length_range : forall x n (l : list A),
  full x n l |-- “ 0 <= n * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.full_length_range A sizeA StoreStructsolver_tAsElement.cell StoreStructsolver_tAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_full_length_range : forall x n (l : list (option A)),
  mixed_full x n l |-- “ 0 <= n * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.mixed_full_length_range A sizeA StoreStructsolver_tAsElement.cell StoreStructsolver_tAsElement.undef_cell cell_laws). Qed.
  Lemma undef_full_length_range : forall x n,
  undef_full x n |-- “ 0 <= n * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.undef_full_length_range A sizeA StoreStructsolver_tAsElement.cell StoreStructsolver_tAsElement.undef_cell cell_laws). Qed.
  Lemma full_shape_length_range : forall x n,
  full_shape x n |-- “ 0 <= n * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.full_shape_length_range A sizeA StoreStructsolver_tAsElement.cell StoreStructsolver_tAsElement.undef_cell cell_laws). Qed.
  End GenericArray.
Ltac ArraySimplify :=
  repeat progress (
    match goal with
      | |- context [seg ?x ?lo ?hi nil] => rewrite (seg_empty x lo hi)
      | |- context [mixed_seg ?x ?lo ?hi nil] => rewrite (mixed_seg_empty x lo hi)
      | |- context [undef_seg ?x ?lo ?lo] => rewrite (undef_seg_empty x lo)
      | |- context [seg_shape ?x ?lo ?lo] => rewrite (seg_shape_empty x lo)
      | |- context [seg ?x ?lo ?hi (?a :: ?l)] => rewrite (seg_unfold x lo hi l a)
      | |- context [mixed_seg ?x ?lo ?hi (?a :: ?l)] => rewrite (mixed_seg_unfold x lo hi l a)
      | |- context [missing_i ?x ?i ?lo ?hi nil] => rewrite (missing_i_empty x i lo hi)
      | |- context [mixed_missing_i ?x ?i ?lo ?hi nil] => rewrite (mixed_missing_i_empty x i lo hi)
      | |- context [undef_missing_i ?x ?i ?lo ?lo] => rewrite (undef_missing_i_empty x i lo)
      | |- context [missing_i_shape ?x ?i ?lo ?lo] => rewrite (missing_i_shape_empty x i lo)
      | |- context [missing_i ?x ?i ?lo ?hi (?a :: ?l)] => rewrite (missing_i_unfold x i lo hi l a)
      | |- context [mixed_missing_i ?x ?i ?lo ?hi (?a :: ?l)] => rewrite (mixed_missing_i_unfold x i lo hi l a)
      | |- context [full ?x ?n nil] => rewrite (full_empty x n)
      | |- context [mixed_full ?x ?n nil] => rewrite (mixed_full_empty x n)
      | |- context [undef_full ?x 0] => rewrite (undef_full_empty x)
      | |- context [full_shape ?x 0] => rewrite (full_shape_empty x)
      | |- context [full ?x ?n (?a :: ?l)] => rewrite (full_unfold x n l a)
      | |- context [mixed_full ?x ?n (?a :: ?l)] => rewrite (mixed_full_unfold x n l a)
      | |- context [undef_full ?x (?n + 1)] => rewrite (undef_full_unfold x n)
      | |- context [full_shape ?x (?n + 1)] => rewrite (full_shape_unfold x n)
    end).
End Structsolver_tArray.

Section solver_tByteProofs.
Context {recordCEnv : CEnv}.
Existing Instance recordCEnv.
Context {recordLayout : @RecordLayoutsolver_t recordCEnv ProgramArch.pointer_model}.
Existing Instance recordLayout.

Lemma undefstore_Predsolver_t_to_uchar_full : forall x,
  UndefStructPredsolver_t x |-- UCharArray.undef_full x 288.
Proof.
  intros. unfold UndefStructPredsolver_t, StructPaddingsolver_t.
  sep_apply union_undef_int_to_uchar_full.
  sep_apply union_undef_int_to_uchar_full.
  sep_apply union_undef_int_to_uchar_full.
  sep_apply union_undef_int_to_uchar_full.
  assert (Hfield_bytes : forall p, UndefStructPredvecp_t p |-- UCharArray.undef_full p 12) by apply undefstore_Predvecp_t_to_uchar_full.
  sep_apply Hfield_bytes. clear Hfield_bytes.
  assert (Hfield_bytes : forall p, UndefStructPredvecp_t p |-- UCharArray.undef_full p 12) by apply undefstore_Predvecp_t_to_uchar_full.
  sep_apply Hfield_bytes. clear Hfield_bytes.
  sep_apply union_undef_double_to_uchar_full.
  sep_apply union_undef_double_to_uchar_full.
  sep_apply union_undef_float_to_uchar_full.
  sep_apply union_undef_float_to_uchar_full.
  sep_apply union_undef_ptr_to_uchar_full.
  sep_apply union_undef_ptr_to_uchar_full.
  sep_apply union_undef_ptr_to_uchar_full.
  sep_apply union_undef_ptr_to_uchar_full.
  sep_apply union_undef_ptr_to_uchar_full.
  sep_apply union_undef_ptr_to_uchar_full.
  sep_apply union_undef_ptr_to_uchar_full.
  sep_apply union_undef_ptr_to_uchar_full.
  sep_apply union_undef_ptr_to_uchar_full.
  assert (Hfield_bytes : forall p, UndefStructPredveci_t p |-- UCharArray.undef_full p 12) by apply undefstore_Predveci_t_to_uchar_full.
  sep_apply Hfield_bytes. clear Hfield_bytes.
  assert (Hfield_bytes : forall p, UndefStructPredveci_t p |-- UCharArray.undef_full p 12) by apply undefstore_Predveci_t_to_uchar_full.
  sep_apply Hfield_bytes. clear Hfield_bytes.
  assert (Hfield_bytes : forall p, UndefStructPredveci_t p |-- UCharArray.undef_full p 12) by apply undefstore_Predveci_t_to_uchar_full.
  sep_apply Hfield_bytes. clear Hfield_bytes.
  assert (Hfield_bytes : forall p, UndefStructPredveci_t p |-- UCharArray.undef_full p 12) by apply undefstore_Predveci_t_to_uchar_full.
  sep_apply Hfield_bytes. clear Hfield_bytes.
  assert (Hfield_bytes : forall p, UndefStructPredveci_t p |-- UCharArray.undef_full p 12) by apply undefstore_Predveci_t_to_uchar_full.
  sep_apply Hfield_bytes. clear Hfield_bytes.
  sep_apply union_undef_int_to_uchar_full.
  sep_apply union_undef_int_to_uchar_full.
  sep_apply union_undef_int_to_uchar_full.
  sep_apply union_undef_double_to_uchar_full.
  sep_apply union_undef_double_to_uchar_full.
  sep_apply union_undef_int_to_uchar_full.
  sep_apply undefstore_Predstats_t_to_uchar_full.
  try rewrite sizeof_int; try rewrite sizeof_int; try rewrite sizeof_int; try rewrite sizeof_int; try rewrite StoreStructvecp_tAsElement_sizeA_eq; try rewrite sizeof_int; try rewrite sizeof_int; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite StoreStructvecp_tAsElement_sizeA_eq; try rewrite sizeof_int; try rewrite sizeof_int; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite sizeof_double; try rewrite sizeof_double; try rewrite sizeof_float; try rewrite sizeof_float; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite StoreStructveci_tAsElement_sizeA_eq; try rewrite sizeof_int; try rewrite sizeof_int; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite StoreStructveci_tAsElement_sizeA_eq; try rewrite sizeof_int; try rewrite sizeof_int; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite StoreStructveci_tAsElement_sizeA_eq; try rewrite sizeof_int; try rewrite sizeof_int; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite StoreStructveci_tAsElement_sizeA_eq; try rewrite sizeof_int; try rewrite sizeof_int; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite StoreStructveci_tAsElement_sizeA_eq; try rewrite sizeof_int; try rewrite sizeof_int; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite sizeof_int; try rewrite sizeof_int; try rewrite sizeof_int; try rewrite sizeof_double; try rewrite sizeof_double; try rewrite sizeof_int; try rewrite StoreStructstats_tAsElement_sizeA_eq; try rewrite sizeof_uint64; try rewrite sizeof_uint64; try rewrite sizeof_uint64; try rewrite sizeof_uint64; try rewrite sizeof_uint64; try rewrite sizeof_uint64; try rewrite sizeof_uint64; try rewrite sizeof_uint64; try rewrite sizeof_uint64; try rewrite sizeof_uint64; try rewrite sizeof_uint64; 
  try rewrite record_eval_addr_expr_struct_solver_t_size; try rewrite record_eval_addr_expr_struct_solver_t_cap; try rewrite record_eval_addr_expr_struct_solver_t_qhead; try rewrite record_eval_addr_expr_struct_solver_t_qtail; try rewrite record_eval_addr_expr_struct_solver_t_clauses; try rewrite record_eval_addr_expr_struct_solver_t_learnts; try rewrite record_eval_addr_expr_struct_solver_t_var_inc; try rewrite record_eval_addr_expr_struct_solver_t_var_decay; try rewrite record_eval_addr_expr_struct_solver_t_cla_inc; try rewrite record_eval_addr_expr_struct_solver_t_cla_decay; try rewrite record_eval_addr_expr_struct_solver_t_wlists; try rewrite record_eval_addr_expr_struct_solver_t_activity; try rewrite record_eval_addr_expr_struct_solver_t_assigns; try rewrite record_eval_addr_expr_struct_solver_t_orderpos; try rewrite record_eval_addr_expr_struct_solver_t_reasons; try rewrite record_eval_addr_expr_struct_solver_t_levels; try rewrite record_eval_addr_expr_struct_solver_t_trail; try rewrite record_eval_addr_expr_struct_solver_t_binary; try rewrite record_eval_addr_expr_struct_solver_t_tags; try rewrite record_eval_addr_expr_struct_solver_t_tagged; try rewrite record_eval_addr_expr_struct_solver_t_stack; try rewrite record_eval_addr_expr_struct_solver_t_order; try rewrite record_eval_addr_expr_struct_solver_t_trail_lim; try rewrite record_eval_addr_expr_struct_solver_t_model; try rewrite record_eval_addr_expr_struct_solver_t_root_level; try rewrite record_eval_addr_expr_struct_solver_t_simpdb_assigns; try rewrite record_eval_addr_expr_struct_solver_t_simpdb_props; try rewrite record_eval_addr_expr_struct_solver_t_random_seed; try rewrite record_eval_addr_expr_struct_solver_t_progress_estimate; try rewrite record_eval_addr_expr_struct_solver_t_verbosity; try rewrite record_eval_addr_expr_struct_solver_t_stats; try lia.
  eapply derivable1_trans with (y := union_uchar_chunks x (cons 4 (cons 4 (cons 4 (cons 4 (cons 12 (cons 12 (cons 8 (cons 8 (cons 4 (cons 4 (cons 4 (cons 4 (cons 4 (cons 4 (cons 4 (cons 4 (cons 4 (cons 4 (cons 4 (cons 12 (cons 12 (cons 12 (cons 12 (cons 12 (cons 4 (cons 4 (cons 4 (cons 4 (cons 8 (cons 8 (cons 4 (cons 4 (cons 88 (nil))))))))))))))))))))))))))))))))))).
  - cbn [union_uchar_chunks].
    try rewrite UCharArray.undef_full_empty.
    try replace (x + 0) with x by lia.
    try replace ((x + 4)) with (x + 4) by lia.
    try replace (((x + 4) + 4)) with (x + 8) by lia.
    try replace (((x + 8) + 4)) with (x + 12) by lia.
    try replace (((x + 12) + 4)) with (x + 16) by lia.
    try replace (((x + 16) + 12)) with (x + 28) by lia.
    try replace (((x + 28) + 12)) with (x + 40) by lia.
    try replace (((x + 40) + 8)) with (x + 48) by lia.
    try replace (((x + 48) + 8)) with (x + 56) by lia.
    try replace (((x + 56) + 4)) with (x + 60) by lia.
    try replace (((x + 60) + 4)) with (x + 64) by lia.
    try replace (((x + 64) + 4)) with (x + 68) by lia.
    try replace (((x + 68) + 4)) with (x + 72) by lia.
    try replace (((x + 72) + 4)) with (x + 76) by lia.
    try replace (((x + 76) + 4)) with (x + 80) by lia.
    try replace (((x + 80) + 4)) with (x + 84) by lia.
    try replace (((x + 84) + 4)) with (x + 88) by lia.
    try replace (((x + 88) + 4)) with (x + 92) by lia.
    try replace (((x + 92) + 4)) with (x + 96) by lia.
    try replace (((x + 96) + 4)) with (x + 100) by lia.
    try replace (((x + 100) + 12)) with (x + 112) by lia.
    try replace (((x + 112) + 12)) with (x + 124) by lia.
    try replace (((x + 124) + 12)) with (x + 136) by lia.
    try replace (((x + 136) + 12)) with (x + 148) by lia.
    try replace (((x + 148) + 12)) with (x + 160) by lia.
    try replace (((x + 160) + 4)) with (x + 164) by lia.
    try replace (((x + 164) + 4)) with (x + 168) by lia.
    try replace (((x + 168) + 4)) with (x + 172) by lia.
    try replace (((x + 172) + 4)) with (x + 176) by lia.
    try replace (((x + 176) + 8)) with (x + 184) by lia.
    try replace (((x + 184) + 8)) with (x + 192) by lia.
    try replace (((x + 192) + 4)) with (x + 196) by lia.
    try replace (((x + 196) + 4)) with (x + 200) by lia.
    cancel; entailer!.
  - eapply derivable1_trans.
    + apply union_uchar_chunks_to_full. repeat constructor; lia.
    + cbn [union_uchar_chunks_size]. entailer!.
Qed.

Lemma uchar_full_to_undefstore_Predsolver_t : forall x,
  aligned 8 x ->
  UCharArray.undef_full x 288 |-- UndefStructPredsolver_t x.
Proof.
  intros x Hx.
  eapply derivable1_trans with (y := union_uchar_chunks x (cons 4 (cons 4 (cons 4 (cons 4 (cons 12 (cons 12 (cons 8 (cons 8 (cons 4 (cons 4 (cons 4 (cons 4 (cons 4 (cons 4 (cons 4 (cons 4 (cons 4 (cons 4 (cons 4 (cons 12 (cons 12 (cons 12 (cons 12 (cons 12 (cons 4 (cons 4 (cons 4 (cons 4 (cons 8 (cons 8 (cons 4 (cons 4 (cons 88 (nil))))))))))))))))))))))))))))))))))).
  - cbn [union_uchar_chunks_size].
    apply (union_uchar_full_to_chunks x (cons 4 (cons 4 (cons 4 (cons 4 (cons 12 (cons 12 (cons 8 (cons 8 (cons 4 (cons 4 (cons 4 (cons 4 (cons 4 (cons 4 (cons 4 (cons 4 (cons 4 (cons 4 (cons 4 (cons 12 (cons 12 (cons 12 (cons 12 (cons 12 (cons 4 (cons 4 (cons 4 (cons 4 (cons 8 (cons 8 (cons 4 (cons 4 (cons 88 (nil))))))))))))))))))))))))))))))))))). repeat constructor; lia.
  - unfold UndefStructPredsolver_t, StructPaddingsolver_t. cbn [union_uchar_chunks].
    try rewrite UCharArray.undef_full_empty.
    try rewrite record_eval_addr_expr_struct_solver_t_size; try rewrite record_eval_addr_expr_struct_solver_t_cap; try rewrite record_eval_addr_expr_struct_solver_t_qhead; try rewrite record_eval_addr_expr_struct_solver_t_qtail; try rewrite record_eval_addr_expr_struct_solver_t_clauses; try rewrite record_eval_addr_expr_struct_solver_t_learnts; try rewrite record_eval_addr_expr_struct_solver_t_var_inc; try rewrite record_eval_addr_expr_struct_solver_t_var_decay; try rewrite record_eval_addr_expr_struct_solver_t_cla_inc; try rewrite record_eval_addr_expr_struct_solver_t_cla_decay; try rewrite record_eval_addr_expr_struct_solver_t_wlists; try rewrite record_eval_addr_expr_struct_solver_t_activity; try rewrite record_eval_addr_expr_struct_solver_t_assigns; try rewrite record_eval_addr_expr_struct_solver_t_orderpos; try rewrite record_eval_addr_expr_struct_solver_t_reasons; try rewrite record_eval_addr_expr_struct_solver_t_levels; try rewrite record_eval_addr_expr_struct_solver_t_trail; try rewrite record_eval_addr_expr_struct_solver_t_binary; try rewrite record_eval_addr_expr_struct_solver_t_tags; try rewrite record_eval_addr_expr_struct_solver_t_tagged; try rewrite record_eval_addr_expr_struct_solver_t_stack; try rewrite record_eval_addr_expr_struct_solver_t_order; try rewrite record_eval_addr_expr_struct_solver_t_trail_lim; try rewrite record_eval_addr_expr_struct_solver_t_model; try rewrite record_eval_addr_expr_struct_solver_t_root_level; try rewrite record_eval_addr_expr_struct_solver_t_simpdb_assigns; try rewrite record_eval_addr_expr_struct_solver_t_simpdb_props; try rewrite record_eval_addr_expr_struct_solver_t_random_seed; try rewrite record_eval_addr_expr_struct_solver_t_progress_estimate; try rewrite record_eval_addr_expr_struct_solver_t_verbosity; try rewrite record_eval_addr_expr_struct_solver_t_stats; try lia.
    try replace (x + 0) with x by lia.
    try replace ((x + 4)) with (x + 4) by lia.
    try replace (((x + 4) + 4)) with (x + 8) by lia.
    try replace (((x + 8) + 4)) with (x + 12) by lia.
    try replace (((x + 12) + 4)) with (x + 16) by lia.
    try replace (((x + 16) + 12)) with (x + 28) by lia.
    try replace (((x + 28) + 12)) with (x + 40) by lia.
    try replace (((x + 40) + 8)) with (x + 48) by lia.
    try replace (((x + 48) + 8)) with (x + 56) by lia.
    try replace (((x + 56) + 4)) with (x + 60) by lia.
    try replace (((x + 60) + 4)) with (x + 64) by lia.
    try replace (((x + 64) + 4)) with (x + 68) by lia.
    try replace (((x + 68) + 4)) with (x + 72) by lia.
    try replace (((x + 72) + 4)) with (x + 76) by lia.
    try replace (((x + 76) + 4)) with (x + 80) by lia.
    try replace (((x + 80) + 4)) with (x + 84) by lia.
    try replace (((x + 84) + 4)) with (x + 88) by lia.
    try replace (((x + 88) + 4)) with (x + 92) by lia.
    try replace (((x + 92) + 4)) with (x + 96) by lia.
    try replace (((x + 96) + 4)) with (x + 100) by lia.
    try replace (((x + 100) + 12)) with (x + 112) by lia.
    try replace (((x + 112) + 12)) with (x + 124) by lia.
    try replace (((x + 124) + 12)) with (x + 136) by lia.
    try replace (((x + 136) + 12)) with (x + 148) by lia.
    try replace (((x + 148) + 12)) with (x + 160) by lia.
    try replace (((x + 160) + 4)) with (x + 164) by lia.
    try replace (((x + 164) + 4)) with (x + 168) by lia.
    try replace (((x + 168) + 4)) with (x + 172) by lia.
    try replace (((x + 172) + 4)) with (x + 176) by lia.
    try replace (((x + 176) + 8)) with (x + 184) by lia.
    try replace (((x + 184) + 8)) with (x + 192) by lia.
    try replace (((x + 192) + 4)) with (x + 196) by lia.
    try replace (((x + 196) + 4)) with (x + 200) by lia.
  sep_apply (union_uchar_full_to_undef_int (x) ltac:(apply (union_aligned_weaken 8 4 x); [lia | lia | reflexivity | assumption])).
  sep_apply (union_uchar_full_to_undef_int (x + 4) ltac:(apply (union_aligned_add_stride 4 x 4); [lia | apply (union_aligned_weaken 8 4 x); [lia | lia | reflexivity | assumption] | reflexivity])).
  sep_apply (union_uchar_full_to_undef_int (x + 8) ltac:(apply (union_aligned_add_stride 4 x 8); [lia | apply (union_aligned_weaken 8 4 x); [lia | lia | reflexivity | assumption] | reflexivity])).
  sep_apply (union_uchar_full_to_undef_int (x + 12) ltac:(apply (union_aligned_add_stride 4 x 12); [lia | apply (union_aligned_weaken 8 4 x); [lia | lia | reflexivity | assumption] | reflexivity])).
  assert (Hbytes_field : forall p, aligned 4 p -> UCharArray.undef_full p 12 |-- UndefStructPredvecp_t p) by apply uchar_full_to_undefstore_Predvecp_t.
  sep_apply (Hbytes_field (x + 16) ltac:(apply (union_aligned_add_stride 4 x 16); [lia | apply (union_aligned_weaken 8 4 x); [lia | lia | reflexivity | assumption] | reflexivity])).
  clear Hbytes_field.
  assert (Hbytes_field : forall p, aligned 4 p -> UCharArray.undef_full p 12 |-- UndefStructPredvecp_t p) by apply uchar_full_to_undefstore_Predvecp_t.
  sep_apply (Hbytes_field (x + 28) ltac:(apply (union_aligned_add_stride 4 x 28); [lia | apply (union_aligned_weaken 8 4 x); [lia | lia | reflexivity | assumption] | reflexivity])).
  clear Hbytes_field.
  sep_apply (union_uchar_full_to_undef_double (x + 40) ltac:(apply (union_aligned_add_stride 8 x 40); [lia | apply (union_aligned_weaken 8 8 x); [lia | lia | reflexivity | assumption] | reflexivity])).
  sep_apply (union_uchar_full_to_undef_double (x + 48) ltac:(apply (union_aligned_add_stride 8 x 48); [lia | apply (union_aligned_weaken 8 8 x); [lia | lia | reflexivity | assumption] | reflexivity])).
  sep_apply (union_uchar_full_to_undef_float (x + 56) ltac:(apply (union_aligned_add_stride 4 x 56); [lia | apply (union_aligned_weaken 8 4 x); [lia | lia | reflexivity | assumption] | reflexivity])).
  sep_apply (union_uchar_full_to_undef_float (x + 60) ltac:(apply (union_aligned_add_stride 4 x 60); [lia | apply (union_aligned_weaken 8 4 x); [lia | lia | reflexivity | assumption] | reflexivity])).
  sep_apply (union_uchar_full_to_undef_ptr (x + 64) ltac:(apply (union_aligned_add_stride 4 x 64); [lia | apply (union_aligned_weaken 8 4 x); [lia | lia | reflexivity | assumption] | reflexivity])).
  sep_apply (union_uchar_full_to_undef_ptr (x + 68) ltac:(apply (union_aligned_add_stride 4 x 68); [lia | apply (union_aligned_weaken 8 4 x); [lia | lia | reflexivity | assumption] | reflexivity])).
  sep_apply (union_uchar_full_to_undef_ptr (x + 72) ltac:(apply (union_aligned_add_stride 4 x 72); [lia | apply (union_aligned_weaken 8 4 x); [lia | lia | reflexivity | assumption] | reflexivity])).
  sep_apply (union_uchar_full_to_undef_ptr (x + 76) ltac:(apply (union_aligned_add_stride 4 x 76); [lia | apply (union_aligned_weaken 8 4 x); [lia | lia | reflexivity | assumption] | reflexivity])).
  sep_apply (union_uchar_full_to_undef_ptr (x + 80) ltac:(apply (union_aligned_add_stride 4 x 80); [lia | apply (union_aligned_weaken 8 4 x); [lia | lia | reflexivity | assumption] | reflexivity])).
  sep_apply (union_uchar_full_to_undef_ptr (x + 84) ltac:(apply (union_aligned_add_stride 4 x 84); [lia | apply (union_aligned_weaken 8 4 x); [lia | lia | reflexivity | assumption] | reflexivity])).
  sep_apply (union_uchar_full_to_undef_ptr (x + 88) ltac:(apply (union_aligned_add_stride 4 x 88); [lia | apply (union_aligned_weaken 8 4 x); [lia | lia | reflexivity | assumption] | reflexivity])).
  sep_apply (union_uchar_full_to_undef_ptr (x + 92) ltac:(apply (union_aligned_add_stride 4 x 92); [lia | apply (union_aligned_weaken 8 4 x); [lia | lia | reflexivity | assumption] | reflexivity])).
  sep_apply (union_uchar_full_to_undef_ptr (x + 96) ltac:(apply (union_aligned_add_stride 4 x 96); [lia | apply (union_aligned_weaken 8 4 x); [lia | lia | reflexivity | assumption] | reflexivity])).
  assert (Hbytes_field : forall p, aligned 4 p -> UCharArray.undef_full p 12 |-- UndefStructPredveci_t p) by apply uchar_full_to_undefstore_Predveci_t.
  sep_apply (Hbytes_field (x + 100) ltac:(apply (union_aligned_add_stride 4 x 100); [lia | apply (union_aligned_weaken 8 4 x); [lia | lia | reflexivity | assumption] | reflexivity])).
  clear Hbytes_field.
  assert (Hbytes_field : forall p, aligned 4 p -> UCharArray.undef_full p 12 |-- UndefStructPredveci_t p) by apply uchar_full_to_undefstore_Predveci_t.
  sep_apply (Hbytes_field (x + 112) ltac:(apply (union_aligned_add_stride 4 x 112); [lia | apply (union_aligned_weaken 8 4 x); [lia | lia | reflexivity | assumption] | reflexivity])).
  clear Hbytes_field.
  assert (Hbytes_field : forall p, aligned 4 p -> UCharArray.undef_full p 12 |-- UndefStructPredveci_t p) by apply uchar_full_to_undefstore_Predveci_t.
  sep_apply (Hbytes_field (x + 124) ltac:(apply (union_aligned_add_stride 4 x 124); [lia | apply (union_aligned_weaken 8 4 x); [lia | lia | reflexivity | assumption] | reflexivity])).
  clear Hbytes_field.
  assert (Hbytes_field : forall p, aligned 4 p -> UCharArray.undef_full p 12 |-- UndefStructPredveci_t p) by apply uchar_full_to_undefstore_Predveci_t.
  sep_apply (Hbytes_field (x + 136) ltac:(apply (union_aligned_add_stride 4 x 136); [lia | apply (union_aligned_weaken 8 4 x); [lia | lia | reflexivity | assumption] | reflexivity])).
  clear Hbytes_field.
  assert (Hbytes_field : forall p, aligned 4 p -> UCharArray.undef_full p 12 |-- UndefStructPredveci_t p) by apply uchar_full_to_undefstore_Predveci_t.
  sep_apply (Hbytes_field (x + 148) ltac:(apply (union_aligned_add_stride 4 x 148); [lia | apply (union_aligned_weaken 8 4 x); [lia | lia | reflexivity | assumption] | reflexivity])).
  clear Hbytes_field.
  sep_apply (union_uchar_full_to_undef_int (x + 160) ltac:(apply (union_aligned_add_stride 4 x 160); [lia | apply (union_aligned_weaken 8 4 x); [lia | lia | reflexivity | assumption] | reflexivity])).
  sep_apply (union_uchar_full_to_undef_int (x + 164) ltac:(apply (union_aligned_add_stride 4 x 164); [lia | apply (union_aligned_weaken 8 4 x); [lia | lia | reflexivity | assumption] | reflexivity])).
  sep_apply (union_uchar_full_to_undef_int (x + 168) ltac:(apply (union_aligned_add_stride 4 x 168); [lia | apply (union_aligned_weaken 8 4 x); [lia | lia | reflexivity | assumption] | reflexivity])).
  sep_apply (union_uchar_full_to_undef_double (x + 176) ltac:(apply (union_aligned_add_stride 8 x 176); [lia | apply (union_aligned_weaken 8 8 x); [lia | lia | reflexivity | assumption] | reflexivity])).
  sep_apply (union_uchar_full_to_undef_double (x + 184) ltac:(apply (union_aligned_add_stride 8 x 184); [lia | apply (union_aligned_weaken 8 8 x); [lia | lia | reflexivity | assumption] | reflexivity])).
  sep_apply (union_uchar_full_to_undef_int (x + 192) ltac:(apply (union_aligned_add_stride 4 x 192); [lia | apply (union_aligned_weaken 8 4 x); [lia | lia | reflexivity | assumption] | reflexivity])).
  sep_apply (uchar_full_to_undefstore_Predstats_t (x + 200) ltac:(apply (union_aligned_add_stride 8 x 200); [lia | apply (union_aligned_weaken 8 8 x); [lia | lia | reflexivity | assumption] | reflexivity])).
    cbn. cancel; entailer!.
Qed.

End solver_tByteProofs.

End RecordPredicates.
