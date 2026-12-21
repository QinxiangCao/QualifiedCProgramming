import SimpleC.SL.CNotation
import Lean.Util.CollectAxioms

open AUXLib
open SimpleC.SL.CNotation SimpleC.SL.CommonAssertion SimpleC.SL.CArch
open scoped SimpleC
open Lean Elab Command

-- Explicit public inventory, exact public type hash, and an audit of EVERY
-- source declaration. Changing an API type requires reviewing its Coq mapping
-- before updating this versioned fingerprint.
-- Only Lean's three standard logical axioms are allowed; no source whitelist.
syntax "#check_cnotation_api " "[" ident,* "]" " => " num : command
elab_rules : command
  | `(#check_cnotation_api [$ids:ident,*] => $expected:num) => do
      let names ← ids.getElems.mapM fun id =>
        liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
      let env ← getEnv
      let mut typeHash := hash names.size
      for name in names do
        let some info := env.find? name
          | throwError "CNotation API declaration missing: {name}"
        typeHash := mixHash typeHash (mixHash (hash name) (hash info.type))
      let some expectedHash := expected.raw.isNatLit?
        | throwErrorAt expected "expected an API type hash"
      unless typeHash = expectedHash.toUInt64 do
        throwError "CNotation API type hash changed: expected {expectedHash}, got {typeHash}"
      for absent in #[`SimpleC.SL.CNotation.addr_of_arrow_field_inv,
          `SimpleC.SL.CNotation.addr_of_LE_var_not_zero,
          `SimpleC.SL.CNotation.CNotationContext,
          `SimpleC.SL.CNotation.CNotationSig.eval_addr,
          `SimpleC.SL.CNotation.TestNotations.TestCEnv] do
        if env.contains absent then
          throwError "obsolete or test-only declaration leaked: {absent}"
      let mut count := 0
      for (name, info) in env.constants.toList do
        if name.toString.startsWith "SimpleC.SL.CNotation." ||
            name.toString.startsWith "_private.SimpleC.SL.CNotation." ||
            name.toString.startsWith "_private.CNotationApiTests." ||
            name.toString.startsWith "CNotationMigrationTests." then
          count := count + 1
          match info with
          | .axiomInfo _ => throwError "CNotation source axiom: {name}"
          | _ => pure ()
          for ax in (← collectAxioms name) do
            unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
              throwError "{name} depends on unexpected axiom {ax}"
      logInfo m!"CNotation: {names.size} public signatures match hash {typeHash}; {count} source/test declarations audited without source axioms or sorryAx"

#check_cnotation_api [
  NULL, SimpleC.SL.CNotation.addr, front_end_type,
  FET_struct, FET_union, FET_enum, FET_alias, FET_bool, FET_int, FET_char,
  FET_int64, FET_short, FET_uint, FET_uchar, FET_uint64, FET_int128,
  FET_uint128, FET_ushort, FET_float, FET_double, FET_long_double, FET_ptr,
  rvalue_expr, lvalue_expr, RE_const, RE_add_pi, RE_sub_pi, RE_addr_of,
  LE_var, LE_arrow_field, LE_array_subst, LE_dot_field,
  c_object_type, COT_base, COT_array, array_element_type,
  rvalue_expr_type_with_layout, lvalue_expr_type_with_layout,
  sizeof_c_object_type_with_layout, eval_addr_expr_with_layout,
  eval_lvalue_expr_with_layout, CEnv, CEnv.cenv_ptr_size,
  CEnv.sizeof_struct_type?, CEnv.sizeof_union_type?, CEnv.sizeof_enum_type?,
  CEnv.sizeof_alias_type?, CEnv.variable_address, CEnv.variable_type,
  CEnv.field_type?, CEnv.field_address?,
  CTypeLayoutFragmentSig, CTypeLayoutFragmentSig.sizeof_struct_type,
  CTypeLayoutFragmentSig.sizeof_union_type, CTypeLayoutFragmentSig.sizeof_enum_type,
  CTypeLayoutFragmentSig.sizeof_alias_type, CTypeLayoutFragmentSig.field_type,
  CTypeLayoutFragmentSig.field_offset, merge_option, sizeof_layout_lookup,
  field_type_lookup, field_address_lookup, EmptyCTypeLayoutFragment,
  MergeCTypeLayoutFragment, EmptyCEnv, emptyCEnvOfPtrSize,
  sizeof_front_end_type, sizeof_c_object_type, rvalue_expr_type,
  lvalue_expr_type, eval_addr_expr, eval_lvalue_expr,
  rvalue_expr_type_with_layout?, lvalue_expr_type_with_layout?, sizeof_c_object_type_with_layout?,
  eval_addr_expr_with_layout?, eval_lvalue_expr_with_layout?, eval_arrow_const_of_lookup,
  addr_of_array_subst?, addr_of_array_subst'?,
  addr_of_arrow_field?, const_array_pi?, const_array_pi'?,
  sizeof_front_end_type?, sizeof_c_object_type?, rvalue_expr_type?, lvalue_expr_type?,
  eval_addr_expr?, eval_lvalue_expr?, field_address?, field_type?, field_address, field_type,
  eval_addr_expr_add_pi?, eval_addr_expr_sub_pi?, eval_addr_expr_addr_of?,
  eval_lvalue_expr_arrow_field?, eval_lvalue_expr_array_subst?, eval_lvalue_expr_dot_field?,
  eval_addr_expr_spec, eval_addr_expr_const, eval_addr_expr_add_pi,
  eval_addr_expr_sub_pi, eval_addr_expr_addr_of, eval_lvalue_expr_var,
  eval_lvalue_expr_arrow_field, eval_lvalue_expr_array_subst,
  eval_lvalue_expr_dot_field, rvalue_expr_equiv, lvalue_expr_equiv,
  rvalue_expr_equiv_equiv, lvalue_expr_equiv_equiv, eval_addr_expr_congr,
  LE_arrow_field_congr, LE_array_subst_congr, LE_dot_field_congr,
  RE_add_pi_congr, RE_sub_pi_congr, RE_addr_of_congr,
  sizeof_bool, sizeof_int, sizeof_char, sizeof_int64, sizeof_short,
  sizeof_uint, sizeof_uchar, sizeof_uint64, sizeof_int128, sizeof_uint128,
  sizeof_ushort, sizeof_float, sizeof_double, sizeof_long_double, sizeof_ptr,
  eval_addr, addr_of_array_subst, addr_of_array_subst', const_array_pi,
  const_array_pi', addr_of_arrow_field, RE_add_pi_inv_l, RE_add_pi_inv_r,
  RE_sub_pi_inv_l, RE_sub_pi_inv_r, struct_or_union, Struct,
  SimpleC.SL.CNotation.Union, composite_definition, Composite,
  get_lvalue_expr, addr_notation_result, addr_notation_result.from_lvalue,
  addr_notation, const_array_simpl_alias_rule, const_array_simpl_alias_rule'
] => 17691417656700227238

namespace CNotationMigrationTests

def genericField [CEnv] [SacArchContext] (p : addr) : addr :=
  &(p # struct "Node" ->ₛ "data")

def genericSize [CEnv] [SacArchContext] : Int := sizeof(struct "Node")
def genericPtr [CEnv] [SacArchContext] : Int := sizeof_front_end_type FET_ptr

theorem genericField_spec [CEnv] [SacArchContext] (p : addr) :
    genericField p = field_address p (COT_base (FET_struct "Node")) "data" := rfl

def env32 : CEnv := {
  emptyCEnvOfPtrSize 4 with
  sizeof_struct_type? := fun _ => some 16
  sizeof_union_type? := fun _ => some 24
  sizeof_enum_type? := fun _ => some 4
  sizeof_alias_type? := fun _ => some 16
  variable_address := fun _ => 4096
  variable_type := fun _ => COT_array (COT_array (COT_base FET_int) 3) 2
  field_type? := fun ty f => some <| if f == "matrix" then
    COT_array (COT_array (COT_base FET_int) 3) 2 else ty
  field_address? := fun p _ _ => some <| p + 8
}
def env64 : CEnv := {
  env32 with
  cenv_ptr_size := 8
  sizeof_struct_type? := fun _ => some 32
  field_address? := fun p _ _ => some <| p + 12
}

example : @genericField env32 ⟨Arch32⟩ 100 = 108 := rfl
example : @genericField env64 ⟨Arch64⟩ 100 = 112 := rfl
example : @genericSize env32 ⟨Arch32⟩ = 16 := rfl
example : @genericSize env64 ⟨Arch64⟩ = 32 := rfl
example : @genericPtr env32 ⟨Arch32⟩ = 4 := rfl
example : @genericPtr env64 ⟨Arch64⟩ = 8 := rfl

-- Native execution exercises the checked csimp implementations, while the
-- rfl examples above and below independently check the kernel definitions.
#eval show IO Unit from do
  let results := [@genericField env32 ⟨Arch32⟩ 100, @genericField env64 ⟨Arch64⟩ 100,
    @eval_lvalue_expr env32 ⟨Arch32⟩ (LE_array_subst (LE_array_subst (LE_var "matrix") 1) 2),
    @eval_addr_expr env64 ⟨Arch64⟩ (RE_sub_pi (RE_const 100 FET_ptr) 2)]
  unless results == ([108, 112, 4116, 84] : List Int) do
    throw (IO.userError "native CEnv address evaluation differs from kernel fixtures")
  let rowType := @lvalue_expr_type env32 ⟨Arch32⟩
    (LE_array_subst (LE_arrow_field (RE_const 100 (FET_struct "Node")) "matrix") 1)
  match rowType with
  | COT_array (COT_base FET_int) 3 => pure ()
  | _ => throw (IO.userError "native CEnv type evaluation lost an array dimension")

section Env32
local instance : CEnv := env32
example : genericField 100 = 108 := rfl
example : &(100 # struct "Node" ->ₛ "data") = (108 : addr) := rfl
example : &(100 # struct "Node" ->ₛ "data") = (108 : addr) := by
  rw [eval_addr_expr_spec]
  rfl
example : &(100 # struct "Node" ->ₛ "data") =
    eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const 100 (FET_struct "Node")) "data")) := rfl
example : (&("x") : rvalue_expr) = RE_addr_of (LE_var "x") := rfl
example : (&("x") : addr) = 4096 := rfl
example : sizeof(struct "Node") = 16 := rfl
example : sizeof(union "U") = 24 := rfl
example : sizeof("NodeAlias") = 16 := rfl
example : sizeof_front_end_type (FET_enum "Tag") = 4 := rfl
example : eval_addr_expr (RE_add_pi (RE_const 100 FET_ptr) 2) = 108 := rfl
example : eval_addr_expr (RE_sub_pi (RE_const 100 FET_ptr) 2) = 92 := rfl
-- 2x3 int matrix: the first subscript advances one 12-byte row.
example : eval_lvalue_expr (LE_array_subst (LE_var "matrix") 1) = 4108 := rfl
example : eval_lvalue_expr (LE_array_subst (LE_array_subst (LE_var "matrix") 1) 2) = 4116 := rfl
example : &(100 # struct "Node" ->ₛ "matrix"[1]) = (120 : addr) := rfl
example : eval_lvalue_expr (LE_array_subst
    (LE_array_subst (LE_arrow_field (RE_const 100 (FET_struct "Node")) "matrix") 1) 2) = 128 := rfl
example : lvalue_expr_type (LE_array_subst
    (LE_arrow_field (RE_const 100 (FET_struct "Node")) "matrix") 1) =
    COT_array (COT_base FET_int) 3 := rfl
example : ¬ rvalue_expr_equiv (RE_const 100 FET_int) (RE_const 100 FET_char) := by
  intro h
  cases h.2
example : ¬ lvalue_expr_equiv
    (LE_arrow_field (RE_const 100 FET_int) "data")
    (LE_arrow_field (RE_const 100 FET_char) "data") := by
  intro h
  cases h.2
-- Reverse reasoning follows the concrete layout, not an inverse axiom.
example (p q : addr)
    (h : &(q # "TaskCB" ->ₛ "pend_list") =
      &((p # "TaskCB" + 10) ->ₛ "pend_list")) : q = p + sizeof("TaskCB") * 10 := by
  change q + 8 = p + 10 * 16 + 8 at h
  change q = p + 16 * 10
  dsimp [addr] at *
  omega
end Env32

section Env64
local instance : SacArchContext := ⟨Arch64⟩
local instance : CEnv := env64
example : genericField 100 = 112 := rfl
example : &(100 # struct "Node" ->ₛ "data") = (112 : addr) := rfl
example : sizeof_front_end_type FET_ptr = 8 := rfl
-- Pointer sizeof uses the active CEnv, just as field and array addressing do.
example : sizeof(PTR) = 8 := rfl
example : sizeof(struct "Node") = 32 := rfl
example : eval_addr_expr (RE_add_pi (RE_const 100 FET_ptr) 2) = 116 := rfl
end Env64

-- This exercises union layout calculation only, not active-field ownership,
-- storage predicates, padding, or read/write strategies.
def unionEnv : CEnv := {
  emptyCEnvOfPtrSize 4 with
  sizeof_struct_type? := fun _ => some 32
  sizeof_union_type? := fun _ => some 24
  field_type? := fun ty f => some <| match ty, f with
    | COT_base (FET_struct "Outer"), "payload" => COT_base (FET_union "Payload")
    | COT_base (FET_union "Payload"), "node" => COT_base (FET_struct "Inner")
    | COT_base (FET_union "Payload"), "scalar" => COT_base FET_int
    | COT_base (FET_struct "Inner"), "value" => COT_base FET_int
    | _, _ => ty
  field_address? := fun p ty f => some <| match ty, f with
    | COT_base (FET_struct "Outer"), "payload" => p + 8
    | COT_base (FET_union "Payload"), _ => p
    | COT_base (FET_struct "Inner"), "value" => p + 4
    | _, _ => p
}

section UnionLayout
local instance : CEnv := unionEnv
example (p : addr) : &(p # union "Payload" ->ₛ "scalar") = p := rfl
example (p : addr) : &(p # union "Payload" ->ₛ "node") = p := rfl
-- Outer.payload (+8) -> Payload.node (+0) -> Inner.value (+4).
example (p : addr) :
    &(&(&(p # struct "Outer" ->ₛ "payload") ->ₛ "node") ->ₛ "value") =
      p + 8 + 4 := rfl
example (p : addr) :
    eval_lvalue_expr (LE_dot_field
      (LE_dot_field (LE_arrow_field (RE_const p (FET_struct "Outer")) "payload") "node")
      "value") = p + 8 + 4 := rfl
example (p : addr) :
    lvalue_expr_type (LE_dot_field
      (LE_dot_field (LE_arrow_field (RE_const p (FET_struct "Outer")) "payload") "node")
      "value") = COT_base FET_int := rfl
-- A union pointer advances by the complete 24-byte union, not by scalar size.
example (p i : Int) : &((p # union "Payload" + i) ->ₛ "scalar") = p + i * 24 := rfl
example (p i : Int) :
    &(&((p # union "Payload" + i) ->ₛ "node") ->ₛ "value") = p + i * 24 + 4 := rfl
end UnionLayout

-- Fixture instances must not leak beyond their sections.
example : sizeof_front_end_type FET_ptr = 4 := rfl
example : (&("x") : addr) = 0 := rfl
example : eval_addr_expr? (RE_addr_of (LE_arrow_field (RE_const 100 (FET_struct "Node")) "data")) = none := rfl
example : &(100 # struct "Node" ->ₛ "data") = (100 : addr) := rfl
example : &(&((100 : Int) # struct "Node" ->ₛ "data") ->ₛ "next") = (100 : addr) := rfl
example : sizeof(struct "Missing") = 0 := rfl
example : sizeof(union "Missing") = 0 := rfl
example : sizeof("MissingAlias") = 0 := rfl
example : sizeof_front_end_type (FET_enum "Missing") = 0 := rfl
example : field_type (COT_base (FET_union "U")) "x" = COT_base (FET_union "U") := rfl
example : field_address 7 (COT_base (FET_union "U")) "x" = 7 := rfl
example : eval_addr_expr (RE_add_pi (RE_const 7 (FET_struct "Missing")) 1) = 7 := rfl

-- Two failed partial lookups do not imply equal addresses.
example : ¬ lvalue_expr_equiv
    (LE_arrow_field (RE_const 7 (FET_struct "Missing")) "a")
    (LE_arrow_field (RE_const 8 (FET_struct "Missing")) "a") := by
  intro h
  exact (by decide : (7 : Int) ≠ 8) h.1

section PartialRecord
local instance : CEnv := { env32 with
  field_type? := fun t f => if f == "x" then some t else none
  field_address? := fun p _ f => if f == "x" then some (p + 4) else none }
example (p : addr) : &(&(&(p # struct "Node" ->ₛ "x") ->ₛ "missing") ->ₛ "x") = p + 4 + 4 := rfl
example (p : addr) : eval_addr_expr? (RE_addr_of
    (LE_dot_field (LE_arrow_field (RE_const p (FET_struct "Node")) "x") "missing")) = none := rfl
end PartialRecord

-- Address elaboration must cooperate with typeclass constraints introduced by
-- surrounding polymorphic terms before their element type is known.
example : List.map (fun x => x + x)
    [(eval_addr_expr (RE_addr_of (LE_var "g")) : addr)] = [(0 : addr)] := rfl
example : List.map (fun x => x + x) [(&("g") : addr)] = [(0 : addr)] := rfl
example : List.foldl (fun x y => x + y) (&("g") : addr) [1, 2] = (3 : addr) := rfl
example : List.append [ &("g") ] [RE_const 0 FET_int] =
    [RE_addr_of (LE_var "g"), RE_const 0 FET_int] := rfl

def leftFragment : CTypeLayoutFragmentSig where
  sizeof_struct_type n := if n == "left" then some 0 else none
  sizeof_union_type n := if n == "left" then some 1 else none
  sizeof_enum_type n := if n == "left" then some 2 else none
  sizeof_alias_type n := if n == "left" then some 3 else none
  field_type _ n := if n == "left" then some (COT_base FET_char) else none
  field_offset _ n := if n == "left" then some 0 else none
def rightFragment : CTypeLayoutFragmentSig where
  sizeof_struct_type _ := some 16
  sizeof_union_type _ := some 24
  sizeof_enum_type _ := some 4
  sizeof_alias_type _ := some 8
  field_type _ _ := some (COT_base FET_ptr)
  field_offset _ _ := some 12
def merged := MergeCTypeLayoutFragment leftFragment rightFragment
example : merged.sizeof_struct_type "left" = some 0 := rfl
example : merged.sizeof_struct_type "right" = some 16 := rfl
example : merged.sizeof_union_type "left" = some 1 := rfl
example : merged.sizeof_union_type "right" = some 24 := rfl
example : merged.sizeof_enum_type "left" = some 2 := rfl
example : merged.sizeof_enum_type "right" = some 4 := rfl
example : merged.sizeof_alias_type "left" = some 3 := rfl
example : merged.sizeof_alias_type "right" = some 8 := rfl
example : merged.field_type (COT_base FET_int) "left" = some (COT_base FET_char) := rfl
example : merged.field_type (COT_base FET_int) "right" = some (COT_base FET_ptr) := rfl
example : merged.field_offset (COT_base FET_int) "left" = some 0 := rfl
example : merged.field_offset (COT_base FET_int) "right" = some 12 := rfl
example : sizeof_layout_lookup merged.sizeof_struct_type "left" = some 0 := rfl
example : field_address_lookup merged.field_offset 100 (COT_base FET_int) "left" = some 100 := rfl
example : field_address_lookup merged.field_offset 100 (COT_base FET_int) "right" = some 112 := rfl
example : sizeof_layout_lookup EmptyCTypeLayoutFragment.sizeof_struct_type "x" = none := rfl
example : field_type_lookup EmptyCTypeLayoutFragment.field_type (COT_base FET_char) "x" = none := rfl
example : field_address_lookup EmptyCTypeLayoutFragment.field_offset 100 (COT_base FET_char) "x" = none := rfl

section GenericNotation
variable [CEnv] [SacArchContext]
example (p : addr) : &(p # struct "Node" ->ₛ "data") =
    eval_addr_expr (RE_addr_of (p # struct "Node" ->ₛ "data")) := rfl
end GenericNotation

section MalformedLayout
local instance : CEnv := { emptyCEnvOfPtrSize 4 with
  field_address? := fun p _ _ => some p }
example : field_address? 100 (COT_base (FET_union "U")) "missing" = none := rfl
example : field_address 100 (COT_base (FET_union "U")) "missing" = 100 := rfl
example : &(100 # union "U" ->ₛ "missing") = (100 : addr) := rfl
end MalformedLayout

section GenericLaws
variable [CEnv] [SacArchContext]
example : AUXLib.Equivalence rvalue_expr_equiv := inferInstance
example : AUXLib.Equivalence lvalue_expr_equiv := inferInstance
example : Proper (rvalue_expr_equiv ==> Eq ==> lvalue_expr_equiv) LE_arrow_field := inferInstance
example : Proper (lvalue_expr_equiv ==> Eq ==> lvalue_expr_equiv) LE_array_subst := inferInstance
example : Proper (lvalue_expr_equiv ==> Eq ==> lvalue_expr_equiv) LE_dot_field := inferInstance
example : Proper (rvalue_expr_equiv ==> Eq ==> rvalue_expr_equiv) RE_add_pi := inferInstance
example : Proper (rvalue_expr_equiv ==> Eq ==> rvalue_expr_equiv) RE_sub_pi := inferInstance
example : Proper (lvalue_expr_equiv ==> rvalue_expr_equiv) RE_addr_of := inferInstance
example : Proper (rvalue_expr_equiv ==> Eq) eval_addr_expr := inferInstance
example (p q : rvalue_expr) (h : rvalue_expr_equiv p q) (f : String) :
    eval_addr_expr (RE_addr_of (LE_arrow_field p f)) =
      eval_addr_expr (RE_addr_of (LE_arrow_field q f)) := by
  rel_rw [h]
  rfl
example (p q : lvalue_expr) (h : lvalue_expr_equiv p q) (i : Int) :
    eval_addr_expr (RE_addr_of (LE_array_subst p i)) =
      eval_addr_expr (RE_addr_of (LE_array_subst q i)) := by
  rel_rw [h]
  rfl
example (p : rvalue_expr) (t : front_end_type) :
    eval_addr_expr (RE_const (eval_addr_expr p) t) = eval_addr_expr p := eval_addr p t
example (L : lvalue_expr) (i : Int) :
    eval_addr_expr? (RE_addr_of (LE_array_subst L i)) =
      (do
        let p ← eval_addr_expr? (RE_addr_of L)
        let ty ← lvalue_expr_type? L
        let n ← sizeof_c_object_type? (array_element_type ty)
        return p + n * i) := addr_of_array_subst'? L i

example (p : rvalue_expr) :
    eval_addr_expr p = eval_addr_expr_with_layout sizeof_front_end_type
      variable_address variable_type field_type field_address p := by
  rw [eval_addr_expr_spec]
example (L : lvalue_expr) (i : Int) :
    eval_addr_expr (RE_addr_of (LE_array_subst L i)) =
      eval_lvalue_expr L + i * sizeof_c_object_type (array_element_type (lvalue_expr_type L)) :=
  addr_of_array_subst L i
example (p i : Int) (ty : front_end_type) :
    eval_addr_expr (RE_add_pi (RE_const p ty) i) =
      p + i * sizeof_front_end_type ty := const_array_pi p i ty
end GenericLaws

section KnownLayoutLaws
local instance : CEnv := env32
example (p : addr) :
    &(&(p # "Node" ->ₛ "data") ->ₛ "next") = &(p # "Node" ->ₛ "data" .ₛ "next") := by
  csimpl
example (p : addr) :
    let q := p + 10 * sizeof("Node")
    &(q # "Node" ->ₛ "next") = &((p # "Node" + 10) ->ₛ "next") := by
  dsimp only
  const_array_simpl
  rfl
example (p : addr) :
    let q := p + sizeof("Node") * 10
    &(q # "Node" ->ₛ "next") = &((p # "Node" + 10) ->ₛ "next") := by
  dsimp only
  const_array_simpl
  rfl
example (p : addr) :
    let q := p + sizeof("Node") * 10
    &(q # "Node" ->ₛ "next") = &((p # "Node" + 10) ->ₛ "next") := by
  dsimp only
  csimpl
  rfl
example (p : addr) :
    (&((p + 10 * sizeof("Node")) # "Node" ->ₛ "next") =
      &((p # "Node" + 10) ->ₛ "next")) ∧ True := by
  const_array_simpl
  exact ⟨rfl, True.intro⟩
example (p : addr) :
    &((p # "Node" + 10) ->ₛ "next") =
      &((p + 10 * sizeof("Node")) # "Node" ->ₛ "next") := by
  const_array_simpl
  rfl
example (p i : Int) :
    eval_addr_expr? (RE_add_pi (RE_const p FET_ptr) i) =
      (sizeof_front_end_type? FET_ptr).map (fun n => p + i * n) := by
  fail_if_success const_array_simpl
  exact const_array_pi? p i FET_ptr
end KnownLayoutLaws

example (p q : rvalue_expr) (i : Int) (h : RE_add_pi p i = RE_add_pi q i) : p = q :=
  RE_add_pi_inv_l p q i h
example (p : rvalue_expr) (i j : Int) (h : RE_add_pi p i = RE_add_pi p j) : i = j :=
  RE_add_pi_inv_r p i j h
example (p q : rvalue_expr) (i : Int) (h : RE_sub_pi p i = RE_sub_pi q i) : p = q :=
  RE_sub_pi_inv_l p q i h
example (p : rvalue_expr) (i j : Int) (h : RE_sub_pi p i = RE_sub_pi p j) : i = j :=
  RE_sub_pi_inv_r p i j h

example (p : addr) :
    [p # BOOL, p # INT, p # CHAR, p # INT64, p # SHORT, p # UINT,
     p # UCHAR, p # UINT64, p # INT128, p # UINT128, p # USHORT,
     p # FLOAT, p # DOUBLE, p # LONGDOUBLE, p # PTR] =
    [RE_const p FET_bool, RE_const p FET_int, RE_const p FET_char,
     RE_const p FET_int64, RE_const p FET_short, RE_const p FET_uint,
     RE_const p FET_uchar, RE_const p FET_uint64, RE_const p FET_int128,
     RE_const p FET_uint128, RE_const p FET_ushort, RE_const p FET_float,
     RE_const p FET_double, RE_const p FET_long_double, RE_const p FET_ptr] := rfl
example : [sizeof(BOOL), sizeof(INT), sizeof(CHAR), sizeof(INT64), sizeof(SHORT),
    sizeof(UINT), sizeof(UCHAR), sizeof(UINT64), sizeof(INT128), sizeof(UINT128),
    sizeof(USHORT), sizeof(FLOAT), sizeof(DOUBLE), sizeof(LONGDOUBLE), sizeof(PTR)] =
    ([1, 4, 1, 8, 2, 4, 1, 8, 16, 16, 2, 4, 8, 16, 4] : List Int) := rfl

-- Coq Abort goals only check parsing/elaboration, not provability.
-- An explicit layout supplies the formerly implicit offsets. For unconstrained
-- expression arguments the parser can still build an AST without evaluating it.
section Parsing
local instance : CEnv := env32
#check fun (_p : addr) (q : rvalue_expr) => (&((q + 1) ->ₛ "pstPrev") : rvalue_expr)
#check fun (_p : addr) (q : rvalue_expr) => (&(q ->ₛ "pstPrev") : rvalue_expr)
#check fun (p : addr) => p = &((p # struct "LOS_DL_LIST") ->ₛ "pstPrev")
#check fun (p : addr) => p = &(p # struct "LOS_DL_LIST" ->ₛ "pstPrev")
#check fun (p : addr) => p = &(p # "LOS_DL_LIST" ->ₛ "pstPrev")
#check fun (p : addr) => p = &(p # "LOS_TaskCB" ->ₛ "readWriteCnt"[0 + 1])
#check fun (p : addr) => p = &(((p + 1)) # "LOS_TaskCB" ->ₛ "readWriteCnt"[0 + 1])
#check fun (p : addr) => p = &("g_TaskCB")
#check fun (p : addr) => p = &("g_TaskCB") + sizeof("TaskCB") * 1
#check fun (p : addr) => p = &("g_X") + sizeof(INT) * 1
#check fun (p : addr) (_n : Int) => p = &((p # "LOS_DL_LIST" + 1) ->ₛ "pstPrev")
#check fun (p : addr) (_n : Int) => p = &((p # "LOS_DL_LIST" + (1)) ->ₛ "pstPrev")

end Parsing
end CNotationMigrationTests

-- Equal addresses do not identify expression constructors. Keep this
-- upstream regression without reinstating the obsolete inversion axiom.
example [CEnv] [SacArchContext] :
    let r := RE_addr_of (LE_var "x")
    let c := RE_const (eval_addr_expr r) FET_int
    eval_addr_expr c = eval_addr_expr r ∧ c ≠ r := by
  dsimp
  constructor
  · rfl
  · intro h
    cases h

-- Recheck after elaborating tests so a failed proof cannot pass via sorryAx.
#check_cnotation_api [] => 0
