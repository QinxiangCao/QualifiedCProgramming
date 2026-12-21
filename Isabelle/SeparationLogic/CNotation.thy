theory CNotation
  imports "./Mem" "./CArch" "AUXLib.SetoidRewrite"
begin

unbundle proper_relation_syntax


definition NULL :: addr where "NULL = 0"
type_synonym addr = Mem.addr

datatype (plugins del: "quickcheck") front_end_type =
    FET_struct string
  | FET_union string
  | FET_enum string
  | FET_alias string
  | FET_bool | FET_int | FET_char | FET_int64 | FET_short
  | FET_uint | FET_uchar | FET_uint64 | FET_int128 | FET_uint128
  | FET_ushort | FET_float | FET_double | FET_long_double | FET_ptr

datatype (plugins del: "quickcheck") rvalue_expr =
    RE_const addr front_end_type
  | RE_add_pi rvalue_expr int
  | RE_sub_pi rvalue_expr int
  | RE_addr_of lvalue_expr
and lvalue_expr =
    LE_var string
  | LE_arrow_field rvalue_expr string
  | LE_array_subst lvalue_expr int
  | LE_dot_field lvalue_expr string

datatype (plugins del: "quickcheck") struct_or_union = Struct | Union
datatype (plugins del: "quickcheck") composite_definition = Composite string struct_or_union "(string \<times> front_end_type) list"

ML \<open>
structure CNotation_Syntax =
struct
  (* Rocq's term-producing Ltac, applied to an already checked Isabelle term.
     No expression equality, coercion axiom, or computation constant is added. *)
  fun get_lvalue_expr t =
    if fastype_of t = @{typ string} then @{term LE_var} $ t
    else if fastype_of t = @{typ lvalue_expr} then t
    else raise TERM ("get_lvalue_expr expects string or lvalue_expr",[t]);
end
\<close>

text \<open>Program inputs are data, not arbitrary evaluator or equivalence axioms.
  This environment is independent of the storage architecture and Rules locales.\<close>

datatype (plugins del: "quickcheck") c_object_type =
    COT_base front_end_type
  | COT_array c_object_type int

fun array_element_type :: "c_object_type \<Rightarrow> c_object_type" where
  "array_element_type (COT_base ty) = COT_base ty"
| "array_element_type (COT_array elem n) = elem"

text \<open>Lookups are partial.  In particular an absent offset is different from
  a zero offset, including for the active member of a union.\<close>

fun rvalue_expr_type_with_layout_opt ::
  "(string \<Rightarrow> c_object_type) \<Rightarrow>
   (c_object_type \<Rightarrow> string \<Rightarrow> c_object_type option) \<Rightarrow>
   rvalue_expr \<Rightarrow> c_object_type option"
and lvalue_expr_type_with_layout_opt ::
  "(string \<Rightarrow> c_object_type) \<Rightarrow>
   (c_object_type \<Rightarrow> string \<Rightarrow> c_object_type option) \<Rightarrow>
   lvalue_expr \<Rightarrow> c_object_type option" where
  "rvalue_expr_type_with_layout_opt vt ft (RE_const p ty) = Some (COT_base ty)"
| "rvalue_expr_type_with_layout_opt vt ft (RE_add_pi p i) = rvalue_expr_type_with_layout_opt vt ft p"
| "rvalue_expr_type_with_layout_opt vt ft (RE_sub_pi p i) = rvalue_expr_type_with_layout_opt vt ft p"
| "rvalue_expr_type_with_layout_opt vt ft (RE_addr_of p) = lvalue_expr_type_with_layout_opt vt ft p"
| "lvalue_expr_type_with_layout_opt vt ft (LE_var x) = Some (vt x)"
| "lvalue_expr_type_with_layout_opt vt ft (LE_arrow_field p f) =
    Option.bind (rvalue_expr_type_with_layout_opt vt ft p) (\<lambda>ty. ft ty f)"
| "lvalue_expr_type_with_layout_opt vt ft (LE_array_subst p i) =
    map_option array_element_type (lvalue_expr_type_with_layout_opt vt ft p)"
| "lvalue_expr_type_with_layout_opt vt ft (LE_dot_field p f) =
    Option.bind (lvalue_expr_type_with_layout_opt vt ft p) (\<lambda>ty. ft ty f)"

fun sizeof_c_object_type_with_layout ::
  "(front_end_type \<Rightarrow> int option) \<Rightarrow> c_object_type \<Rightarrow> int option" where
  "sizeof_c_object_type_with_layout sz (COT_base ty) = sz ty"
| "sizeof_c_object_type_with_layout sz (COT_array elem n) =
    (if n < 0 then None else map_option (\<lambda>m. n * m) (sizeof_c_object_type_with_layout sz elem))"

definition index_address ::
  "addr option \<Rightarrow> int \<Rightarrow> int option \<Rightarrow> addr option" where
  "index_address p i n = Option.bind p (\<lambda>x. map_option (\<lambda>size. x + i * size) n)"

definition field_address_of ::
  "(addr \<Rightarrow> c_object_type \<Rightarrow> string \<Rightarrow> addr option) \<Rightarrow>
   addr option \<Rightarrow> c_object_type option \<Rightarrow> string \<Rightarrow> addr option" where
  "field_address_of fa p ty f = Option.bind p (\<lambda>x. Option.bind ty (\<lambda>t. fa x t f))"

fun eval_addr_expr_with_layout_opt ::
  "(front_end_type \<Rightarrow> int option) \<Rightarrow> (string \<Rightarrow> addr) \<Rightarrow>
   (string \<Rightarrow> c_object_type) \<Rightarrow>
   (c_object_type \<Rightarrow> string \<Rightarrow> c_object_type option) \<Rightarrow>
   (addr \<Rightarrow> c_object_type \<Rightarrow> string \<Rightarrow> addr option) \<Rightarrow>
   rvalue_expr \<Rightarrow> addr option"
and eval_lvalue_expr_with_layout_opt ::
  "(front_end_type \<Rightarrow> int option) \<Rightarrow> (string \<Rightarrow> addr) \<Rightarrow>
   (string \<Rightarrow> c_object_type) \<Rightarrow>
   (c_object_type \<Rightarrow> string \<Rightarrow> c_object_type option) \<Rightarrow>
   (addr \<Rightarrow> c_object_type \<Rightarrow> string \<Rightarrow> addr option) \<Rightarrow>
   lvalue_expr \<Rightarrow> addr option" where
  "eval_addr_expr_with_layout_opt sz va vt ft fa (RE_const p ty) = Some p"
| "eval_addr_expr_with_layout_opt sz va vt ft fa (RE_add_pi p i) =
     index_address (eval_addr_expr_with_layout_opt sz va vt ft fa p) i
       (Option.bind (rvalue_expr_type_with_layout_opt vt ft p) (sizeof_c_object_type_with_layout sz))"
| "eval_addr_expr_with_layout_opt sz va vt ft fa (RE_sub_pi p i) =
     index_address (eval_addr_expr_with_layout_opt sz va vt ft fa p) (-i)
       (Option.bind (rvalue_expr_type_with_layout_opt vt ft p) (sizeof_c_object_type_with_layout sz))"
| "eval_addr_expr_with_layout_opt sz va vt ft fa (RE_addr_of p) =
     eval_lvalue_expr_with_layout_opt sz va vt ft fa p"
| "eval_lvalue_expr_with_layout_opt sz va vt ft fa (LE_var x) = Some (va x)"
| "eval_lvalue_expr_with_layout_opt sz va vt ft fa (LE_arrow_field p f) =
     field_address_of fa (eval_addr_expr_with_layout_opt sz va vt ft fa p) (rvalue_expr_type_with_layout_opt vt ft p) f"
| "eval_lvalue_expr_with_layout_opt sz va vt ft fa (LE_array_subst p i) =
     index_address (eval_lvalue_expr_with_layout_opt sz va vt ft fa p) i
       (Option.bind (map_option array_element_type (lvalue_expr_type_with_layout_opt vt ft p))
         (sizeof_c_object_type_with_layout sz))"
| "eval_lvalue_expr_with_layout_opt sz va vt ft fa (LE_dot_field p f) =
     field_address_of fa (eval_lvalue_expr_with_layout_opt sz va vt ft fa p) (lvalue_expr_type_with_layout_opt vt ft p) f"

record c_env =
  cenv_ptr_size :: int
  cenv_sizeof_struct_type :: "string \<Rightarrow> int option"
  cenv_sizeof_union_type :: "string \<Rightarrow> int option"
  cenv_sizeof_enum_type :: "string \<Rightarrow> int option"
  cenv_sizeof_alias_type :: "string \<Rightarrow> int option"
  cenv_variable_address :: "string \<Rightarrow> addr"
  cenv_variable_type :: "string \<Rightarrow> c_object_type"
  cenv_field_type :: "c_object_type \<Rightarrow> string \<Rightarrow> c_object_type option"
  cenv_field_address :: "addr \<Rightarrow> c_object_type \<Rightarrow> string \<Rightarrow> addr option"

record c_layout_fragment =
  fragment_sizeof_struct_type :: "string \<Rightarrow> int option"
  fragment_sizeof_union_type :: "string \<Rightarrow> int option"
  fragment_sizeof_enum_type :: "string \<Rightarrow> int option"
  fragment_sizeof_alias_type :: "string \<Rightarrow> int option"
  fragment_field_type :: "c_object_type \<Rightarrow> string \<Rightarrow> c_object_type option"
  fragment_field_offset :: "c_object_type \<Rightarrow> string \<Rightarrow> int option"

fun merge_option :: "'a option \<Rightarrow> 'a option \<Rightarrow> 'a option" where
  "merge_option (Some x) y = Some x"
| "merge_option None y = y"

definition field_address_lookup ::
  "(c_object_type \<Rightarrow> string \<Rightarrow> int option) \<Rightarrow>
    addr \<Rightarrow> c_object_type \<Rightarrow> string \<Rightarrow> addr option" where
  "field_address_lookup lookup p ty f = map_option (\<lambda>offset. p + offset) (lookup ty f)"

definition EmptyCTypeLayoutFragment :: c_layout_fragment where
  "EmptyCTypeLayoutFragment = \<lparr>
    fragment_sizeof_struct_type = (\<lambda>_. None),
    fragment_sizeof_union_type = (\<lambda>_. None),
    fragment_sizeof_enum_type = (\<lambda>_. None),
    fragment_sizeof_alias_type = (\<lambda>_. None),
    fragment_field_type = (\<lambda>_ _. None),
    fragment_field_offset = (\<lambda>_ _. None) \<rparr>"

definition MergeCTypeLayoutFragment ::
  "c_layout_fragment \<Rightarrow> c_layout_fragment \<Rightarrow> c_layout_fragment" where
  "MergeCTypeLayoutFragment l r = \<lparr>
    fragment_sizeof_struct_type = (\<lambda>n. merge_option (fragment_sizeof_struct_type l n) (fragment_sizeof_struct_type r n)),
    fragment_sizeof_union_type = (\<lambda>n. merge_option (fragment_sizeof_union_type l n) (fragment_sizeof_union_type r n)),
    fragment_sizeof_enum_type = (\<lambda>n. merge_option (fragment_sizeof_enum_type l n) (fragment_sizeof_enum_type r n)),
    fragment_sizeof_alias_type = (\<lambda>n. merge_option (fragment_sizeof_alias_type l n) (fragment_sizeof_alias_type r n)),
    fragment_field_type = (\<lambda>ty f. merge_option (fragment_field_type l ty f) (fragment_field_type r ty f)),
    fragment_field_offset = (\<lambda>ty f. merge_option (fragment_field_offset l ty f) (fragment_field_offset r ty f)) \<rparr>"

definition emptyCEnvOfPtrSize :: "int \<Rightarrow> c_env" where
  "emptyCEnvOfPtrSize n = \<lparr>
    cenv_ptr_size = n,
    cenv_sizeof_struct_type = (\<lambda>_. None),
    cenv_sizeof_union_type = (\<lambda>_. None),
    cenv_sizeof_enum_type = (\<lambda>_. None),
    cenv_sizeof_alias_type = (\<lambda>_. None),
    cenv_variable_address = (\<lambda>_. 0),
    cenv_variable_type = (\<lambda>_. COT_base FET_int),
    cenv_field_type = (\<lambda>_ _. None),
    cenv_field_address = (\<lambda>_ _ _. None) \<rparr>"

definition EmptyCEnv :: c_env where "EmptyCEnv = emptyCEnvOfPtrSize 4"

fun sizeof_front_end_type_with_env_opt :: "c_env \<Rightarrow> front_end_type \<Rightarrow> int option" where
  "sizeof_front_end_type_with_env_opt e (FET_struct n) = cenv_sizeof_struct_type e n"
| "sizeof_front_end_type_with_env_opt e (FET_union n) = cenv_sizeof_union_type e n"
| "sizeof_front_end_type_with_env_opt e (FET_enum n) = cenv_sizeof_enum_type e n"
| "sizeof_front_end_type_with_env_opt e (FET_alias n) = cenv_sizeof_alias_type e n"
| "sizeof_front_end_type_with_env_opt e FET_bool = Some 1"
| "sizeof_front_end_type_with_env_opt e FET_int = Some 4"
| "sizeof_front_end_type_with_env_opt e FET_char = Some 1"
| "sizeof_front_end_type_with_env_opt e FET_int64 = Some 8"
| "sizeof_front_end_type_with_env_opt e FET_short = Some 2"
| "sizeof_front_end_type_with_env_opt e FET_uint = Some 4"
| "sizeof_front_end_type_with_env_opt e FET_uchar = Some 1"
| "sizeof_front_end_type_with_env_opt e FET_uint64 = Some 8"
| "sizeof_front_end_type_with_env_opt e FET_int128 = Some 16"
| "sizeof_front_end_type_with_env_opt e FET_uint128 = Some 16"
| "sizeof_front_end_type_with_env_opt e FET_ushort = Some 2"
| "sizeof_front_end_type_with_env_opt e FET_float = Some 4"
| "sizeof_front_end_type_with_env_opt e FET_double = Some 8"
| "sizeof_front_end_type_with_env_opt e FET_long_double = Some 16"
| "sizeof_front_end_type_with_env_opt e FET_ptr = Some (cenv_ptr_size e)"

definition sizeof_c_object_type_with_env_opt :: "c_env \<Rightarrow> c_object_type \<Rightarrow> int option" where
  "sizeof_c_object_type_with_env_opt e = sizeof_c_object_type_with_layout (sizeof_front_end_type_with_env_opt e)"
definition rvalue_expr_type_with_env_opt :: "c_env \<Rightarrow> rvalue_expr \<Rightarrow> c_object_type option" where
  "rvalue_expr_type_with_env_opt e = rvalue_expr_type_with_layout_opt (cenv_variable_type e) (cenv_field_type e)"
definition lvalue_expr_type_with_env_opt :: "c_env \<Rightarrow> lvalue_expr \<Rightarrow> c_object_type option" where
  "lvalue_expr_type_with_env_opt e = lvalue_expr_type_with_layout_opt (cenv_variable_type e) (cenv_field_type e)"
abbreviation field_address_with_env_opt where
  "field_address_with_env_opt e p t f \<equiv>
    (if cenv_field_type e t f = None then None else cenv_field_address e p t f)"
definition eval_addr_expr_with_env_opt :: "c_env \<Rightarrow> rvalue_expr \<Rightarrow> addr option" where
  "eval_addr_expr_with_env_opt e = eval_addr_expr_with_layout_opt (sizeof_front_end_type_with_env_opt e)
    (cenv_variable_address e) (cenv_variable_type e) (cenv_field_type e) (field_address_with_env_opt e)"
definition eval_lvalue_expr_with_env_opt :: "c_env \<Rightarrow> lvalue_expr \<Rightarrow> addr option" where
  "eval_lvalue_expr_with_env_opt e = eval_lvalue_expr_with_layout_opt (sizeof_front_end_type_with_env_opt e)
    (cenv_variable_address e) (cenv_variable_type e) (cenv_field_type e) (field_address_with_env_opt e)"
text \<open>Public operations use a value at each lookup.  The partial versions
  above retain absence, including the distinction between a zero offset and a
  missing member.  Falling back at the current base, not at the outermost
  expression, preserves offsets already computed in a nested lvalue.\<close>

fun layout_value :: "'a \<Rightarrow> 'a option \<Rightarrow> 'a" where
  "layout_value d None = d"
| "layout_value d (Some x) = x"

definition sizeof_front_end_type_with_env :: "c_env \<Rightarrow> front_end_type \<Rightarrow> int" where
  "sizeof_front_end_type_with_env e t = layout_value 0 (sizeof_front_end_type_with_env_opt e t)"

definition sizeof_c_object_type_with_env :: "c_env \<Rightarrow> c_object_type \<Rightarrow> int" where
  "sizeof_c_object_type_with_env e t = layout_value 0 (sizeof_c_object_type_with_env_opt e t)"

definition field_type_with_env :: "c_env \<Rightarrow> c_object_type \<Rightarrow> string \<Rightarrow> c_object_type" where
  "field_type_with_env e t f = layout_value t (cenv_field_type e t f)"

definition field_address_with_env :: "c_env \<Rightarrow> addr \<Rightarrow> c_object_type \<Rightarrow> string \<Rightarrow> addr" where
  "field_address_with_env e p t f = layout_value p (field_address_with_env_opt e p t f)"

fun rvalue_expr_type_with_layout ::
  "(string \<Rightarrow> c_object_type) \<Rightarrow> (c_object_type \<Rightarrow> string \<Rightarrow> c_object_type) \<Rightarrow>
   rvalue_expr \<Rightarrow> c_object_type"
and lvalue_expr_type_with_layout ::
  "(string \<Rightarrow> c_object_type) \<Rightarrow> (c_object_type \<Rightarrow> string \<Rightarrow> c_object_type) \<Rightarrow>
   lvalue_expr \<Rightarrow> c_object_type" where
  "rvalue_expr_type_with_layout vt ft (RE_const p ty) = COT_base ty"
| "rvalue_expr_type_with_layout vt ft (RE_add_pi p i) = rvalue_expr_type_with_layout vt ft p"
| "rvalue_expr_type_with_layout vt ft (RE_sub_pi p i) = rvalue_expr_type_with_layout vt ft p"
| "rvalue_expr_type_with_layout vt ft (RE_addr_of p) = lvalue_expr_type_with_layout vt ft p"
| "lvalue_expr_type_with_layout vt ft (LE_var x) = vt x"
| "lvalue_expr_type_with_layout vt ft (LE_arrow_field p f) = ft (rvalue_expr_type_with_layout vt ft p) f"
| "lvalue_expr_type_with_layout vt ft (LE_array_subst p i) = array_element_type (lvalue_expr_type_with_layout vt ft p)"
| "lvalue_expr_type_with_layout vt ft (LE_dot_field p f) = ft (lvalue_expr_type_with_layout vt ft p) f"

definition rvalue_expr_type_with_env :: "c_env \<Rightarrow> rvalue_expr \<Rightarrow> c_object_type" where
  "rvalue_expr_type_with_env e = rvalue_expr_type_with_layout (cenv_variable_type e) (field_type_with_env e)"
definition lvalue_expr_type_with_env :: "c_env \<Rightarrow> lvalue_expr \<Rightarrow> c_object_type" where
  "lvalue_expr_type_with_env e = lvalue_expr_type_with_layout (cenv_variable_type e) (field_type_with_env e)"

fun eval_addr_expr_with_layout ::
  "(c_object_type \<Rightarrow> int) \<Rightarrow> (string \<Rightarrow> addr) \<Rightarrow> (string \<Rightarrow> c_object_type) \<Rightarrow>
   (c_object_type \<Rightarrow> string \<Rightarrow> c_object_type) \<Rightarrow> (addr \<Rightarrow> c_object_type \<Rightarrow> string \<Rightarrow> addr) \<Rightarrow>
   rvalue_expr \<Rightarrow> addr"
and eval_lvalue_expr_with_layout ::
  "(c_object_type \<Rightarrow> int) \<Rightarrow> (string \<Rightarrow> addr) \<Rightarrow> (string \<Rightarrow> c_object_type) \<Rightarrow>
   (c_object_type \<Rightarrow> string \<Rightarrow> c_object_type) \<Rightarrow> (addr \<Rightarrow> c_object_type \<Rightarrow> string \<Rightarrow> addr) \<Rightarrow>
   lvalue_expr \<Rightarrow> addr" where
  "eval_addr_expr_with_layout sz va vt ft fa (RE_const p ty) = p"
| "eval_addr_expr_with_layout sz va vt ft fa (RE_add_pi p i) =
     eval_addr_expr_with_layout sz va vt ft fa p + i * sz (rvalue_expr_type_with_layout vt ft p)"
| "eval_addr_expr_with_layout sz va vt ft fa (RE_sub_pi p i) =
     eval_addr_expr_with_layout sz va vt ft fa p - i * sz (rvalue_expr_type_with_layout vt ft p)"
| "eval_addr_expr_with_layout sz va vt ft fa (RE_addr_of p) = eval_lvalue_expr_with_layout sz va vt ft fa p"
| "eval_lvalue_expr_with_layout sz va vt ft fa (LE_var x) = va x"
| "eval_lvalue_expr_with_layout sz va vt ft fa (LE_arrow_field p f) =
     fa (eval_addr_expr_with_layout sz va vt ft fa p) (rvalue_expr_type_with_layout vt ft p) f"
| "eval_lvalue_expr_with_layout sz va vt ft fa (LE_array_subst p i) =
     eval_lvalue_expr_with_layout sz va vt ft fa p + i * sz (array_element_type (lvalue_expr_type_with_layout vt ft p))"
| "eval_lvalue_expr_with_layout sz va vt ft fa (LE_dot_field p f) =
     fa (eval_lvalue_expr_with_layout sz va vt ft fa p) (lvalue_expr_type_with_layout vt ft p) f"

definition eval_addr_expr_with_env :: "c_env \<Rightarrow> rvalue_expr \<Rightarrow> addr" where
  "eval_addr_expr_with_env e = eval_addr_expr_with_layout (sizeof_c_object_type_with_env e)
    (cenv_variable_address e) (cenv_variable_type e) (field_type_with_env e) (field_address_with_env e)"
definition eval_lvalue_expr_with_env :: "c_env \<Rightarrow> lvalue_expr \<Rightarrow> addr" where
  "eval_lvalue_expr_with_env e = eval_lvalue_expr_with_layout (sizeof_c_object_type_with_env e)
    (cenv_variable_address e) (cenv_variable_type e) (field_type_with_env e) (field_address_with_env e)"

lemma eval_variable_with_env [simp]:
  "eval_addr_expr_with_env e (RE_addr_of (LE_var x)) = cenv_variable_address e x"
  by (simp add: eval_addr_expr_with_env_def)

lemma eval_field_with_env [simp]:
  "eval_addr_expr_with_env e (RE_addr_of (LE_arrow_field (RE_const x ty) f)) =
     field_address_with_env e x (COT_base ty) f"
  by (simp add: eval_addr_expr_with_env_def)

definition rvalue_expr_equiv_with_env :: "c_env \<Rightarrow> rvalue_expr \<Rightarrow> rvalue_expr \<Rightarrow> bool" where
  "rvalue_expr_equiv_with_env e x y \<longleftrightarrow>
    eval_addr_expr_with_env e x = eval_addr_expr_with_env e y \<and>
    rvalue_expr_type_with_env e x = rvalue_expr_type_with_env e y"
definition lvalue_expr_equiv_with_env :: "c_env \<Rightarrow> lvalue_expr \<Rightarrow> lvalue_expr \<Rightarrow> bool" where
  "lvalue_expr_equiv_with_env e x y \<longleftrightarrow>
    eval_lvalue_expr_with_env e x = eval_lvalue_expr_with_env e y \<and>
    lvalue_expr_type_with_env e x = lvalue_expr_type_with_env e y"

definition layout_matches :: "nat \<Rightarrow> c_env \<Rightarrow> bool" where
  "layout_matches width e \<longleftrightarrow> width \<in> {4,8} \<and> cenv_ptr_size e = int width"

definition check_layout :: "nat \<Rightarrow> c_env \<Rightarrow> 'a option \<Rightarrow> 'a option" where
  "check_layout width e result = (if layout_matches width e then result else None)"

lemma check_layout_success:
  "check_layout width e result = Some x \<longleftrightarrow> layout_matches width e \<and> result = Some x"
  by (simp add: check_layout_def)

abbreviation checked_sizeof where
  "checked_sizeof width e t \<equiv> check_layout width e (sizeof_front_end_type_with_env_opt e t)"
abbreviation checked_field_type where
  "checked_field_type width e t f \<equiv> check_layout width e (cenv_field_type e t f)"
abbreviation checked_field_address where
  "checked_field_address width e p t f \<equiv>
    check_layout width e (field_address_with_env_opt e p t f)"
abbreviation checked_eval_addr where
  "checked_eval_addr width e r \<equiv>
    (if rvalue_expr_type_with_env_opt e r = None then None
     else check_layout width e (eval_addr_expr_with_env_opt e r))"

lemma checked_eval_addr_success:
  "checked_eval_addr width e r = Some p \<longleftrightarrow>
   layout_matches width e \<and> rvalue_expr_type_with_env_opt e r \<noteq> None \<and>
   eval_addr_expr_with_env_opt e r = Some p"
  by (auto simp: check_layout_success split: if_splits)

text \<open>Generated terms have a selected Rules architecture.  Pointer size
  is its width even when the supplied environment belongs to another ABI.\<close>
definition sizeof_for_arch :: "nat \<Rightarrow> c_env \<Rightarrow> front_end_type \<Rightarrow> int" where
  "sizeof_for_arch width e t = (if t = FET_ptr then int width else
     layout_value 0 (sizeof_front_end_type_with_env_opt (if layout_matches width e then e else EmptyCEnv) t))"

definition field_address_for_arch :: "nat \<Rightarrow> c_env \<Rightarrow> addr \<Rightarrow> c_object_type \<Rightarrow> string \<Rightarrow> addr" where
  "field_address_for_arch width e p t f = layout_value p (checked_field_address width e p t f)"

lemma sizeof_for_arch_match:
  "layout_matches width e \<Longrightarrow> sizeof_for_arch width e t = sizeof_front_end_type_with_env e t"
  by (auto simp: sizeof_for_arch_def sizeof_front_end_type_with_env_def check_layout_def layout_matches_def)

lemma scalar_sizes_for_arch:
  "sizeof_for_arch width e FET_bool = 1"
  "sizeof_for_arch width e FET_char = 1"
  "sizeof_for_arch width e FET_uchar = 1"
  "sizeof_for_arch width e FET_short = 2"
  "sizeof_for_arch width e FET_ushort = 2"
  "sizeof_for_arch width e FET_int = 4"
  "sizeof_for_arch width e FET_uint = 4"
  "sizeof_for_arch width e FET_int64 = 8"
  "sizeof_for_arch width e FET_uint64 = 8"
  "sizeof_for_arch width e FET_int128 = 16"
  "sizeof_for_arch width e FET_uint128 = 16"
  "sizeof_for_arch width e FET_float = 4"
  "sizeof_for_arch width e FET_double = 8"
  "sizeof_for_arch width e FET_long_double = 16"
  "sizeof_for_arch width e FET_ptr = int width"
  by (simp_all add: sizeof_for_arch_def)

lemma field_address_for_arch_match:
  "layout_matches width e \<Longrightarrow> field_address_for_arch width e p t f = field_address_with_env e p t f"
  by (simp add: field_address_for_arch_def field_address_with_env_def check_layout_def)

ML \<open>
(* Local interpretations do not install the locale's abbreviations. Keep the
   selected environment in the proof context via the interpretation morphism;
   no theory-global environment or additional logical assumption is introduced. *)
structure CNotation_Environment = Proof_Data
(
  type T = term option;
  fun init _ = NONE;
);
\<close>

locale CEnv = fixes env :: c_env
begin

declaration \<open>fn phi => Context.mapping I
  (CNotation_Environment.put (SOME (Morphism.term phi @{term env})))\<close>

abbreviation sizeof_struct_type where "sizeof_struct_type n \<equiv> layout_value 0 (cenv_sizeof_struct_type env n)"
abbreviation sizeof_union_type where "sizeof_union_type n \<equiv> layout_value 0 (cenv_sizeof_union_type env n)"
abbreviation sizeof_enum_type where "sizeof_enum_type n \<equiv> layout_value 0 (cenv_sizeof_enum_type env n)"
abbreviation sizeof_alias_type where "sizeof_alias_type n \<equiv> layout_value 0 (cenv_sizeof_alias_type env n)"
abbreviation field_type_opt where "field_type_opt \<equiv> cenv_field_type env"
abbreviation field_address_opt where "field_address_opt \<equiv> field_address_with_env_opt env"
abbreviation sizeof_front_end_type_opt where "sizeof_front_end_type_opt \<equiv> sizeof_front_end_type_with_env_opt env"
abbreviation sizeof_c_object_type_opt where "sizeof_c_object_type_opt \<equiv> sizeof_c_object_type_with_env_opt env"
abbreviation rvalue_expr_type_opt where "rvalue_expr_type_opt \<equiv> rvalue_expr_type_with_env_opt env"
abbreviation lvalue_expr_type_opt where "lvalue_expr_type_opt \<equiv> lvalue_expr_type_with_env_opt env"
abbreviation eval_addr_expr_opt where "eval_addr_expr_opt \<equiv> eval_addr_expr_with_env_opt env"
abbreviation eval_lvalue_expr_opt where "eval_lvalue_expr_opt \<equiv> eval_lvalue_expr_with_env_opt env"
abbreviation variable_address where "variable_address \<equiv> cenv_variable_address env"
abbreviation variable_type where "variable_type \<equiv> cenv_variable_type env"
abbreviation field_type where "field_type \<equiv> field_type_with_env env"
abbreviation field_address where "field_address \<equiv> field_address_with_env env"
abbreviation sizeof_front_end_type where "sizeof_front_end_type \<equiv> sizeof_front_end_type_with_env env"
abbreviation sizeof_c_object_type where "sizeof_c_object_type \<equiv> sizeof_c_object_type_with_env env"
abbreviation rvalue_expr_type where "rvalue_expr_type \<equiv> rvalue_expr_type_with_env env"
abbreviation lvalue_expr_type where "lvalue_expr_type \<equiv> lvalue_expr_type_with_env env"
abbreviation eval_addr_expr where "eval_addr_expr \<equiv> eval_addr_expr_with_env env"
abbreviation eval_lvalue_expr where "eval_lvalue_expr \<equiv> eval_lvalue_expr_with_env env"
abbreviation rvalue_expr_equiv where "rvalue_expr_equiv \<equiv> rvalue_expr_equiv_with_env env"
abbreviation lvalue_expr_equiv where "lvalue_expr_equiv \<equiv> lvalue_expr_equiv_with_env env"

lemma eval_addr_expr_spec:
  "eval_addr_expr r = eval_addr_expr_with_layout sizeof_c_object_type
     variable_address variable_type field_type field_address r"
  by (simp add: eval_addr_expr_with_env_def)

lemma eval_addr_expr_const: "eval_addr_expr (RE_const p ty) = p"
  by (simp add: eval_addr_expr_with_env_def)
lemma eval_addr_expr_add_pi:
  "eval_addr_expr (RE_add_pi p i) = eval_addr_expr p + i * sizeof_c_object_type (rvalue_expr_type p)"
  by (simp add: eval_addr_expr_with_env_def rvalue_expr_type_with_env_def)
lemma eval_addr_expr_sub_pi:
  "eval_addr_expr (RE_sub_pi p i) = eval_addr_expr p - i * sizeof_c_object_type (rvalue_expr_type p)"
  by (simp add: eval_addr_expr_with_env_def rvalue_expr_type_with_env_def)
lemma eval_addr_expr_addr_of: "eval_addr_expr (RE_addr_of p) = eval_lvalue_expr p"
  by (simp add: eval_addr_expr_with_env_def eval_lvalue_expr_with_env_def)
lemma eval_lvalue_expr_var: "eval_lvalue_expr (LE_var x) = (variable_address x)"
  by (simp add: eval_lvalue_expr_with_env_def)
lemma eval_lvalue_expr_arrow_field:
  "eval_lvalue_expr (LE_arrow_field p f) = field_address (eval_addr_expr p) (rvalue_expr_type p) f"
  by (simp add: eval_addr_expr_with_env_def eval_lvalue_expr_with_env_def rvalue_expr_type_with_env_def)
lemma eval_lvalue_expr_array_subst:
  "eval_lvalue_expr (LE_array_subst p i) = eval_lvalue_expr p + i * sizeof_c_object_type (array_element_type (lvalue_expr_type p))"
  by (simp add: eval_lvalue_expr_with_env_def lvalue_expr_type_with_env_def)
lemma eval_lvalue_expr_dot_field:
  "eval_lvalue_expr (LE_dot_field p f) = field_address (eval_lvalue_expr p) (lvalue_expr_type p) f"
  by (simp add: eval_lvalue_expr_with_env_def lvalue_expr_type_with_env_def)

lemma rvalue_expr_equiv_equiv:
  "(\<forall>x. rvalue_expr_equiv x x) \<and>
    (\<forall>x y. rvalue_expr_equiv x y \<longrightarrow> rvalue_expr_equiv y x) \<and>
    (\<forall>x y z. rvalue_expr_equiv x y \<longrightarrow> rvalue_expr_equiv y z \<longrightarrow> rvalue_expr_equiv x z)"
  unfolding rvalue_expr_equiv_with_env_def by auto
lemma lvalue_expr_equiv_equiv:
  "(\<forall>x. lvalue_expr_equiv x x) \<and>
    (\<forall>x y. lvalue_expr_equiv x y \<longrightarrow> lvalue_expr_equiv y x) \<and>
    (\<forall>x y z. lvalue_expr_equiv x y \<longrightarrow> lvalue_expr_equiv y z \<longrightarrow> lvalue_expr_equiv x z)"
  unfolding lvalue_expr_equiv_with_env_def by auto

lemma eval_addr_expr_congr:
  "Proper (rvalue_expr_equiv \<Rightarrow>\<^sub>r (=)) eval_addr_expr"
  by (auto simp: Proper_def respectful_def rvalue_expr_equiv_with_env_def)
lemma LE_arrow_field_congr:
  "Proper (rvalue_expr_equiv \<Rightarrow>\<^sub>r ((=) \<Rightarrow>\<^sub>r lvalue_expr_equiv)) LE_arrow_field"
  by (auto simp: Proper_def respectful_def rvalue_expr_equiv_with_env_def lvalue_expr_equiv_with_env_def
      eval_lvalue_expr_arrow_field lvalue_expr_type_with_env_def rvalue_expr_type_with_env_def)
lemma LE_array_subst_congr:
  "Proper (lvalue_expr_equiv \<Rightarrow>\<^sub>r ((=) \<Rightarrow>\<^sub>r lvalue_expr_equiv)) LE_array_subst"
  by (auto simp: Proper_def respectful_def lvalue_expr_equiv_with_env_def
      eval_lvalue_expr_array_subst lvalue_expr_type_with_env_def)
lemma LE_dot_field_congr:
  "Proper (lvalue_expr_equiv \<Rightarrow>\<^sub>r ((=) \<Rightarrow>\<^sub>r lvalue_expr_equiv)) LE_dot_field"
  by (auto simp: Proper_def respectful_def lvalue_expr_equiv_with_env_def
      eval_lvalue_expr_dot_field lvalue_expr_type_with_env_def)
lemma RE_add_pi_congr:
  "Proper (rvalue_expr_equiv \<Rightarrow>\<^sub>r ((=) \<Rightarrow>\<^sub>r rvalue_expr_equiv)) RE_add_pi"
  by (auto simp: Proper_def respectful_def rvalue_expr_equiv_with_env_def
      eval_addr_expr_add_pi rvalue_expr_type_with_env_def)
lemma RE_sub_pi_congr:
  "Proper (rvalue_expr_equiv \<Rightarrow>\<^sub>r ((=) \<Rightarrow>\<^sub>r rvalue_expr_equiv)) RE_sub_pi"
  by (auto simp: Proper_def respectful_def rvalue_expr_equiv_with_env_def
      eval_addr_expr_sub_pi rvalue_expr_type_with_env_def)
lemma RE_addr_of_congr:
  "Proper (lvalue_expr_equiv \<Rightarrow>\<^sub>r rvalue_expr_equiv) RE_addr_of"
  by (auto simp: Proper_def respectful_def rvalue_expr_equiv_with_env_def lvalue_expr_equiv_with_env_def
      eval_addr_expr_addr_of rvalue_expr_type_with_env_def lvalue_expr_type_with_env_def)

lemma sizeof_bool: "sizeof_front_end_type FET_bool = 1" by (simp add: sizeof_front_end_type_with_env_def)
lemma sizeof_int: "sizeof_front_end_type FET_int = 4" by (simp add: sizeof_front_end_type_with_env_def)
lemma sizeof_char: "sizeof_front_end_type FET_char = 1" by (simp add: sizeof_front_end_type_with_env_def)
lemma sizeof_int64: "sizeof_front_end_type FET_int64 = 8" by (simp add: sizeof_front_end_type_with_env_def)
lemma sizeof_short: "sizeof_front_end_type FET_short = 2" by (simp add: sizeof_front_end_type_with_env_def)
lemma sizeof_uint: "sizeof_front_end_type FET_uint = 4" by (simp add: sizeof_front_end_type_with_env_def)
lemma sizeof_uchar: "sizeof_front_end_type FET_uchar = 1" by (simp add: sizeof_front_end_type_with_env_def)
lemma sizeof_uint64: "sizeof_front_end_type FET_uint64 = 8" by (simp add: sizeof_front_end_type_with_env_def)
lemma sizeof_int128: "sizeof_front_end_type FET_int128 = 16" by (simp add: sizeof_front_end_type_with_env_def)
lemma sizeof_uint128: "sizeof_front_end_type FET_uint128 = 16" by (simp add: sizeof_front_end_type_with_env_def)
lemma sizeof_ushort: "sizeof_front_end_type FET_ushort = 2" by (simp add: sizeof_front_end_type_with_env_def)
lemma sizeof_float: "sizeof_front_end_type FET_float = 4" by (simp add: sizeof_front_end_type_with_env_def)
lemma sizeof_double: "sizeof_front_end_type FET_double = 8" by (simp add: sizeof_front_end_type_with_env_def)
lemma sizeof_long_double: "sizeof_front_end_type FET_long_double = 16" by (simp add: sizeof_front_end_type_with_env_def)
lemma sizeof_ptr: "sizeof_front_end_type FET_ptr = (cenv_ptr_size env)" by (simp add: sizeof_front_end_type_with_env_def)

lemma eval_addr: "eval_addr_expr r = x \<Longrightarrow> eval_addr_expr (RE_const x ty) = eval_addr_expr r"
  by (simp add: eval_addr_expr_const)
lemma addr_of_array_subst:
  "eval_addr_expr (RE_addr_of (LE_array_subst l i)) =
    eval_addr_expr (RE_addr_of l) + i * sizeof_c_object_type (array_element_type (lvalue_expr_type l))"
  by (simp add: eval_addr_expr_addr_of eval_lvalue_expr_array_subst)
lemma addr_of_array_subst':
  assumes "eval_addr_expr (RE_addr_of l) = x" "lvalue_expr_type l = ty"
    "sizeof_c_object_type (array_element_type ty) = n"
  shows "eval_addr_expr (RE_addr_of (LE_array_subst l i)) = (x + n * i)"
  by (simp add: addr_of_array_subst assms mult.commute)
lemma const_array_pi:
  "eval_addr_expr (RE_add_pi (RE_const p ty) i) =
    p + i * sizeof_front_end_type ty"
  by (simp add: eval_addr_expr_add_pi eval_addr_expr_const
      sizeof_c_object_type_with_env_def sizeof_c_object_type_with_env_opt_def sizeof_front_end_type_with_env_def rvalue_expr_type_with_env_def)
lemma const_array_pi':
  "sizeof_front_end_type ty = n \<Longrightarrow>
   eval_addr_expr (RE_add_pi (RE_const p ty) i) = (p + n * i)"
  by (simp add: const_array_pi mult.commute)
lemma addr_of_arrow_field:
  "eval_addr_expr (RE_addr_of (LE_dot_field l f)) =
    eval_addr_expr (RE_addr_of (LE_arrow_field (RE_addr_of l) f))"
  by (simp add: eval_addr_expr_addr_of eval_lvalue_expr_dot_field eval_lvalue_expr_arrow_field
      rvalue_expr_type_with_env_def lvalue_expr_type_with_env_def)

lemma const_array_simpl_alias_rule:
  assumes "sizeof_front_end_type (FET_alias name) = sz"
  shows "eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const (p + i * sz) (FET_alias name)) f)) =
   eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_add_pi (RE_const p (FET_alias name)) i) f))"
  by (simp add: eval_addr_expr_addr_of eval_lvalue_expr_arrow_field eval_addr_expr_const
      const_array_pi assms rvalue_expr_type_with_env_def)
lemma const_array_simpl_alias_rule':
  assumes "sizeof_front_end_type (FET_alias name) = sz"
  shows "eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const (p + sz * i) (FET_alias name)) f)) =
   eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_add_pi (RE_const p (FET_alias name)) i) f))"
  by (simp add: eval_addr_expr_addr_of eval_lvalue_expr_arrow_field eval_addr_expr_const
      const_array_pi assms rvalue_expr_type_with_env_def mult.commute)

method const_array_simpl =
  (subst const_array_simpl_alias_rule | subst const_array_simpl_alias_rule')
method csimpl =
  (((subst addr_of_array_subst | subst addr_of_array_subst' | subst addr_of_arrow_field)+)?;
   (const_array_simpl)?)

end

lemma RE_add_pi_inv_l: "RE_add_pi x i = RE_add_pi y i \<Longrightarrow> x = y" by simp
lemma RE_add_pi_inv_r: "RE_add_pi x a = RE_add_pi x b \<Longrightarrow> a = b" by simp
lemma RE_sub_pi_inv_l: "RE_sub_pi x i = RE_sub_pi y i \<Longrightarrow> x = y" by simp
lemma RE_sub_pi_inv_r: "RE_sub_pi x a = RE_sub_pi x b \<Longrightarrow> a = b" by simp

nonterminal qcp_c_lvalue and qcp_c_rvalue

text \<open>The address operand marker is resolved by type inference;
  checked terms contain either the original lvalue or its variable constructor.\<close>
consts surface_lvalue :: "'a \<Rightarrow> lvalue_expr"

ML_file "Support/CNotation_Surface.ML"
setup \<open>Context.theory_map
  (Syntax_Phases.term_check 0 "simplec_address_operand_input" CNotation_Surface.check_address_operands #>
   Syntax_Phases.term_check 1 "simplec_address_operand_resolved" CNotation_Surface.reject_address_marker)\<close>
parse_ast_translation \<open>CNotation_Surface.ast_translations\<close>
parse_translation \<open>CNotation_Surface.translations\<close>

bundle simplec_c_notation
begin
notation NULL ("NULL")
syntax
  "_qcp_sizeof_int" :: logic ("sizeof'(INT')")
  "_qcp_sizeof_bool" :: logic ("sizeof'(BOOL')")
  "_qcp_sizeof_char" :: logic ("sizeof'(CHAR')")
  "_qcp_sizeof_int64" :: logic ("sizeof'(INT64')")
  "_qcp_sizeof_short" :: logic ("sizeof'(SHORT')")
  "_qcp_sizeof_uint" :: logic ("sizeof'(UINT')")
  "_qcp_sizeof_uchar" :: logic ("sizeof'(UCHAR')")
  "_qcp_sizeof_uint64" :: logic ("sizeof'(UINT64')")
  "_qcp_sizeof_int128" :: logic ("sizeof'(INT128')")
  "_qcp_sizeof_uint128" :: logic ("sizeof'(UINT128')")
  "_qcp_sizeof_ushort" :: logic ("sizeof'(USHORT')")
  "_qcp_sizeof_float" :: logic ("sizeof'(FLOAT')")
  "_qcp_sizeof_double" :: logic ("sizeof'(DOUBLE')")
  "_qcp_sizeof_longdouble" :: logic ("sizeof'(LONGDOUBLE')")
  "_qcp_sizeof_ptr" :: logic ("sizeof'(PTR')")
  "_qcp_sizeof_struct" :: "logic \<Rightarrow> logic" ("sizeof'(struct _')")
  "_qcp_sizeof_union" :: "logic \<Rightarrow> logic" ("sizeof'(union _')")
  "_qcp_sizeof_alias" :: "logic \<Rightarrow> logic" ("sizeof'(_')")
  "_qcp_c_lembed" :: "logic \<Rightarrow> qcp_c_lvalue" ("_" [1000] 1000)
  "_qcp_c_rembed" :: "logic \<Rightarrow> qcp_c_rvalue" ("_" [1000] 1000)
  "_qcp_c_lgroup" :: "qcp_c_rvalue \<Rightarrow> qcp_c_lvalue" ("'(_')" [0] 1000)
  "_qcp_c_eval" :: "qcp_c_lvalue \<Rightarrow> logic" ("&'(_')" [0] 1000)
  "_qcp_c_laddr" :: "qcp_c_lvalue \<Rightarrow> qcp_c_lvalue" ("&'(_')" [0] 1000)
  "_qcp_c_raddr" :: "qcp_c_lvalue \<Rightarrow> qcp_c_rvalue" ("&'(_')" [0] 1000)
  "_qcp_c_arrow" :: "qcp_c_lvalue \<Rightarrow> logic \<Rightarrow> qcp_c_lvalue" ("_ ->ₛ _" [55,1000] 54)
  "_qcp_c_index" :: "qcp_c_lvalue \<Rightarrow> logic \<Rightarrow> qcp_c_lvalue" ("_ '[_']" [53,0] 53)
  "_qcp_c_dot" :: "qcp_c_lvalue \<Rightarrow> logic \<Rightarrow> qcp_c_lvalue" ("_ .ₛ _" [53,1000] 53)
  "_qcp_c_plus" :: "qcp_c_rvalue \<Rightarrow> logic \<Rightarrow> qcp_c_rvalue" ("_ + _" [51,52] 51)
  "_qcp_c_minus" :: "qcp_c_rvalue \<Rightarrow> logic \<Rightarrow> qcp_c_rvalue" ("_ - _" [51,52] 51)
  "_qcp_c_ltag_int" :: "qcp_c_lvalue \<Rightarrow> qcp_c_lvalue" ("_ # INT" [61] 60)
  "_qcp_c_rtag_int" :: "qcp_c_rvalue \<Rightarrow> qcp_c_rvalue" ("_ # INT" [61] 60)
  "_qcp_c_ltag_bool" :: "qcp_c_lvalue \<Rightarrow> qcp_c_lvalue" ("_ # BOOL" [61] 60)
  "_qcp_c_rtag_bool" :: "qcp_c_rvalue \<Rightarrow> qcp_c_rvalue" ("_ # BOOL" [61] 60)
  "_qcp_c_ltag_char" :: "qcp_c_lvalue \<Rightarrow> qcp_c_lvalue" ("_ # CHAR" [61] 60)
  "_qcp_c_rtag_char" :: "qcp_c_rvalue \<Rightarrow> qcp_c_rvalue" ("_ # CHAR" [61] 60)
  "_qcp_c_ltag_int64" :: "qcp_c_lvalue \<Rightarrow> qcp_c_lvalue" ("_ # INT64" [61] 60)
  "_qcp_c_rtag_int64" :: "qcp_c_rvalue \<Rightarrow> qcp_c_rvalue" ("_ # INT64" [61] 60)
  "_qcp_c_ltag_short" :: "qcp_c_lvalue \<Rightarrow> qcp_c_lvalue" ("_ # SHORT" [61] 60)
  "_qcp_c_rtag_short" :: "qcp_c_rvalue \<Rightarrow> qcp_c_rvalue" ("_ # SHORT" [61] 60)
  "_qcp_c_ltag_uint" :: "qcp_c_lvalue \<Rightarrow> qcp_c_lvalue" ("_ # UINT" [61] 60)
  "_qcp_c_rtag_uint" :: "qcp_c_rvalue \<Rightarrow> qcp_c_rvalue" ("_ # UINT" [61] 60)
  "_qcp_c_ltag_uchar" :: "qcp_c_lvalue \<Rightarrow> qcp_c_lvalue" ("_ # UCHAR" [61] 60)
  "_qcp_c_rtag_uchar" :: "qcp_c_rvalue \<Rightarrow> qcp_c_rvalue" ("_ # UCHAR" [61] 60)
  "_qcp_c_ltag_uint64" :: "qcp_c_lvalue \<Rightarrow> qcp_c_lvalue" ("_ # UINT64" [61] 60)
  "_qcp_c_rtag_uint64" :: "qcp_c_rvalue \<Rightarrow> qcp_c_rvalue" ("_ # UINT64" [61] 60)
  "_qcp_c_ltag_int128" :: "qcp_c_lvalue \<Rightarrow> qcp_c_lvalue" ("_ # INT128" [61] 60)
  "_qcp_c_rtag_int128" :: "qcp_c_rvalue \<Rightarrow> qcp_c_rvalue" ("_ # INT128" [61] 60)
  "_qcp_c_ltag_uint128" :: "qcp_c_lvalue \<Rightarrow> qcp_c_lvalue" ("_ # UINT128" [61] 60)
  "_qcp_c_rtag_uint128" :: "qcp_c_rvalue \<Rightarrow> qcp_c_rvalue" ("_ # UINT128" [61] 60)
  "_qcp_c_ltag_ushort" :: "qcp_c_lvalue \<Rightarrow> qcp_c_lvalue" ("_ # USHORT" [61] 60)
  "_qcp_c_rtag_ushort" :: "qcp_c_rvalue \<Rightarrow> qcp_c_rvalue" ("_ # USHORT" [61] 60)
  "_qcp_c_ltag_float" :: "qcp_c_lvalue \<Rightarrow> qcp_c_lvalue" ("_ # FLOAT" [61] 60)
  "_qcp_c_rtag_float" :: "qcp_c_rvalue \<Rightarrow> qcp_c_rvalue" ("_ # FLOAT" [61] 60)
  "_qcp_c_ltag_double" :: "qcp_c_lvalue \<Rightarrow> qcp_c_lvalue" ("_ # DOUBLE" [61] 60)
  "_qcp_c_rtag_double" :: "qcp_c_rvalue \<Rightarrow> qcp_c_rvalue" ("_ # DOUBLE" [61] 60)
  "_qcp_c_ltag_longdouble" :: "qcp_c_lvalue \<Rightarrow> qcp_c_lvalue" ("_ # LONGDOUBLE" [61] 60)
  "_qcp_c_rtag_longdouble" :: "qcp_c_rvalue \<Rightarrow> qcp_c_rvalue" ("_ # LONGDOUBLE" [61] 60)
  "_qcp_c_ltag_ptr" :: "qcp_c_lvalue \<Rightarrow> qcp_c_lvalue" ("_ # PTR" [61] 60)
  "_qcp_c_rtag_ptr" :: "qcp_c_rvalue \<Rightarrow> qcp_c_rvalue" ("_ # PTR" [61] 60)
  "_qcp_c_ltag_struct" :: "qcp_c_lvalue \<Rightarrow> logic \<Rightarrow> qcp_c_lvalue" ("_ # struct _" [61,1000] 60)
  "_qcp_c_rtag_struct" :: "qcp_c_rvalue \<Rightarrow> logic \<Rightarrow> qcp_c_rvalue" ("_ # struct _" [61,1000] 60)
  "_qcp_c_ltag_union" :: "qcp_c_lvalue \<Rightarrow> logic \<Rightarrow> qcp_c_lvalue" ("_ # union _" [61,1000] 60)
  "_qcp_c_rtag_union" :: "qcp_c_rvalue \<Rightarrow> logic \<Rightarrow> qcp_c_rvalue" ("_ # union _" [61,1000] 60)
  "_qcp_c_ltag_alias" :: "qcp_c_lvalue \<Rightarrow> logic \<Rightarrow> qcp_c_lvalue" ("_ # _" [61,1000] 60)
  "_qcp_c_rtag_alias" :: "qcp_c_rvalue \<Rightarrow> logic \<Rightarrow> qcp_c_rvalue" ("_ # _" [61,1000] 60)
end

hide_const (open) surface_lvalue

unbundle no proper_relation_syntax

end
