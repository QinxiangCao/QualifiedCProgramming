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

consts eval_addr_expr :: "rvalue_expr \<Rightarrow> addr"
  sizeof_struct_type :: "string \<Rightarrow> int"
  sizeof_union_type :: "string \<Rightarrow> int"
  sizeof_enum_type :: "string \<Rightarrow> int"
  sizeof_alias_type :: "string \<Rightarrow> int"
  rvalue_expr_equiv :: "rvalue_expr \<Rightarrow> rvalue_expr \<Rightarrow> bool"
  lvalue_expr_equiv :: "lvalue_expr \<Rightarrow> lvalue_expr \<Rightarrow> bool"

locale c_size_parameters_Internal =
  fixes sizeof_struct_type :: "string \<Rightarrow> int"
    and sizeof_union_type :: "string \<Rightarrow> int"
    and sizeof_enum_type :: "string \<Rightarrow> int"
    and sizeof_alias_type :: "string \<Rightarrow> int"
begin

fun sizeof_front_end_type_of_ptr_size :: "int \<Rightarrow> front_end_type \<Rightarrow> int" where
  "sizeof_front_end_type_of_ptr_size pointer_bytes (FET_struct x) = sizeof_struct_type x"
| "sizeof_front_end_type_of_ptr_size pointer_bytes (FET_union x) = sizeof_union_type x"
| "sizeof_front_end_type_of_ptr_size pointer_bytes (FET_enum x) = sizeof_enum_type x"
| "sizeof_front_end_type_of_ptr_size pointer_bytes (FET_alias x) = sizeof_alias_type x"
| "sizeof_front_end_type_of_ptr_size pointer_bytes FET_bool = 1"
| "sizeof_front_end_type_of_ptr_size pointer_bytes FET_int = 4"
| "sizeof_front_end_type_of_ptr_size pointer_bytes FET_char = 1"
| "sizeof_front_end_type_of_ptr_size pointer_bytes FET_int64 = 8"
| "sizeof_front_end_type_of_ptr_size pointer_bytes FET_short = 2"
| "sizeof_front_end_type_of_ptr_size pointer_bytes FET_uint = 4"
| "sizeof_front_end_type_of_ptr_size pointer_bytes FET_uchar = 1"
| "sizeof_front_end_type_of_ptr_size pointer_bytes FET_uint64 = 8"
| "sizeof_front_end_type_of_ptr_size pointer_bytes FET_int128 = 16"
| "sizeof_front_end_type_of_ptr_size pointer_bytes FET_uint128 = 16"
| "sizeof_front_end_type_of_ptr_size pointer_bytes FET_ushort = 2"
| "sizeof_front_end_type_of_ptr_size pointer_bytes FET_float = 4"
| "sizeof_front_end_type_of_ptr_size pointer_bytes FET_double = 8"
| "sizeof_front_end_type_of_ptr_size pointer_bytes FET_long_double = 16"
| "sizeof_front_end_type_of_ptr_size pointer_bytes FET_ptr = pointer_bytes"

end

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

locale c_layout_operations_Internal = c_size_parameters_Internal sizeof_struct_type sizeof_union_type
    sizeof_enum_type sizeof_alias_type
  for sizeof_struct_type :: "string \<Rightarrow> int"
    and sizeof_union_type :: "string \<Rightarrow> int"
    and sizeof_enum_type :: "string \<Rightarrow> int"
    and sizeof_alias_type :: "string \<Rightarrow> int" +
  fixes eval_addr_expr :: "rvalue_expr \<Rightarrow> addr"
    and ptr_size :: int
    and rvalue_expr_equiv :: "rvalue_expr \<Rightarrow> rvalue_expr \<Rightarrow> bool"
    and lvalue_expr_equiv :: "lvalue_expr \<Rightarrow> lvalue_expr \<Rightarrow> bool"

locale c_layout_Internal = c_layout_operations_Internal sizeof_struct_type sizeof_union_type
    sizeof_enum_type sizeof_alias_type eval_addr_expr ptr_size
    rvalue_expr_equiv lvalue_expr_equiv
  for sizeof_struct_type :: "string \<Rightarrow> int"
    and sizeof_union_type :: "string \<Rightarrow> int"
    and sizeof_enum_type :: "string \<Rightarrow> int"
    and sizeof_alias_type :: "string \<Rightarrow> int"
    and eval_addr_expr :: "rvalue_expr \<Rightarrow> addr"
    and ptr_size :: int
    and rvalue_expr_equiv :: "rvalue_expr \<Rightarrow> rvalue_expr \<Rightarrow> bool"
    and lvalue_expr_equiv :: "lvalue_expr \<Rightarrow> lvalue_expr \<Rightarrow> bool" +
  assumes rvalue_expr_equiv_refl: "\<And>x :: rvalue_expr. rvalue_expr_equiv x x"
    and lvalue_expr_equiv_refl: "\<And>x :: lvalue_expr. lvalue_expr_equiv x x"
    and rvalue_expr_equiv_sym: "\<And>x y :: rvalue_expr. rvalue_expr_equiv x y \<Longrightarrow> rvalue_expr_equiv y x"
    and lvalue_expr_equiv_sym: "\<And>x y :: lvalue_expr. lvalue_expr_equiv x y \<Longrightarrow> lvalue_expr_equiv y x"
    and rvalue_expr_equiv_trans: "\<And>x y z :: rvalue_expr. rvalue_expr_equiv x y \<Longrightarrow> rvalue_expr_equiv y z \<Longrightarrow> rvalue_expr_equiv x z"
    and lvalue_expr_equiv_trans: "\<And>x y z :: lvalue_expr. lvalue_expr_equiv x y \<Longrightarrow> lvalue_expr_equiv y z \<Longrightarrow> lvalue_expr_equiv x z"

context c_layout_Internal
begin

lemma rvalue_expr_equiv_equiv:
  "(\<forall>x. rvalue_expr_equiv x x) \<and>
   (\<forall>x y. rvalue_expr_equiv x y \<longrightarrow> rvalue_expr_equiv y x) \<and>
   (\<forall>x y z. rvalue_expr_equiv x y \<longrightarrow> rvalue_expr_equiv y z \<longrightarrow>
      rvalue_expr_equiv x z)"
  using rvalue_expr_equiv_refl rvalue_expr_equiv_sym rvalue_expr_equiv_trans by blast

lemma lvalue_expr_equiv_equiv:
  "(\<forall>x. lvalue_expr_equiv x x) \<and>
   (\<forall>x y. lvalue_expr_equiv x y \<longrightarrow> lvalue_expr_equiv y x) \<and>
   (\<forall>x y z. lvalue_expr_equiv x y \<longrightarrow> lvalue_expr_equiv y z \<longrightarrow>
      lvalue_expr_equiv x z)"
  using lvalue_expr_equiv_refl lvalue_expr_equiv_sym lvalue_expr_equiv_trans by blast

end

context c_layout_operations_Internal
begin

definition sizeof_front_end_type :: "front_end_type \<Rightarrow> int" where
  "sizeof_front_end_type ty = sizeof_front_end_type_of_ptr_size ptr_size ty"

lemma sizeof_bool: "sizeof_front_end_type FET_bool = 1" by (simp add: sizeof_front_end_type_def)
lemma sizeof_int: "sizeof_front_end_type FET_int = 4" by (simp add: sizeof_front_end_type_def)
lemma sizeof_char: "sizeof_front_end_type FET_char = 1" by (simp add: sizeof_front_end_type_def)
lemma sizeof_int64: "sizeof_front_end_type FET_int64 = 8" by (simp add: sizeof_front_end_type_def)
lemma sizeof_short: "sizeof_front_end_type FET_short = 2" by (simp add: sizeof_front_end_type_def)
lemma sizeof_uint: "sizeof_front_end_type FET_uint = 4" by (simp add: sizeof_front_end_type_def)
lemma sizeof_uchar: "sizeof_front_end_type FET_uchar = 1" by (simp add: sizeof_front_end_type_def)
lemma sizeof_uint64: "sizeof_front_end_type FET_uint64 = 8" by (simp add: sizeof_front_end_type_def)
lemma sizeof_int128: "sizeof_front_end_type FET_int128 = 16" by (simp add: sizeof_front_end_type_def)
lemma sizeof_uint128: "sizeof_front_end_type FET_uint128 = 16" by (simp add: sizeof_front_end_type_def)
lemma sizeof_ushort: "sizeof_front_end_type FET_ushort = 2" by (simp add: sizeof_front_end_type_def)
lemma sizeof_float: "sizeof_front_end_type FET_float = 4" by (simp add: sizeof_front_end_type_def)
lemma sizeof_double: "sizeof_front_end_type FET_double = 8" by (simp add: sizeof_front_end_type_def)
lemma sizeof_long_double: "sizeof_front_end_type FET_long_double = 16" by (simp add: sizeof_front_end_type_def)
lemma sizeof_ptr: "sizeof_front_end_type FET_ptr = ptr_size" by (simp add: sizeof_front_end_type_def)

end

locale c_notation_source_contract_Internal = c_layout_Internal sizeof_struct_type sizeof_union_type
    sizeof_enum_type sizeof_alias_type eval_addr_expr ptr_size
    rvalue_expr_equiv lvalue_expr_equiv
  for sizeof_struct_type :: "string \<Rightarrow> int"
    and sizeof_union_type :: "string \<Rightarrow> int"
    and sizeof_enum_type :: "string \<Rightarrow> int"
    and sizeof_alias_type :: "string \<Rightarrow> int"
    and eval_addr_expr :: "rvalue_expr \<Rightarrow> addr"
    and ptr_size :: int
    and rvalue_expr_equiv :: "rvalue_expr \<Rightarrow> rvalue_expr \<Rightarrow> bool"
    and lvalue_expr_equiv :: "lvalue_expr \<Rightarrow> lvalue_expr \<Rightarrow> bool" +
  assumes LE_arrow_field_congr:
      "Proper (rvalue_expr_equiv \<Rightarrow>\<^sub>r ((=) \<Rightarrow>\<^sub>r lvalue_expr_equiv)) LE_arrow_field"
    and LE_array_subst_congr:
      "Proper (lvalue_expr_equiv \<Rightarrow>\<^sub>r ((=) \<Rightarrow>\<^sub>r lvalue_expr_equiv)) LE_array_subst"
    and LE_dot_field_congr:
      "Proper (lvalue_expr_equiv \<Rightarrow>\<^sub>r ((=) \<Rightarrow>\<^sub>r lvalue_expr_equiv)) LE_dot_field"
    and RE_add_pi_congr:
      "Proper (rvalue_expr_equiv \<Rightarrow>\<^sub>r ((=) \<Rightarrow>\<^sub>r rvalue_expr_equiv)) RE_add_pi"
    and RE_sub_pi_congr:
      "Proper (rvalue_expr_equiv \<Rightarrow>\<^sub>r ((=) \<Rightarrow>\<^sub>r rvalue_expr_equiv)) RE_sub_pi"
    and RE_addr_of_congr:
      "Proper (lvalue_expr_equiv \<Rightarrow>\<^sub>r rvalue_expr_equiv) RE_addr_of"
    and eval_addr_expr_congr:
      "Proper (rvalue_expr_equiv \<Rightarrow>\<^sub>r (=)) eval_addr_expr"
    and eval_addr: "rvalue_expr_equiv (RE_const (eval_addr_expr EvalR) EvalT) EvalR"
    and addr_of_array_subst:
      "rvalue_expr_equiv
        (RE_const (eval_addr_expr (RE_addr_of ArrL) + ArrX * sizeof_front_end_type ArrT) ArrT)
        (RE_addr_of (LE_array_subst ArrL ArrX))"
    and addr_of_array_subst':
      "\<And>ArrL' ArrX' ArrT'. rvalue_expr_equiv
        (RE_const (eval_addr_expr (RE_addr_of ArrL') + sizeof_front_end_type ArrT' * ArrX') ArrT')
        (RE_addr_of (LE_array_subst ArrL' ArrX'))"
    and const_array_pi:
      "rvalue_expr_equiv (RE_const (ConstP + ConstX * sizeof_front_end_type ConstT) ConstT)
        (RE_add_pi (RE_const ConstP ConstT) ConstX)"
    and const_array_pi':
      "\<And>ConstP' ConstX' ConstT'. rvalue_expr_equiv (RE_const (ConstP' + sizeof_front_end_type ConstT' * ConstX') ConstT')
        (RE_add_pi (RE_const ConstP' ConstT') ConstX')"
    and addr_of_arrow_field:
      "rvalue_expr_equiv (RE_addr_of (LE_dot_field FieldL FieldX))
        (RE_addr_of (LE_arrow_field (RE_addr_of FieldL) FieldX))"
    and addr_of_LE_var_not_zero:
      "eval_addr_expr (RE_addr_of (LE_var VarName)) \<noteq> 0"

locale CNotationSig_Internal =
  c_notation_source_contract_Internal sizeof_struct_type sizeof_union_type
    sizeof_enum_type sizeof_alias_type eval_addr_expr "int arch_ptr_size"
    rvalue_expr_equiv lvalue_expr_equiv +
  Arch: CArchSig arch_ptr_size arch_ptr_align arch_addr_max_unsigned
  for sizeof_struct_type :: "string \<Rightarrow> int"
    and sizeof_union_type :: "string \<Rightarrow> int"
    and sizeof_enum_type :: "string \<Rightarrow> int"
    and sizeof_alias_type :: "string \<Rightarrow> int"
    and eval_addr_expr :: "rvalue_expr \<Rightarrow> addr"
    and arch_ptr_size :: nat and arch_ptr_align :: int
    and arch_addr_max_unsigned :: int
    and rvalue_expr_equiv :: "rvalue_expr \<Rightarrow> rvalue_expr \<Rightarrow> bool"
    and lvalue_expr_equiv :: "lvalue_expr \<Rightarrow> lvalue_expr \<Rightarrow> bool"

ML_file "Support/CNotation_Automation.ML"

method_setup qcp_cnotation_rewrite = \<open>
  Attrib.thms >> (fn facts => fn ctxt =>
    let val [rule,arrow,array,dot,add,sub,addr,eval,rleft,rright,lleft,lright] = facts;
        val laws = {arrow=arrow,array=array,dot=dot,add=add,sub=sub,addr=addr,
          eval=eval,rleft=rleft,rright=rright,lleft=lleft,lright=lright}
    in SIMPLE_METHOD' (Subgoal.FOCUS (fn {context,...} =>
      REPEAT_DETERM (QCP_CNotation_Automation.rewrite_once laws context rule 1)) ctxt) end)
\<close>

method_setup qcp_cnotation_array = \<open>
  Attrib.thms >> (fn facts => fn ctxt =>
    let val [first,second,arrow,array,dot,add,sub,addr,eval,rleft,rright,lleft,lright] = facts;
        val laws = {arrow=arrow,array=array,dot=dot,add=add,sub=sub,addr=addr,
          eval=eval,rleft=rleft,rright=rright,lleft=lleft,lright=lright}
    in SIMPLE_METHOD' (QCP_CNotation_Automation.const_array laws first second ctxt) end)
\<close>

context CNotationSig_Internal
begin

lemma qcp_rleft:
  "rvalue_expr_equiv x y \<Longrightarrow> (rvalue_expr_equiv x z \<longleftrightarrow> rvalue_expr_equiv y z)"
  using rvalue_expr_equiv_sym rvalue_expr_equiv_trans by blast
lemma qcp_rright:
  "rvalue_expr_equiv x y \<Longrightarrow> (rvalue_expr_equiv z x \<longleftrightarrow> rvalue_expr_equiv z y)"
  using rvalue_expr_equiv_sym rvalue_expr_equiv_trans by blast
lemma qcp_lleft:
  "lvalue_expr_equiv x y \<Longrightarrow> (lvalue_expr_equiv x z \<longleftrightarrow> lvalue_expr_equiv y z)"
  using lvalue_expr_equiv_sym lvalue_expr_equiv_trans by blast
lemma qcp_lright:
  "lvalue_expr_equiv x y \<Longrightarrow> (lvalue_expr_equiv z x \<longleftrightarrow> lvalue_expr_equiv z y)"
  using lvalue_expr_equiv_sym lvalue_expr_equiv_trans by blast
lemma qcp_array:
  "rvalue_expr_equiv
    (RE_const (p + i * sizeof_front_end_type (FET_alias name)) (FET_alias name))
    (RE_add_pi (RE_const p (FET_alias name)) i)"
  by (rule const_array_pi)
lemma qcp_array':
  "rvalue_expr_equiv
    (RE_const (p + sizeof_front_end_type (FET_alias name) * i) (FET_alias name))
    (RE_add_pi (RE_const p (FET_alias name)) i)"
  by (rule const_array_pi')

method qcp_source_rewrite uses r =
  (qcp_cnotation_rewrite r LE_arrow_field_congr[proper_rule] LE_array_subst_congr[proper_rule]
    LE_dot_field_congr[proper_rule] RE_add_pi_congr[proper_rule] RE_sub_pi_congr[proper_rule]
    RE_addr_of_congr[proper_rule] eval_addr_expr_congr[proper_rule]
    qcp_rleft qcp_rright qcp_lleft qcp_lright)

method const_array_simpl =
  (qcp_cnotation_array qcp_array qcp_array' LE_arrow_field_congr[proper_rule] LE_array_subst_congr[proper_rule]
    LE_dot_field_congr[proper_rule] RE_add_pi_congr[proper_rule] RE_sub_pi_congr[proper_rule]
    RE_addr_of_congr[proper_rule] eval_addr_expr_congr[proper_rule]
    qcp_rleft qcp_rright qcp_lleft qcp_lright)

method csimpl =
  (qcp_source_rewrite r: eval_addr;
   qcp_source_rewrite r: addr_of_array_subst;
   qcp_source_rewrite r: addr_of_array_subst';
   qcp_source_rewrite r: addr_of_arrow_field;
   (const_array_simpl)?)

end

text \<open>
  Rocq's addr_of_arrow_field_inv is intentionally NOT an assumption or theorem
  here. It concludes syntactic expression equality from equal field addresses.
  Together with eval_addr and the congruence laws it entails False by constructor
  disjointness. The user-authorized source exception is recorded in
  SOURCE_INVENTORY.json; see CNOTATION_SOURCE_BLOCKER.md for the original
  statement and the independently checked contradiction. No weaker axiom is
  substituted. Source consumers must be proved independently or remain blocked.
\<close>

lemma RE_add_pi_inv_l: "RE_add_pi x i = RE_add_pi y i \<Longrightarrow> x = y" by simp
lemma RE_add_pi_inv_r: "RE_add_pi x a = RE_add_pi x b \<Longrightarrow> a = b" by simp
lemma RE_sub_pi_inv_l: "RE_sub_pi x i = RE_sub_pi y i \<Longrightarrow> x = y" by simp
lemma RE_sub_pi_inv_r: "RE_sub_pi x a = RE_sub_pi x b \<Longrightarrow> a = b" by simp

locale TestNotations_Internal = CNotationSig_Internal sizeof_struct_type sizeof_union_type
    sizeof_enum_type sizeof_alias_type eval_addr_expr
    Arch32.ptr_size Arch32.ptr_align Arch32.addr_max_unsigned
    rvalue_expr_equiv lvalue_expr_equiv
  for sizeof_struct_type :: "string \<Rightarrow> int"
    and sizeof_union_type :: "string \<Rightarrow> int"
    and sizeof_enum_type :: "string \<Rightarrow> int"
    and sizeof_alias_type :: "string \<Rightarrow> int"
    and eval_addr_expr :: "rvalue_expr \<Rightarrow> addr"
    and rvalue_expr_equiv :: "rvalue_expr \<Rightarrow> rvalue_expr \<Rightarrow> bool"
    and lvalue_expr_equiv :: "lvalue_expr \<Rightarrow> lvalue_expr \<Rightarrow> bool"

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
  "_qcp_c_ltag_alias" :: "qcp_c_lvalue \<Rightarrow> logic \<Rightarrow> qcp_c_lvalue" ("_ # _" [61,1000] 60)
  "_qcp_c_rtag_alias" :: "qcp_c_rvalue \<Rightarrow> logic \<Rightarrow> qcp_c_rvalue" ("_ # _" [61,1000] 60)
end

hide_const (open) surface_lvalue

text \<open>The fixed source contract combines the six source proof gaps and
  fourteen retained source axioms. Architecture-dependent laws are available
  only for a source CArchSig instance. The conflicting address inverse is absent.\<close>

axiomatization where fixed_source_contract:
  "CArchSig arch_ptr_size arch_ptr_align arch_addr_max_unsigned \<Longrightarrow>
   c_notation_source_contract_Internal
     CNotation.sizeof_struct_type CNotation.sizeof_union_type
     CNotation.sizeof_enum_type CNotation.sizeof_alias_type
     CNotation.eval_addr_expr (int arch_ptr_size)
     CNotation.rvalue_expr_equiv CNotation.lvalue_expr_equiv"

interpretation fixed32: c_notation_source_contract_Internal
  CNotation.sizeof_struct_type CNotation.sizeof_union_type
  CNotation.sizeof_enum_type CNotation.sizeof_alias_type
  CNotation.eval_addr_expr "int Arch32.ptr_size"
  CNotation.rvalue_expr_equiv CNotation.lvalue_expr_equiv
  by (rule fixed_source_contract[OF Arch32_instance.CArchSig_axioms])

interpretation fixed64: c_notation_source_contract_Internal
  CNotation.sizeof_struct_type CNotation.sizeof_union_type
  CNotation.sizeof_enum_type CNotation.sizeof_alias_type
  CNotation.eval_addr_expr "int Arch64.ptr_size"
  CNotation.rvalue_expr_equiv CNotation.lvalue_expr_equiv
  by (rule fixed_source_contract[OF Arch64_instance.CArchSig_axioms])

lemmas rvalue_expr_equiv_refl = fixed32.rvalue_expr_equiv_refl
  and lvalue_expr_equiv_refl = fixed32.lvalue_expr_equiv_refl
  and rvalue_expr_equiv_sym = fixed32.rvalue_expr_equiv_sym
  and lvalue_expr_equiv_sym = fixed32.lvalue_expr_equiv_sym
  and rvalue_expr_equiv_trans = fixed32.rvalue_expr_equiv_trans
  and lvalue_expr_equiv_trans = fixed32.lvalue_expr_equiv_trans
  and LE_arrow_field_congr = fixed32.LE_arrow_field_congr
  and LE_array_subst_congr = fixed32.LE_array_subst_congr
  and LE_dot_field_congr = fixed32.LE_dot_field_congr
  and RE_add_pi_congr = fixed32.RE_add_pi_congr
  and RE_sub_pi_congr = fixed32.RE_sub_pi_congr
  and RE_addr_of_congr = fixed32.RE_addr_of_congr
  and eval_addr_expr_congr = fixed32.eval_addr_expr_congr
  and addr_of_LE_var_not_zero = fixed32.addr_of_LE_var_not_zero

locale c_size_parameters = c_size_parameters_Internal
  CNotation.sizeof_struct_type CNotation.sizeof_union_type
  CNotation.sizeof_enum_type CNotation.sizeof_alias_type

locale c_layout_operations = c_layout_operations_Internal
  CNotation.sizeof_struct_type CNotation.sizeof_union_type
  CNotation.sizeof_enum_type CNotation.sizeof_alias_type
  CNotation.eval_addr_expr ptr_size
  CNotation.rvalue_expr_equiv CNotation.lvalue_expr_equiv
  for ptr_size :: int
begin
lemmas sizeof_front_end_type_def = sizeof_front_end_type_def
end

locale c_layout = c_layout_operations ptr_size for ptr_size :: int
begin

sublocale retained?: c_layout_Internal
  CNotation.sizeof_struct_type CNotation.sizeof_union_type
  CNotation.sizeof_enum_type CNotation.sizeof_alias_type
  CNotation.eval_addr_expr ptr_size
  CNotation.rvalue_expr_equiv CNotation.lvalue_expr_equiv
  by unfold_locales (fact rvalue_expr_equiv_refl lvalue_expr_equiv_refl
      rvalue_expr_equiv_sym lvalue_expr_equiv_sym
      rvalue_expr_equiv_trans lvalue_expr_equiv_trans)+

end

locale c_notation_source_contract =
  Arch: CArchSig arch_ptr_size arch_ptr_align arch_addr_max_unsigned +
  c_layout_operations "int arch_ptr_size"
  for arch_ptr_size :: nat and arch_ptr_align :: int and arch_addr_max_unsigned :: int
begin

sublocale retained?: c_notation_source_contract_Internal
  CNotation.sizeof_struct_type CNotation.sizeof_union_type
  CNotation.sizeof_enum_type CNotation.sizeof_alias_type
  CNotation.eval_addr_expr "int arch_ptr_size"
  CNotation.rvalue_expr_equiv CNotation.lvalue_expr_equiv
  by (rule fixed_source_contract[OF Arch.CArchSig_axioms])

end

locale CNotationSig = c_notation_source_contract
  arch_ptr_size arch_ptr_align arch_addr_max_unsigned
  for arch_ptr_size :: nat and arch_ptr_align :: int and arch_addr_max_unsigned :: int
begin

sublocale retained_sig?: CNotationSig_Internal
  CNotation.sizeof_struct_type CNotation.sizeof_union_type
  CNotation.sizeof_enum_type CNotation.sizeof_alias_type CNotation.eval_addr_expr
  arch_ptr_size arch_ptr_align arch_addr_max_unsigned
  CNotation.rvalue_expr_equiv CNotation.lvalue_expr_equiv
  using fixed_source_contract[OF Arch.CArchSig_axioms] Arch.CArchSig_axioms
  unfolding CNotationSig_Internal_def by blast

lemmas eval_addr = eval_addr
  and addr_of_array_subst = addr_of_array_subst
  and addr_of_array_subst' = addr_of_array_subst'
  and const_array_pi = const_array_pi
  and const_array_pi' = const_array_pi'
  and addr_of_arrow_field = addr_of_arrow_field

end

locale TestNotations
begin
sublocale source_notation?: CNotationSig Arch32.ptr_size Arch32.ptr_align Arch32.addr_max_unsigned
  by unfold_locales
end

unbundle no proper_relation_syntax

end
