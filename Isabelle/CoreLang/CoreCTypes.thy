theory CoreCTypes
  imports SimpleC_Common.CTypes Proper_Support.Proper_Relations
begin

unbundle proper_relation_syntax

datatype (plugins del: "quickcheck") FieldName =
    CFN_named string | CFN_unnamed int

datatype (plugins del: "quickcheck") TypeName =
    CTN_named string | CTN_unnamed int

datatype (plugins del: "quickcheck") SimpleCtype =
    CT_basic CBasicType
  | CT_pointer SimpleCtype
  | CT_array SimpleCtype "int option"
  | CT_function SimpleCtype "SimpleCtype list"
  | CT_struct TypeName nat
  | CT_union TypeName nat
  | CT_enum TypeName nat
  | CT_alias string nat

parse_translation \<open>
  let fun fixed term _ [] = term
        | fixed _ _ ts = raise TERM ("C type notation arity", ts)
  in [("_core_i8", fixed @{term "CT_basic (CT_int Signed I8)"}),
      ("_core_i16", fixed @{term "CT_basic (CT_int Signed I16)"}),
      ("_core_i32", fixed @{term "CT_basic (CT_int Signed I32)"}),
      ("_core_i64", fixed @{term "CT_basic (CT_int Signed I64)"}),
      ("_core_u8", fixed @{term "CT_basic (CT_int Unsigned I8)"}),
      ("_core_u16", fixed @{term "CT_basic (CT_int Unsigned I16)"}),
      ("_core_u32", fixed @{term "CT_basic (CT_int Unsigned I32)"}),
      ("_core_u64", fixed @{term "CT_basic (CT_int Unsigned I64)"}),
      ("_core_void", fixed @{term "CT_basic CT_void"}),
      ("_core_bool", fixed @{term "CT_basic CT_bool"}),
      ("_core_array", fn _ => fn [t,n] => @{term CT_array} $ t $ (@{term "Some :: int \<Rightarrow> int option"} $ n)
        | ts => raise TERM ("C array notation arity",ts)),
      ("_core_dyn_array", fn _ => fn [t] => @{term CT_array} $ t $ @{term "None :: int option"}
        | ts => raise TERM ("C array notation arity",ts)),
      ("_core_types_one", fn _ => fn [t] => @{term "Cons :: SimpleCtype \<Rightarrow> SimpleCtype list \<Rightarrow> SimpleCtype list"} $ t $ @{term "[] :: SimpleCtype list"}
        | ts => raise TERM ("C parameter notation arity",ts)),
      ("_core_types_cons", fn _ => fn [t,ts] => @{term "Cons :: SimpleCtype \<Rightarrow> SimpleCtype list \<Rightarrow> SimpleCtype list"} $ t $ ts
        | ts => raise TERM ("C parameter notation arity",ts)),
      ("_core_fn", fn _ => fn [ts,t] => @{term CT_function} $ t $ ts
        | ts => raise TERM ("C function notation arity",ts)),
      ("_core_fn0", fn _ => fn [t] => @{term CT_function} $ t $ @{term "[] :: SimpleCtype list"}
        | ts => raise TERM ("C function notation arity",ts)),
      ("_core_struct", fn _ => fn [s] => @{term CT_struct} $ (@{term CTN_named} $ s) $ @{term "0::nat"}
        | ts => raise TERM ("C struct notation arity",ts)),
      ("_core_union", fn _ => fn [s] => @{term CT_union} $ (@{term CTN_named} $ s) $ @{term "0::nat"}
        | ts => raise TERM ("C union notation arity",ts)),
      ("_core_enum", fn _ => fn [s] => @{term CT_enum} $ (@{term CTN_named} $ s) $ @{term "0::nat"}
        | ts => raise TERM ("C enum notation arity",ts))]
  end
\<close>

nonterminal core_ctypes

bundle SimpleCtypeNotations
begin
syntax
  "_core_i8" :: logic ("i8")
  "_core_i16" :: logic ("i16")
  "_core_i32" :: logic ("i32")
  "_core_i64" :: logic ("i64")
  "_core_u8" :: logic ("u8")
  "_core_u16" :: logic ("u16")
  "_core_u32" :: logic ("u32")
  "_core_u64" :: logic ("u64")
  "_core_void" :: logic ("void")
  "_core_bool" :: logic ("cbool")
  "_core_array" :: "logic \<Rightarrow> logic \<Rightarrow> logic" ("_ .[_]\<^sub>c" [100,0] 100)
  "_core_dyn_array" :: "logic \<Rightarrow> logic" ("_ .[]\<^sub>c" [100] 100)
  "_core_types_one" :: "logic \<Rightarrow> core_ctypes" ("_")
  "_core_types_cons" :: "logic \<Rightarrow> core_ctypes \<Rightarrow> core_ctypes" ("_,/ _")
  "_core_fn" :: "core_ctypes \<Rightarrow> logic \<Rightarrow> logic" ("fn '(_') _" [0,80] 80)
  "_core_fn0" :: "logic \<Rightarrow> logic" ("fn '(') _" [80] 80)
  "_core_struct" :: "logic \<Rightarrow> logic" ("struct _" [100] 100)
  "_core_union" :: "logic \<Rightarrow> logic" ("union _" [100] 100)
  "_core_enum" :: "logic \<Rightarrow> logic" ("enum _" [100] 100)
notation CT_pointer ("*\<^sub>c _" [80] 80)
end

fun is_integral_type :: "SimpleCtype \<Rightarrow> bool" where
  "is_integral_type (CT_basic CT_bool) = True"
| "is_integral_type (CT_basic (CT_int s n)) = True"
| "is_integral_type _ = False"

fun is_pointer_type :: "SimpleCtype \<Rightarrow> bool" where
  "is_pointer_type (CT_pointer t) = True"
| "is_pointer_type _ = False"

fun is_arith_type :: "SimpleCtype \<Rightarrow> bool" where
  "is_arith_type (CT_basic CT_void) = False"
| "is_arith_type (CT_basic _) = True"
| "is_arith_type _ = False"

fun is_scalar_type :: "SimpleCtype \<Rightarrow> bool" where
  "is_scalar_type (CT_basic CT_void) = False"
| "is_scalar_type (CT_basic _) = True"
| "is_scalar_type (CT_pointer _) = True"
| "is_scalar_type _ = False"

definition FieldName_eqdec :: "FieldName \<Rightarrow> FieldName \<Rightarrow> bool" where
  "FieldName_eqdec x y \<longleftrightarrow> x = y"
definition TypeName_eqdec :: "TypeName \<Rightarrow> TypeName \<Rightarrow> bool" where
  "TypeName_eqdec x y \<longleftrightarrow> x = y"
definition SimpleCtype_eqdec :: "SimpleCtype \<Rightarrow> SimpleCtype \<Rightarrow> bool" where
  "SimpleCtype_eqdec x y \<longleftrightarrow> x = y"

datatype (plugins del: "quickcheck") TypeDecl =
    CTDecl_struct string | CTDecl_union string | CTDecl_enum string

record FieldDecl =
  field_name :: FieldName
  field_type :: SimpleCtype

abbreviation Build_FieldDecl where "Build_FieldDecl \<equiv> FieldDecl.make"

record Enumerator =
  enumerator_name :: string
  enumerator_value :: int

abbreviation Build_Enumerator where "Build_Enumerator \<equiv> Enumerator.make"

datatype (plugins del: "quickcheck") TypeDef =
    CTDef_struct TypeName "FieldDecl list"
  | CTDef_union TypeName "FieldDecl list"
  | CTDef_enum TypeName "Enumerator list"
  | CTDef_typedef string SimpleCtype

lemma SimpleCtype_full_ind:
  fixes P :: "SimpleCtype \<Rightarrow> bool" and Q :: "SimpleCtype list \<Rightarrow> bool"
  assumes h_basic: "\<And>t. P (CT_basic t)"
    and h_pointer: "\<And>t. P t \<Longrightarrow> P (CT_pointer t)"
    and h_array: "\<And>t n. P t \<Longrightarrow> P (CT_array t n)"
    and h_function: "\<And>t ts. P t \<Longrightarrow> Q ts \<Longrightarrow> P (CT_function t ts)"
    and h_struct: "\<And>i n. P (CT_struct i n)"
    and h_union: "\<And>i n. P (CT_union i n)"
    and h_enum: "\<And>i n. P (CT_enum i n)"
    and h_alias: "\<And>s n. P (CT_alias s n)"
    and h_nil: "Q []"
    and h_cons: "\<And>t ts. P t \<Longrightarrow> Q ts \<Longrightarrow> Q (t # ts)"
  shows "P t"
proof -
  have list: "(\<And>x. x \<in> set ts \<Longrightarrow> P x) \<Longrightarrow> Q ts" for ts
    by (induction ts) (auto intro: h_nil h_cons)
  show ?thesis
    by (induction t) (auto intro: h_basic h_pointer h_array h_function h_struct h_union h_enum h_alias list)
qed

locale FieldName
begin
type_synonym t = FieldName
definition eq :: "t \<Rightarrow> t \<Rightarrow> bool" where "eq x y \<longleftrightarrow> x = y"
definition eqb :: "t \<Rightarrow> t \<Rightarrow> bool" where "eqb x y \<longleftrightarrow> x = y"
lemma eqb_eq: "eqb x y \<longleftrightarrow> eq x y" by (simp add: eqb_def eq_def)
lemma eq_equiv: "equivp eq" by (rule equivpI) (auto simp: eq_def reflp_def symp_def transp_def)
lemma eqb_compat: "Proper (eq \<Rightarrow>\<^sub>r (eq \<Rightarrow>\<^sub>r (=))) eqb"
  by (auto simp: Proper_def respectful_def eq_def)
definition eqb_spec :: "t \<Rightarrow> t \<Rightarrow> bool" where "eqb_spec x y = eqb x y"
lemma eqb_spec_valid: "eqb_spec x y = eqb x y \<and> (eqb_spec x y \<longleftrightarrow> eq x y)"
  by (simp add: eqb_spec_def eqb_eq)
lemma eqb_neq: "\<not> eqb x y \<longleftrightarrow> \<not> eq x y" by (simp add: eqb_eq)
lemma eqb_refl: "eqb x x" by (simp add: eqb_def)
lemma eqb_sym: "eqb x y = eqb y x" by (auto simp: eqb_def)
definition eq_dec :: "t \<Rightarrow> t \<Rightarrow> bool" where "eq_dec x y = eqb x y"
lemma eq_dec_valid: "eq_dec x y \<longleftrightarrow> eq x y" by (simp add: eq_dec_def eqb_eq)
end

locale TypeName
begin
type_synonym t = TypeName
definition eq :: "t \<Rightarrow> t \<Rightarrow> bool" where "eq x y \<longleftrightarrow> x = y"
definition eqb :: "t \<Rightarrow> t \<Rightarrow> bool" where "eqb x y \<longleftrightarrow> x = y"
lemma eqb_eq: "eqb x y \<longleftrightarrow> eq x y" by (simp add: eqb_def eq_def)
lemma eq_equiv: "equivp eq" by (rule equivpI) (auto simp: eq_def reflp_def symp_def transp_def)
lemma eqb_compat: "Proper (eq \<Rightarrow>\<^sub>r (eq \<Rightarrow>\<^sub>r (=))) eqb"
  by (auto simp: Proper_def respectful_def eq_def)
definition eqb_spec :: "t \<Rightarrow> t \<Rightarrow> bool" where "eqb_spec x y = eqb x y"
lemma eqb_spec_valid: "eqb_spec x y = eqb x y \<and> (eqb_spec x y \<longleftrightarrow> eq x y)"
  by (simp add: eqb_spec_def eqb_eq)
lemma eqb_neq: "\<not> eqb x y \<longleftrightarrow> \<not> eq x y" by (simp add: eqb_eq)
lemma eqb_refl: "eqb x x" by (simp add: eqb_def)
lemma eqb_sym: "eqb x y = eqb y x" by (auto simp: eqb_def)
definition eq_dec :: "t \<Rightarrow> t \<Rightarrow> bool" where "eq_dec x y = eqb x y"
lemma eq_dec_valid: "eq_dec x y \<longleftrightarrow> eq x y" by (simp add: eq_dec_def eqb_eq)
end

locale SimpleCtype
begin
type_synonym t = SimpleCtype
definition eq :: "t \<Rightarrow> t \<Rightarrow> bool" where "eq x y \<longleftrightarrow> x = y"
definition eqb :: "t \<Rightarrow> t \<Rightarrow> bool" where "eqb x y \<longleftrightarrow> x = y"
lemma eqb_eq: "eqb x y \<longleftrightarrow> eq x y" by (simp add: eqb_def eq_def)
lemma eq_equiv: "equivp eq" by (rule equivpI) (auto simp: eq_def reflp_def symp_def transp_def)
lemma eqb_compat: "Proper (eq \<Rightarrow>\<^sub>r (eq \<Rightarrow>\<^sub>r (=))) eqb"
  by (auto simp: Proper_def respectful_def eq_def)
definition eqb_spec :: "t \<Rightarrow> t \<Rightarrow> bool" where "eqb_spec x y = eqb x y"
lemma eqb_spec_valid: "eqb_spec x y = eqb x y \<and> (eqb_spec x y \<longleftrightarrow> eq x y)"
  by (simp add: eqb_spec_def eqb_eq)
lemma eqb_neq: "\<not> eqb x y \<longleftrightarrow> \<not> eq x y" by (simp add: eqb_eq)
lemma eqb_refl: "eqb x x" by (simp add: eqb_def)
lemma eqb_sym: "eqb x y = eqb y x" by (auto simp: eqb_def)
definition eq_dec :: "t \<Rightarrow> t \<Rightarrow> bool" where "eq_dec x y = eqb x y"
lemma eq_dec_valid: "eq_dec x y \<longleftrightarrow> eq x y" by (simp add: eq_dec_def eqb_eq)
end

end
