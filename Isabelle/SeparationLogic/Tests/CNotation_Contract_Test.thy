theory CNotation_Contract_Test imports "SimpleC_SL.CNotation" begin

text \<open>Six source proof gaps plus fourteen retained source axioms.
  Public congruence laws retain Proper, including equality arguments.
  This budget test expands them explicitly; no excluded inverse occurs here.\<close>

definition source_cnotation_laws where
  "source_cnotation_laws ss su se sa ev ptr rv lv \<longleftrightarrow>
   (let size = c_size_parameters_Internal.sizeof_front_end_type_of_ptr_size ss su se sa ptr in
    (\<forall>x. rv x x) \<and> (\<forall>x. lv x x) \<and>
    (\<forall>x y. rv x y \<longrightarrow> rv y x) \<and>
    (\<forall>x y. lv x y \<longrightarrow> lv y x) \<and>
    (\<forall>x y z. rv x y \<longrightarrow> rv y z \<longrightarrow> rv x z) \<and>
    (\<forall>x y z. lv x y \<longrightarrow> lv y z \<longrightarrow> lv x z) \<and>
    (\<forall>x y s t. rv x y \<longrightarrow> s=t \<longrightarrow> lv (LE_arrow_field x s) (LE_arrow_field y t)) \<and>
    (\<forall>x y i j. lv x y \<longrightarrow> i=j \<longrightarrow> lv (LE_array_subst x i) (LE_array_subst y j)) \<and>
    (\<forall>x y s t. lv x y \<longrightarrow> s=t \<longrightarrow> lv (LE_dot_field x s) (LE_dot_field y t)) \<and>
    (\<forall>x y i j. rv x y \<longrightarrow> i=j \<longrightarrow> rv (RE_add_pi x i) (RE_add_pi y j)) \<and>
    (\<forall>x y i j. rv x y \<longrightarrow> i=j \<longrightarrow> rv (RE_sub_pi x i) (RE_sub_pi y j)) \<and>
    (\<forall>x y. lv x y \<longrightarrow> rv (RE_addr_of x) (RE_addr_of y)) \<and>
    (\<forall>x y. rv x y \<longrightarrow> ev x = ev y) \<and>
    (\<forall>x t. rv (RE_const (ev x) t) x) \<and>
    (\<forall>x i t. rv (RE_const (ev (RE_addr_of x) + i*size t) t) (RE_addr_of (LE_array_subst x i))) \<and>
    (\<forall>x i t. rv (RE_const (ev (RE_addr_of x) + size t*i) t) (RE_addr_of (LE_array_subst x i))) \<and>
    (\<forall>p i t. rv (RE_const (p+i*size t) t) (RE_add_pi (RE_const p t) i)) \<and>
    (\<forall>p i t. rv (RE_const (p+size t*i) t) (RE_add_pi (RE_const p t) i)) \<and>
    (\<forall>x s. rv (RE_addr_of (LE_dot_field x s)) (RE_addr_of (LE_arrow_field (RE_addr_of x) s))) \<and>
    (\<forall>s. ev (RE_addr_of (LE_var s)) \<noteq> 0))"

lemma source_cnotation_law_budget:
  "c_notation_source_contract_Internal ss su se sa ev ptr rv lv \<longleftrightarrow>
    source_cnotation_laws ss su se sa ev ptr rv lv"
  unfolding c_notation_source_contract_Internal_def c_notation_source_contract_Internal_axioms_def
    c_layout_Internal_def source_cnotation_laws_def Let_def c_layout_operations_Internal.sizeof_front_end_type_def
    Proper_def respectful_def
  by (simp only: conj_assoc all_simps)

end
