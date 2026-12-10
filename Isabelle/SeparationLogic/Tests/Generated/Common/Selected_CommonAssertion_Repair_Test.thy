theory Selected_CommonAssertion_Repair_Test imports "SimpleC_SL.CommonAssertion" begin

context simple_c_separation_logic
begin
lemma dup_error_source_parameter: "dup_data_at_error x = coq_prop False"
  by (rule dup_data_at_error_def)
lemma dup_error_source_proposition: "dup_data_at_error_prop"
  by (simp add: dup_data_at_error_prop_def)
lemma invalid_polymorphic: "Invalid_store x (v::'a) = coq_prop False"
  by (rule Invalid_store_def)
lemma bytes_empty: "store_bytes x 0 [] = emp" by simp
lemma bytes_step:
  "store_bytes x (Suc n) (b#bs) = sepcon (mstore x b) (store_bytes (x+1) n bs)"
  by simp
lemma bytes_bad_empty: "store_bytes x (Suc n) [] = coq_prop False" by simp
lemma bytes_bad_zero: "store_bytes x 0 (b#bs) = coq_prop False" by simp
end

context SimpleC_Store_Operations
begin
lemma operations_need_no_storage_laws:
  "dup_data_at_error_prop \<and> Invalid_store x (v::'a) = coq_prop False"
  by (simp add: dup_data_at_error_prop_def Invalid_store_def)
end

context DerivedPredSig
begin
lemma merged_storage_has_length:
  "m \<in> store_16byte x v \<Longrightarrow>
    \<exists>bs. vector_wf 16 bs \<and> merge_n_bytes 16 bs v \<and> m \<in> store_bytes x 16 bs"
  unfolding store_16byte_def exp_def andp_def coq_prop_def by blast
lemma wrong_value_tag_rejected:
  "\<not> qcp_front_end_value_wf ty v \<Longrightarrow> typed_poly_store ty x v = coq_prop False"
  by (cases ty; cases v; simp add: typed_poly_store_def)
lemma bool_value_range:
  "m \<in> store_bool x v \<Longrightarrow> v=0 \<or> v=1"
  unfolding store_bool_def andp_def coq_prop_def by blast
lemma source_two_byte_body:
  "store_2byte x v = exp (\<lambda>z1. exp (\<lambda>z2.
    andp (coq_prop (merge_short z1 z2 v))
      (sepcon (store_byte x z1) (store_byte (x+1) z2))))"
  by (rule store_2byte_def)
end

ML \<open>
  val _ = List.app (fn th => if Thm.nprems_of th = 0 then ()
    else error "operation equation acquired a law premise")
    [@{thm SimpleC_Store_Operations.store_bool_def},
     @{thm DerivedPred_Operations.store_2byte_def},
     @{thm DerivedPred_Operations.store_16byte_def},
     @{thm DerivedPred_Operations.typed_poly_store_def}];
  val [source_theory] = filter (fn t =>
    Long_Name.base_name (Context.theory_long_name t) = "CommonAssertion")
    (Context.ancestors_of @{theory});
  val source_owner = Context.theory_long_name source_theory;
  fun owned space name = #theory_long_name (Name_Space.the_entry space name) = source_owner;
  val {const_space,...} = Consts.dest (Sign.consts_of @{theory});
  val forbidden = filter (fn name => owned const_space name andalso
    member (op =) ["norm_asrt","dependent_asrt"] (Long_Name.base_name name))
    (Name_Space.get_names const_space);
  val _ = if null forbidden then () else error ("removed constant: " ^ commas forbidden);
  val type_space = Type.type_space (Sign.tsig_of @{theory});
  val forbidden_types = filter (fn name => owned type_space name andalso
    Long_Name.base_name name = "all_list") (Name_Space.get_names type_space);
  val _ = if null forbidden_types then () else error ("removed type: " ^ commas forbidden_types);
  val own = filter (fn ((name,_),_) => String.isPrefix "Selected_CommonAssertion_Repair_Test." name)
    (Global_Theory.all_thms_of @{theory} false);
  val _ = if null ((Thm_Deps.all_oracles o map (Thm.transfer @{theory})) (map #2 own)) then () else error "repair oracle";
\<close>
end
