theory StoreAux
  imports "./CommonAssertion"
begin

text \<open>Rocq mirror: SeparationLogic/StoreAux.v.\<close>

locale StoreLib_Operations_Internal = DerivedPred_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned
  join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes
  endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  for arch_ptr_size :: nat and arch_ptr_align :: int and arch_addr_max_unsigned :: int
    and join :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"
    and is_unit :: "'m \<Rightarrow> bool"
    and mstore :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"
    and mstore_noninit :: "addr \<Rightarrow> 'm Model_L"
    and endian_bytes_eqm :: "nat \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> bool"
    and endian_n_bytes_to_Z :: "nat \<Rightarrow> int list \<Rightarrow> int"
    and endian_Z_to_n_bytes :: "int \<Rightarrow> nat \<Rightarrow> int list"
    and endian_merge_n_bytes :: "nat \<Rightarrow> int list \<Rightarrow> int \<Rightarrow> bool"
    and endian_merge_short :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool"
    and endian_merge_int :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool"
    and endian_merge_int64 :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow>
      int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool"

locale StoreLibSig_Internal = DerivedPredSig_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned
  join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes
  endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr
  rvalue_expr_equiv lvalue_expr_equiv
  + StoreLib_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned
  join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes
  endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  for arch_ptr_size :: nat and arch_ptr_align :: int and arch_addr_max_unsigned :: int
    and join :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"
    and is_unit :: "'m \<Rightarrow> bool"
    and mstore :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"
    and mstore_noninit :: "addr \<Rightarrow> 'm Model_L"
    and endian_bytes_eqm :: "nat \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> bool"
    and endian_n_bytes_to_Z :: "nat \<Rightarrow> int list \<Rightarrow> int"
    and endian_Z_to_n_bytes :: "int \<Rightarrow> nat \<Rightarrow> int list"
    and endian_merge_n_bytes :: "nat \<Rightarrow> int list \<Rightarrow> int \<Rightarrow> bool"
    and endian_merge_short :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool"
    and endian_merge_int :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool"
    and endian_merge_int64 :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow>
      int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool"
    and sizeof_struct_type :: "string \<Rightarrow> int"
    and sizeof_union_type :: "string \<Rightarrow> int"
    and sizeof_enum_type :: "string \<Rightarrow> int"
    and sizeof_alias_type :: "string \<Rightarrow> int"
    and eval_addr_expr :: "rvalue_expr \<Rightarrow> addr"
    and rvalue_expr_equiv :: "rvalue_expr \<Rightarrow> rvalue_expr \<Rightarrow> bool"
    and lvalue_expr_equiv :: "lvalue_expr \<Rightarrow> lvalue_expr \<Rightarrow> bool"

context StoreLibSig_Internal
begin

no_notation derivable1 (infix "|--" 70)
no_notation logic_equiv (infix "--||--" 70)
notation derivable1 (infix "|--" 40)
notation logic_equiv (infix "--||--" 39)

lemma store_byte_eqm:
  "Byte.eqm v v' \<Longrightarrow> store_byte p v |-- store_byte p v'"
  using mstore_eqm unfolding store_byte_def derivable1_def by blast

lemma eqm_iff_mod_eq:
  "Byte.eqm x y \<longleftrightarrow> x mod 256 = y mod 256"
  by (simp add: Byte_eqm_mod Byte.modulus_def)

lemma byte_eqm_unsigned_last_8:
  "Byte.eqm x (unsigned_last_nbits x 8)"
  by (rule Byte_cast_correct)

lemma byte_eqm_signed_last_8:
  "Byte.eqm x (signed_last_nbits x 8)"
  by (rule UByte_cast_correct)

end

context StoreLib_Operations_Internal
begin

definition store_n_bytes :: "addr \<Rightarrow> nat \<Rightarrow> int list \<Rightarrow> 'm Model_L" where
  "store_n_bytes x n bs = store_bytes x n bs"



abbreviation store_n_bytes_Z :: "addr \<Rightarrow> nat \<Rightarrow> int \<Rightarrow> 'm Model_L" where
  "store_n_bytes_Z \<equiv> store_bytes_Z"

lemma store_n_bytes_Z_def:
  "store_n_bytes_Z x n v =
    exp (\<lambda>bs :: int list.
      \<lceil>vector_wf n bs \<and> merge_n_bytes n bs v\<rceil>\<^sub>p && store_n_bytes x n bs)"
  by (simp only: store_bytes_Z_def store_n_bytes_def)



definition store_n_bytes_noninit :: "addr \<Rightarrow> nat \<Rightarrow> int list \<Rightarrow> 'm Model_L" where
  "store_n_bytes_noninit x n bs =
    (if vector_wf n bs then store_bytes_noninit x n else (\<lceil>False\<rceil>\<^sub>p))"

end

context StoreLibSig_Internal
begin

lemma storeaux_merge_wf:
  "merge_n_bytes n bs v \<Longrightarrow> vector_wf n bs"
  unfolding merge_n_bytes_def by (rule endian.merge_n_bytes_wf)

lemma store_byte_equiv_store_n_bytes_Z:
  "store_byte a v --||-- store_n_bytes_Z a 1 v"
proof (unfold logic_equiv_def, rule conjI)
  have merge: "merge_n_bytes 1 [v] v"
    using merge_byte_equiv_merge_n_bytes[of v v]
    by (simp add: Byte.eqm_refl)
  have payload: "store_byte a v |-- store_n_bytes a 1 [v]"
    using derivable1_sepcon_emp_r[of "store_byte a v"]
    by (simp add: store_n_bytes_def store_byte_def)
  have wf: "vector_wf 1 [v]" by (simp add: vector_wf_def)
  show "store_byte a v |-- store_n_bytes_Z a 1 v"
    using merge payload wf
    unfolding store_n_bytes_Z_def derivable1_def exp_def andp_def coq_prop_def
    by blast
next
  show "store_n_bytes_Z a 1 v |-- store_byte a v"
  proof (unfold derivable1_def, intro allI impI)
    fix w
    assume source: "w \<in> store_n_bytes_Z a 1 v"
    obtain bs where guard: "merge_n_bytes 1 bs v"
      and payload: "w \<in> store_n_bytes a 1 bs"
      using source unfolding store_n_bytes_Z_def exp_def andp_def coq_prop_def
      by blast
    from guard have length: "length bs = 1"
      using storeaux_merge_wf unfolding vector_wf_def by simp
    then obtain b where bs: "bs=[b]" by (cases bs; auto)
    from guard bs have eqm: "Byte.eqm b v"
      using merge_byte_equiv_merge_n_bytes by blast
    have eliminate_emp: "store_n_bytes a 1 [b] |-- store_byte a b"
      using derivable1_sepcon_emp_l[of "store_byte a b"]
      by (simp add: store_n_bytes_def store_byte_def)
    have convert: "store_byte a b |-- store_byte a v"
      by (rule store_byte_eqm[OF eqm])
    have result: "store_n_bytes a 1 [b] |-- store_byte a v"
      by (rule derivable1_trans[OF eliminate_emp convert])
    show "w \<in> store_byte a v"
      using result payload unfolding bs derivable1_def by blast
  qed
qed

lemma storeaux_sep_emp: "(P \<star>\<^sub>p emp) = P"
  using logic_equiv_sepcon_emp[of P]
  unfolding logic_equiv_def derivable1_def by blast

lemma storeaux_2byte_vector_equation:
  "store_2byte p v = exp (\<lambda>bs. (\<lceil>(merge_n_bytes 2 bs v)\<rceil>\<^sub>p) && store_bytes p (length bs) bs)"
proof (rule set_eqI, rule iffI)
  fix m
  assume "m \<in> store_2byte p v"
  then obtain b1 b2 where merge: "merge_short b1 b2 v" and chain: "m \<in> ((store_byte p b1) \<star>\<^sub>p (store_byte (p+1) b2))"
    unfolding store_2byte_def exp_def andp_def coq_prop_def by blast
  have sequence: "store_bytes p 2 [b1,b2] = ((store_byte p b1) \<star>\<^sub>p (store_byte (p+1) b2))"
    by (simp add: numeral_eq_Suc store_byte_def storeaux_sep_emp add.commute)
  have length: "length [b1,b2] = 2" by simp
  show "m \<in> exp (\<lambda>bs. (\<lceil>(merge_n_bytes 2 bs v)\<rceil>\<^sub>p) && store_bytes p (length bs) bs)"
    unfolding exp_def andp_def coq_prop_def
    apply (simp only: mem_Collect_eq)
    apply (rule exI[of _ "[b1,b2]"])
    using merge chain by (simp only: length sequence; blast intro: merge_short_equiv_merge_n_bytes[THEN iffD1])
next
  fix m
  assume "m \<in> exp (\<lambda>bs. (\<lceil>(merge_n_bytes 2 bs v)\<rceil>\<^sub>p) && store_bytes p (length bs) bs)"
  then obtain bs where merged: "merge_n_bytes 2 bs v" and bytes: "m \<in> store_bytes p (length bs) bs"
    unfolding exp_def andp_def coq_prop_def by blast
  have len: "length bs=2" using storeaux_merge_wf[OF merged] by (simp add: vector_wf_def)
  then obtain b1 b2 where shape: "bs=[b1,b2]" by (auto simp: numeral_eq_Suc length_Suc_conv)
  have length: "length [b1,b2]=2" by simp
  have sequence: "store_bytes p 2 [b1,b2] = ((store_byte p b1) \<star>\<^sub>p (store_byte (p+1) b2))"
    by (simp add: numeral_eq_Suc store_byte_def storeaux_sep_emp add.commute)
  have chain: "m \<in> ((store_byte p b1) \<star>\<^sub>p (store_byte (p+1) b2))" using bytes by (simp only: shape length sequence)
  show "m \<in> store_2byte p v"
    using merged shape chain merge_short_equiv_merge_n_bytes
    unfolding store_2byte_def exp_def andp_def coq_prop_def by blast
qed

lemma store_2byte_equiv_store_n_bytes_Z:
  "store_2byte x v --||-- store_n_bytes_Z x 2 v"
  unfolding storeaux_2byte_vector_equation store_n_bytes_Z_def store_n_bytes_def
    logic_equiv_def derivable1_def exp_def andp_def coq_prop_def
  using storeaux_merge_wf by (auto simp: vector_wf_def)

lemma storeaux_bytes4_to_chain:
  "store_bytes p 4 [z1,z2,z3,z4] |--
    store_byte p z1 \<star>\<^sub>p
      (store_byte (p+1) z2 \<star>\<^sub>p
        (store_byte (p+2) z3 \<star>\<^sub>p store_byte (p+3) z4))"
proof -
  have a2: "p + 1 + 1 = p + 2" by simp
  have a3: "p + 1 + 1 + 1 = p + 3" by simp
  have a3': "p + 2 + 1 = p + 3" by simp
  show ?thesis
    apply (simp add: numeral_eq_Suc store_byte_def a2 a3 a3')
    by (rule derivable1_sepcon_mono[OF derivable1_refl
          derivable1_sepcon_mono[OF derivable1_refl
            derivable1_sepcon_mono[OF derivable1_refl
              derivable1_sepcon_emp_l]]])
qed

lemma storeaux_chain_to_bytes4:
  "store_byte p z1 \<star>\<^sub>p
      (store_byte (p+1) z2 \<star>\<^sub>p
        (store_byte (p+2) z3 \<star>\<^sub>p store_byte (p+3) z4)) |--
    store_bytes p 4 [z1,z2,z3,z4]"
proof -
  have a2: "p + 1 + 1 = p + 2" by simp
  have a3: "p + 1 + 1 + 1 = p + 3" by simp
  have a3': "p + 2 + 1 = p + 3" by simp
  show ?thesis
    apply (simp add: numeral_eq_Suc store_byte_def a2 a3 a3')
    by (rule derivable1_sepcon_mono[OF derivable1_refl
          derivable1_sepcon_mono[OF derivable1_refl
            derivable1_sepcon_mono[OF derivable1_refl
              derivable1_sepcon_emp_r]]])
qed

lemma storeaux_4byte_vector_equation:
  "store_4byte p v = exp (\<lambda>bs. (\<lceil>(merge_n_bytes 4 bs v)\<rceil>\<^sub>p) &&
    store_bytes p (length bs) bs)"
proof (rule set_eqI, rule iffI)
  fix m
  assume stored: "m \<in> store_4byte p v"
  then obtain a b c d where merge: "merge_int a b c d v"
    and chain: "m \<in> store_byte p a \<star>\<^sub>p (store_byte (p+1) b \<star>\<^sub>p
      (store_byte (p+2) c \<star>\<^sub>p store_byte (p+3) d))"
    unfolding store_4byte_def exp_def andp_def coq_prop_def by blast
  have bytes: "m \<in> store_bytes p 4 [a,b,c,d]"
    using storeaux_chain_to_bytes4 chain unfolding derivable1_def by blast
  have list_length: "length [a,b,c,d] = 4" by simp
  show "m \<in> exp (\<lambda>bs. (\<lceil>(merge_n_bytes 4 bs v)\<rceil>\<^sub>p) && store_bytes p (length bs) bs)"
    unfolding exp_def andp_def coq_prop_def
    apply (simp only: mem_Collect_eq)
    apply (rule exI[of _ "[a,b,c,d]"])
    using merge bytes by (simp only: list_length; blast intro: merge_int_equiv_merge_n_bytes[THEN iffD1])
next
  fix m
  assume "m \<in> exp (\<lambda>bs. (\<lceil>(merge_n_bytes 4 bs v)\<rceil>\<^sub>p) && store_bytes p (length bs) bs)"
  then obtain bs where merged: "merge_n_bytes 4 bs v" and bytes: "m \<in> store_bytes p (length bs) bs"
    unfolding exp_def andp_def coq_prop_def by blast
  have len: "length bs=4" using storeaux_merge_wf[OF merged] by (simp add: vector_wf_def)
  then obtain a b c d where shape: "bs=[a,b,c,d]"
    by (auto simp: numeral_eq_Suc length_Suc_conv)
  have list_length: "length [a,b,c,d]=4" by simp
  have bytes4: "m \<in> store_bytes p 4 [a,b,c,d]"
    using bytes by (simp only: shape list_length)
  have chain: "m \<in> store_byte p a \<star>\<^sub>p (store_byte (p+1) b \<star>\<^sub>p
      (store_byte (p+2) c \<star>\<^sub>p store_byte (p+3) d))"
    using bytes4 storeaux_bytes4_to_chain[of p a b c d]
    unfolding derivable1_def by blast
  show "m \<in> store_4byte p v"
    using merged shape chain merge_int_equiv_merge_n_bytes
    unfolding store_4byte_def exp_def andp_def coq_prop_def by blast
qed

lemma store_4byte_equiv_store_n_bytes_Z:
  "store_4byte x v --||-- store_n_bytes_Z x 4 v"
  unfolding storeaux_4byte_vector_equation store_n_bytes_Z_def store_n_bytes_def
    logic_equiv_def derivable1_def exp_def andp_def coq_prop_def
  using storeaux_merge_wf by (auto simp: vector_wf_def)

lemma storeaux_8byte_vector_equation:
  "store_8byte p v = exp (\<lambda>bs. (\<lceil>(merge_n_bytes 8 bs v)\<rceil>\<^sub>p) && store_bytes p (length bs) bs)"
proof (rule set_eqI, rule iffI)
  fix m
  assume "m \<in> store_8byte p v"
  then obtain b1 b2 b3 b4 b5 b6 b7 b8 where merge: "merge_int64 b1 b2 b3 b4 b5 b6 b7 b8 v" and chain: "m \<in> ((store_byte p b1) \<star>\<^sub>p ((store_byte (p+1) b2) \<star>\<^sub>p ((store_byte (p+2) b3) \<star>\<^sub>p ((store_byte (p+3) b4) \<star>\<^sub>p ((store_byte (p+4) b5) \<star>\<^sub>p ((store_byte (p+5) b6) \<star>\<^sub>p ((store_byte (p+6) b7) \<star>\<^sub>p (store_byte (p+7) b8))))))))"
    unfolding store_8byte_def exp_def andp_def coq_prop_def by blast
  have sequence: "store_bytes p 8 [b1,b2,b3,b4,b5,b6,b7,b8] = ((store_byte p b1) \<star>\<^sub>p ((store_byte (p+1) b2) \<star>\<^sub>p ((store_byte (p+2) b3) \<star>\<^sub>p ((store_byte (p+3) b4) \<star>\<^sub>p ((store_byte (p+4) b5) \<star>\<^sub>p ((store_byte (p+5) b6) \<star>\<^sub>p ((store_byte (p+6) b7) \<star>\<^sub>p (store_byte (p+7) b8))))))))"
    by (simp add: numeral_eq_Suc store_byte_def storeaux_sep_emp add.commute)
  have length: "length [b1,b2,b3,b4,b5,b6,b7,b8] = 8" by simp
  show "m \<in> exp (\<lambda>bs. (\<lceil>(merge_n_bytes 8 bs v)\<rceil>\<^sub>p) && store_bytes p (length bs) bs)"
    unfolding exp_def andp_def coq_prop_def
    apply (simp only: mem_Collect_eq)
    apply (rule exI[of _ "[b1,b2,b3,b4,b5,b6,b7,b8]"])
    using merge chain by (simp only: length sequence; blast intro: merge_int64_equiv_merge_n_bytes[THEN iffD1])
next
  fix m
  assume "m \<in> exp (\<lambda>bs. (\<lceil>(merge_n_bytes 8 bs v)\<rceil>\<^sub>p) && store_bytes p (length bs) bs)"
  then obtain bs where merged: "merge_n_bytes 8 bs v" and bytes: "m \<in> store_bytes p (length bs) bs"
    unfolding exp_def andp_def coq_prop_def by blast
  have len: "length bs=8" using storeaux_merge_wf[OF merged] by (simp add: vector_wf_def)
  then obtain b1 b2 b3 b4 b5 b6 b7 b8 where shape: "bs=[b1,b2,b3,b4,b5,b6,b7,b8]" by (auto simp: numeral_eq_Suc length_Suc_conv)
  have length: "length [b1,b2,b3,b4,b5,b6,b7,b8]=8" by simp
  have sequence: "store_bytes p 8 [b1,b2,b3,b4,b5,b6,b7,b8] = ((store_byte p b1) \<star>\<^sub>p ((store_byte (p+1) b2) \<star>\<^sub>p ((store_byte (p+2) b3) \<star>\<^sub>p ((store_byte (p+3) b4) \<star>\<^sub>p ((store_byte (p+4) b5) \<star>\<^sub>p ((store_byte (p+5) b6) \<star>\<^sub>p ((store_byte (p+6) b7) \<star>\<^sub>p (store_byte (p+7) b8))))))))"
    by (simp add: numeral_eq_Suc store_byte_def storeaux_sep_emp add.commute)
  have chain: "m \<in> ((store_byte p b1) \<star>\<^sub>p ((store_byte (p+1) b2) \<star>\<^sub>p ((store_byte (p+2) b3) \<star>\<^sub>p ((store_byte (p+3) b4) \<star>\<^sub>p ((store_byte (p+4) b5) \<star>\<^sub>p ((store_byte (p+5) b6) \<star>\<^sub>p ((store_byte (p+6) b7) \<star>\<^sub>p (store_byte (p+7) b8))))))))" using bytes by (simp only: shape length sequence)
  show "m \<in> store_8byte p v"
    using merged shape chain merge_int64_equiv_merge_n_bytes
    unfolding store_8byte_def exp_def andp_def coq_prop_def by blast
qed

lemma store_8byte_equiv_store_n_bytes_Z:
  "store_8byte x v --||-- store_n_bytes_Z x 8 v"
  unfolding storeaux_8byte_vector_equation store_n_bytes_Z_def store_n_bytes_def
    logic_equiv_def derivable1_def exp_def andp_def coq_prop_def
  using storeaux_merge_wf by (auto simp: vector_wf_def)

lemma storeaux_length4: "length [a,b,c,d] = 4" by simp

lemma store_bytes_Z_4_equation:
  "store_bytes_Z x 4 v = store_4byte x v"
  using store_4byte_equiv_store_n_bytes_Z
  unfolding logic_equiv_def derivable1_def by (auto intro: set_eqI)

lemma store_bytes_Z_8_equation:
  "store_bytes_Z x 8 v = store_8byte x v"
  using store_8byte_equiv_store_n_bytes_Z
  unfolding logic_equiv_def derivable1_def by (auto intro: set_eqI)

definition storeaux_store_char4 :: "addr \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow>
  'm Model_L" where
  "storeaux_store_char4 p z1 z2 z3 z4 =
    store_char p z1 \<star>\<^sub>p
      (store_char (p+1) z2 \<star>\<^sub>p
        (store_char (p+2) z3 \<star>\<^sub>p store_char (p+3) z4))"

definition storeaux_store_int_char_rhs :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L" where
  "storeaux_store_int_char_rhs p v =
    exp (\<lambda>z1. exp (\<lambda>z2. exp (\<lambda>z3. exp (\<lambda>z4.
      \<lceil>merge_int z1 z2 z3 z4 v\<rceil>\<^sub>p &&
      (\<lceil>Int.min_signed \<le> v \<and> v \<le> Int.max_signed\<rceil>\<^sub>p &&
      (\<lceil>aligned_4 p\<rceil>\<^sub>p && storeaux_store_char4 p z1 z2 z3 z4))))))"

lemma storeaux_valid_int_to_chars:
  assumes "isvalidptr_int p"
  shows "aligned_4 p \<and> isvalidptr_char p \<and>
    isvalidptr_char (p+1) \<and>
    isvalidptr_char (p+2) \<and>
    isvalidptr_char (p+3)"
  using assms unfolding isvalidptr_int_def addr_max_unsigned_def ptr_size_def ptr_align_def isvalidptr_char_def addr_max_unsigned_def ptr_size_def ptr_align_def by linarith

lemma storeaux_chars_to_valid_int:
  assumes "aligned_4 p"
    "isvalidptr_char p"
    "isvalidptr_char (p+1)"
    "isvalidptr_char (p+2)"
    "isvalidptr_char (p+3)"
  shows "isvalidptr_int p"
  using assms unfolding isvalidptr_int_def addr_max_unsigned_def ptr_size_def ptr_align_def isvalidptr_char_def addr_max_unsigned_def ptr_size_def ptr_align_def by linarith

lemma storeaux_byte_eqm_signed_repr:
  "Byte.eqm z (Byte.signed (Byte.repr z))"
  by (rule Byte.eqm_signed_repr)

lemma storeaux_merge_int_signed_repr:
  assumes "merge_int z1 z2 z3 z4 v"
  shows "merge_int (Byte.signed (Byte.repr z1))
    (Byte.signed (Byte.repr z2)) (Byte.signed (Byte.repr z3))
    (Byte.signed (Byte.repr z4)) v"
  by (rule merge_int_eqm[OF storeaux_byte_eqm_signed_repr[of z1]
        storeaux_byte_eqm_signed_repr[of z2]
        storeaux_byte_eqm_signed_repr[of z3]
        storeaux_byte_eqm_signed_repr[of z4] assms])

lemma storeaux_merge_int_equiv_merge_n_bytes:
  "merge_int x1 x2 x3 x4 y \<longleftrightarrow>
    merge_n_bytes 4 [x1,x2,x3,x4] y"
  by (rule merge_int_equiv_merge_n_bytes)

lemma storeaux_byte_to_signed_char:
  assumes valid: "isvalidptr_char p"
  shows "store_byte p z |-- store_char p (Byte.signed (Byte.repr z))"
proof -
  have converted:
    "store_byte p z |-- store_byte p (Byte.signed (Byte.repr z))"
    using mstore_eqm[OF storeaux_byte_eqm_signed_repr]
    unfolding store_byte_def derivable1_def by blast
  have range:
    "-128 \<le> Byte.signed (Byte.repr z) \<and>
     Byte.signed (Byte.repr z) \<le> 127"
    using Byte.signed_range[of "Byte.repr z"]
    by (simp add: Byte.min_signed_def Byte.max_signed_def
        Byte.half_modulus_def Byte.modulus_def)
  show ?thesis
    using converted valid range
    unfolding store_char_def derivable1_def andp_def coq_prop_def
    by (auto simp: Byte.min_signed_def Byte.max_signed_def Byte.half_modulus_def Byte.modulus_def)
qed

lemma storeaux_bytes4_to_signed_chars:
  assumes valid: "isvalidptr_int p"
  shows "store_byte p z1 \<star>\<^sub>p
      (store_byte (p+1) z2 \<star>\<^sub>p
        (store_byte (p+2) z3 \<star>\<^sub>p store_byte (p+3) z4)) |--
    storeaux_store_char4 p (Byte.signed (Byte.repr z1))
      (Byte.signed (Byte.repr z2)) (Byte.signed (Byte.repr z3))
      (Byte.signed (Byte.repr z4))"
proof -
  note addresses = storeaux_valid_int_to_chars[OF valid]
  have h1: "store_byte p z1 |-- store_char p (Byte.signed (Byte.repr z1))"
    by (rule storeaux_byte_to_signed_char; use addresses in blast)
  have h2: "store_byte (p+1) z2 |--
      store_char (p+1) (Byte.signed (Byte.repr z2))"
    by (rule storeaux_byte_to_signed_char; use addresses in blast)
  have h3: "store_byte (p+2) z3 |--
      store_char (p+2) (Byte.signed (Byte.repr z3))"
    by (rule storeaux_byte_to_signed_char; use addresses in blast)
  have h4: "store_byte (p+3) z4 |--
      store_char (p+3) (Byte.signed (Byte.repr z4))"
    by (rule storeaux_byte_to_signed_char; use addresses in blast)
  show ?thesis unfolding storeaux_store_char4_def
    by (rule derivable1_sepcon_mono[OF h1
          derivable1_sepcon_mono[OF h2
            derivable1_sepcon_mono[OF h3 h4]]])
qed

lemma storeaux_char_to_byte:
  "store_char p z |-- store_byte p z"
  unfolding store_char_def by (rule derivable1_andp_elim2)

lemma storeaux_chars4_to_bytes:
  "storeaux_store_char4 p z1 z2 z3 z4 |--
    store_byte p z1 \<star>\<^sub>p
      (store_byte (p+1) z2 \<star>\<^sub>p
        (store_byte (p+2) z3 \<star>\<^sub>p store_byte (p+3) z4))"
  unfolding storeaux_store_char4_def
  by (rule derivable1_sepcon_mono[OF storeaux_char_to_byte
        derivable1_sepcon_mono[OF storeaux_char_to_byte
          derivable1_sepcon_mono[OF storeaux_char_to_byte
            storeaux_char_to_byte]]])

lemma storeaux_chars4_valid:
  "storeaux_store_char4 p z1 z2 z3 z4 |--
    \<lceil>isvalidptr_char p \<and>
      isvalidptr_char (p+1) \<and>
      isvalidptr_char (p+2) \<and>
      isvalidptr_char (p+3)\<rceil>\<^sub>p"
  unfolding storeaux_store_char4_def store_char_def derivable1_def sepcon_def
    andp_def coq_prop_def by blast

lemma store_int_store_char:
  "store_int p v --||-- storeaux_store_int_char_rhs p v"
proof (unfold logic_equiv_def, intro conjI)
  show "store_int p v |-- storeaux_store_int_char_rhs p v"
  proof (unfold derivable1_def, intro allI impI)
    fix w
    assume source: "w \<in> store_int p v"
    have valid: "isvalidptr_int p"
      and range: "Int.min_signed \<le> v \<and> v \<le> Int.max_signed"
      and stored: "w \<in> store_4byte p v"
      using source unfolding store_int_def andp_def coq_prop_def by blast+
    obtain bs where merged: "merge_n_bytes 4 bs v"
      and bytes: "w \<in> store_bytes p (length bs) bs"
      using stored unfolding storeaux_4byte_vector_equation
        exp_def andp_def coq_prop_def by blast
    have len: "length bs = 4"
      using storeaux_merge_wf[OF merged] unfolding vector_wf_def by simp
    obtain z1 bs1 where b1: "bs=z1#bs1" using len by (cases bs; auto)
    have len1: "length bs1=3" using len b1 by simp
    obtain z2 bs2 where b2: "bs1=z2#bs2" using len1 by (cases bs1; auto)
    have len2: "length bs2=2" using len1 b2 by simp
    obtain z3 bs3 where b3: "bs2=z3#bs3" using len2 by (cases bs2; auto)
    have len3: "length bs3=1" using len2 b3 by simp
    obtain z4 bs4 where b4: "bs3=z4#bs4" using len3 by (cases bs3; auto)
    have "bs4=[]" using len3 b4 by (cases bs4; auto)
    with b1 b2 b3 b4 have shape: "bs=[z1,z2,z3,z4]" by simp
    have merge4: "merge_int z1 z2 z3 z4 v"
      using merged shape storeaux_merge_int_equiv_merge_n_bytes by blast
    let ?s1 = "Byte.signed (Byte.repr z1)"
    let ?s2 = "Byte.signed (Byte.repr z2)"
    let ?s3 = "Byte.signed (Byte.repr z3)"
    let ?s4 = "Byte.signed (Byte.repr z4)"
    have merge_signed: "merge_int ?s1 ?s2 ?s3 ?s4 v"
      by (rule storeaux_merge_int_signed_repr[OF merge4])
    have byte_chain: "w \<in> store_byte p z1 \<star>\<^sub>p
        (store_byte (p+1) z2 \<star>\<^sub>p
          (store_byte (p+2) z3 \<star>\<^sub>p store_byte (p+3) z4))"
      using storeaux_bytes4_to_chain bytes shape len unfolding derivable1_def by metis
    have char_chain: "w \<in> storeaux_store_char4 p ?s1 ?s2 ?s3 ?s4"
      using storeaux_bytes4_to_signed_chars[OF valid] byte_chain
      unfolding derivable1_def by blast
    have align: "aligned_4 p" using storeaux_valid_int_to_chars[OF valid] by blast
    show "w \<in> storeaux_store_int_char_rhs p v"
      unfolding storeaux_store_int_char_rhs_def exp_def andp_def coq_prop_def
      apply (simp only: mem_Collect_eq)
      apply (rule exI[of _ ?s1], rule exI[of _ ?s2],
          rule exI[of _ ?s3], rule exI[of _ ?s4])
      using merge_signed range align char_chain by blast
  qed
next
  show "storeaux_store_int_char_rhs p v |-- store_int p v"
  proof (unfold derivable1_def, intro allI impI)
    fix w
    assume source: "w \<in> storeaux_store_int_char_rhs p v"
    obtain z1 z2 z3 z4 where merge4: "merge_int z1 z2 z3 z4 v"
      and range: "Int.min_signed \<le> v \<and> v \<le> Int.max_signed"
      and align: "aligned_4 p"
      and chars: "w \<in> storeaux_store_char4 p z1 z2 z3 z4"
      using source unfolding storeaux_store_int_char_rhs_def exp_def andp_def
        coq_prop_def by blast
    have valid_chars:
      "isvalidptr_char p \<and>
       isvalidptr_char (p+1) \<and>
       isvalidptr_char (p+2) \<and>
       isvalidptr_char (p+3)"
      using storeaux_chars4_valid chars unfolding derivable1_def coq_prop_def by blast
    have valid: "isvalidptr_int p"
      using storeaux_chars_to_valid_int[of p] align valid_chars by blast
    have byte_chain: "w \<in> store_byte p z1 \<star>\<^sub>p
        (store_byte (p+1) z2 \<star>\<^sub>p
          (store_byte (p+2) z3 \<star>\<^sub>p store_byte (p+3) z4))"
      using storeaux_chars4_to_bytes chars unfolding derivable1_def by blast
    have bytes: "w \<in> store_bytes p 4 [z1,z2,z3,z4]"
      using storeaux_chain_to_bytes4 byte_chain unfolding derivable1_def by blast
    have stored: "w \<in> store_4byte p v"
      unfolding storeaux_4byte_vector_equation exp_def andp_def coq_prop_def
      apply (simp only: mem_Collect_eq)
      apply (rule exI[of _ "[z1,z2,z3,z4]"])
      using merge4 bytes storeaux_merge_int_equiv_merge_n_bytes
      by (simp only: storeaux_length4; blast)
    show "w \<in> store_int p v"
      using valid range stored unfolding store_int_def andp_def coq_prop_def by blast
  qed
qed

definition storeaux_undef_char4 :: "addr \<Rightarrow> 'm Model_L" where
  "storeaux_undef_char4 p =
    undef_store_char p \<star>\<^sub>p
      (undef_store_char (p+1) \<star>\<^sub>p
        (undef_store_char (p+2) \<star>\<^sub>p undef_store_char (p+3)))"

definition storeaux_noninit4 :: "addr \<Rightarrow> 'm Model_L" where
  "storeaux_noninit4 p =
    store_byte_noninit p \<star>\<^sub>p
      (store_byte_noninit (p+1) \<star>\<^sub>p
        (store_byte_noninit (p+2) \<star>\<^sub>p store_byte_noninit (p+3)))"

lemma storeaux_store4_noninit_to_chain:
  "store_4byte_noninit p |-- storeaux_noninit4 p"
  unfolding store_4byte_noninit_def storeaux_noninit4_def by (rule derivable1_refl)

lemma storeaux_chain_to_store4_noninit:
  "storeaux_noninit4 p |-- store_4byte_noninit p"
  unfolding store_4byte_noninit_def storeaux_noninit4_def by (rule derivable1_refl)

lemma storeaux_noninit_to_undef_char:
  assumes "isvalidptr_char p"
  shows "store_byte_noninit p |-- undef_store_char p"
  using assms unfolding undef_store_char_def undef_store_uchar_def derivable1_def andp_def
    coq_prop_def by blast

lemma storeaux_noninit4_to_undef_chars:
  assumes valid: "isvalidptr_int p"
  shows "storeaux_noninit4 p |-- storeaux_undef_char4 p"
proof -
  note addresses = storeaux_valid_int_to_chars[OF valid]
  have h1: "store_byte_noninit p |-- undef_store_char p"
    by (rule storeaux_noninit_to_undef_char; use addresses in blast)
  have h2: "store_byte_noninit (p+1) |-- undef_store_char (p+1)"
    by (rule storeaux_noninit_to_undef_char; use addresses in blast)
  have h3: "store_byte_noninit (p+2) |-- undef_store_char (p+2)"
    by (rule storeaux_noninit_to_undef_char; use addresses in blast)
  have h4: "store_byte_noninit (p+3) |-- undef_store_char (p+3)"
    by (rule storeaux_noninit_to_undef_char; use addresses in blast)
  show ?thesis unfolding storeaux_noninit4_def storeaux_undef_char4_def
    by (rule derivable1_sepcon_mono[OF h1
          derivable1_sepcon_mono[OF h2
            derivable1_sepcon_mono[OF h3 h4]]])
qed

lemma storeaux_undef_char_to_noninit:
  "undef_store_char p |-- store_byte_noninit p"
  unfolding undef_store_char_def undef_store_uchar_def by (rule derivable1_andp_elim2)

lemma storeaux_undef_chars_to_noninit4:
  "storeaux_undef_char4 p |-- storeaux_noninit4 p"
  unfolding storeaux_undef_char4_def storeaux_noninit4_def
  by (rule derivable1_sepcon_mono[OF storeaux_undef_char_to_noninit
        derivable1_sepcon_mono[OF storeaux_undef_char_to_noninit
          derivable1_sepcon_mono[OF storeaux_undef_char_to_noninit
            storeaux_undef_char_to_noninit]]])

lemma storeaux_undef_chars4_valid:
  "storeaux_undef_char4 p |--
    \<lceil>isvalidptr_char p \<and>
      isvalidptr_char (p+1) \<and>
      isvalidptr_char (p+2) \<and>
      isvalidptr_char (p+3)\<rceil>\<^sub>p"
  unfolding storeaux_undef_char4_def undef_store_char_def undef_store_uchar_def derivable1_def
    sepcon_def andp_def coq_prop_def by blast

lemma undef_store_uint_undef_store_char:
  "undef_store_uint p --||--
    \<lceil>aligned_4 p\<rceil>\<^sub>p && storeaux_undef_char4 p"
proof (unfold logic_equiv_def, intro conjI)
  show "undef_store_uint p |--
      \<lceil>aligned_4 p\<rceil>\<^sub>p && storeaux_undef_char4 p"
  proof (unfold derivable1_def, intro allI impI)
    fix w
    assume source: "w \<in> undef_store_uint p"
    have valid: "isvalidptr_int p"
      and bytes: "w \<in> store_4byte_noninit p"
      using source unfolding undef_store_uint_def andp_def coq_prop_def by blast+
    have chain: "w \<in> storeaux_noninit4 p"
      using storeaux_store4_noninit_to_chain bytes unfolding derivable1_def by blast
    have chars: "w \<in> storeaux_undef_char4 p"
      using storeaux_noninit4_to_undef_chars[OF valid] chain
      unfolding derivable1_def by blast
    have align: "aligned_4 p" using storeaux_valid_int_to_chars[OF valid] by blast
    show "w \<in> \<lceil>aligned_4 p\<rceil>\<^sub>p && storeaux_undef_char4 p"
      using align chars unfolding andp_def coq_prop_def by blast
  qed
next
  show "\<lceil>aligned_4 p\<rceil>\<^sub>p && storeaux_undef_char4 p |--
      undef_store_uint p"
  proof (unfold derivable1_def, intro allI impI)
    fix w
    assume source:
      "w \<in> \<lceil>aligned_4 p\<rceil>\<^sub>p && storeaux_undef_char4 p"
    have align: "aligned_4 p" and chars: "w \<in> storeaux_undef_char4 p"
      using source unfolding andp_def coq_prop_def by blast+
    have valid_chars:
      "isvalidptr_char p \<and>
       isvalidptr_char (p+1) \<and>
       isvalidptr_char (p+2) \<and>
       isvalidptr_char (p+3)"
      using storeaux_undef_chars4_valid chars unfolding derivable1_def coq_prop_def by blast
    have valid: "isvalidptr_int p"
      using storeaux_chars_to_valid_int[of p] align valid_chars by blast
    have chain: "w \<in> storeaux_noninit4 p"
      using storeaux_undef_chars_to_noninit4 chars unfolding derivable1_def by blast
    have bytes: "w \<in> store_4byte_noninit p"
      using storeaux_chain_to_store4_noninit chain unfolding derivable1_def by blast
    show "w \<in> undef_store_uint p"
      using valid bytes unfolding undef_store_uint_def andp_def coq_prop_def by blast
  qed
qed

lemma undef_store_int_undef_store_char:
  "undef_store_int p --||--
    \<lceil>aligned_4 p\<rceil>\<^sub>p && storeaux_undef_char4 p"
  using undef_store_uint_undef_store_char
  by (simp add: undef_store_uint_def undef_store_int_def undef_store_uint_def)

definition storeaux_store_uint_char_rhs :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L" where
  "storeaux_store_uint_char_rhs p v =
    exp (\<lambda>z1. exp (\<lambda>z2. exp (\<lambda>z3. exp (\<lambda>z4.
      \<lceil>merge_int z1 z2 z3 z4 v\<rceil>\<^sub>p &&
      (\<lceil>0 \<le> v \<and> v \<le> Int.max_unsigned\<rceil>\<^sub>p &&
      (\<lceil>aligned_4 p\<rceil>\<^sub>p && storeaux_store_char4 p z1 z2 z3 z4))))))"

lemma store_uint_store_char:
  "store_uint p v --||-- storeaux_store_uint_char_rhs p v"
proof (unfold logic_equiv_def, intro conjI)
  show "store_uint p v |-- storeaux_store_uint_char_rhs p v"
  proof (unfold derivable1_def, intro allI impI)
    fix w
    assume source: "w \<in> store_uint p v"
    have valid: "isvalidptr_int p"
      and range: "0 \<le> v \<and> v \<le> Int.max_unsigned"
      and stored: "w \<in> store_4byte p v"
      using source unfolding store_uint_def andp_def coq_prop_def by blast+
    obtain bs where merged: "merge_n_bytes 4 bs v"
      and bytes: "w \<in> store_bytes p (length bs) bs"
      using stored unfolding storeaux_4byte_vector_equation
        exp_def andp_def coq_prop_def by blast
    have len: "length bs = 4"
      using storeaux_merge_wf[OF merged] unfolding vector_wf_def by simp
    obtain z1 bs1 where b1: "bs=z1#bs1" using len by (cases bs; auto)
    have len1: "length bs1=3" using len b1 by simp
    obtain z2 bs2 where b2: "bs1=z2#bs2" using len1 by (cases bs1; auto)
    have len2: "length bs2=2" using len1 b2 by simp
    obtain z3 bs3 where b3: "bs2=z3#bs3" using len2 by (cases bs2; auto)
    have len3: "length bs3=1" using len2 b3 by simp
    obtain z4 bs4 where b4: "bs3=z4#bs4" using len3 by (cases bs3; auto)
    have "bs4=[]" using len3 b4 by (cases bs4; auto)
    with b1 b2 b3 b4 have shape: "bs=[z1,z2,z3,z4]" by simp
    have merge4: "merge_int z1 z2 z3 z4 v"
      using merged shape storeaux_merge_int_equiv_merge_n_bytes by blast
    let ?s1 = "Byte.signed (Byte.repr z1)"
    let ?s2 = "Byte.signed (Byte.repr z2)"
    let ?s3 = "Byte.signed (Byte.repr z3)"
    let ?s4 = "Byte.signed (Byte.repr z4)"
    have merge_signed: "merge_int ?s1 ?s2 ?s3 ?s4 v"
      by (rule storeaux_merge_int_signed_repr[OF merge4])
    have byte_chain: "w \<in> store_byte p z1 \<star>\<^sub>p
        (store_byte (p+1) z2 \<star>\<^sub>p
          (store_byte (p+2) z3 \<star>\<^sub>p store_byte (p+3) z4))"
      using storeaux_bytes4_to_chain bytes shape len unfolding derivable1_def by metis
    have char_chain: "w \<in> storeaux_store_char4 p ?s1 ?s2 ?s3 ?s4"
      using storeaux_bytes4_to_signed_chars[OF valid] byte_chain
      unfolding derivable1_def by blast
    have align: "aligned_4 p" using storeaux_valid_int_to_chars[OF valid] by blast
    show "w \<in> storeaux_store_uint_char_rhs p v"
      unfolding storeaux_store_uint_char_rhs_def exp_def andp_def coq_prop_def
      apply (simp only: mem_Collect_eq)
      apply (rule exI[of _ ?s1], rule exI[of _ ?s2],
          rule exI[of _ ?s3], rule exI[of _ ?s4])
      using merge_signed range align char_chain by blast
  qed
next
  show "storeaux_store_uint_char_rhs p v |-- store_uint p v"
  proof (unfold derivable1_def, intro allI impI)
    fix w
    assume source: "w \<in> storeaux_store_uint_char_rhs p v"
    obtain z1 z2 z3 z4 where merge4: "merge_int z1 z2 z3 z4 v"
      and range: "0 \<le> v \<and> v \<le> Int.max_unsigned"
      and align: "aligned_4 p"
      and chars: "w \<in> storeaux_store_char4 p z1 z2 z3 z4"
      using source unfolding storeaux_store_uint_char_rhs_def exp_def andp_def
        coq_prop_def by blast
    have valid_chars:
      "isvalidptr_char p \<and>
       isvalidptr_char (p+1) \<and>
       isvalidptr_char (p+2) \<and>
       isvalidptr_char (p+3)"
      using storeaux_chars4_valid chars unfolding derivable1_def coq_prop_def by blast
    have valid: "isvalidptr_int p"
      using storeaux_chars_to_valid_int[of p] align valid_chars by blast
    have byte_chain: "w \<in> store_byte p z1 \<star>\<^sub>p
        (store_byte (p+1) z2 \<star>\<^sub>p
          (store_byte (p+2) z3 \<star>\<^sub>p store_byte (p+3) z4))"
      using storeaux_chars4_to_bytes chars unfolding derivable1_def by blast
    have bytes: "w \<in> store_bytes p 4 [z1,z2,z3,z4]"
      using storeaux_chain_to_bytes4 byte_chain unfolding derivable1_def by blast
    have stored: "w \<in> store_4byte p v"
      unfolding storeaux_4byte_vector_equation exp_def andp_def coq_prop_def
      apply (simp only: mem_Collect_eq)
      apply (rule exI[of _ "[z1,z2,z3,z4]"])
      using merge4 bytes storeaux_merge_int_equiv_merge_n_bytes
      by (simp only: storeaux_length4; blast)
    show "w \<in> store_uint p v"
      using valid range stored unfolding store_uint_def andp_def coq_prop_def by blast
  qed
qed

definition storeaux_store_char8 :: "addr \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow>
  int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> 'm Model_L" where
  "storeaux_store_char8 p z1 z2 z3 z4 z5 z6 z7 z8 =
    store_char p z1 \<star>\<^sub>p (store_char (p+1) z2 \<star>\<^sub>p
    (store_char (p+2) z3 \<star>\<^sub>p (store_char (p+3) z4 \<star>\<^sub>p
    (store_char (p+4) z5 \<star>\<^sub>p (store_char (p+5) z6 \<star>\<^sub>p
    (store_char (p+6) z7 \<star>\<^sub>p store_char (p+7) z8))))))"

definition storeaux_signed_char8_repr :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L" where
  "storeaux_signed_char8_repr p v =
    exp (\<lambda>z1. exp (\<lambda>z2. exp (\<lambda>z3. exp (\<lambda>z4.
    exp (\<lambda>z5. exp (\<lambda>z6. exp (\<lambda>z7. exp (\<lambda>z8.
      \<lceil>merge_int64 z1 z2 z3 z4 z5 z6 z7 z8 v\<rceil>\<^sub>p &&
        storeaux_store_char8 p z1 z2 z3 z4 z5 z6 z7 z8))))))))"

definition storeaux_store_int64_char_rhs :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L" where
  "storeaux_store_int64_char_rhs p v =
    exp (\<lambda>z1. exp (\<lambda>z2. exp (\<lambda>z3. exp (\<lambda>z4.
    exp (\<lambda>z5. exp (\<lambda>z6. exp (\<lambda>z7. exp (\<lambda>z8.
      \<lceil>merge_int64 z1 z2 z3 z4 z5 z6 z7 z8 v\<rceil>\<^sub>p &&
      (\<lceil>Int64.min_signed \<le> v \<and> v \<le> Int64.max_signed\<rceil>\<^sub>p &&
      (\<lceil>aligned_4 p\<rceil>\<^sub>p &&
        storeaux_store_char8 p z1 z2 z3 z4 z5 z6 z7 z8))))))))))"

lemma storeaux_length8_shape:
  assumes "length bs = 8"
  obtains b1 b2 b3 b4 b5 b6 b7 b8 where
    "bs = [b1,b2,b3,b4,b5,b6,b7,b8]"
proof -
  obtain b1 bs1 where e1: "bs = b1 # bs1" using assms by (cases bs; auto)
  obtain b2 bs2 where e2: "bs1 = b2 # bs2" using assms e1 by (cases bs1; auto)
  obtain b3 bs3 where e3: "bs2 = b3 # bs3" using assms e1 e2 by (cases bs2; auto)
  obtain b4 bs4 where e4: "bs3 = b4 # bs4" using assms e1 e2 e3 by (cases bs3; auto)
  obtain b5 bs5 where e5: "bs4 = b5 # bs5" using assms e1 e2 e3 e4 by (cases bs4; auto)
  obtain b6 bs6 where e6: "bs5 = b6 # bs6" using assms e1 e2 e3 e4 e5 by (cases bs5; auto)
  obtain b7 bs7 where e7: "bs6 = b7 # bs7" using assms e1 e2 e3 e4 e5 e6 by (cases bs6; auto)
  obtain b8 bs8 where e8: "bs7 = b8 # bs8" using assms e1 e2 e3 e4 e5 e6 e7 by (cases bs7; auto)
  have "bs8 = []" using assms e1 e2 e3 e4 e5 e6 e7 e8 by (cases bs8; auto)
  with e1 e2 e3 e4 e5 e6 e7 e8 show thesis by (intro that; simp)
qed

definition storeaux_store_byte8 :: "addr \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow>
  int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> 'm Model_L" where
  "storeaux_store_byte8 p z1 z2 z3 z4 z5 z6 z7 z8 =
    store_byte p z1 \<star>\<^sub>p (store_byte (p+1) z2 \<star>\<^sub>p
    (store_byte (p+2) z3 \<star>\<^sub>p (store_byte (p+3) z4 \<star>\<^sub>p
    (store_byte (p+4) z5 \<star>\<^sub>p (store_byte (p+5) z6 \<star>\<^sub>p
    (store_byte (p+6) z7 \<star>\<^sub>p store_byte (p+7) z8))))))"

lemma storeaux_length8: "length [a,b,c,d,e,f,g,h] = 8" by simp

lemma storeaux_store_bytes_split:
  "store_bytes x (length (xs @ ys)) (xs @ ys) |--
   store_bytes x (length xs) xs \<star>\<^sub>p store_bytes (x + int (length xs)) (length ys) ys"
proof (induction xs arbitrary: x)
  case Nil
  have add_emp: "store_bytes x (length ys) ys |-- store_bytes x (length ys) ys \<star>\<^sub>p emp"
    by (rule derivable1_sepcon_emp_r)
  have commute: "store_bytes x (length ys) ys \<star>\<^sub>p emp |-- emp \<star>\<^sub>p store_bytes x (length ys) ys"
    by (rule derivable1_sepcon_comm)
  show ?case using derivable1_trans[OF add_emp commute] by simp
next
  case (Cons z zs)
  have tail:
    "store_bytes (x+1) (length (zs @ ys)) (zs @ ys) |--
     store_bytes (x+1) (length zs) zs \<star>\<^sub>p
       store_bytes ((x+1) + int (length zs)) (length ys) ys"
    by (rule Cons.IH)
  have lifted:
    "mstore x z \<star>\<^sub>p store_bytes (x+1) (length (zs @ ys)) (zs @ ys) |--
     mstore x z \<star>\<^sub>p
       (store_bytes (x+1) (length zs) zs \<star>\<^sub>p
         store_bytes ((x+1) + int (length zs)) (length ys) ys)"
    by (rule derivable1_sepcon_mono[OF derivable1_refl tail])
  have associated:
    "mstore x z \<star>\<^sub>p
       (store_bytes (x+1) (length zs) zs \<star>\<^sub>p
         store_bytes ((x+1) + int (length zs)) (length ys) ys) |--
     (mstore x z \<star>\<^sub>p store_bytes (x+1) (length zs) zs) \<star>\<^sub>p
       store_bytes ((x+1) + int (length zs)) (length ys) ys"
    by (rule derivable1_sepcon_assoc1)
  note result = derivable1_trans[OF lifted associated]
  show ?case using result by (simp add: algebra_simps)
qed

lemma storeaux_sepcon_append4:
  "(P1 \<star>\<^sub>p (P2 \<star>\<^sub>p (P3 \<star>\<^sub>p P4))) \<star>\<^sub>p R |--
   P1 \<star>\<^sub>p (P2 \<star>\<^sub>p (P3 \<star>\<^sub>p (P4 \<star>\<^sub>p R)))"
proof -
  have s1:
    "(P1 \<star>\<^sub>p (P2 \<star>\<^sub>p (P3 \<star>\<^sub>p P4))) \<star>\<^sub>p R |--
     P1 \<star>\<^sub>p ((P2 \<star>\<^sub>p (P3 \<star>\<^sub>p P4)) \<star>\<^sub>p R)"
    by (rule isabelle_sepcon_assoc_left_to_right)
  have s2:
    "(P2 \<star>\<^sub>p (P3 \<star>\<^sub>p P4)) \<star>\<^sub>p R |--
     P2 \<star>\<^sub>p ((P3 \<star>\<^sub>p P4) \<star>\<^sub>p R)"
    by (rule isabelle_sepcon_assoc_left_to_right)
  have s3:
    "(P3 \<star>\<^sub>p P4) \<star>\<^sub>p R |-- P3 \<star>\<^sub>p (P4 \<star>\<^sub>p R)"
    by (rule isabelle_sepcon_assoc_left_to_right)
  show ?thesis
    by (rule derivable1_trans[OF s1],
        rule derivable1_sepcon_mono[OF derivable1_refl],
        rule derivable1_trans[OF s2],
        rule derivable1_sepcon_mono[OF derivable1_refl],
        rule derivable1_trans[OF s3],
        rule derivable1_refl)
qed

lemma storeaux_store_bytes8_to_chain:
  "store_bytes p 8 [z1,z2,z3,z4,z5,z6,z7,z8] |--
   storeaux_store_byte8 p z1 z2 z3 z4 z5 z6 z7 z8"
proof -
  have split:
    "store_bytes p 8 [z1,z2,z3,z4,z5,z6,z7,z8] |--
     store_bytes p 4 [z1,z2,z3,z4] \<star>\<^sub>p
       store_bytes (p+4) 4 [z5,z6,z7,z8]"
    using storeaux_store_bytes_split[of p "[z1,z2,z3,z4]" "[z5,z6,z7,z8]"] by (simp only: append.simps storeaux_length4 storeaux_length8 of_nat_numeral)
  have groups:
    "store_bytes p 4 [z1,z2,z3,z4] \<star>\<^sub>p
       store_bytes (p+4) 4 [z5,z6,z7,z8] |--
     (store_byte p z1 \<star>\<^sub>p
       (store_byte (p+1) z2 \<star>\<^sub>p
        (store_byte (p+2) z3 \<star>\<^sub>p store_byte (p+3) z4))) \<star>\<^sub>p
     (store_byte (p+4) z5 \<star>\<^sub>p
       (store_byte (p+5) z6 \<star>\<^sub>p
        (store_byte (p+6) z7 \<star>\<^sub>p store_byte (p+7) z8)))"
    using derivable1_sepcon_mono[OF storeaux_bytes4_to_chain[of p z1 z2 z3 z4]
      storeaux_bytes4_to_chain[of "p+4" z5 z6 z7 z8]]
    by (simp add: algebra_simps)
  show ?thesis
    unfolding storeaux_store_byte8_def
    by (rule derivable1_trans[OF split],
        rule derivable1_trans[OF groups storeaux_sepcon_append4])
qed

lemma storeaux_merge_int64_signed_repr:
  assumes "merge_int64 z1 z2 z3 z4 z5 z6 z7 z8 v"
  shows "merge_int64 (Byte.signed (Byte.repr z1))
    (Byte.signed (Byte.repr z2)) (Byte.signed (Byte.repr z3))
    (Byte.signed (Byte.repr z4)) (Byte.signed (Byte.repr z5))
    (Byte.signed (Byte.repr z6)) (Byte.signed (Byte.repr z7))
    (Byte.signed (Byte.repr z8)) v"
  by (rule merge_int64_eqm[OF storeaux_byte_eqm_signed_repr[of z1]
        storeaux_byte_eqm_signed_repr[of z2] storeaux_byte_eqm_signed_repr[of z3]
        storeaux_byte_eqm_signed_repr[of z4] storeaux_byte_eqm_signed_repr[of z5]
        storeaux_byte_eqm_signed_repr[of z6] storeaux_byte_eqm_signed_repr[of z7]
        storeaux_byte_eqm_signed_repr[of z8] assms])

lemma storeaux_isvalidptr_int64_two_ints:
  "isvalidptr_int64 x \<Longrightarrow>
   isvalidptr_int x \<and>
   isvalidptr_int (x+4)"
  unfolding isvalidptr_int64_def addr_max_unsigned_def ptr_size_def ptr_align_def isvalidptr_int_def addr_max_unsigned_def ptr_size_def ptr_align_def aligned_4_def
  by (auto simp: mod_add_left_eq; linarith)

lemma storeaux_sepcon_unappend4:
  "P1 \<star>\<^sub>p (P2 \<star>\<^sub>p (P3 \<star>\<^sub>p (P4 \<star>\<^sub>p R))) |--
   (P1 \<star>\<^sub>p (P2 \<star>\<^sub>p (P3 \<star>\<^sub>p P4))) \<star>\<^sub>p R"
proof -
  have s3: "P3 \<star>\<^sub>p (P4 \<star>\<^sub>p R) |-- (P3 \<star>\<^sub>p P4) \<star>\<^sub>p R"
    by (rule derivable1_sepcon_assoc1)
  have s2:
    "P2 \<star>\<^sub>p ((P3 \<star>\<^sub>p P4) \<star>\<^sub>p R) |--
     (P2 \<star>\<^sub>p (P3 \<star>\<^sub>p P4)) \<star>\<^sub>p R"
    by (rule derivable1_sepcon_assoc1)
  have s1:
    "P1 \<star>\<^sub>p ((P2 \<star>\<^sub>p (P3 \<star>\<^sub>p P4)) \<star>\<^sub>p R) |--
     (P1 \<star>\<^sub>p (P2 \<star>\<^sub>p (P3 \<star>\<^sub>p P4))) \<star>\<^sub>p R"
    by (rule derivable1_sepcon_assoc1)
  have t3:
    "P1 \<star>\<^sub>p (P2 \<star>\<^sub>p (P3 \<star>\<^sub>p (P4 \<star>\<^sub>p R))) |--
     P1 \<star>\<^sub>p (P2 \<star>\<^sub>p ((P3 \<star>\<^sub>p P4) \<star>\<^sub>p R))"
    by (rule derivable1_sepcon_mono[OF derivable1_refl
          derivable1_sepcon_mono[OF derivable1_refl s3]])
  have t2:
    "P1 \<star>\<^sub>p (P2 \<star>\<^sub>p ((P3 \<star>\<^sub>p P4) \<star>\<^sub>p R)) |--
     P1 \<star>\<^sub>p ((P2 \<star>\<^sub>p (P3 \<star>\<^sub>p P4)) \<star>\<^sub>p R)"
    by (rule derivable1_sepcon_mono[OF derivable1_refl s2])
  show ?thesis
    by (rule derivable1_trans[OF t3],
        rule derivable1_trans[OF t2 s1])
qed

lemma storeaux_bytes8_to_signed_chars:
  assumes valid64: "isvalidptr_int64 p"
  shows "storeaux_store_byte8 p z1 z2 z3 z4 z5 z6 z7 z8 |--
    storeaux_store_char8 p (Byte.signed (Byte.repr z1))
      (Byte.signed (Byte.repr z2)) (Byte.signed (Byte.repr z3))
      (Byte.signed (Byte.repr z4)) (Byte.signed (Byte.repr z5))
      (Byte.signed (Byte.repr z6)) (Byte.signed (Byte.repr z7))
      (Byte.signed (Byte.repr z8))"
proof -
  note valid_words = storeaux_isvalidptr_int64_two_ints[OF valid64]
  have groups:
    "storeaux_store_byte8 p z1 z2 z3 z4 z5 z6 z7 z8 |--
     (store_byte p z1 \<star>\<^sub>p (store_byte (p+1) z2 \<star>\<^sub>p
       (store_byte (p+2) z3 \<star>\<^sub>p store_byte (p+3) z4))) \<star>\<^sub>p
     (store_byte (p+4) z5 \<star>\<^sub>p (store_byte (p+5) z6 \<star>\<^sub>p
       (store_byte (p+6) z7 \<star>\<^sub>p store_byte (p+7) z8)))"
    unfolding storeaux_store_byte8_def by (rule storeaux_sepcon_unappend4)
  have left:
    "store_byte p z1 \<star>\<^sub>p (store_byte (p+1) z2 \<star>\<^sub>p
       (store_byte (p+2) z3 \<star>\<^sub>p store_byte (p+3) z4)) |--
     storeaux_store_char4 p (Byte.signed (Byte.repr z1))
       (Byte.signed (Byte.repr z2)) (Byte.signed (Byte.repr z3))
       (Byte.signed (Byte.repr z4))"
    by (rule storeaux_bytes4_to_signed_chars[OF valid_words[THEN conjunct1]])
  have right0:
    "store_byte (p+4) z5 \<star>\<^sub>p (store_byte ((p+4)+1) z6 \<star>\<^sub>p
       (store_byte ((p+4)+2) z7 \<star>\<^sub>p store_byte ((p+4)+3) z8)) |--
     storeaux_store_char4 (p+4) (Byte.signed (Byte.repr z5))
       (Byte.signed (Byte.repr z6)) (Byte.signed (Byte.repr z7))
       (Byte.signed (Byte.repr z8))"
    by (rule storeaux_bytes4_to_signed_chars[OF valid_words[THEN conjunct2]])
  have right:
    "store_byte (p+4) z5 \<star>\<^sub>p (store_byte (p+5) z6 \<star>\<^sub>p
       (store_byte (p+6) z7 \<star>\<^sub>p store_byte (p+7) z8)) |--
     storeaux_store_char4 (p+4) (Byte.signed (Byte.repr z5))
       (Byte.signed (Byte.repr z6)) (Byte.signed (Byte.repr z7))
       (Byte.signed (Byte.repr z8))"
    using right0 by (simp add: algebra_simps)
  have converted:
    "(store_byte p z1 \<star>\<^sub>p (store_byte (p+1) z2 \<star>\<^sub>p
       (store_byte (p+2) z3 \<star>\<^sub>p store_byte (p+3) z4))) \<star>\<^sub>p
     (store_byte (p+4) z5 \<star>\<^sub>p (store_byte (p+5) z6 \<star>\<^sub>p
       (store_byte (p+6) z7 \<star>\<^sub>p store_byte (p+7) z8))) |--
     storeaux_store_char4 p (Byte.signed (Byte.repr z1))
       (Byte.signed (Byte.repr z2)) (Byte.signed (Byte.repr z3))
       (Byte.signed (Byte.repr z4)) \<star>\<^sub>p
     storeaux_store_char4 (p+4) (Byte.signed (Byte.repr z5))
       (Byte.signed (Byte.repr z6)) (Byte.signed (Byte.repr z7))
       (Byte.signed (Byte.repr z8))"
    by (rule derivable1_sepcon_mono[OF left right])
  have append:
    "storeaux_store_char4 p (Byte.signed (Byte.repr z1))
       (Byte.signed (Byte.repr z2)) (Byte.signed (Byte.repr z3))
       (Byte.signed (Byte.repr z4)) \<star>\<^sub>p
     storeaux_store_char4 (p+4) (Byte.signed (Byte.repr z5))
       (Byte.signed (Byte.repr z6)) (Byte.signed (Byte.repr z7))
       (Byte.signed (Byte.repr z8)) |--
     storeaux_store_char8 p (Byte.signed (Byte.repr z1))
       (Byte.signed (Byte.repr z2)) (Byte.signed (Byte.repr z3))
       (Byte.signed (Byte.repr z4)) (Byte.signed (Byte.repr z5))
       (Byte.signed (Byte.repr z6)) (Byte.signed (Byte.repr z7))
       (Byte.signed (Byte.repr z8))"
    unfolding storeaux_store_char4_def storeaux_store_char8_def
    using storeaux_sepcon_append4 by (simp add: algebra_simps)
  show ?thesis by (rule derivable1_trans[OF groups],
      rule derivable1_trans[OF converted append])
qed

lemma storeaux_store8_to_signed_char_repr:
  assumes valid64: "isvalidptr_int64 p"
  shows "store_8byte p v |-- storeaux_signed_char8_repr p v"
proof (unfold derivable1_def, intro allI impI)
  fix w
  assume stored: "w \<in> store_8byte p v"
  obtain bs where merged8: "merge_n_bytes 8 bs v"
    and bytes: "w \<in> store_bytes p (length bs) bs"
    using stored unfolding storeaux_8byte_vector_equation exp_def
      andp_def coq_prop_def by blast
  have len: "length bs=8"
    using storeaux_merge_wf[OF merged8] unfolding vector_wf_def by simp
  obtain z1 z2 z3 z4 z5 z6 z7 z8 where
    shape: "bs=[z1,z2,z3,z4,z5,z6,z7,z8]"
    by (rule storeaux_length8_shape[OF len])
  have merge8: "merge_int64 z1 z2 z3 z4 z5 z6 z7 z8 v"
    using merged8 shape merge_int64_equiv_merge_n_bytes by blast
  let ?s1 = "Byte.signed (Byte.repr z1)"
  let ?s2 = "Byte.signed (Byte.repr z2)"
  let ?s3 = "Byte.signed (Byte.repr z3)"
  let ?s4 = "Byte.signed (Byte.repr z4)"
  let ?s5 = "Byte.signed (Byte.repr z5)"
  let ?s6 = "Byte.signed (Byte.repr z6)"
  let ?s7 = "Byte.signed (Byte.repr z7)"
  let ?s8 = "Byte.signed (Byte.repr z8)"
  have merge_signed: "merge_int64 ?s1 ?s2 ?s3 ?s4 ?s5 ?s6 ?s7 ?s8 v"
    by (rule storeaux_merge_int64_signed_repr[OF merge8])
  have raw: "w \<in> storeaux_store_byte8 p z1 z2 z3 z4 z5 z6 z7 z8"
    using storeaux_store_bytes8_to_chain bytes shape len unfolding derivable1_def by metis
  have chars: "w \<in> storeaux_store_char8 p ?s1 ?s2 ?s3 ?s4 ?s5 ?s6 ?s7 ?s8"
    using storeaux_bytes8_to_signed_chars[OF valid64] raw
    unfolding derivable1_def by blast
  show "w \<in> storeaux_signed_char8_repr p v"
    unfolding storeaux_signed_char8_repr_def exp_def andp_def coq_prop_def
    apply (simp only: mem_Collect_eq)
    apply (rule exI[of _ ?s1], rule exI[of _ ?s2],
      rule exI[of _ ?s3], rule exI[of _ ?s4],
      rule exI[of _ ?s5], rule exI[of _ ?s6],
      rule exI[of _ ?s7], rule exI[of _ ?s8])
    using merge_signed chars by blast
qed

lemma storeaux_emp_left:
  "(emp \<star>\<^sub>p P) --||-- P"
  by (rule logic_equiv_trans[OF logic_equiv_sepcon_comm logic_equiv_sepcon_emp])

lemma storeaux_store_bytes_merge:
  "store_bytes x (length xs) xs \<star>\<^sub>p store_bytes (x + int (length xs)) (length ys) ys |--
   store_bytes x (length (xs @ ys)) (xs @ ys)"
proof (induction xs arbitrary: x)
  case Nil
  show ?case
    using storeaux_emp_left[of "store_bytes x (length ys) ys"]
    unfolding logic_equiv_def by simp
next
  case (Cons z zs)
  have associated:
    "(mstore x z \<star>\<^sub>p store_bytes (x+1) (length zs) zs) \<star>\<^sub>p
       store_bytes (x + int (length (z#zs))) (length ys) ys |--
     mstore x z \<star>\<^sub>p
       (store_bytes (x+1) (length zs) zs \<star>\<^sub>p
         store_bytes ((x+1) + int (length zs)) (length ys) ys)"
    using isabelle_sepcon_assoc_left_to_right by (simp add: algebra_simps)
  have lifted:
    "mstore x z \<star>\<^sub>p
       (store_bytes (x+1) (length zs) zs \<star>\<^sub>p
         store_bytes ((x+1) + int (length zs)) (length ys) ys) |--
     mstore x z \<star>\<^sub>p store_bytes (x+1) (length (zs @ ys)) (zs @ ys)"
    by (rule derivable1_sepcon_mono[OF derivable1_refl Cons.IH])
  show ?case
    using derivable1_trans[OF associated lifted] by simp
qed

lemma storeaux_chain8_to_store_bytes:
  "storeaux_store_byte8 p z1 z2 z3 z4 z5 z6 z7 z8 |--
   store_bytes p 8 [z1,z2,z3,z4,z5,z6,z7,z8]"
proof -
  have groups:
    "storeaux_store_byte8 p z1 z2 z3 z4 z5 z6 z7 z8 |--
     (store_byte p z1 \<star>\<^sub>p
       (store_byte (p+1) z2 \<star>\<^sub>p
        (store_byte (p+2) z3 \<star>\<^sub>p store_byte (p+3) z4))) \<star>\<^sub>p
     (store_byte (p+4) z5 \<star>\<^sub>p
       (store_byte (p+5) z6 \<star>\<^sub>p
        (store_byte (p+6) z7 \<star>\<^sub>p store_byte (p+7) z8)))"
    unfolding storeaux_store_byte8_def by (rule storeaux_sepcon_unappend4)
  have bytes:
    "(store_byte p z1 \<star>\<^sub>p
       (store_byte (p+1) z2 \<star>\<^sub>p
        (store_byte (p+2) z3 \<star>\<^sub>p store_byte (p+3) z4))) \<star>\<^sub>p
     (store_byte (p+4) z5 \<star>\<^sub>p
       (store_byte (p+5) z6 \<star>\<^sub>p
        (store_byte (p+6) z7 \<star>\<^sub>p store_byte (p+7) z8))) |--
     store_bytes p 4 [z1,z2,z3,z4] \<star>\<^sub>p
       store_bytes (p+4) 4 [z5,z6,z7,z8]"
    using derivable1_sepcon_mono[OF storeaux_chain_to_bytes4[of p z1 z2 z3 z4]
      storeaux_chain_to_bytes4[of "p+4" z5 z6 z7 z8]]
    by (simp add: algebra_simps)
  have merge:
    "store_bytes p 4 [z1,z2,z3,z4] \<star>\<^sub>p
       store_bytes (p+4) 4 [z5,z6,z7,z8] |--
     store_bytes p 8 [z1,z2,z3,z4,z5,z6,z7,z8]"
    using storeaux_store_bytes_merge[of p "[z1,z2,z3,z4]" "[z5,z6,z7,z8]"] by (simp only: append.simps storeaux_length4 storeaux_length8 of_nat_numeral)
  show ?thesis by (rule derivable1_trans[OF groups],
      rule derivable1_trans[OF bytes merge])
qed

lemma storeaux_signed_chars8_to_bytes:
  "storeaux_store_char8 p z1 z2 z3 z4 z5 z6 z7 z8 |--
    storeaux_store_byte8 p z1 z2 z3 z4 z5 z6 z7 z8"
proof -
  have groups:
    "storeaux_store_char8 p z1 z2 z3 z4 z5 z6 z7 z8 |--
     storeaux_store_char4 p z1 z2 z3 z4 \<star>\<^sub>p
       storeaux_store_char4 (p+4) z5 z6 z7 z8"
    unfolding storeaux_store_char8_def storeaux_store_char4_def
    using storeaux_sepcon_unappend4 by (simp add: algebra_simps)
  have left:
    "storeaux_store_char4 p z1 z2 z3 z4 |--
     store_byte p z1 \<star>\<^sub>p (store_byte (p+1) z2 \<star>\<^sub>p
       (store_byte (p+2) z3 \<star>\<^sub>p store_byte (p+3) z4))"
    by (rule storeaux_chars4_to_bytes)
  have right0:
    "storeaux_store_char4 (p+4) z5 z6 z7 z8 |--
     store_byte (p+4) z5 \<star>\<^sub>p (store_byte ((p+4)+1) z6 \<star>\<^sub>p
       (store_byte ((p+4)+2) z7 \<star>\<^sub>p store_byte ((p+4)+3) z8))"
    by (rule storeaux_chars4_to_bytes)
  have right:
    "storeaux_store_char4 (p+4) z5 z6 z7 z8 |--
     store_byte (p+4) z5 \<star>\<^sub>p (store_byte (p+5) z6 \<star>\<^sub>p
       (store_byte (p+6) z7 \<star>\<^sub>p store_byte (p+7) z8))"
    using right0 by (simp add: algebra_simps)
  have converted:
    "storeaux_store_char4 p z1 z2 z3 z4 \<star>\<^sub>p
       storeaux_store_char4 (p+4) z5 z6 z7 z8 |--
     (store_byte p z1 \<star>\<^sub>p (store_byte (p+1) z2 \<star>\<^sub>p
       (store_byte (p+2) z3 \<star>\<^sub>p store_byte (p+3) z4))) \<star>\<^sub>p
     (store_byte (p+4) z5 \<star>\<^sub>p (store_byte (p+5) z6 \<star>\<^sub>p
       (store_byte (p+6) z7 \<star>\<^sub>p store_byte (p+7) z8)))"
    by (rule derivable1_sepcon_mono[OF left right])
  have append:
    "(store_byte p z1 \<star>\<^sub>p (store_byte (p+1) z2 \<star>\<^sub>p
       (store_byte (p+2) z3 \<star>\<^sub>p store_byte (p+3) z4))) \<star>\<^sub>p
     (store_byte (p+4) z5 \<star>\<^sub>p (store_byte (p+5) z6 \<star>\<^sub>p
       (store_byte (p+6) z7 \<star>\<^sub>p store_byte (p+7) z8))) |--
     storeaux_store_byte8 p z1 z2 z3 z4 z5 z6 z7 z8"
    unfolding storeaux_store_byte8_def by (rule storeaux_sepcon_append4)
  show ?thesis by (rule derivable1_trans[OF groups],
      rule derivable1_trans[OF converted append])
qed

lemma storeaux_char8_valid:
  "storeaux_store_char8 p z1 z2 z3 z4 z5 z6 z7 z8 |--
   \<lceil>isvalidptr_char p \<and>
     isvalidptr_char (p+1) \<and>
     isvalidptr_char (p+2) \<and>
     isvalidptr_char (p+3) \<and>
     isvalidptr_char (p+4) \<and>
     isvalidptr_char (p+5) \<and>
     isvalidptr_char (p+6) \<and>
     isvalidptr_char (p+7)\<rceil>\<^sub>p"
  unfolding storeaux_store_char8_def store_char_def derivable1_def sepcon_def
    andp_def coq_prop_def by blast

lemma storeaux_chars_to_valid_int64:
  assumes "aligned_4 p"
    "isvalidptr_char p"
    "isvalidptr_char (p+7)"
  shows "isvalidptr_int64 p"
  using assms unfolding isvalidptr_int64_def addr_max_unsigned_def ptr_size_def ptr_align_def isvalidptr_char_def addr_max_unsigned_def ptr_size_def ptr_align_def by linarith

lemma storeaux_signed_char_repr_to_store8:
  assumes align: "aligned_4 p"
  shows "storeaux_signed_char8_repr p v |--
    \<lceil>isvalidptr_int64 p\<rceil>\<^sub>p && store_8byte p v"
proof (unfold derivable1_def, intro allI impI)
  fix w
  assume source: "w \<in> storeaux_signed_char8_repr p v"
  obtain z1 z2 z3 z4 z5 z6 z7 z8 where
    merged: "merge_int64 z1 z2 z3 z4 z5 z6 z7 z8 v"
    and chars: "w \<in> storeaux_store_char8 p z1 z2 z3 z4 z5 z6 z7 z8"
    using source unfolding storeaux_signed_char8_repr_def exp_def andp_def
      coq_prop_def by blast
  have valid_chars:
    "isvalidptr_char p \<and>
     isvalidptr_char (p+1) \<and>
     isvalidptr_char (p+2) \<and>
     isvalidptr_char (p+3) \<and>
     isvalidptr_char (p+4) \<and>
     isvalidptr_char (p+5) \<and>
     isvalidptr_char (p+6) \<and>
     isvalidptr_char (p+7)"
    using storeaux_char8_valid chars unfolding derivable1_def coq_prop_def by blast
  have valid64: "isvalidptr_int64 p"
    by (rule storeaux_chars_to_valid_int64[OF align]; use valid_chars in blast)
  have raw: "w \<in> storeaux_store_byte8 p z1 z2 z3 z4 z5 z6 z7 z8"
    using storeaux_signed_chars8_to_bytes chars unfolding derivable1_def by blast
  have bytes: "w \<in> store_bytes p 8 [z1,z2,z3,z4,z5,z6,z7,z8]"
    using storeaux_chain8_to_store_bytes raw unfolding derivable1_def by blast
  have stored: "w \<in> store_8byte p v"
    unfolding storeaux_8byte_vector_equation exp_def andp_def coq_prop_def
    apply (simp only: mem_Collect_eq)
    apply (rule exI[of _ "[z1,z2,z3,z4,z5,z6,z7,z8]"])
    using merged bytes merge_int64_equiv_merge_n_bytes by (simp only: storeaux_length4 storeaux_length8; blast)
  show "w \<in> \<lceil>isvalidptr_int64 p\<rceil>\<^sub>p &&
      store_8byte p v"
    using valid64 stored unfolding andp_def coq_prop_def by blast
qed

lemma store_int64_store_char:
  "store_int64 p v --||-- storeaux_store_int64_char_rhs p v"
proof (unfold logic_equiv_def, intro conjI)
  show "store_int64 p v |-- storeaux_store_int64_char_rhs p v"
  proof (unfold derivable1_def, intro allI impI)
    fix w
    assume source: "w \<in> store_int64 p v"
    have valid: "isvalidptr_int64 p"
      and range: "Int64.min_signed \<le> v \<and> v \<le> Int64.max_signed"
      and stored: "w \<in> store_8byte p v"
      using source unfolding store_int64_def andp_def coq_prop_def by blast+
    obtain z1 z2 z3 z4 z5 z6 z7 z8 where
      merged: "merge_int64 z1 z2 z3 z4 z5 z6 z7 z8 v"
      and chars: "w \<in> storeaux_store_char8 p z1 z2 z3 z4 z5 z6 z7 z8"
      using storeaux_store8_to_signed_char_repr[OF valid] stored
      unfolding derivable1_def storeaux_signed_char8_repr_def exp_def andp_def
        coq_prop_def by blast
    have align: "aligned_4 p" using valid unfolding isvalidptr_int64_def addr_max_unsigned_def ptr_size_def ptr_align_def by blast
    show "w \<in> storeaux_store_int64_char_rhs p v"
      unfolding storeaux_store_int64_char_rhs_def exp_def andp_def coq_prop_def
      apply (simp only: mem_Collect_eq)
      apply (rule exI[of _ z1], rule exI[of _ z2], rule exI[of _ z3],
        rule exI[of _ z4], rule exI[of _ z5], rule exI[of _ z6],
        rule exI[of _ z7], rule exI[of _ z8])
      using merged range align chars by blast
  qed
next
  show "storeaux_store_int64_char_rhs p v |-- store_int64 p v"
  proof (unfold derivable1_def, intro allI impI)
    fix w
    assume source: "w \<in> storeaux_store_int64_char_rhs p v"
    obtain z1 z2 z3 z4 z5 z6 z7 z8 where
      merged: "merge_int64 z1 z2 z3 z4 z5 z6 z7 z8 v"
      and range: "Int64.min_signed \<le> v \<and> v \<le> Int64.max_signed"
      and align: "aligned_4 p"
      and chars: "w \<in> storeaux_store_char8 p z1 z2 z3 z4 z5 z6 z7 z8"
      using source unfolding storeaux_store_int64_char_rhs_def exp_def andp_def
        coq_prop_def by blast
    have repr: "w \<in> storeaux_signed_char8_repr p v"
      unfolding storeaux_signed_char8_repr_def exp_def andp_def coq_prop_def
      apply (simp only: mem_Collect_eq)
      apply (rule exI[of _ z1], rule exI[of _ z2], rule exI[of _ z3],
        rule exI[of _ z4], rule exI[of _ z5], rule exI[of _ z6],
        rule exI[of _ z7], rule exI[of _ z8])
      using merged chars by blast
    have converted:
      "w \<in> \<lceil>isvalidptr_int64 p\<rceil>\<^sub>p &&
        store_8byte p v"
      using storeaux_signed_char_repr_to_store8[OF align] repr
      unfolding derivable1_def by blast
    show "w \<in> store_int64 p v"
      using converted range unfolding store_int64_def andp_def coq_prop_def by blast
  qed
qed

definition storeaux_store_uchar8 :: "addr \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow>
  int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> 'm Model_L" where
  "storeaux_store_uchar8 p z1 z2 z3 z4 z5 z6 z7 z8 =
    store_uchar p z1 \<star>\<^sub>p (store_uchar (p+1) z2 \<star>\<^sub>p
    (store_uchar (p+2) z3 \<star>\<^sub>p (store_uchar (p+3) z4 \<star>\<^sub>p
    (store_uchar (p+4) z5 \<star>\<^sub>p (store_uchar (p+5) z6 \<star>\<^sub>p
    (store_uchar (p+6) z7 \<star>\<^sub>p store_uchar (p+7) z8))))))"

definition storeaux_unsigned_uchar8_repr :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L" where
  "storeaux_unsigned_uchar8_repr p v =
    exp (\<lambda>z1. exp (\<lambda>z2. exp (\<lambda>z3. exp (\<lambda>z4.
    exp (\<lambda>z5. exp (\<lambda>z6. exp (\<lambda>z7. exp (\<lambda>z8.
      \<lceil>merge_int64 z1 z2 z3 z4 z5 z6 z7 z8 v\<rceil>\<^sub>p &&
        storeaux_store_uchar8 p z1 z2 z3 z4 z5 z6 z7 z8))))))))"

definition storeaux_store_uint64_uchar_rhs :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L" where
  "storeaux_store_uint64_uchar_rhs p v =
    exp (\<lambda>z1. exp (\<lambda>z2. exp (\<lambda>z3. exp (\<lambda>z4.
    exp (\<lambda>z5. exp (\<lambda>z6. exp (\<lambda>z7. exp (\<lambda>z8.
      \<lceil>merge_int64 z1 z2 z3 z4 z5 z6 z7 z8 v\<rceil>\<^sub>p &&
      (\<lceil>0 \<le> v \<and> v \<le> Int64.max_unsigned\<rceil>\<^sub>p &&
      (\<lceil>aligned_4 p\<rceil>\<^sub>p &&
        storeaux_store_uchar8 p z1 z2 z3 z4 z5 z6 z7 z8))))))))))"

lemma storeaux_byte_eqm_unsigned_repr:
  "Byte.eqm z (Byte.unsigned (Byte.repr z))"
  by (rule Byte.eqm_unsigned_repr)

lemma storeaux_merge_int64_unsigned_repr:
  assumes "merge_int64 z1 z2 z3 z4 z5 z6 z7 z8 v"
  shows "merge_int64 (Byte.unsigned (Byte.repr z1))
    (Byte.unsigned (Byte.repr z2)) (Byte.unsigned (Byte.repr z3))
    (Byte.unsigned (Byte.repr z4)) (Byte.unsigned (Byte.repr z5))
    (Byte.unsigned (Byte.repr z6)) (Byte.unsigned (Byte.repr z7))
    (Byte.unsigned (Byte.repr z8)) v"
  by (rule merge_int64_eqm[OF storeaux_byte_eqm_unsigned_repr[of z1]
        storeaux_byte_eqm_unsigned_repr[of z2] storeaux_byte_eqm_unsigned_repr[of z3]
        storeaux_byte_eqm_unsigned_repr[of z4] storeaux_byte_eqm_unsigned_repr[of z5]
        storeaux_byte_eqm_unsigned_repr[of z6] storeaux_byte_eqm_unsigned_repr[of z7]
        storeaux_byte_eqm_unsigned_repr[of z8] assms])

definition storeaux_store_uchar4 :: "addr \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow>
  'm Model_L" where
  "storeaux_store_uchar4 p z1 z2 z3 z4 =
    store_uchar p z1 \<star>\<^sub>p
      (store_uchar (p+1) z2 \<star>\<^sub>p
        (store_uchar (p+2) z3 \<star>\<^sub>p store_uchar (p+3) z4))"

lemma storeaux_byte_to_unsigned_uchar:
  assumes valid: "isvalidptr_char p"
  shows "store_byte p z |-- store_uchar p (Byte.unsigned (Byte.repr z))"
proof -
  have converted:
    "store_byte p z |-- store_byte p (Byte.unsigned (Byte.repr z))"
    by (rule store_byte_eqm[OF storeaux_byte_eqm_unsigned_repr])
  have range: "0 \<le> Byte.unsigned (Byte.repr z) \<and>
      Byte.unsigned (Byte.repr z) \<le> 255"
    using Byte.unsigned_range_2[of "Byte.repr z"]
    by (simp add: Byte.max_unsigned_def Byte.modulus_def)
  show ?thesis using converted valid range
    unfolding store_uchar_def derivable1_def andp_def coq_prop_def by blast
qed

lemma storeaux_bytes4_to_unsigned_uchars:
  assumes valid: "isvalidptr_int p"
  shows "store_byte p z1 \<star>\<^sub>p (store_byte (p+1) z2 \<star>\<^sub>p
    (store_byte (p+2) z3 \<star>\<^sub>p store_byte (p+3) z4)) |--
    storeaux_store_uchar4 p (Byte.unsigned (Byte.repr z1))
      (Byte.unsigned (Byte.repr z2)) (Byte.unsigned (Byte.repr z3))
      (Byte.unsigned (Byte.repr z4))"
proof -
  note addresses = storeaux_valid_int_to_chars[OF valid]
  show ?thesis unfolding storeaux_store_uchar4_def
    by (rule derivable1_sepcon_mono[OF
      storeaux_byte_to_unsigned_uchar[where p=p, OF addresses[THEN conjunct2, THEN conjunct1]]
      derivable1_sepcon_mono[OF
        storeaux_byte_to_unsigned_uchar[where p="p+1", OF addresses[THEN conjunct2, THEN conjunct2, THEN conjunct1]]
        derivable1_sepcon_mono[OF
          storeaux_byte_to_unsigned_uchar[where p="p+2", OF addresses[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1]]
          storeaux_byte_to_unsigned_uchar[where p="p+3", OF addresses[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2]]]]])
qed

lemma storeaux_bytes8_to_unsigned_uchars:
  assumes valid64: "isvalidptr_int64 p"
  shows "storeaux_store_byte8 p z1 z2 z3 z4 z5 z6 z7 z8 |--
    storeaux_store_uchar8 p (Byte.unsigned (Byte.repr z1))
      (Byte.unsigned (Byte.repr z2)) (Byte.unsigned (Byte.repr z3))
      (Byte.unsigned (Byte.repr z4)) (Byte.unsigned (Byte.repr z5))
      (Byte.unsigned (Byte.repr z6)) (Byte.unsigned (Byte.repr z7))
      (Byte.unsigned (Byte.repr z8))"
proof -
  note valid_words = storeaux_isvalidptr_int64_two_ints[OF valid64]
  have groups:
    "storeaux_store_byte8 p z1 z2 z3 z4 z5 z6 z7 z8 |--
     (store_byte p z1 \<star>\<^sub>p (store_byte (p+1) z2 \<star>\<^sub>p
       (store_byte (p+2) z3 \<star>\<^sub>p store_byte (p+3) z4))) \<star>\<^sub>p
     (store_byte (p+4) z5 \<star>\<^sub>p (store_byte (p+5) z6 \<star>\<^sub>p
       (store_byte (p+6) z7 \<star>\<^sub>p store_byte (p+7) z8)))"
    unfolding storeaux_store_byte8_def by (rule storeaux_sepcon_unappend4)
  have left:
    "store_byte p z1 \<star>\<^sub>p (store_byte (p+1) z2 \<star>\<^sub>p
       (store_byte (p+2) z3 \<star>\<^sub>p store_byte (p+3) z4)) |--
     storeaux_store_uchar4 p (Byte.unsigned (Byte.repr z1))
       (Byte.unsigned (Byte.repr z2)) (Byte.unsigned (Byte.repr z3))
       (Byte.unsigned (Byte.repr z4))"
    by (rule storeaux_bytes4_to_unsigned_uchars[OF valid_words[THEN conjunct1]])
  have right0:
    "store_byte (p+4) z5 \<star>\<^sub>p (store_byte ((p+4)+1) z6 \<star>\<^sub>p
       (store_byte ((p+4)+2) z7 \<star>\<^sub>p store_byte ((p+4)+3) z8)) |--
     storeaux_store_uchar4 (p+4) (Byte.unsigned (Byte.repr z5))
       (Byte.unsigned (Byte.repr z6)) (Byte.unsigned (Byte.repr z7))
       (Byte.unsigned (Byte.repr z8))"
    by (rule storeaux_bytes4_to_unsigned_uchars[OF valid_words[THEN conjunct2]])
  have right:
    "store_byte (p+4) z5 \<star>\<^sub>p (store_byte (p+5) z6 \<star>\<^sub>p
       (store_byte (p+6) z7 \<star>\<^sub>p store_byte (p+7) z8)) |--
     storeaux_store_uchar4 (p+4) (Byte.unsigned (Byte.repr z5))
       (Byte.unsigned (Byte.repr z6)) (Byte.unsigned (Byte.repr z7))
       (Byte.unsigned (Byte.repr z8))"
    using right0 by (simp add: algebra_simps)
  have converted:
    "(store_byte p z1 \<star>\<^sub>p (store_byte (p+1) z2 \<star>\<^sub>p
       (store_byte (p+2) z3 \<star>\<^sub>p store_byte (p+3) z4))) \<star>\<^sub>p
     (store_byte (p+4) z5 \<star>\<^sub>p (store_byte (p+5) z6 \<star>\<^sub>p
       (store_byte (p+6) z7 \<star>\<^sub>p store_byte (p+7) z8))) |--
     storeaux_store_uchar4 p (Byte.unsigned (Byte.repr z1))
       (Byte.unsigned (Byte.repr z2)) (Byte.unsigned (Byte.repr z3))
       (Byte.unsigned (Byte.repr z4)) \<star>\<^sub>p
     storeaux_store_uchar4 (p+4) (Byte.unsigned (Byte.repr z5))
       (Byte.unsigned (Byte.repr z6)) (Byte.unsigned (Byte.repr z7))
       (Byte.unsigned (Byte.repr z8))"
    by (rule derivable1_sepcon_mono[OF left right])
  have append:
    "storeaux_store_uchar4 p (Byte.unsigned (Byte.repr z1))
       (Byte.unsigned (Byte.repr z2)) (Byte.unsigned (Byte.repr z3))
       (Byte.unsigned (Byte.repr z4)) \<star>\<^sub>p
     storeaux_store_uchar4 (p+4) (Byte.unsigned (Byte.repr z5))
       (Byte.unsigned (Byte.repr z6)) (Byte.unsigned (Byte.repr z7))
       (Byte.unsigned (Byte.repr z8)) |--
     storeaux_store_uchar8 p (Byte.unsigned (Byte.repr z1))
       (Byte.unsigned (Byte.repr z2)) (Byte.unsigned (Byte.repr z3))
       (Byte.unsigned (Byte.repr z4)) (Byte.unsigned (Byte.repr z5))
       (Byte.unsigned (Byte.repr z6)) (Byte.unsigned (Byte.repr z7))
       (Byte.unsigned (Byte.repr z8))"
    unfolding storeaux_store_uchar4_def storeaux_store_uchar8_def
    using storeaux_sepcon_append4 by (simp add: algebra_simps)
  show ?thesis by (rule derivable1_trans[OF groups],
      rule derivable1_trans[OF converted append])
qed

lemma storeaux_store8_to_unsigned_uchar_repr:
  assumes valid64: "isvalidptr_int64 p"
  shows "store_8byte p v |-- storeaux_unsigned_uchar8_repr p v"
proof (unfold derivable1_def, intro allI impI)
  fix w
  assume stored: "w \<in> store_8byte p v"
  obtain bs where merged8: "merge_n_bytes 8 bs v"
    and bytes: "w \<in> store_bytes p (length bs) bs"
    using stored unfolding storeaux_8byte_vector_equation exp_def
      andp_def coq_prop_def by blast
  have len: "length bs=8"
    using storeaux_merge_wf[OF merged8] unfolding vector_wf_def by simp
  obtain z1 z2 z3 z4 z5 z6 z7 z8 where
    shape: "bs=[z1,z2,z3,z4,z5,z6,z7,z8]"
    by (rule storeaux_length8_shape[OF len])
  have merge8: "merge_int64 z1 z2 z3 z4 z5 z6 z7 z8 v"
    using merged8 shape merge_int64_equiv_merge_n_bytes by blast
  let ?u1 = "Byte.unsigned (Byte.repr z1)"
  let ?u2 = "Byte.unsigned (Byte.repr z2)"
  let ?u3 = "Byte.unsigned (Byte.repr z3)"
  let ?u4 = "Byte.unsigned (Byte.repr z4)"
  let ?u5 = "Byte.unsigned (Byte.repr z5)"
  let ?u6 = "Byte.unsigned (Byte.repr z6)"
  let ?u7 = "Byte.unsigned (Byte.repr z7)"
  let ?u8 = "Byte.unsigned (Byte.repr z8)"
  have merge_unsigned: "merge_int64 ?u1 ?u2 ?u3 ?u4 ?u5 ?u6 ?u7 ?u8 v"
    by (rule storeaux_merge_int64_unsigned_repr[OF merge8])
  have raw: "w \<in> storeaux_store_byte8 p z1 z2 z3 z4 z5 z6 z7 z8"
    using storeaux_store_bytes8_to_chain bytes shape len unfolding derivable1_def by metis
  have uchars: "w \<in> storeaux_store_uchar8 p ?u1 ?u2 ?u3 ?u4 ?u5 ?u6 ?u7 ?u8"
    using storeaux_bytes8_to_unsigned_uchars[OF valid64] raw
    unfolding derivable1_def by blast
  show "w \<in> storeaux_unsigned_uchar8_repr p v"
    unfolding storeaux_unsigned_uchar8_repr_def exp_def andp_def coq_prop_def
    apply (simp only: mem_Collect_eq)
    apply (rule exI[of _ ?u1], rule exI[of _ ?u2],
      rule exI[of _ ?u3], rule exI[of _ ?u4],
      rule exI[of _ ?u5], rule exI[of _ ?u6],
      rule exI[of _ ?u7], rule exI[of _ ?u8])
    using merge_unsigned uchars by blast
qed

lemma storeaux_uchar8_valid:
  "storeaux_store_uchar8 p z1 z2 z3 z4 z5 z6 z7 z8 |--
   \<lceil>isvalidptr_char p \<and>
     isvalidptr_char (p+1) \<and>
     isvalidptr_char (p+2) \<and>
     isvalidptr_char (p+3) \<and>
     isvalidptr_char (p+4) \<and>
     isvalidptr_char (p+5) \<and>
     isvalidptr_char (p+6) \<and>
     isvalidptr_char (p+7)\<rceil>\<^sub>p"
  unfolding storeaux_store_uchar8_def store_uchar_def derivable1_def sepcon_def
    andp_def coq_prop_def by blast

lemma storeaux_uchar_to_byte:
  "store_uchar p z |-- store_byte p z"
  unfolding store_uchar_def by (rule derivable1_andp_elim2)

lemma storeaux_uchars4_to_bytes:
  "storeaux_store_uchar4 p z1 z2 z3 z4 |--
    store_byte p z1 \<star>\<^sub>p (store_byte (p+1) z2 \<star>\<^sub>p
      (store_byte (p+2) z3 \<star>\<^sub>p store_byte (p+3) z4))"
  unfolding storeaux_store_uchar4_def
  by (rule derivable1_sepcon_mono[OF storeaux_uchar_to_byte
    derivable1_sepcon_mono[OF storeaux_uchar_to_byte
      derivable1_sepcon_mono[OF storeaux_uchar_to_byte storeaux_uchar_to_byte]]])

lemma storeaux_unsigned_uchars8_to_bytes:
  "storeaux_store_uchar8 p z1 z2 z3 z4 z5 z6 z7 z8 |--
    storeaux_store_byte8 p z1 z2 z3 z4 z5 z6 z7 z8"
proof -
  have groups:
    "storeaux_store_uchar8 p z1 z2 z3 z4 z5 z6 z7 z8 |--
     storeaux_store_uchar4 p z1 z2 z3 z4 \<star>\<^sub>p
       storeaux_store_uchar4 (p+4) z5 z6 z7 z8"
    unfolding storeaux_store_uchar8_def storeaux_store_uchar4_def
    using storeaux_sepcon_unappend4 by (simp add: algebra_simps)
  have left:
    "storeaux_store_uchar4 p z1 z2 z3 z4 |--
     store_byte p z1 \<star>\<^sub>p (store_byte (p+1) z2 \<star>\<^sub>p
       (store_byte (p+2) z3 \<star>\<^sub>p store_byte (p+3) z4))"
    by (rule storeaux_uchars4_to_bytes)
  have right0:
    "storeaux_store_uchar4 (p+4) z5 z6 z7 z8 |--
     store_byte (p+4) z5 \<star>\<^sub>p (store_byte ((p+4)+1) z6 \<star>\<^sub>p
       (store_byte ((p+4)+2) z7 \<star>\<^sub>p store_byte ((p+4)+3) z8))"
    by (rule storeaux_uchars4_to_bytes)
  have right:
    "storeaux_store_uchar4 (p+4) z5 z6 z7 z8 |--
     store_byte (p+4) z5 \<star>\<^sub>p (store_byte (p+5) z6 \<star>\<^sub>p
       (store_byte (p+6) z7 \<star>\<^sub>p store_byte (p+7) z8))"
    using right0 by (simp add: algebra_simps)
  have converted:
    "storeaux_store_uchar4 p z1 z2 z3 z4 \<star>\<^sub>p
       storeaux_store_uchar4 (p+4) z5 z6 z7 z8 |--
     (store_byte p z1 \<star>\<^sub>p (store_byte (p+1) z2 \<star>\<^sub>p
       (store_byte (p+2) z3 \<star>\<^sub>p store_byte (p+3) z4))) \<star>\<^sub>p
     (store_byte (p+4) z5 \<star>\<^sub>p (store_byte (p+5) z6 \<star>\<^sub>p
       (store_byte (p+6) z7 \<star>\<^sub>p store_byte (p+7) z8)))"
    by (rule derivable1_sepcon_mono[OF left right])
  have append:
    "(store_byte p z1 \<star>\<^sub>p (store_byte (p+1) z2 \<star>\<^sub>p
       (store_byte (p+2) z3 \<star>\<^sub>p store_byte (p+3) z4))) \<star>\<^sub>p
     (store_byte (p+4) z5 \<star>\<^sub>p (store_byte (p+5) z6 \<star>\<^sub>p
       (store_byte (p+6) z7 \<star>\<^sub>p store_byte (p+7) z8))) |--
     storeaux_store_byte8 p z1 z2 z3 z4 z5 z6 z7 z8"
    unfolding storeaux_store_byte8_def by (rule storeaux_sepcon_append4)
  show ?thesis by (rule derivable1_trans[OF groups],
      rule derivable1_trans[OF converted append])
qed

lemma storeaux_unsigned_uchar_repr_to_store8:
  assumes align: "aligned_4 p"
  shows "storeaux_unsigned_uchar8_repr p v |--
    \<lceil>isvalidptr_int64 p\<rceil>\<^sub>p && store_8byte p v"
proof (unfold derivable1_def, intro allI impI)
  fix w
  assume source: "w \<in> storeaux_unsigned_uchar8_repr p v"
  obtain z1 z2 z3 z4 z5 z6 z7 z8 where
    merged: "merge_int64 z1 z2 z3 z4 z5 z6 z7 z8 v"
    and uchars: "w \<in> storeaux_store_uchar8 p z1 z2 z3 z4 z5 z6 z7 z8"
    using source unfolding storeaux_unsigned_uchar8_repr_def exp_def andp_def
      coq_prop_def by blast
  have valid_chars:
    "isvalidptr_char p \<and>
     isvalidptr_char (p+1) \<and>
     isvalidptr_char (p+2) \<and>
     isvalidptr_char (p+3) \<and>
     isvalidptr_char (p+4) \<and>
     isvalidptr_char (p+5) \<and>
     isvalidptr_char (p+6) \<and>
     isvalidptr_char (p+7)"
    using storeaux_uchar8_valid uchars unfolding derivable1_def coq_prop_def by blast
  have valid64: "isvalidptr_int64 p"
    by (rule storeaux_chars_to_valid_int64[OF align]; use valid_chars in blast)
  have raw: "w \<in> storeaux_store_byte8 p z1 z2 z3 z4 z5 z6 z7 z8"
    using storeaux_unsigned_uchars8_to_bytes uchars unfolding derivable1_def by blast
  have bytes: "w \<in> store_bytes p 8 [z1,z2,z3,z4,z5,z6,z7,z8]"
    using storeaux_chain8_to_store_bytes raw unfolding derivable1_def by blast
  have stored: "w \<in> store_8byte p v"
    unfolding storeaux_8byte_vector_equation exp_def andp_def coq_prop_def
    apply (simp only: mem_Collect_eq)
    apply (rule exI[of _ "[z1,z2,z3,z4,z5,z6,z7,z8]"])
    using merged bytes merge_int64_equiv_merge_n_bytes by (simp only: storeaux_length4 storeaux_length8; blast)
  show "w \<in> \<lceil>isvalidptr_int64 p\<rceil>\<^sub>p &&
      store_8byte p v"
    using valid64 stored unfolding andp_def coq_prop_def by blast
qed

lemma store_uint64_store_uchar:
  "store_uint64 p v --||-- storeaux_store_uint64_uchar_rhs p v"
proof (unfold logic_equiv_def, intro conjI)
  show "store_uint64 p v |-- storeaux_store_uint64_uchar_rhs p v"
  proof (unfold derivable1_def, intro allI impI)
    fix w
    assume source: "w \<in> store_uint64 p v"
    have valid: "isvalidptr_int64 p"
      and range: "0 \<le> v \<and> v \<le> Int64.max_unsigned"
      and stored: "w \<in> store_8byte p v"
      using source unfolding store_uint64_def andp_def coq_prop_def by blast+
    obtain z1 z2 z3 z4 z5 z6 z7 z8 where
      merged: "merge_int64 z1 z2 z3 z4 z5 z6 z7 z8 v"
      and uchars: "w \<in> storeaux_store_uchar8 p z1 z2 z3 z4 z5 z6 z7 z8"
      using storeaux_store8_to_unsigned_uchar_repr[OF valid] stored
      unfolding derivable1_def storeaux_unsigned_uchar8_repr_def exp_def andp_def
        coq_prop_def by blast
    have align: "aligned_4 p" using valid unfolding isvalidptr_int64_def addr_max_unsigned_def ptr_size_def ptr_align_def by blast
    show "w \<in> storeaux_store_uint64_uchar_rhs p v"
      unfolding storeaux_store_uint64_uchar_rhs_def exp_def andp_def coq_prop_def
      apply (simp only: mem_Collect_eq)
      apply (rule exI[of _ z1], rule exI[of _ z2], rule exI[of _ z3],
        rule exI[of _ z4], rule exI[of _ z5], rule exI[of _ z6],
        rule exI[of _ z7], rule exI[of _ z8])
      using merged range align uchars by blast
  qed
next
  show "storeaux_store_uint64_uchar_rhs p v |-- store_uint64 p v"
  proof (unfold derivable1_def, intro allI impI)
    fix w
    assume source: "w \<in> storeaux_store_uint64_uchar_rhs p v"
    obtain z1 z2 z3 z4 z5 z6 z7 z8 where
      merged: "merge_int64 z1 z2 z3 z4 z5 z6 z7 z8 v"
      and range: "0 \<le> v \<and> v \<le> Int64.max_unsigned"
      and align: "aligned_4 p"
      and uchars: "w \<in> storeaux_store_uchar8 p z1 z2 z3 z4 z5 z6 z7 z8"
      using source unfolding storeaux_store_uint64_uchar_rhs_def exp_def andp_def
        coq_prop_def by blast
    have repr: "w \<in> storeaux_unsigned_uchar8_repr p v"
      unfolding storeaux_unsigned_uchar8_repr_def exp_def andp_def coq_prop_def
      apply (simp only: mem_Collect_eq)
      apply (rule exI[of _ z1], rule exI[of _ z2], rule exI[of _ z3],
        rule exI[of _ z4], rule exI[of _ z5], rule exI[of _ z6],
        rule exI[of _ z7], rule exI[of _ z8])
      using merged uchars by blast
    have converted:
      "w \<in> \<lceil>isvalidptr_int64 p\<rceil>\<^sub>p &&
        store_8byte p v"
      using storeaux_unsigned_uchar_repr_to_store8[OF align] repr
      unfolding derivable1_def by blast
    show "w \<in> store_uint64 p v"
      using converted range unfolding store_uint64_def andp_def coq_prop_def by blast
  qed
qed

definition storeaux_store_int64_uchar_rhs :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L" where
  "storeaux_store_int64_uchar_rhs p v =
    exp (\<lambda>z1. exp (\<lambda>z2. exp (\<lambda>z3. exp (\<lambda>z4.
    exp (\<lambda>z5. exp (\<lambda>z6. exp (\<lambda>z7. exp (\<lambda>z8.
      \<lceil>merge_int64 z1 z2 z3 z4 z5 z6 z7 z8 v\<rceil>\<^sub>p &&
      (\<lceil>Int64.min_signed \<le> v \<and> v \<le> Int64.max_signed\<rceil>\<^sub>p &&
      (\<lceil>aligned_4 p\<rceil>\<^sub>p &&
        storeaux_store_uchar8 p z1 z2 z3 z4 z5 z6 z7 z8))))))))))"

lemma store_int64_store_uchar:
  "store_int64 p v --||-- storeaux_store_int64_uchar_rhs p v"
proof (unfold logic_equiv_def, intro conjI)
  show "store_int64 p v |-- storeaux_store_int64_uchar_rhs p v"
  proof (unfold derivable1_def, intro allI impI)
    fix w
    assume source: "w \<in> store_int64 p v"
    have valid: "isvalidptr_int64 p"
      and range: "Int64.min_signed \<le> v \<and> v \<le> Int64.max_signed"
      and stored: "w \<in> store_8byte p v"
      using source unfolding store_int64_def andp_def coq_prop_def by blast+
    obtain z1 z2 z3 z4 z5 z6 z7 z8 where
      merged: "merge_int64 z1 z2 z3 z4 z5 z6 z7 z8 v"
      and uchars: "w \<in> storeaux_store_uchar8 p z1 z2 z3 z4 z5 z6 z7 z8"
      using storeaux_store8_to_unsigned_uchar_repr[OF valid] stored
      unfolding derivable1_def storeaux_unsigned_uchar8_repr_def exp_def andp_def
        coq_prop_def by blast
    have align: "aligned_4 p" using valid unfolding isvalidptr_int64_def addr_max_unsigned_def ptr_size_def ptr_align_def by blast
    show "w \<in> storeaux_store_int64_uchar_rhs p v"
      unfolding storeaux_store_int64_uchar_rhs_def exp_def andp_def coq_prop_def
      apply (simp only: mem_Collect_eq)
      apply (rule exI[of _ z1], rule exI[of _ z2], rule exI[of _ z3],
        rule exI[of _ z4], rule exI[of _ z5], rule exI[of _ z6],
        rule exI[of _ z7], rule exI[of _ z8])
      using merged range align uchars by blast
  qed
next
  show "storeaux_store_int64_uchar_rhs p v |-- store_int64 p v"
  proof (unfold derivable1_def, intro allI impI)
    fix w
    assume source: "w \<in> storeaux_store_int64_uchar_rhs p v"
    obtain z1 z2 z3 z4 z5 z6 z7 z8 where
      merged: "merge_int64 z1 z2 z3 z4 z5 z6 z7 z8 v"
      and range: "Int64.min_signed \<le> v \<and> v \<le> Int64.max_signed"
      and align: "aligned_4 p"
      and uchars: "w \<in> storeaux_store_uchar8 p z1 z2 z3 z4 z5 z6 z7 z8"
      using source unfolding storeaux_store_int64_uchar_rhs_def exp_def andp_def
        coq_prop_def by blast
    have repr: "w \<in> storeaux_unsigned_uchar8_repr p v"
      unfolding storeaux_unsigned_uchar8_repr_def exp_def andp_def coq_prop_def
      apply (simp only: mem_Collect_eq)
      apply (rule exI[of _ z1], rule exI[of _ z2], rule exI[of _ z3],
        rule exI[of _ z4], rule exI[of _ z5], rule exI[of _ z6],
        rule exI[of _ z7], rule exI[of _ z8])
      using merged uchars by blast
    have converted:
      "w \<in> \<lceil>isvalidptr_int64 p\<rceil>\<^sub>p &&
        store_8byte p v"
      using storeaux_unsigned_uchar_repr_to_store8[OF align] repr
      unfolding derivable1_def by blast
    show "w \<in> store_int64 p v"
      using converted range unfolding store_int64_def andp_def coq_prop_def by blast
  qed
qed

definition storeaux_store_uint64_char_rhs :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L" where
  "storeaux_store_uint64_char_rhs p v =
    exp (\<lambda>z1. exp (\<lambda>z2. exp (\<lambda>z3. exp (\<lambda>z4.
    exp (\<lambda>z5. exp (\<lambda>z6. exp (\<lambda>z7. exp (\<lambda>z8.
      \<lceil>merge_int64 z1 z2 z3 z4 z5 z6 z7 z8 v\<rceil>\<^sub>p &&
      (\<lceil>0 \<le> v \<and> v \<le> Int64.max_unsigned\<rceil>\<^sub>p &&
      (\<lceil>aligned_4 p\<rceil>\<^sub>p &&
        storeaux_store_char8 p z1 z2 z3 z4 z5 z6 z7 z8))))))))))"

lemma store_uint64_store_char:
  "store_uint64 p v --||-- storeaux_store_uint64_char_rhs p v"
proof (unfold logic_equiv_def, intro conjI)
  show "store_uint64 p v |-- storeaux_store_uint64_char_rhs p v"
  proof (unfold derivable1_def, intro allI impI)
    fix w
    assume source: "w \<in> store_uint64 p v"
    have valid: "isvalidptr_int64 p"
      and range: "0 \<le> v \<and> v \<le> Int64.max_unsigned"
      and stored: "w \<in> store_8byte p v"
      using source unfolding store_uint64_def andp_def coq_prop_def by blast+
    obtain z1 z2 z3 z4 z5 z6 z7 z8 where
      merged: "merge_int64 z1 z2 z3 z4 z5 z6 z7 z8 v"
      and chars: "w \<in> storeaux_store_char8 p z1 z2 z3 z4 z5 z6 z7 z8"
      using storeaux_store8_to_signed_char_repr[OF valid] stored
      unfolding derivable1_def storeaux_signed_char8_repr_def exp_def andp_def
        coq_prop_def by blast
    have align: "aligned_4 p" using valid unfolding isvalidptr_int64_def addr_max_unsigned_def ptr_size_def ptr_align_def by blast
    show "w \<in> storeaux_store_uint64_char_rhs p v"
      unfolding storeaux_store_uint64_char_rhs_def exp_def andp_def coq_prop_def
      apply (simp only: mem_Collect_eq)
      apply (rule exI[of _ z1], rule exI[of _ z2], rule exI[of _ z3],
        rule exI[of _ z4], rule exI[of _ z5], rule exI[of _ z6],
        rule exI[of _ z7], rule exI[of _ z8])
      using merged range align chars by blast
  qed
next
  show "storeaux_store_uint64_char_rhs p v |-- store_uint64 p v"
  proof (unfold derivable1_def, intro allI impI)
    fix w
    assume source: "w \<in> storeaux_store_uint64_char_rhs p v"
    obtain z1 z2 z3 z4 z5 z6 z7 z8 where
      merged: "merge_int64 z1 z2 z3 z4 z5 z6 z7 z8 v"
      and range: "0 \<le> v \<and> v \<le> Int64.max_unsigned"
      and align: "aligned_4 p"
      and chars: "w \<in> storeaux_store_char8 p z1 z2 z3 z4 z5 z6 z7 z8"
      using source unfolding storeaux_store_uint64_char_rhs_def exp_def andp_def
        coq_prop_def by blast
    have repr: "w \<in> storeaux_signed_char8_repr p v"
      unfolding storeaux_signed_char8_repr_def exp_def andp_def coq_prop_def
      apply (simp only: mem_Collect_eq)
      apply (rule exI[of _ z1], rule exI[of _ z2], rule exI[of _ z3],
        rule exI[of _ z4], rule exI[of _ z5], rule exI[of _ z6],
        rule exI[of _ z7], rule exI[of _ z8])
      using merged chars by blast
    have converted:
      "w \<in> \<lceil>isvalidptr_int64 p\<rceil>\<^sub>p &&
        store_8byte p v"
      using storeaux_signed_char_repr_to_store8[OF align] repr
      unfolding derivable1_def by blast
    show "w \<in> store_uint64 p v"
      using converted range unfolding store_uint64_def andp_def coq_prop_def by blast
  qed
qed

end

context StoreLib_Operations_Internal
begin

definition merge_int64_by_ints :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "merge_int64_by_ints w1 w2 v \<longleftrightarrow>
    (\<exists>b1 b2 b3 b4 b5 b6 b7 b8.
      merge_int b1 b2 b3 b4 w1 \<and>
      merge_int b5 b6 b7 b8 w2 \<and>
      merge_int64 b1 b2 b3 b4 b5 b6 b7 b8 v)"



definition signed_int_of_bytes :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int" where
  "signed_int_of_bytes b1 b2 b3 b4 =
    signed_last_nbits (n_bytes_to_Z 4 [b1,b2,b3,b4]) 32"



definition unsigned_int_of_bytes :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int" where
  "unsigned_int_of_bytes b1 b2 b3 b4 =
    unsigned_last_nbits (n_bytes_to_Z 4 [b1,b2,b3,b4]) 32"

end

context StoreLibSig_Internal
begin

lemma merge_int_signed_of_bytes:
  "merge_int b1 b2 b3 b4 (signed_int_of_bytes b1 b2 b3 b4)"
proof -
  have base: "merge_int b1 b2 b3 b4 (n_bytes_to_Z 4 [b1,b2,b3,b4])"
    using merge_n_bytes_self[of 4 "[b1,b2,b3,b4]"]
      merge_int_equiv_merge_n_bytes
    by (simp add: vector_wf_def)
  have congr:
      "n_bytes_to_Z 4 [b1,b2,b3,b4] mod 2^32 =
       signed_last_nbits (n_bytes_to_Z 4 [b1,b2,b3,b4]) 32 mod 2^32"
    using signed_Lastnbits_mod_correct
      [of 32 "n_bytes_to_Z 4 [b1,b2,b3,b4]"]
    by (simp add: pow2_def zpow_def)
  show ?thesis
    unfolding signed_int_of_bytes_def
    by (rule merge_int_value_eqm[OF congr base])
qed

lemma merge_int_unsigned_of_bytes:
  "merge_int b1 b2 b3 b4 (unsigned_int_of_bytes b1 b2 b3 b4)"
proof -
  have base: "merge_int b1 b2 b3 b4 (n_bytes_to_Z 4 [b1,b2,b3,b4])"
    using merge_n_bytes_self[of 4 "[b1,b2,b3,b4]"]
      merge_int_equiv_merge_n_bytes
    by (simp add: vector_wf_def)
  have congr:
      "n_bytes_to_Z 4 [b1,b2,b3,b4] mod 2^32 =
       unsigned_last_nbits (n_bytes_to_Z 4 [b1,b2,b3,b4]) 32 mod 2^32"
    using unsigned_Lastnbits_mod_correct
      [of 32 "n_bytes_to_Z 4 [b1,b2,b3,b4]"]
    by (simp add: pow2_def zpow_def)
  show ?thesis
    unfolding unsigned_int_of_bytes_def
    by (rule merge_int_value_eqm[OF congr base])
qed

lemma signed_int_of_bytes_range:
  "Int.min_signed \<le> signed_int_of_bytes b1 b2 b3 b4 \<and>
   signed_int_of_bytes b1 b2 b3 b4 \<le> Int.max_signed"
proof -
  note range = signed_Lastnbits_range
    [where x="n_bytes_to_Z 4 [b1,b2,b3,b4]" and n=32]
  show ?thesis
    using range
    by (simp add: signed_int_of_bytes_def pow2_def zpow_def
        Int.min_signed_def Int.max_signed_def Int.half_modulus_def
        Int.modulus_def)
qed

lemma unsigned_int_of_bytes_range:
  "0 \<le> unsigned_int_of_bytes b1 b2 b3 b4 \<and>
   unsigned_int_of_bytes b1 b2 b3 b4 \<le> Int.max_unsigned"
  using unsigned_Lastnbits_range[of 32 "n_bytes_to_Z 4 [b1,b2,b3,b4]"]
  by (simp add: unsigned_int_of_bytes_def pow2_def zpow_def Int.max_unsigned_def Int.modulus_def two_power_nat_def)

definition storeaux_store_signed_words_rhs :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L" where
  "storeaux_store_signed_words_rhs p v =
    exp (\<lambda>w1. exp (\<lambda>w2.
      \<lceil>merge_int64_by_ints w1 w2 v \<and> aligned_4 p\<rceil>\<^sub>p &&
        (store_int p w1 \<star>\<^sub>p store_int (p+4) w2)))"

definition storeaux_store_int64_int_rhs :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L" where
  "storeaux_store_int64_int_rhs p v =
    exp (\<lambda>w1. exp (\<lambda>w2.
      \<lceil>merge_int64_by_ints w1 w2 v \<and>
        Int64.min_signed \<le> v \<and> v \<le> Int64.max_signed \<and>
        aligned_4 p\<rceil>\<^sub>p &&
      (store_int p w1 \<star>\<^sub>p store_int (p+4) w2)))"

lemma storeaux_bytes4_to_store_int_value:
  assumes valid: "isvalidptr_int p"
    and merged: "merge_int z1 z2 z3 z4 v"
    and range: "Int.min_signed \<le> v \<and> v \<le> Int.max_signed"
  shows "store_bytes p 4 [z1,z2,z3,z4] |-- store_int p v"
proof (unfold derivable1_def, intro allI impI)
  fix w
  assume bytes: "w \<in> store_bytes p 4 [z1,z2,z3,z4]"
  have stored: "w \<in> store_4byte p v"
    unfolding storeaux_4byte_vector_equation exp_def andp_def coq_prop_def
    apply (simp only: mem_Collect_eq)
    apply (rule exI[of _ "[z1,z2,z3,z4]"])
    using merged bytes merge_int_equiv_merge_n_bytes by (simp only: storeaux_length4 storeaux_length8; blast)
  show "w \<in> store_int p v"
    using valid range stored unfolding store_int_def andp_def coq_prop_def by blast
qed

lemma storeaux_store8_to_signed_words:
  assumes valid64: "isvalidptr_int64 p"
  shows "store_8byte p v |-- storeaux_store_signed_words_rhs p v"
proof (unfold derivable1_def, intro allI impI)
  fix w
  assume stored: "w \<in> store_8byte p v"
  obtain bs where merged8: "merge_n_bytes 8 bs v"
    and bytes: "w \<in> store_bytes p (length bs) bs"
    using stored unfolding storeaux_8byte_vector_equation exp_def
      andp_def coq_prop_def by blast
  have len: "length bs=8"
    using storeaux_merge_wf[OF merged8] unfolding vector_wf_def by simp
  obtain z1 z2 z3 z4 z5 z6 z7 z8 where
    shape: "bs=[z1,z2,z3,z4,z5,z6,z7,z8]"
    by (rule storeaux_length8_shape[OF len])
  have merge8: "merge_int64 z1 z2 z3 z4 z5 z6 z7 z8 v"
    using merged8 shape merge_int64_equiv_merge_n_bytes by blast
  let ?w1 = "signed_int_of_bytes z1 z2 z3 z4"
  let ?w2 = "signed_int_of_bytes z5 z6 z7 z8"
  have merge1: "merge_int z1 z2 z3 z4 ?w1" by (rule merge_int_signed_of_bytes)
  have merge2: "merge_int z5 z6 z7 z8 ?w2" by (rule merge_int_signed_of_bytes)
  have range1: "Int.min_signed \<le> ?w1 \<and> ?w1 \<le> Int.max_signed"
    using signed_int_of_bytes_range[of z1 z2 z3 z4]
    by (simp add: Int.min_signed_def Int.max_signed_def
        Int.half_modulus_def Int.modulus_def
        Int.min_signed_def Int.half_modulus_def Int.modulus_def two_power_nat_def Int.max_signed_def Int.half_modulus_def Int.modulus_def two_power_nat_def; linarith)
  have range2: "Int.min_signed \<le> ?w2 \<and> ?w2 \<le> Int.max_signed"
    using signed_int_of_bytes_range[of z5 z6 z7 z8]
    by (simp add: Int.min_signed_def Int.max_signed_def
        Int.half_modulus_def Int.modulus_def
        Int.min_signed_def Int.half_modulus_def Int.modulus_def two_power_nat_def Int.max_signed_def Int.half_modulus_def Int.modulus_def two_power_nat_def; linarith)
  have valid_words:
    "isvalidptr_int p \<and>
     isvalidptr_int (p+4)"
    by (rule storeaux_isvalidptr_int64_two_ints[OF valid64])
  have split:
    "store_bytes p 8 [z1,z2,z3,z4,z5,z6,z7,z8] |--
     store_bytes p 4 [z1,z2,z3,z4] \<star>\<^sub>p
       store_bytes (p+4) 4 [z5,z6,z7,z8]"
    using storeaux_store_bytes_split[of p "[z1,z2,z3,z4]" "[z5,z6,z7,z8]"]
    by (simp only: append.simps storeaux_length4 storeaux_length8 of_nat_numeral)
  have words:
    "store_bytes p 4 [z1,z2,z3,z4] \<star>\<^sub>p
       store_bytes (p+4) 4 [z5,z6,z7,z8] |--
     store_int p ?w1 \<star>\<^sub>p store_int (p+4) ?w2"
    by (rule derivable1_sepcon_mono[OF
          storeaux_bytes4_to_store_int_value[OF valid_words[THEN conjunct1]
            merge1 range1]
          storeaux_bytes4_to_store_int_value[OF valid_words[THEN conjunct2]
            merge2 range2]])
  have word_member: "w \<in> store_int p ?w1 \<star>\<^sub>p store_int (p+4) ?w2"
    using split words bytes shape len unfolding derivable1_def by metis
  have relation: "merge_int64_by_ints ?w1 ?w2 v"
    unfolding merge_int64_by_ints_def using merge1 merge2 merge8 by blast
  have align: "aligned_4 p" using valid64 unfolding isvalidptr_int64_def addr_max_unsigned_def ptr_size_def ptr_align_def by blast
  show "w \<in> storeaux_store_signed_words_rhs p v"
    unfolding storeaux_store_signed_words_rhs_def exp_def andp_def coq_prop_def
    apply (simp only: mem_Collect_eq)
    apply (rule exI[of _ ?w1], rule exI[of _ ?w2])
    using relation align word_member by blast
qed

lemma store_int64_store_int:
  "store_int64 p v |-- storeaux_store_int64_int_rhs p v"
proof (unfold derivable1_def, intro allI impI)
  fix w
  assume source: "w \<in> store_int64 p v"
  have valid: "isvalidptr_int64 p"
    and range: "Int64.min_signed \<le> v \<and> v \<le> Int64.max_signed"
    and bytes: "w \<in> store_8byte p v"
    using source unfolding store_int64_def andp_def coq_prop_def by blast+
  obtain w1 w2 where relation: "merge_int64_by_ints w1 w2 v"
    and align: "aligned_4 p"
    and words: "w \<in> store_int p w1 \<star>\<^sub>p store_int (p+4) w2"
    using storeaux_store8_to_signed_words[OF valid] bytes
    unfolding storeaux_store_signed_words_rhs_def derivable1_def exp_def
      andp_def coq_prop_def by blast
  show "w \<in> storeaux_store_int64_int_rhs p v"
    unfolding storeaux_store_int64_int_rhs_def exp_def andp_def coq_prop_def
    apply (simp only: mem_Collect_eq)
    apply (rule exI[of _ w1], rule exI[of _ w2])
    using relation range align words by blast
qed

definition storeaux_store_unsigned_words_rhs :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L" where
  "storeaux_store_unsigned_words_rhs p v =
    exp (\<lambda>w1. exp (\<lambda>w2.
      \<lceil>merge_int64_by_ints w1 w2 v \<and> aligned_4 p\<rceil>\<^sub>p &&
        (store_uint p w1 \<star>\<^sub>p store_uint (p+4) w2)))"

definition storeaux_store_uint64_uint_rhs :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L" where
  "storeaux_store_uint64_uint_rhs p v =
    exp (\<lambda>w1. exp (\<lambda>w2.
      \<lceil>merge_int64_by_ints w1 w2 v \<and>
        0 \<le> v \<and> v \<le> Int64.max_unsigned \<and> aligned_4 p\<rceil>\<^sub>p &&
      (store_uint p w1 \<star>\<^sub>p store_uint (p+4) w2)))"

lemma storeaux_bytes4_to_store_uint_value:
  assumes valid: "isvalidptr_int p"
    and merged: "merge_int z1 z2 z3 z4 v"
    and range: "0 \<le> v \<and> v \<le> Int.max_unsigned"
  shows "store_bytes p 4 [z1,z2,z3,z4] |-- store_uint p v"
proof (unfold derivable1_def, intro allI impI)
  fix w
  assume bytes: "w \<in> store_bytes p 4 [z1,z2,z3,z4]"
  have stored: "w \<in> store_4byte p v"
    unfolding storeaux_4byte_vector_equation exp_def andp_def coq_prop_def
    apply (simp only: mem_Collect_eq)
    apply (rule exI[of _ "[z1,z2,z3,z4]"])
    using merged bytes merge_int_equiv_merge_n_bytes by (simp only: storeaux_length4 storeaux_length8; blast)
  show "w \<in> store_uint p v"
    using valid range stored unfolding store_uint_def andp_def coq_prop_def by blast
qed

lemma storeaux_store8_to_unsigned_words:
  assumes valid64: "isvalidptr_int64 p"
  shows "store_8byte p v |-- storeaux_store_unsigned_words_rhs p v"
proof (unfold derivable1_def, intro allI impI)
  fix w
  assume stored: "w \<in> store_8byte p v"
  obtain bs where merged8: "merge_n_bytes 8 bs v"
    and bytes: "w \<in> store_bytes p (length bs) bs"
    using stored unfolding storeaux_8byte_vector_equation exp_def
      andp_def coq_prop_def by blast
  have len: "length bs=8"
    using storeaux_merge_wf[OF merged8] unfolding vector_wf_def by simp
  obtain z1 z2 z3 z4 z5 z6 z7 z8 where
    shape: "bs=[z1,z2,z3,z4,z5,z6,z7,z8]"
    by (rule storeaux_length8_shape[OF len])
  have merge8: "merge_int64 z1 z2 z3 z4 z5 z6 z7 z8 v"
    using merged8 shape merge_int64_equiv_merge_n_bytes by blast
  let ?w1 = "unsigned_int_of_bytes z1 z2 z3 z4"
  let ?w2 = "unsigned_int_of_bytes z5 z6 z7 z8"
  have merge1: "merge_int z1 z2 z3 z4 ?w1" by (rule merge_int_unsigned_of_bytes)
  have merge2: "merge_int z5 z6 z7 z8 ?w2" by (rule merge_int_unsigned_of_bytes)
  have range1: "0 \<le> ?w1 \<and> ?w1 \<le> Int.max_unsigned"
    by (rule unsigned_int_of_bytes_range)
  have range2: "0 \<le> ?w2 \<and> ?w2 \<le> Int.max_unsigned"
    by (rule unsigned_int_of_bytes_range)
  have valid_words:
    "isvalidptr_int p \<and>
     isvalidptr_int (p+4)"
    by (rule storeaux_isvalidptr_int64_two_ints[OF valid64])
  have split:
    "store_bytes p 8 [z1,z2,z3,z4,z5,z6,z7,z8] |--
     store_bytes p 4 [z1,z2,z3,z4] \<star>\<^sub>p
       store_bytes (p+4) 4 [z5,z6,z7,z8]"
    using storeaux_store_bytes_split[of p "[z1,z2,z3,z4]" "[z5,z6,z7,z8]"]
    by (simp only: append.simps storeaux_length4 storeaux_length8 of_nat_numeral)
  have words:
    "store_bytes p 4 [z1,z2,z3,z4] \<star>\<^sub>p
       store_bytes (p+4) 4 [z5,z6,z7,z8] |--
     store_uint p ?w1 \<star>\<^sub>p store_uint (p+4) ?w2"
    by (rule derivable1_sepcon_mono[OF
          storeaux_bytes4_to_store_uint_value[OF valid_words[THEN conjunct1]
            merge1 range1]
          storeaux_bytes4_to_store_uint_value[OF valid_words[THEN conjunct2]
            merge2 range2]])
  have word_member: "w \<in> store_uint p ?w1 \<star>\<^sub>p store_uint (p+4) ?w2"
    using split words bytes shape len unfolding derivable1_def by metis
  have relation: "merge_int64_by_ints ?w1 ?w2 v"
    unfolding merge_int64_by_ints_def using merge1 merge2 merge8 by blast
  have align: "aligned_4 p" using valid64 unfolding isvalidptr_int64_def addr_max_unsigned_def ptr_size_def ptr_align_def by blast
  show "w \<in> storeaux_store_unsigned_words_rhs p v"
    unfolding storeaux_store_unsigned_words_rhs_def exp_def andp_def coq_prop_def
    apply (simp only: mem_Collect_eq)
    apply (rule exI[of _ ?w1], rule exI[of _ ?w2])
    using relation align word_member by blast
qed

lemma store_uint64_store_uint:
  "store_uint64 p v |-- storeaux_store_uint64_uint_rhs p v"
proof (unfold derivable1_def, intro allI impI)
  fix w
  assume source: "w \<in> store_uint64 p v"
  have valid: "isvalidptr_int64 p"
    and range: "0 \<le> v \<and> v \<le> Int64.max_unsigned"
    and bytes: "w \<in> store_8byte p v"
    using source unfolding store_uint64_def andp_def coq_prop_def by blast+
  obtain w1 w2 where relation: "merge_int64_by_ints w1 w2 v"
    and align: "aligned_4 p"
    and words: "w \<in> store_uint p w1 \<star>\<^sub>p store_uint (p+4) w2"
    using storeaux_store8_to_unsigned_words[OF valid] bytes
    unfolding storeaux_store_unsigned_words_rhs_def derivable1_def exp_def
      andp_def coq_prop_def by blast
  show "w \<in> storeaux_store_uint64_uint_rhs p v"
    unfolding storeaux_store_uint64_uint_rhs_def exp_def andp_def coq_prop_def
    apply (simp only: mem_Collect_eq)
    apply (rule exI[of _ w1], rule exI[of _ w2])
    using relation range align words by blast
qed

definition storeaux_store_int64_uint_rhs :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L" where
  "storeaux_store_int64_uint_rhs p v =
    exp (\<lambda>w1. exp (\<lambda>w2.
      \<lceil>merge_int64_by_ints w1 w2 v \<and>
        Int64.min_signed \<le> v \<and> v \<le> Int64.max_signed \<and>
        aligned_4 p\<rceil>\<^sub>p &&
      (store_uint p w1 \<star>\<^sub>p store_uint (p+4) w2)))"

lemma store_int64_store_uint:
  "store_int64 p v |-- storeaux_store_int64_uint_rhs p v"
proof (unfold derivable1_def, intro allI impI)
  fix w
  assume source: "w \<in> store_int64 p v"
  have valid: "isvalidptr_int64 p"
    and range: "Int64.min_signed \<le> v \<and> v \<le> Int64.max_signed"
    and bytes: "w \<in> store_8byte p v"
    using source unfolding store_int64_def andp_def coq_prop_def by blast+
  obtain w1 w2 where relation: "merge_int64_by_ints w1 w2 v"
    and align: "aligned_4 p"
    and words: "w \<in> store_uint p w1 \<star>\<^sub>p store_uint (p+4) w2"
    using storeaux_store8_to_unsigned_words[OF valid] bytes
    unfolding storeaux_store_unsigned_words_rhs_def derivable1_def exp_def
      andp_def coq_prop_def by blast
  show "w \<in> storeaux_store_int64_uint_rhs p v"
    unfolding storeaux_store_int64_uint_rhs_def exp_def andp_def coq_prop_def
    apply (simp only: mem_Collect_eq)
    apply (rule exI[of _ w1], rule exI[of _ w2])
    using relation range align words by blast
qed

definition storeaux_store_uint64_int_rhs :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L" where
  "storeaux_store_uint64_int_rhs p v =
    exp (\<lambda>w1. exp (\<lambda>w2.
      \<lceil>merge_int64_by_ints w1 w2 v \<and>
        0 \<le> v \<and> v \<le> Int64.max_unsigned \<and> aligned_4 p\<rceil>\<^sub>p &&
      (store_int p w1 \<star>\<^sub>p store_int (p+4) w2)))"

lemma store_uint64_store_int:
  "store_uint64 p v |-- storeaux_store_uint64_int_rhs p v"
proof (unfold derivable1_def, intro allI impI)
  fix w
  assume source: "w \<in> store_uint64 p v"
  have valid: "isvalidptr_int64 p"
    and range: "0 \<le> v \<and> v \<le> Int64.max_unsigned"
    and bytes: "w \<in> store_8byte p v"
    using source unfolding store_uint64_def andp_def coq_prop_def by blast+
  obtain w1 w2 where relation: "merge_int64_by_ints w1 w2 v"
    and align: "aligned_4 p"
    and words: "w \<in> store_int p w1 \<star>\<^sub>p store_int (p+4) w2"
    using storeaux_store8_to_signed_words[OF valid] bytes
    unfolding storeaux_store_signed_words_rhs_def derivable1_def exp_def
      andp_def coq_prop_def by blast
  show "w \<in> storeaux_store_uint64_int_rhs p v"
    unfolding storeaux_store_uint64_int_rhs_def exp_def andp_def coq_prop_def
    apply (simp only: mem_Collect_eq)
    apply (rule exI[of _ w1], rule exI[of _ w2])
    using relation range align words by blast
qed

lemma store_byte_store_byte_noninit:
  "store_byte p v |-- store_byte_noninit p"
  using mstore_mstore_noninit
  unfolding store_byte_def store_byte_noninit_def derivable1_def by blast

lemma store_byte_store_byte_noinit:
  "store_byte x v |-- store_byte_noninit x"
  by (rule store_byte_store_byte_noninit)

lemma store_bytes_weaken:
  "store_bytes x (length bs) bs |-- store_bytes_noninit x (length bs)"
  unfolding derivable1_def
proof (induction bs arbitrary: x)
  case Nil
  show ?case by (simp add: emp_def)
next
  case (Cons b bs)
  from Cons.IH[of "x + 1"] mstore_mstore_noninit[of x b]
  show ?case
    by (simp only: store_bytes.simps store_bytes_noninit.simps length_Cons;
        unfold sepcon_def; blast)
qed

lemma store_n_bytes_Z_weaken:
  "store_n_bytes_Z x n v |-- store_bytes_noninit x n"
proof (unfold derivable1_def, intro allI impI)
  fix m
  assume source: "m \<in> store_n_bytes_Z x n v"
  obtain bs where merged: "merge_n_bytes n bs v"
    and stored: "m \<in> store_n_bytes x n bs"
    using source unfolding store_n_bytes_Z_def exp_def andp_def coq_prop_def
    by blast
  have len: "length bs = n"
    using storeaux_merge_wf[OF merged] unfolding vector_wf_def by simp
  have "m \<in> store_bytes_noninit x (length bs)"
    using store_bytes_weaken[of x bs] stored len
    unfolding derivable1_def store_n_bytes_def by metis
  then show "m \<in> store_bytes_noninit x n" using len by simp
qed

lemma store_2byte_store_2byte_noinit:
  "store_2byte x v |-- store_2byte_noninit x"
proof -
  have initialized: "store_2byte x v |-- store_n_bytes_Z x 2 v"
    using store_2byte_equiv_store_n_bytes_Z unfolding logic_equiv_def by blast
  have undefined: "store_bytes_noninit x 2 = store_2byte_noninit x"
    by (simp add: store_2byte_noninit_def store_byte_noninit_def numeral_eq_Suc storeaux_sep_emp add.commute)
  show ?thesis using derivable1_trans[OF initialized store_n_bytes_Z_weaken]
    by (simp only: undefined)
qed

lemma store_4byte_store_4byte_noinit:
  "store_4byte x v |-- store_4byte_noninit x"
proof -
  have initialized: "store_4byte x v |-- store_n_bytes_Z x 4 v"
    using store_4byte_equiv_store_n_bytes_Z unfolding logic_equiv_def by blast
  have undefined: "store_bytes_noninit x 4 = store_4byte_noninit x"
    by (simp add: store_4byte_noninit_def store_byte_noninit_def numeral_eq_Suc storeaux_sep_emp add.commute)
  show ?thesis using derivable1_trans[OF initialized store_n_bytes_Z_weaken]
    by (simp only: undefined)
qed

lemma store_8byte_store_8byte_noinit:
  "store_8byte x v |-- store_8byte_noninit x"
proof -
  have initialized: "store_8byte x v |-- store_n_bytes_Z x 8 v"
    using store_8byte_equiv_store_n_bytes_Z unfolding logic_equiv_def by blast
  have undefined: "store_bytes_noninit x 8 = store_8byte_noninit x"
    by (simp add: store_8byte_noninit_def store_byte_noninit_def numeral_eq_Suc storeaux_sep_emp add.commute)
  show ?thesis using derivable1_trans[OF initialized store_n_bytes_Z_weaken]
    by (simp only: undefined)
qed

lemma store_bytes_store_bytes_noninit:
  "vector_wf n bs \<Longrightarrow> store_bytes x n bs |-- store_bytes_noninit x n"
  using store_bytes_weaken unfolding vector_wf_def by metis

lemma store_16byte_store_16byte_noinit:
  "store_16byte x v |-- store_16byte_noninit x"
proof -
  have representation: "store_16byte x v = store_n_bytes_Z x 16 v"
    by (simp only: store_16byte_def store_n_bytes_Z_def store_n_bytes_def)
  show ?thesis unfolding representation store_16byte_noninit_def
    by (rule store_n_bytes_Z_weaken)
qed

lemma store_ptr_undef_store_ptr:
  "store_ptr x v |-- undef_store_ptr x"
  using store_n_bytes_Z_weaken[of x ptr_size v]
  unfolding store_ptr_def undef_store_ptr_def derivable1_def andp_def coq_prop_def ptr_size_def
  by blast


lemma store_int_range:
  "store_int x v |-- \<lceil>Int.min_signed \<le> v \<and> v \<le> Int.max_signed\<rceil>\<^sub>p"
  unfolding store_int_def derivable1_def andp_def coq_prop_def by blast

lemma store_int_undef_store_int:
  "store_int x v |-- undef_store_int x"
  unfolding store_int_def undef_store_int_def undef_store_uint_def derivable1_def andp_def coq_prop_def
  using store_4byte_store_4byte_noinit unfolding derivable1_def by blast

lemma store_char_range:
  "store_char x v |-- \<lceil>Byte.min_signed \<le> v \<and> v \<le> Byte.max_signed\<rceil>\<^sub>p"
  unfolding store_char_def derivable1_def andp_def coq_prop_def by blast

lemma store_char_undef_store_char:
  "store_char x v |-- undef_store_char x"
  unfolding store_char_def undef_store_char_def undef_store_uchar_def derivable1_def andp_def coq_prop_def
  using mstore_mstore_noninit unfolding store_byte_def store_byte_noninit_def derivable1_def by blast

lemma store_short_range:
  "store_short x v |-- \<lceil>-32768 \<le> v \<and> v \<le> 32767\<rceil>\<^sub>p"
  unfolding store_short_def derivable1_def andp_def coq_prop_def by blast

lemma store_short_undef_store_short:
  "store_short x v |-- undef_store_short x"
  unfolding store_short_def undef_store_short_def undef_store_ushort_def derivable1_def andp_def coq_prop_def
  using store_2byte_store_2byte_noinit unfolding derivable1_def by blast

lemma store_int64_range:
  "store_int64 x v |-- \<lceil>Int64.min_signed \<le> v \<and> v \<le> Int64.max_signed\<rceil>\<^sub>p"
  unfolding store_int64_def derivable1_def andp_def coq_prop_def by blast

lemma store_int64_undef_store_int64:
  "store_int64 x v |-- undef_store_int64 x"
  unfolding store_int64_def undef_store_int64_def undef_store_uint64_def derivable1_def andp_def coq_prop_def
  using store_8byte_store_8byte_noinit unfolding derivable1_def by blast

lemma store_uint_range:
  "store_uint x v |-- \<lceil>0 \<le> v \<and> v \<le> Int.max_unsigned\<rceil>\<^sub>p"
  unfolding store_uint_def derivable1_def andp_def coq_prop_def by blast

lemma store_uint_undef_store_uint:
  "store_uint x v |-- undef_store_uint x"
  unfolding store_uint_def undef_store_int_def undef_store_uint_def derivable1_def andp_def coq_prop_def
  using store_4byte_store_4byte_noinit unfolding derivable1_def by blast

lemma store_uchar_range:
  "store_uchar x v |-- \<lceil>0 \<le> v \<and> v \<le> Byte.max_unsigned\<rceil>\<^sub>p"
  unfolding store_uchar_def derivable1_def andp_def coq_prop_def
    Byte.max_unsigned_def Byte.modulus_def by auto

lemma store_uchar_undef_store_uchar:
  "store_uchar x v |-- undef_store_uchar x"
  unfolding store_uchar_def undef_store_char_def undef_store_uchar_def derivable1_def andp_def coq_prop_def
  using mstore_mstore_noninit unfolding store_byte_def store_byte_noninit_def derivable1_def by blast

lemma store_ushort_range:
  "store_ushort x v |-- \<lceil>0 \<le> v \<and> v \<le> 65535\<rceil>\<^sub>p"
  unfolding store_ushort_def derivable1_def andp_def coq_prop_def by blast

lemma store_bool_undef_store_bool:
  "store_bool x v |-- undef_store_bool x"
  unfolding store_bool_def undef_store_bool_def derivable1_def andp_def coq_prop_def
  using mstore_mstore_noninit unfolding store_byte_def store_byte_noninit_def derivable1_def by blast

lemma valid_store_bool:
  "store_bool x v |-- \<lceil>0 \<le> v \<and> v \<le> 1\<rceil>\<^sub>p"
  unfolding store_bool_def derivable1_def andp_def coq_prop_def by auto

lemma store_ushort_undef_store_ushort:
  "store_ushort x v |-- undef_store_ushort x"
  unfolding store_ushort_def undef_store_short_def undef_store_ushort_def derivable1_def andp_def coq_prop_def
  using store_2byte_store_2byte_noinit unfolding derivable1_def by blast

lemma store_uint64_range:
  "store_uint64 x v |-- \<lceil>0 \<le> v \<and> v \<le> Int64.max_unsigned\<rceil>\<^sub>p"
  unfolding store_uint64_def derivable1_def andp_def coq_prop_def by blast

lemma store_uint64_undef_store_uint64:
  "store_uint64 x v |-- undef_store_uint64 x"
  unfolding store_uint64_def undef_store_int64_def undef_store_uint64_def derivable1_def andp_def coq_prop_def
  using store_8byte_store_8byte_noinit unfolding derivable1_def by blast

lemma store_int128_range:
  "store_int128 x v |-- \<lceil>Int128.min_signed \<le> v \<and> v \<le> Int128.max_signed\<rceil>\<^sub>p"
  unfolding store_int128_def derivable1_def andp_def coq_prop_def by blast

lemma store_int128_undef_store_int128:
  "store_int128 x v |-- undef_store_int128 x"
  unfolding store_int128_def undef_store_int128_def undef_store_uint128_def derivable1_def andp_def coq_prop_def
  using store_16byte_store_16byte_noinit unfolding derivable1_def by blast

lemma store_uint128_range:
  "store_uint128 x v |-- \<lceil>0 \<le> v \<and> v \<le> Int128.max_unsigned\<rceil>\<^sub>p"
  unfolding store_uint128_def derivable1_def andp_def coq_prop_def by blast

lemma store_uint128_undef_store_uint128:
  "store_uint128 x v |-- undef_store_uint128 x"
  unfolding store_uint128_def undef_store_int128_def undef_store_uint128_def derivable1_def andp_def coq_prop_def
  using store_16byte_store_16byte_noinit unfolding derivable1_def by blast

lemma store_float_undef_store_float:
  "store_float x v |-- undef_store_float x"
proof (cases "bits_of_float_value v")
  case None
  then show ?thesis
    unfolding store_float_def undef_store_float_def None
      derivable1_def andp_def coq_prop_def by simp
next
  case (Some z)
  then show ?thesis
    unfolding store_float_def undef_store_float_def Some
      derivable1_def andp_def coq_prop_def
    using store_4byte_store_4byte_noinit unfolding derivable1_def
    by (simp only: option.simps; blast)
qed

lemma store_double_undef_store_double:
  "store_double x v |-- undef_store_double x"
proof (cases "bits_of_double_value v")
  case None
  then show ?thesis
    unfolding store_double_def undef_store_double_def None
      derivable1_def andp_def coq_prop_def by simp
next
  case (Some z)
  then show ?thesis
    unfolding store_double_def undef_store_double_def Some
      derivable1_def andp_def coq_prop_def
    using store_8byte_store_8byte_noinit unfolding derivable1_def
    by (simp only: option.simps; blast)
qed

lemma store_long_double_undef_store_long_double:
  "store_long_double x v |-- undef_store_long_double x"
proof (cases "bits_of_long_double_value v")
  case None
  then show ?thesis
    unfolding store_long_double_def undef_store_long_double_def None
      derivable1_def andp_def coq_prop_def by simp
next
  case (Some z)
  then show ?thesis
    unfolding store_long_double_def undef_store_long_double_def Some
      derivable1_def andp_def coq_prop_def
    using store_16byte_store_16byte_noinit unfolding derivable1_def
    by (simp only: option.simps; blast)
qed

lemma store_finite_float_undef_store_finite_float:
  "store_finite_float x v |-- undef_store_finite_float x"
  unfolding store_finite_float_def undef_store_finite_float_def
    derivable1_def andp_def coq_prop_def
  using store_float_undef_store_float unfolding derivable1_def by blast

lemma store_finite_double_undef_store_finite_double:
  "store_finite_double x v |-- undef_store_finite_double x"
  unfolding store_finite_double_def undef_store_finite_double_def
    derivable1_def andp_def coq_prop_def
  using store_double_undef_store_double unfolding derivable1_def by blast

lemma store_finite_long_double_undef_store_finite_long_double:
  "store_finite_long_double x v |-- undef_store_finite_long_double x"
  unfolding store_finite_long_double_def undef_store_finite_long_double_def
    derivable1_def andp_def coq_prop_def
  using store_long_double_undef_store_long_double unfolding derivable1_def by blast

lemma valid_store_float:
  "store_float x v |-- \<lceil>isvalidptr_float x\<rceil>\<^sub>p"
proof (cases "bits_of_float_value v")
  case None
  then show ?thesis
    unfolding store_float_def None derivable1_def andp_def coq_prop_def by simp
next
  case (Some z)
  then show ?thesis
    unfolding store_float_def Some derivable1_def andp_def coq_prop_def
    by (simp only: option.simps; blast)
qed

lemma valid_store_double:
  "store_double x v |-- \<lceil>isvalidptr_double x\<rceil>\<^sub>p"
proof (cases "bits_of_double_value v")
  case None
  then show ?thesis
    unfolding store_double_def None derivable1_def andp_def coq_prop_def by simp
next
  case (Some z)
  then show ?thesis
    unfolding store_double_def Some derivable1_def andp_def coq_prop_def
    by (simp only: option.simps; blast)
qed

lemma valid_store_long_double:
  "store_long_double x v |-- \<lceil>isvalidptr_long_double x\<rceil>\<^sub>p"
proof (cases "bits_of_long_double_value v")
  case None
  then show ?thesis
    unfolding store_long_double_def None derivable1_def andp_def coq_prop_def by simp
next
  case (Some z)
  then show ?thesis
    unfolding store_long_double_def Some derivable1_def andp_def coq_prop_def
    by (simp only: option.simps; blast)
qed

lemma valid_store_finite_float:
  "store_finite_float x v |--
    \<lceil>fp32_isFinite v \<and> isvalidptr_float x\<rceil>\<^sub>p"
  unfolding store_finite_float_def derivable1_def andp_def coq_prop_def
  using valid_store_float unfolding derivable1_def coq_prop_def by blast

lemma valid_store_finite_double:
  "store_finite_double x v |--
    \<lceil>fp64_isFinite v \<and> isvalidptr_double x\<rceil>\<^sub>p"
  unfolding store_finite_double_def derivable1_def andp_def coq_prop_def
  using valid_store_double unfolding derivable1_def coq_prop_def by blast

lemma valid_store_finite_long_double:
  "store_finite_long_double x v |--
    \<lceil>fp128_isFinite v \<and> isvalidptr_long_double x\<rceil>\<^sub>p"
  unfolding store_finite_long_double_def derivable1_def andp_def coq_prop_def
  using valid_store_long_double unfolding derivable1_def coq_prop_def by blast

lemma poly_store_poly_undef_store:
  "poly_store ty x v |-- poly_undef_store ty x"
proof (induction ty)
  case (FET_struct name)
  then show ?case by (simp add: poly_store_def poly_undef_store_def Invalid_store_def
        Invalid_undef_store_def derivable1_def coq_prop_def)
next
  case (FET_union name)
  then show ?case by (simp add: poly_store_def poly_undef_store_def Invalid_store_def
        Invalid_undef_store_def derivable1_def coq_prop_def)
next
  case (FET_enum name)
  then show ?case by (simp add: poly_store_def poly_undef_store_def Invalid_store_def
        Invalid_undef_store_def derivable1_def coq_prop_def)
next
  case (FET_alias name)
  then show ?case by (simp add: poly_store_def poly_undef_store_def Invalid_store_def
        Invalid_undef_store_def derivable1_def coq_prop_def)
next
  case FET_bool
  then show ?case by (simp add: poly_store_def poly_undef_store_def
        store_bool_undef_store_bool)
next
  case FET_int
  then show ?case by (simp add: poly_store_def poly_undef_store_def store_int_undef_store_int)
next
  case FET_char
  then show ?case by (simp add: poly_store_def poly_undef_store_def store_char_undef_store_char)
next
  case FET_int64
  then show ?case by (simp add: poly_store_def poly_undef_store_def store_int64_undef_store_int64)
next
  case FET_short
  then show ?case by (simp add: poly_store_def poly_undef_store_def store_short_undef_store_short)
next
  case FET_uint
  then show ?case by (simp add: poly_store_def poly_undef_store_def store_uint_undef_store_uint)
next
  case FET_uchar
  then show ?case by (simp add: poly_store_def poly_undef_store_def store_uchar_undef_store_uchar)
next
  case FET_uint64
  then show ?case by (simp add: poly_store_def poly_undef_store_def store_uint64_undef_store_uint64)
next
  case FET_int128
  then show ?case by (simp add: poly_store_def poly_undef_store_def
        store_int128_undef_store_int128)
next
  case FET_uint128
  then show ?case by (simp add: poly_store_def poly_undef_store_def
        store_uint128_undef_store_uint128)
next
  case FET_ushort
  then show ?case by (simp add: poly_store_def poly_undef_store_def store_ushort_undef_store_ushort)
next
  case FET_float
  then show ?case by (simp add: poly_store_def poly_undef_store_def
        store_float_undef_store_float)
next
  case FET_double
  then show ?case by (simp add: poly_store_def poly_undef_store_def
        store_double_undef_store_double)
next
  case FET_long_double
  then show ?case by (simp add: poly_store_def poly_undef_store_def
        store_long_double_undef_store_long_double)
next
  case FET_ptr
  show ?case
    using store_ptr_undef_store_ptr
    by (simp add: poly_store_def poly_undef_store_def)
qed

lemma typed_poly_store_poly_undef_store:
  "typed_poly_store ty x v |-- poly_undef_store ty x"
  using store_bool_undef_store_bool store_int_undef_store_int store_char_undef_store_char
    store_int64_undef_store_int64 store_short_undef_store_short
    store_uint_undef_store_uint store_uchar_undef_store_uchar
    store_uint64_undef_store_uint64 store_ushort_undef_store_ushort
    store_int128_undef_store_int128 store_uint128_undef_store_uint128
    store_float_undef_store_float store_double_undef_store_double
    store_long_double_undef_store_long_double store_ptr_undef_store_ptr
  unfolding typed_poly_store_def poly_undef_store_def derivable1_def coq_prop_def
  by (auto split: front_end_type.split front_end_type_value.split)

lemma storeaux_early_dup_store_byte_noninit:
  "store_byte_noninit x \<star>\<^sub>p store_byte_noninit x |-- \<lceil>False\<rceil>\<^sub>p"
  using dup_mstore_noninit
  unfolding store_byte_noninit_def derivable1_def sepcon_def coq_prop_def by blast

lemma dup_mstore:
  "mstore x v1 \<star>\<^sub>p mstore x v2 |-- \<lceil>False\<rceil>\<^sub>p"
proof -
  have "store_byte x v1 \<star>\<^sub>p store_byte x v2 |--
      store_byte_noninit x \<star>\<^sub>p store_byte_noninit x"
    using derivable1_sepcon_mono store_byte_store_byte_noninit by blast
  then show ?thesis using storeaux_early_dup_store_byte_noninit derivable1_trans
    unfolding store_byte_def by blast
qed

lemma dup_store_byte_noninit:
  "store_byte_noninit x \<star>\<^sub>p store_byte_noninit x |-- \<lceil>False\<rceil>\<^sub>p"
  by (rule storeaux_early_dup_store_byte_noninit)

lemma dup_store_byte:
  "store_byte x v1 \<star>\<^sub>p store_byte x v2 |-- \<lceil>False\<rceil>\<^sub>p"
  unfolding store_byte_def by (rule dup_mstore)

lemma false_sepcon_elim:
  "\<lceil>False\<rceil>\<^sub>p \<star>\<^sub>p Q |-- \<lceil>False\<rceil>\<^sub>p"
  unfolding derivable1_def sepcon_def coq_prop_def by blast

lemma dup_sepcon_prefix:
  assumes duplicate: "P \<star>\<^sub>p P |-- \<lceil>False\<rceil>\<^sub>p"
  shows "(P \<star>\<^sub>p Q) \<star>\<^sub>p (P \<star>\<^sub>p R) |-- \<lceil>False\<rceil>\<^sub>p"
proof -
  have first:
      "(P \<star>\<^sub>p Q) \<star>\<^sub>p (P \<star>\<^sub>p R) |--
       P \<star>\<^sub>p (Q \<star>\<^sub>p (P \<star>\<^sub>p R))"
    by (rule isabelle_sepcon_assoc_left_to_right)
  have swapped: "Q \<star>\<^sub>p (P \<star>\<^sub>p R) |-- P \<star>\<^sub>p (Q \<star>\<^sub>p R)"
    using logic_equiv_sepcon_swap unfolding logic_equiv_def by blast
  have lifted:
      "P \<star>\<^sub>p (Q \<star>\<^sub>p (P \<star>\<^sub>p R)) |--
       P \<star>\<^sub>p (P \<star>\<^sub>p (Q \<star>\<^sub>p R))"
    by (rule derivable1_sepcon_mono[OF derivable1_refl swapped])
  have associated:
      "P \<star>\<^sub>p (P \<star>\<^sub>p (Q \<star>\<^sub>p R)) |--
       (P \<star>\<^sub>p P) \<star>\<^sub>p (Q \<star>\<^sub>p R)"
    by (rule derivable1_sepcon_assoc1)
  have contradiction:
      "(P \<star>\<^sub>p P) \<star>\<^sub>p (Q \<star>\<^sub>p R) |--
       \<lceil>False\<rceil>\<^sub>p \<star>\<^sub>p (Q \<star>\<^sub>p R)"
    by (rule derivable1_sepcon_mono[OF duplicate derivable1_refl])
  show ?thesis
    by (rule derivable1_trans[OF first],
        rule derivable1_trans[OF lifted],
        rule derivable1_trans[OF associated],
        rule derivable1_trans[OF contradiction false_sepcon_elim])
qed

lemma dup_store_2bytes_noninit:
  "store_2byte_noninit x \<star>\<^sub>p store_2byte_noninit x |-- \<lceil>False\<rceil>\<^sub>p"
  apply (simp only: store_2byte_noninit_def store_bytes_noninit.simps
      numeral_eq_Suc)
  by (rule dup_sepcon_prefix[OF dup_store_byte_noninit])

lemma dup_store_2bytes:
  "store_2byte x v1 \<star>\<^sub>p store_2byte x v2 |-- \<lceil>False\<rceil>\<^sub>p"
proof -
  have weaken1: "store_2byte x v1 |-- store_2byte_noninit x"
    by (rule store_2byte_store_2byte_noinit)
  have weaken2: "store_2byte x v2 |-- store_2byte_noninit x"
    by (rule store_2byte_store_2byte_noinit)
  show ?thesis by (rule derivable1_trans[OF
        derivable1_sepcon_mono[OF weaken1 weaken2]
        dup_store_2bytes_noninit])
qed

lemma dup_store_4bytes_noninit:
  "store_4byte_noninit x \<star>\<^sub>p store_4byte_noninit x |-- \<lceil>False\<rceil>\<^sub>p"
  apply (simp only: store_4byte_noninit_def store_bytes_noninit.simps
      numeral_eq_Suc)
  by (rule dup_sepcon_prefix[OF dup_store_byte_noninit])

lemma dup_store_4bytes:
  "store_4byte x v1 \<star>\<^sub>p store_4byte x v2 |-- \<lceil>False\<rceil>\<^sub>p"
proof -
  have weaken1: "store_4byte x v1 |-- store_4byte_noninit x"
    by (rule store_4byte_store_4byte_noinit)
  have weaken2: "store_4byte x v2 |-- store_4byte_noninit x"
    by (rule store_4byte_store_4byte_noinit)
  show ?thesis by (rule derivable1_trans[OF
        derivable1_sepcon_mono[OF weaken1 weaken2]
        dup_store_4bytes_noninit])
qed

lemma dup_store_8bytes_noninit:
  "store_8byte_noninit x \<star>\<^sub>p store_8byte_noninit x |-- \<lceil>False\<rceil>\<^sub>p"
  apply (simp only: store_8byte_noninit_def store_bytes_noninit.simps
      numeral_eq_Suc)
  by (rule dup_sepcon_prefix[OF dup_store_byte_noninit])

lemma dup_store_8bytes:
  "store_8byte x v1 \<star>\<^sub>p store_8byte x v2 |-- \<lceil>False\<rceil>\<^sub>p"
proof -
  have weaken1: "store_8byte x v1 |-- store_8byte_noninit x"
    by (rule store_8byte_store_8byte_noinit)
  have weaken2: "store_8byte x v2 |-- store_8byte_noninit x"
    by (rule store_8byte_store_8byte_noinit)
  show ?thesis by (rule derivable1_trans[OF
        derivable1_sepcon_mono[OF weaken1 weaken2]
        dup_store_8bytes_noninit])
qed

lemma dup_undef_store_int:
  "undef_store_int x \<star>\<^sub>p undef_store_int x |-- \<lceil>False\<rceil>\<^sub>p"
proof -
  have erase: "undef_store_int x |-- store_4byte_noninit x"
    unfolding undef_store_int_def undef_store_uint_def derivable1_def andp_def by blast
  show ?thesis
    by (rule derivable1_trans[OF derivable1_sepcon_mono[OF erase erase]
          dup_store_4bytes_noninit])
qed

lemma dup_store_int:
  "store_int x v1 \<star>\<^sub>p store_int x v2 |-- \<lceil>False\<rceil>\<^sub>p"
proof -
  have weaken: "store_int x v |-- undef_store_int x" for v
    using store_4byte_store_4byte_noinit
    unfolding store_int_def undef_store_int_def undef_store_uint_def derivable1_def andp_def coq_prop_def by blast
  show ?thesis by (rule derivable1_trans[OF
    derivable1_sepcon_mono[OF weaken weaken] dup_undef_store_int])
qed

lemma dup_undef_store_ptr:
  "undef_store_ptr x \<star>\<^sub>p undef_store_ptr x |-- \<lceil>False\<rceil>\<^sub>p"
proof -
  obtain n where size: "ptr_size = Suc n"
    using ptr_size_pos unfolding ptr_size_Z_def CArch_Operations.ptr_size_Z_def
      ptr_size_def by (cases arch_ptr_size) auto
  have erase: "undef_store_ptr x |-- store_bytes_noninit x ptr_size"
    unfolding undef_store_ptr_def derivable1_def andp_def coq_prop_def ptr_size_def by blast
  have duplicate: "store_bytes_noninit x ptr_size \<star>\<^sub>p
      store_bytes_noninit x ptr_size |-- \<lceil>False\<rceil>\<^sub>p"
    unfolding size store_bytes_noninit.simps
    by (rule dup_sepcon_prefix[OF dup_store_byte_noninit, unfolded store_byte_noninit_def])
  show ?thesis
    by (rule derivable1_trans[OF derivable1_sepcon_mono[OF erase erase] duplicate])
qed


lemma dup_store_ptr:
  "store_ptr x v1 \<star>\<^sub>p store_ptr x v2 |-- \<lceil>False\<rceil>\<^sub>p"
  by (rule derivable1_trans[OF
        derivable1_sepcon_mono[OF store_ptr_undef_store_ptr
          store_ptr_undef_store_ptr]
        dup_undef_store_ptr])

lemma store_byte_cast:
  "store_byte x v |-- store_byte x (signed_last_nbits v 8)"
  by (rule store_byte_eqm, rule UByte_cast_correct)

lemma store_byte_cast':
  "store_byte x v |-- store_byte x (unsigned_last_nbits v 8)"
  by (rule store_byte_eqm, rule Byte_cast_correct)

lemma store_char_cast:
  "store_char x v |-- store_uchar x (unsigned_last_nbits v 8)"
proof -
  have byte: "store_byte x v |-- store_byte x (unsigned_last_nbits v 8)"
    by (rule store_byte_eqm[OF byte_eqm_unsigned_last_8])
  have range: "0 \<le> unsigned_last_nbits v 8 \<and>
      unsigned_last_nbits v 8 \<le> 255"
    using unsigned_Lastnbits_range[of 8 v]
    by (simp add: pow2_def zpow_def)
  show ?thesis using byte range
    unfolding store_char_def store_uchar_def derivable1_def andp_def
      coq_prop_def by blast
qed

lemma store_uchar_cast:
  "store_uchar x v |-- store_char x (signed_last_nbits v 8)"
proof -
  have byte: "store_byte x v |-- store_byte x (signed_last_nbits v 8)"
    by (rule store_byte_eqm[OF byte_eqm_signed_last_8])
  have range: "Byte.min_signed \<le> signed_last_nbits v 8 \<and>
      signed_last_nbits v 8 \<le> Byte.max_signed"
    using signed_Lastnbits_range[of 8 v]
    by (simp add: pow2_def zpow_def Byte.min_signed_def Byte.max_signed_def Byte.half_modulus_def Byte.modulus_def)
  show ?thesis using byte range
    unfolding store_char_def store_uchar_def derivable1_def andp_def
      coq_prop_def by blast
qed

lemma storeaux_length2_shape:
  assumes "length bs = 2"
  obtains b1 b2 where "bs = [b1,b2]"
proof -
  obtain b1 bs1 where first: "bs = b1 # bs1" using assms by (cases bs; auto)
  obtain b2 bs2 where second: "bs1 = b2 # bs2"
    using assms first by (cases bs1; auto)
  have "bs2 = []" using assms first second by (cases bs2; auto)
  with first second show thesis by (intro that; simp)
qed

lemma merge_n_bytes_2_value_eqm:
  assumes value_relation: "v mod (2^16) = v2 mod (2^16)"
    and merged: "merge_n_bytes 2 bs v"
  shows "merge_n_bytes 2 bs v2"
proof -
  have len: "length bs = 2"
    using storeaux_merge_wf[OF merged] unfolding vector_wf_def by simp
  then obtain b1 b2 where shape: "bs = [b1,b2]"
    by (rule storeaux_length2_shape)
  have short: "merge_short b1 b2 v"
    using merged shape merge_short_equiv_merge_n_bytes by blast
  have "merge_short b1 b2 v2"
    by (rule merge_short_value_eqm[OF value_relation short])
  then show ?thesis using shape merge_short_equiv_merge_n_bytes by blast
qed

lemma store_2byte_cong:
  assumes "v mod (2^16) = v2 mod (2^16)"
  shows "store_2byte x v = store_2byte x v2"
  unfolding storeaux_2byte_vector_equation
    exp_def andp_def coq_prop_def
  using merge_n_bytes_2_value_eqm[OF assms]
    merge_n_bytes_2_value_eqm[OF assms[symmetric]]
  by blast

lemma store_short_cast:
  "store_short x v |-- store_ushort x (unsigned_last_nbits v 16)"
proof -
  have storage:
      "store_2byte x v = store_2byte x (unsigned_last_nbits v 16)"
    apply (rule store_2byte_cong)
    using unsigned_Lastnbits_mod_correct[of 16 v]
    by (simp add: pow2_def zpow_def)
  have range: "0 \<le> unsigned_last_nbits v 16 \<and>
      unsigned_last_nbits v 16 \<le> 65535"
    using unsigned_Lastnbits_range[of 16 v]
    by (simp add: pow2_def zpow_def)
  show ?thesis using storage range
    unfolding store_short_def store_ushort_def derivable1_def andp_def
      coq_prop_def by blast
qed

lemma store_ushort_cast:
  "store_ushort x v |-- store_short x (signed_last_nbits v 16)"
proof -
  have storage:
      "store_2byte x v = store_2byte x (signed_last_nbits v 16)"
    apply (rule store_2byte_cong)
    using signed_Lastnbits_mod_correct[of 16 v]
    by (simp add: pow2_def zpow_def)
  have range: "-32768 \<le> signed_last_nbits v 16 \<and>
      signed_last_nbits v 16 \<le> 32767"
    using signed_Lastnbits_range[of 16 v]
    by (simp add: pow2_def zpow_def)
  show ?thesis using storage range
    unfolding store_short_def store_ushort_def derivable1_def andp_def
      coq_prop_def by blast
qed

lemma storeaux_length4_shape:
  assumes "length bs = 4"
  obtains b1 b2 b3 b4 where "bs = [b1,b2,b3,b4]"
proof -
  obtain b1 bs1 where e1: "bs = b1 # bs1" using assms by (cases bs; auto)
  obtain b2 bs2 where e2: "bs1 = b2 # bs2" using assms e1 by (cases bs1; auto)
  obtain b3 bs3 where e3: "bs2 = b3 # bs3" using assms e1 e2 by (cases bs2; auto)
  obtain b4 bs4 where e4: "bs3 = b4 # bs4" using assms e1 e2 e3 by (cases bs3; auto)
  have "bs4 = []" using assms e1 e2 e3 e4 by (cases bs4; auto)
  with e1 e2 e3 e4 show thesis by (intro that; simp)
qed

lemma merge_n_bytes_4_value_eqm:
  assumes value_relation: "v mod (2^32) = v2 mod (2^32)"
    and merged: "merge_n_bytes 4 bs v"
  shows "merge_n_bytes 4 bs v2"
proof -
  have len: "length bs = 4"
    using storeaux_merge_wf[OF merged] unfolding vector_wf_def by simp
  then obtain b1 b2 b3 b4 where shape: "bs = [b1,b2,b3,b4]"
    by (rule storeaux_length4_shape)
  have word: "merge_int b1 b2 b3 b4 v"
    using merged shape merge_int_equiv_merge_n_bytes by blast
  have "merge_int b1 b2 b3 b4 v2"
    by (rule merge_int_value_eqm[OF value_relation word])
  then show ?thesis using shape merge_int_equiv_merge_n_bytes by blast
qed

lemma store_4byte_cong:
  assumes "v mod (2^32) = v2 mod (2^32)"
  shows "store_4byte x v = store_4byte x v2"
  unfolding storeaux_4byte_vector_equation
    exp_def andp_def coq_prop_def
  using merge_n_bytes_4_value_eqm[OF assms]
    merge_n_bytes_4_value_eqm[OF assms[symmetric]]
  by blast

lemma store_int_cast:
  "store_int x v |-- store_uint x (unsigned_last_nbits v 32)"
proof -
  have storage:
      "store_4byte x v = store_4byte x (unsigned_last_nbits v 32)"
    apply (rule store_4byte_cong)
    using unsigned_Lastnbits_mod_correct[of 32 v]
    by (simp add: pow2_def zpow_def)
  have range: "0 \<le> unsigned_last_nbits v 32 \<and>
      unsigned_last_nbits v 32 \<le> Int.max_unsigned"
    using unsigned_Lastnbits_range[of 32 v]
    by (simp add: pow2_def zpow_def Int.max_unsigned_def Int.half_modulus_def Int.modulus_def two_power_nat_def)
  show ?thesis using storage range
    unfolding store_int_def store_uint_def derivable1_def andp_def
      coq_prop_def by blast
qed

lemma store_uint_cast:
  "store_uint x v |-- store_int x (signed_last_nbits v 32)"
proof -
  have storage:
      "store_4byte x v = store_4byte x (signed_last_nbits v 32)"
    apply (rule store_4byte_cong)
    using signed_Lastnbits_mod_correct[of 32 v]
    by (simp add: pow2_def zpow_def)
  have range: "Int.min_signed \<le> signed_last_nbits v 32 \<and>
      signed_last_nbits v 32 \<le> Int.max_signed"
    using signed_Lastnbits_range[of 32 v]
    by (simp add: pow2_def zpow_def Int.min_signed_def Int.half_modulus_def Int.modulus_def two_power_nat_def Int.max_signed_def Int.half_modulus_def Int.modulus_def two_power_nat_def)
  show ?thesis using storage range
    unfolding store_int_def store_uint_def derivable1_def andp_def
      coq_prop_def by blast
qed

lemma merge_n_bytes_8_value_eqm:
  assumes value_relation: "v mod (2^64) = v2 mod (2^64)"
    and merged: "merge_n_bytes 8 bs v"
  shows "merge_n_bytes 8 bs v2"
proof -
  have len: "length bs = 8"
    using storeaux_merge_wf[OF merged] unfolding vector_wf_def by simp
  then obtain b1 b2 b3 b4 b5 b6 b7 b8 where
      shape: "bs = [b1,b2,b3,b4,b5,b6,b7,b8]"
    by (rule storeaux_length8_shape)
  have word: "merge_int64 b1 b2 b3 b4 b5 b6 b7 b8 v"
    using merged shape merge_int64_equiv_merge_n_bytes by blast
  have "merge_int64 b1 b2 b3 b4 b5 b6 b7 b8 v2"
    by (rule merge_int64_value_eqm[OF value_relation word])
  then show ?thesis using shape merge_int64_equiv_merge_n_bytes by blast
qed

lemma store_8byte_cong:
  assumes "v mod (2^64) = v2 mod (2^64)"
  shows "store_8byte x v = store_8byte x v2"
  unfolding storeaux_8byte_vector_equation
    exp_def andp_def coq_prop_def
  using merge_n_bytes_8_value_eqm[OF assms]
    merge_n_bytes_8_value_eqm[OF assms[symmetric]]
  by blast

lemma store_int64_cast:
  "store_int64 x v |-- store_uint64 x (unsigned_last_nbits v 64)"
proof -
  have storage:
      "store_8byte x v = store_8byte x (unsigned_last_nbits v 64)"
    apply (rule store_8byte_cong)
    using unsigned_Lastnbits_mod_correct[of 64 v]
    by (simp add: pow2_def zpow_def)
  have range: "0 \<le> unsigned_last_nbits v 64 \<and>
      unsigned_last_nbits v 64 \<le> Int64.max_unsigned"
    using unsigned_Lastnbits_range[of 64 v]
    by (simp add: pow2_def zpow_def Int64.max_unsigned_def Int64.half_modulus_def Int64.modulus_def two_power_nat_def)
  show ?thesis using storage range
    unfolding store_int64_def store_uint64_def derivable1_def andp_def
      coq_prop_def by blast
qed

lemma store_uint64_cast:
  "store_uint64 x v |-- store_int64 x (signed_last_nbits v 64)"
proof -
  have storage:
      "store_8byte x v = store_8byte x (signed_last_nbits v 64)"
    apply (rule store_8byte_cong)
    using signed_Lastnbits_mod_correct[of 64 v]
    by (simp add: pow2_def zpow_def)
  have range: "Int64.min_signed \<le> signed_last_nbits v 64 \<and>
      signed_last_nbits v 64 \<le> Int64.max_signed"
    using signed_Lastnbits_range[of 64 v]
    by (simp add: pow2_def zpow_def Int64.min_signed_def Int64.half_modulus_def Int64.modulus_def two_power_nat_def Int64.max_signed_def Int64.half_modulus_def Int64.modulus_def two_power_nat_def)
  show ?thesis using storage range
    unfolding store_int64_def store_uint64_def derivable1_def andp_def
      coq_prop_def by blast
qed

lemma valid_store_char:
  "store_char x v |-- \<lceil>(Byte.min_signed \<le> v \<and> v \<le> Byte.max_signed) \<and> isvalidptr_char x\<rceil>\<^sub>p"
  unfolding store_char_def derivable1_def andp_def coq_prop_def by blast

lemma valid_store_uchar:
  "store_uchar x v |-- \<lceil>(0 \<le> v \<and> v \<le> Byte.max_unsigned) \<and> isvalidptr_char x\<rceil>\<^sub>p"
  unfolding store_uchar_def derivable1_def andp_def coq_prop_def by (auto simp: Byte.max_unsigned_def Byte.modulus_def)

lemma valid_undef_store_char:
  "undef_store_char x |-- \<lceil>isvalidptr_char x\<rceil>\<^sub>p"
  unfolding undef_store_char_def undef_store_uchar_def derivable1_def andp_def coq_prop_def by blast

lemma valid_undef_store_uchar:
  "undef_store_uchar x |-- \<lceil>isvalidptr_char x\<rceil>\<^sub>p"
  unfolding undef_store_uchar_def derivable1_def andp_def coq_prop_def by blast

lemma valid_store_short:
  "store_short x v |-- \<lceil>(-32768 \<le> v \<and> v \<le> 32767) \<and> isvalidptr_short x\<rceil>\<^sub>p"
  unfolding store_short_def derivable1_def andp_def coq_prop_def by blast

lemma valid_store_ushort:
  "store_ushort x v |-- \<lceil>(0 \<le> v \<and> v \<le> 65535) \<and> isvalidptr_short x\<rceil>\<^sub>p"
  unfolding store_ushort_def derivable1_def andp_def coq_prop_def by blast

lemma valid_undef_store_short:
  "undef_store_short x |-- \<lceil>isvalidptr_short x\<rceil>\<^sub>p"
  unfolding undef_store_short_def undef_store_ushort_def derivable1_def andp_def coq_prop_def by blast

lemma valid_undef_store_ushort:
  "undef_store_ushort x |-- \<lceil>isvalidptr_short x\<rceil>\<^sub>p"
  unfolding undef_store_ushort_def derivable1_def andp_def coq_prop_def by blast

lemma valid_store_int:
  "store_int x v |-- \<lceil>(Int.min_signed \<le> v \<and> v \<le> Int.max_signed) \<and> isvalidptr_int x\<rceil>\<^sub>p"
  unfolding store_int_def derivable1_def andp_def coq_prop_def by blast

lemma valid_store_uint:
  "store_uint x v |-- \<lceil>(0 \<le> v \<and> v \<le> Int.max_unsigned) \<and> isvalidptr_int x\<rceil>\<^sub>p"
  unfolding store_uint_def derivable1_def andp_def coq_prop_def by blast

lemma valid_undef_store_int:
  "undef_store_int x |-- \<lceil>isvalidptr_int x\<rceil>\<^sub>p"
  unfolding undef_store_int_def undef_store_uint_def derivable1_def andp_def coq_prop_def by blast

lemma valid_undef_store_uint:
  "undef_store_uint x |-- \<lceil>isvalidptr_int x\<rceil>\<^sub>p"
  unfolding undef_store_uint_def derivable1_def andp_def coq_prop_def by blast

lemma valid_store_int64:
  "store_int64 x v |-- \<lceil>(Int64.min_signed \<le> v \<and> v \<le> Int64.max_signed) \<and> isvalidptr_int64 x\<rceil>\<^sub>p"
  unfolding store_int64_def derivable1_def andp_def coq_prop_def by blast

lemma valid_store_uint64:
  "store_uint64 x v |-- \<lceil>(0 \<le> v \<and> v \<le> Int64.max_unsigned) \<and> isvalidptr_int64 x\<rceil>\<^sub>p"
  unfolding store_uint64_def derivable1_def andp_def coq_prop_def by blast

lemma valid_store_int128:
  "store_int128 x v |-- \<lceil>(Int128.min_signed \<le> v \<and> v \<le> Int128.max_signed) \<and> isvalidptr_int128 x\<rceil>\<^sub>p"
  unfolding store_int128_def derivable1_def andp_def coq_prop_def by blast

lemma valid_store_uint128:
  "store_uint128 x v |-- \<lceil>(0 \<le> v \<and> v \<le> Int128.max_unsigned) \<and> isvalidptr_int128 x\<rceil>\<^sub>p"
  unfolding store_uint128_def derivable1_def andp_def coq_prop_def by blast

lemma valid_undef_store_int64:
  "undef_store_int64 x |-- \<lceil>isvalidptr_int64 x\<rceil>\<^sub>p"
  unfolding undef_store_int64_def undef_store_uint64_def derivable1_def andp_def coq_prop_def by blast

lemma valid_undef_store_uint64:
  "undef_store_uint64 x |-- \<lceil>isvalidptr_int64 x\<rceil>\<^sub>p"
  unfolding undef_store_uint64_def derivable1_def andp_def coq_prop_def by blast

lemma valid_undef_store_int128:
  "undef_store_int128 x |-- \<lceil>isvalidptr_int128 x\<rceil>\<^sub>p"
  unfolding undef_store_int128_def undef_store_uint128_def derivable1_def andp_def coq_prop_def by blast

lemma valid_undef_store_uint128:
  "undef_store_uint128 x |-- \<lceil>isvalidptr_int128 x\<rceil>\<^sub>p"
  unfolding undef_store_uint128_def derivable1_def andp_def coq_prop_def by blast

lemma valid_store_ptr:
  "store_ptr x v |-- \<lceil>isvalidptr x \<and> valid_ptr_value v\<rceil>\<^sub>p"
  unfolding store_ptr_def
    derivable1_def andp_def coq_prop_def by blast

lemma valid_undef_store_ptr:
  "undef_store_ptr x |-- \<lceil>isvalidptr x\<rceil>\<^sub>p"
  unfolding undef_store_ptr_def
    derivable1_def andp_def coq_prop_def by blast

fun consecutive_addresses :: "addr \<Rightarrow> nat \<Rightarrow> addr list" where
  "consecutive_addresses x 0 = []"
| "consecutive_addresses x (Suc n) = x # consecutive_addresses (x+1) n"

lemma consecutive_addresses_lower_bound:
  assumes "y \<in> set (consecutive_addresses x n)"
  shows "x \<le> y"
  using assms
proof (induction n arbitrary: x)
  case 0
  then show ?case by simp
next
  case (Suc n)
  from Suc.prems have "y=x \<or> y \<in> set (consecutive_addresses (x+1) n)"
    by simp
  then show ?case
  proof
    assume "y=x"
    then show ?thesis by simp
  next
    assume tail: "y \<in> set (consecutive_addresses (x+1) n)"
    have "x+1 \<le> y" by (rule Suc.IH[OF tail])
    then show ?thesis by linarith
  qed
qed

lemma consecutive_addresses_interval:
  assumes "0 \<le> x" "x + int n - 1 \<le> addr_max_unsigned"
  shows "interval_list 0 0 addr_max_unsigned (consecutive_addresses x n)"
  using assms
proof (induction n arbitrary: x)
  case 0
  show ?case
    by (simp only: consecutive_addresses.simps;
        rule ListLib.interval_list_nil)
next
  case (Suc n)
  have tail_bounds: "0 \<le> x+1"
      "x+1 + int n - 1 \<le> addr_max_unsigned"
    using Suc.prems by simp_all
  have tail:
    "interval_list 0 0 addr_max_unsigned (consecutive_addresses (x+1) n)"
    by (rule Suc.IH[OF tail_bounds])
  have separated:
    "list_all (\<lambda>y. x+0<y \<or> y+0<x)
      (consecutive_addresses (x+1) n)"
  proof (unfold list_all_iff, intro ballI)
    fix y
    assume member: "y \<in> set (consecutive_addresses (x+1) n)"
    have "x+1 \<le> y"
      by (rule consecutive_addresses_lower_bound[OF member])
    then show "x+0<y \<or> y+0<x" by linarith
  qed
  show ?case
    apply simp
    apply (rule ListLib.interval_list_cons[OF tail])
    using Suc.prems separated by auto
qed

lemma store_bytes_noninit_to_align_list:
  assumes "0 \<le> x" "x + int n - 1 \<le> addr_max_unsigned"
  shows "store_bytes_noninit x n |-- store_align_list (consecutive_addresses x n)"
  using assms
proof (induction n arbitrary: x)
  case 0
  then show ?case by (simp add: derivable1_refl)
next
  case (Suc n)
  have valid: "isvalidptr_char x"
    using Suc.prems by (simp add: isvalidptr_char_def addr_max_unsigned_def ptr_size_def ptr_align_def)
  have tail_bounds: "0 \<le> x+1" "x+1 + int n - 1 \<le> addr_max_unsigned"
    using Suc.prems by simp_all
  have tail: "store_bytes_noninit (x+1) n |--
      store_align_list (consecutive_addresses (x+1) n)"
    by (rule Suc.IH[OF tail_bounds])
  have spatial: "store_byte_noninit x \<star>\<^sub>p store_bytes_noninit (x+1) n |--
      store_byte_noninit x \<star>\<^sub>p
        store_align_list (consecutive_addresses (x+1) n)"
    by (rule derivable1_sepcon_mono[OF derivable1_refl tail])
  have spatial_unfolded:
      "mstore_noninit x \<star>\<^sub>p store_bytes_noninit (x+1) n |--
        mstore_noninit x \<star>\<^sub>p
          store_align_list (consecutive_addresses (x+1) n)"
    using spatial unfolding store_byte_noninit_def .
  show ?case
    unfolding store_bytes_noninit.simps consecutive_addresses.simps
      store_align_list.simps store_byte_noninit_def
    using spatial_unfolded valid
    unfolding derivable1_def andp_def coq_prop_def by blast
qed

lemma store_align_list_to_store_align_n:
  assumes "interval_list 0 0 addr_max_unsigned xs"
  shows "store_align_list xs |-- store_align_n (Zlength xs)"
  using assms
  unfolding derivable1_def store_align_n_def addr_max_unsigned_def ptr_size_def ptr_align_def exp_def andp_def coq_prop_def
  by blast

lemma consecutive_addresses_length [simp]:
  "length (consecutive_addresses x n) = n"
  by (induction n arbitrary: x; simp)

lemma guarded_store_bytes_noninit_align:
  fixes G :: bool
  assumes bounds: "G \<Longrightarrow> 0 \<le> x"
    "G \<Longrightarrow> x + int n - 1 \<le> addr_max_unsigned"
  shows "\<lceil>G\<rceil>\<^sub>p && store_bytes_noninit x n |-- store_align_n (int n)"
proof (unfold derivable1_def andp_def coq_prop_def, intro allI impI)
  fix w
  assume source: "w \<in> {w. w \<in> {w. G} \<and> w \<in> store_bytes_noninit x n}"
  have guard: G using source by blast
  have member: "w \<in> store_bytes_noninit x n" using source by blast
  have aligned:
    "w \<in> store_align_list (consecutive_addresses x n)"
  proof -
    have conversion:
      "store_bytes_noninit x n |-- store_align_list (consecutive_addresses x n)"
      by (rule store_bytes_noninit_to_align_list
          [OF bounds(1)[OF guard] bounds(2)[OF guard]])
    show ?thesis using conversion member unfolding derivable1_def by blast
  qed
  have interval:
    "interval_list 0 0 addr_max_unsigned (consecutive_addresses x n)"
    by (rule consecutive_addresses_interval
        [OF bounds(1)[OF guard] bounds(2)[OF guard]])
  have finish:
    "store_align_list (consecutive_addresses x n) |-- store_align_n (int n)"
    using store_align_list_to_store_align_n[OF interval]
    by (simp add: Zlength_def)
  show "w \<in> store_align_n (int n)"
    using finish aligned unfolding derivable1_def by blast
qed

lemma undef_store_char_align:
  "undef_store_char x |-- store_align_n 1"
proof -
  have byte_as_bytes: "store_byte_noninit x |-- store_bytes_noninit x 1"
    unfolding store_byte_noninit_def
    by (simp add: derivable1_sepcon_emp_r)
  have extend: "\<lceil>isvalidptr_char x\<rceil>\<^sub>p && store_byte_noninit x |--
      \<lceil>isvalidptr_char x\<rceil>\<^sub>p && store_bytes_noninit x 1"
    by (rule qcp_and_mono[OF derivable1_refl byte_as_bytes])
  have align: "\<lceil>isvalidptr_char x\<rceil>\<^sub>p && store_bytes_noninit x 1 |--
      store_align_n 1"
    using guarded_store_bytes_noninit_align
      [where G="isvalidptr_char x" and x=x and n=1]
    by (simp add: isvalidptr_char_def addr_max_unsigned_def ptr_size_def ptr_align_def)
  show ?thesis unfolding undef_store_char_def undef_store_uchar_def
    by (rule derivable1_trans[OF extend align])
qed

lemma store_char_align:
  "store_char x v |-- store_align_n 1"
  by (rule derivable1_trans[OF store_char_undef_store_char
        undef_store_char_align])

lemma store_byte_align1:
  assumes "isvalidptr_char x"
  shows "store_byte_noninit x |-- store_align_n 1"
proof -
  have introduce:
      "store_byte_noninit x |--
       \<lceil>isvalidptr_char x\<rceil>\<^sub>p && store_byte_noninit x"
    using assms unfolding derivable1_def andp_def coq_prop_def by blast
  have as_undef: "store_byte_noninit x |-- undef_store_char x"
    using introduce unfolding undef_store_char_def undef_store_uchar_def .
  show ?thesis by (rule derivable1_trans[OF as_undef undef_store_char_align])
qed

lemma undef_store_uchar_align:
  "undef_store_uchar x |-- store_align_n 1"
  using undef_store_char_align
  by (simp add: undef_store_char_def undef_store_uchar_def)

lemma store_uchar_align:
  "store_uchar x v |-- store_align_n 1"
  by (rule derivable1_trans[OF store_uchar_undef_store_uchar undef_store_uchar_align])

lemma undef_store_bool_align:
  "undef_store_bool x |-- store_align_n 1"
  unfolding undef_store_bool_def
  using undef_store_char_align
  unfolding undef_store_char_def undef_store_uchar_def derivable1_def andp_def coq_prop_def by blast

lemma store_bool_align:
  "store_bool x v |-- store_align_n 1"
  by (rule derivable1_trans[OF store_bool_undef_store_bool undef_store_bool_align])

lemma store_4byte_noninit_align4_support:
  assumes "isvalidptr_int x"
  shows "store_4byte_noninit x |-- store_align4_n 1"
  unfolding derivable1_def store_align4_n_def addr_max_unsigned_def ptr_size_def ptr_align_def exp_def
  apply (intro allI impI)
  subgoal premises prems for w
  proof -
    have interval: "interval_list 3 0 addr_max_unsigned [x]"
      apply (rule ListLib.interval_list_cons[OF ListLib.interval_list_nil])
      using assms unfolding isvalidptr_int_def addr_max_unsigned_def ptr_size_def ptr_align_def by simp_all
    have spatial: "w \<in> store_4byte_noninit x \<star>\<^sub>p emp"
      using derivable1_sepcon_emp_r prems
      unfolding derivable1_def by blast
    show ?thesis
      apply (simp only: mem_Collect_eq)
      apply (rule exI[of _ "[x]"])
      using assms interval[unfolded addr_max_unsigned_def] spatial
      by (simp add: store_align4_list.simps Zlength_def andp_def coq_prop_def)
  qed
  done

lemma store_4byte_noninit_align4:
  assumes "isvalidptr_int x"
  shows "store_4byte_noninit x |-- store_align4_n 1"
  by (rule store_4byte_noninit_align4_support[OF assms])

lemma undef_store_int_align4:
  "undef_store_int x |-- store_align4_n 1"
proof (unfold derivable1_def, intro allI impI)
  fix w
  assume source: "w \<in> undef_store_int x"
  have valid: "isvalidptr_int x"
    using source unfolding undef_store_int_def undef_store_uint_def andp_def coq_prop_def by blast
  have bytes: "w \<in> store_4byte_noninit x"
    using source unfolding undef_store_int_def undef_store_uint_def andp_def by blast
  show "w \<in> store_align4_n 1"
    using store_4byte_noninit_align4[OF valid] bytes
    unfolding derivable1_def by blast
qed

lemma store_int_align4:
  "store_int x v |-- store_align4_n 1"
  by (rule derivable1_trans[OF store_int_undef_store_int undef_store_int_align4])

lemma undef_store_uint_align4:
  "undef_store_uint x |-- store_align4_n 1"
  using undef_store_int_align4
  by (simp add: undef_store_int_def undef_store_uint_def)

lemma store_uint_align4:
  "store_uint x v |-- store_align4_n 1"
  by (rule derivable1_trans[OF store_uint_undef_store_uint undef_store_uint_align4])

lemma sepcon_left_pure:
  "\<lceil>P\<rceil>\<^sub>p \<star>\<^sub>p Q |-- \<lceil>P\<rceil>\<^sub>p"
  unfolding derivable1_def sepcon_def coq_prop_def by blast

lemma sepcon_right_pure:
  "Q \<star>\<^sub>p \<lceil>P\<rceil>\<^sub>p |-- \<lceil>P\<rceil>\<^sub>p"
  unfolding derivable1_def sepcon_def coq_prop_def by blast

lemma storeaux_noninit4_equation:
  "store_4byte_noninit x = store_bytes_noninit x 4"
  by (simp add: store_4byte_noninit_def store_byte_noninit_def numeral_eq_Suc storeaux_sep_emp add.commute)

lemma store_bytes_noninit_extract:
  assumes "k < n"
  shows "store_bytes_noninit x n |--
    store_byte_noninit (x + int k) \<star>\<^sub>p truep"
  using assms
proof (induction n arbitrary: x k)
  case 0
  then show ?case by simp
next
  case (Suc n)
  show ?case
  proof (cases k)
    case 0
    have tail_true: "store_bytes_noninit (x + 1) n |-- (TT)"
      by (rule derivable1_truep_intros)
    show ?thesis
      unfolding 0 store_bytes_noninit.simps store_byte_noninit_def
      apply simp
      by (rule derivable1_sepcon_mono[OF derivable1_refl tail_true])
  next
    case (Suc k')
    have lt: "k' < n" using Suc.prems unfolding Suc by simp
    have tail:
      "store_bytes_noninit (x + 1) n |--
       store_byte_noninit ((x + 1) + int k') \<star>\<^sub>p truep"
      by (rule Suc.IH[OF lt])
    have lifted:
      "store_byte_noninit x \<star>\<^sub>p store_bytes_noninit (x + 1) n |--
       store_byte_noninit x \<star>\<^sub>p
         (store_byte_noninit ((x + 1) + int k') \<star>\<^sub>p truep)"
      by (rule derivable1_sepcon_mono[OF derivable1_refl tail])
    have swapped:
      "store_byte_noninit x \<star>\<^sub>p
         (store_byte_noninit ((x + 1) + int k') \<star>\<^sub>p truep) |--
       store_byte_noninit ((x + 1) + int k') \<star>\<^sub>p
         (store_byte_noninit x \<star>\<^sub>p truep)"
      using logic_equiv_sepcon_swap unfolding logic_equiv_def by blast
    have discard_tail:
      "store_byte_noninit ((x + 1) + int k') \<star>\<^sub>p
         (store_byte_noninit x \<star>\<^sub>p truep) |--
       store_byte_noninit ((x + 1) + int k') \<star>\<^sub>p truep"
      by (rule derivable1_sepcon_mono[OF derivable1_refl
            derivable1_truep_intros])
    have result:
      "store_byte_noninit x \<star>\<^sub>p store_bytes_noninit (x + 1) n |--
       store_byte_noninit ((x + 1) + int k') \<star>\<^sub>p truep"
      by (rule derivable1_trans[OF lifted],
          rule derivable1_trans[OF swapped discard_tail])
    show ?thesis
      using result
      unfolding Suc store_bytes_noninit.simps store_byte_noninit_def
      by (simp add: add.assoc)
  qed
qed

lemma store_bytes_noninit_overlap_false:
  assumes "k < n" "j < m" "x + int k = y + int j"
  shows "store_bytes_noninit x n \<star>\<^sub>p store_bytes_noninit y m |--
    \<lceil>False\<rceil>\<^sub>p"
proof -
  have left: "store_bytes_noninit x n |--
      store_byte_noninit (x + int k) \<star>\<^sub>p truep"
    by (rule store_bytes_noninit_extract[OF assms(1)])
  have right: "store_bytes_noninit y m |--
      store_byte_noninit (y + int j) \<star>\<^sub>p truep"
    by (rule store_bytes_noninit_extract[OF assms(2)])
  have normalized:
    "store_bytes_noninit x n \<star>\<^sub>p store_bytes_noninit y m |--
     (store_byte_noninit (x + int k) \<star>\<^sub>p truep) \<star>\<^sub>p
     (store_byte_noninit (x + int k) \<star>\<^sub>p truep)"
    using derivable1_sepcon_mono[OF left right] assms(3) by simp
  show ?thesis
    by (rule derivable1_trans[OF normalized
          dup_sepcon_prefix[OF dup_store_byte_noninit]])
qed

lemma storeaux_early_store_4byte_valid:
  "store_4byte_noninit x \<star>\<^sub>p store_4byte_noninit y |--
    \<lceil>x + 3 < y \<or> y + 3 < x\<rceil>\<^sub>p"
proof (unfold derivable1_def, intro allI impI)
  fix w
  assume source:
    "w \<in> store_4byte_noninit x \<star>\<^sub>p store_4byte_noninit y"
  show "w \<in> \<lceil>x + 3 < y \<or> y + 3 < x\<rceil>\<^sub>p"
  proof (cases "x + 3 < y \<or> y + 3 < x")
    case True
    then show ?thesis unfolding coq_prop_def by simp
  next
    case False
    let ?z = "max x y"
    let ?k = "nat (?z - x)"
    let ?j = "nat (?z - y)"
    have k_nonnegative: "0 \<le> ?z - x" by simp
    have j_nonnegative: "0 \<le> ?z - y" by simp
    have k_int: "int ?k = ?z - x"
      using k_nonnegative by simp
    have j_int: "int ?j = ?z - y"
      using j_nonnegative by simp
    have k_lt: "?k < 4"
      using False k_int by (simp; linarith)
    have j_lt: "?j < 4"
      using False j_int by (simp; linarith)
    have same: "x + int ?k = y + int ?j"
      using k_int j_int by simp
    have contradiction:
      "store_4byte_noninit x \<star>\<^sub>p store_4byte_noninit y |--
       \<lceil>False\<rceil>\<^sub>p"
      unfolding storeaux_noninit4_equation
      by (rule store_bytes_noninit_overlap_false[OF k_lt j_lt same])
    have "w \<in> \<lceil>False\<rceil>\<^sub>p"
      using contradiction source unfolding derivable1_def by blast
    then show ?thesis unfolding coq_prop_def by blast
  qed
qed

lemma storeaux_early_store_align4_valid:
  "store_align4_list l \<star>\<^sub>p store_4byte_noninit x |--
    \<lceil>list_all (\<lambda>x'. x + 3 < x' \<or> x' + 3 < x) l\<rceil>\<^sub>p"
proof (induction l)
  case Nil
  show ?case unfolding derivable1_def coq_prop_def by simp
next
  case (Cons a l)
  let ?A = "store_4byte_noninit a"
  let ?L = "store_align4_list l"
  let ?X = "store_4byte_noninit x"
  let ?Source = "store_align4_list (a # l) \<star>\<^sub>p ?X"
  have spatial: "?Source |-- (?A \<star>\<^sub>p ?L) \<star>\<^sub>p ?X"
    unfolding store_align4_list.simps
    by (rule derivable1_sepcon_mono[OF derivable1_andp_elim2
          derivable1_refl])
  have reorder: "(?A \<star>\<^sub>p ?L) \<star>\<^sub>p ?X |--
      (?A \<star>\<^sub>p ?X) \<star>\<^sub>p ?L"
  proof -
    have first: "(?A \<star>\<^sub>p ?L) \<star>\<^sub>p ?X |--
        ?X \<star>\<^sub>p (?A \<star>\<^sub>p ?L)"
      by (rule derivable1_sepcon_comm)
    have second: "?X \<star>\<^sub>p (?A \<star>\<^sub>p ?L) |--
        (?X \<star>\<^sub>p ?A) \<star>\<^sub>p ?L"
      by (rule derivable1_sepcon_assoc1)
    have third: "(?X \<star>\<^sub>p ?A) \<star>\<^sub>p ?L |--
        (?A \<star>\<^sub>p ?X) \<star>\<^sub>p ?L"
      by (rule derivable1_sepcon_mono[OF derivable1_sepcon_comm
            derivable1_refl])
    show ?thesis
      by (rule derivable1_trans[OF first],
          rule derivable1_trans[OF second third])
  qed
  have head_raw:
    "?Source |-- \<lceil>a + 3 < x \<or> x + 3 < a\<rceil>\<^sub>p"
  proof -
    have pair:
      "(?A \<star>\<^sub>p ?X) \<star>\<^sub>p ?L |--
       \<lceil>a + 3 < x \<or> x + 3 < a\<rceil>\<^sub>p \<star>\<^sub>p truep"
      by (rule derivable1_sepcon_mono[OF storeaux_early_store_4byte_valid
            derivable1_truep_intros])
    show ?thesis
      by (rule derivable1_trans[OF spatial],
          rule derivable1_trans[OF reorder],
          rule derivable1_trans[OF pair sepcon_left_pure])
  qed
  have tail_raw:
    "?Source |--
      \<lceil>list_all (\<lambda>x'. x + 3 < x' \<or> x' + 3 < x) l\<rceil>\<^sub>p"
  proof -
    have associated: "(?A \<star>\<^sub>p ?L) \<star>\<^sub>p ?X |--
        ?A \<star>\<^sub>p (?L \<star>\<^sub>p ?X)"
      using logic_equiv_sepcon_assoc unfolding logic_equiv_def by blast
    have lifted:
      "?A \<star>\<^sub>p (?L \<star>\<^sub>p ?X) |--
       (TT) \<star>\<^sub>p
         \<lceil>list_all (\<lambda>x'. x + 3 < x' \<or> x' + 3 < x) l\<rceil>\<^sub>p"
      by (rule derivable1_sepcon_mono[OF derivable1_truep_intros Cons.IH])
    show ?thesis
      by (rule derivable1_trans[OF spatial],
          rule derivable1_trans[OF associated],
          rule derivable1_trans[OF lifted sepcon_right_pure])
  qed
  show ?case
    using head_raw tail_raw
    unfolding derivable1_def coq_prop_def by auto
qed

lemma list_all_append:
  assumes "list_all P xs" "list_all P ys"
  shows "list_all P (xs @ ys)"
  using assms by (auto simp: list_all_iff)

lemma store_align4_lists_merge:
  assumes h1: "interval_list 3 0 addr_max_unsigned l1"
    and h2: "interval_list 3 0 addr_max_unsigned l2"
  shows "store_align4_list l1 \<star>\<^sub>p store_align4_list l2 |--
    \<lceil>interval_list 3 0 addr_max_unsigned (l1 @ l2)\<rceil>\<^sub>p &&
      store_align4_list (l1 @ l2)"
  using h1 h2
proof (induction l1 arbitrary: l2 rule: list.induct)
  case Nil
  have spatial: "emp \<star>\<^sub>p store_align4_list l2 |-- store_align4_list l2"
    using storeaux_emp_left[of "store_align4_list l2"]
    unfolding logic_equiv_def by blast
  show ?case
    using Nil.prems(2) spatial
    unfolding derivable1_def andp_def coq_prop_def by simp
next
  case (Cons a l1)
  note parts = ListLib.interval_list_ConsD[OF Cons.prems(1)]
  have tail_interval: "interval_list 3 0 addr_max_unsigned l1"
    using parts by blast
  have alo: "0 \<le> a" and ahi: "a + 3 \<le> addr_max_unsigned"
    using parts by blast+
  have asep: "list_all (\<lambda>z. a + 3 < z \<or> z + 3 < a) l1"
    using parts by blast
  have ih:
    "store_align4_list l1 \<star>\<^sub>p store_align4_list l2 |--
     \<lceil>interval_list 3 0 addr_max_unsigned (l1 @ l2)\<rceil>\<^sub>p &&
       store_align4_list (l1 @ l2)"
    by (rule Cons.IH[OF tail_interval Cons.prems(2)])
  let ?A = "store_4byte_noninit a"
  let ?Tail = "store_align4_list l1"
  let ?Other = "store_align4_list l2"
  let ?Merged = "store_align4_list (l1 @ l2)"
  let ?Source = "store_align4_list (a # l1) \<star>\<^sub>p ?Other"
  have base: "?Source |-- (?A \<star>\<^sub>p ?Tail) \<star>\<^sub>p ?Other"
    unfolding store_align4_list.simps
    by (rule derivable1_sepcon_mono[OF derivable1_andp_elim2
          derivable1_refl])
  have valid_result: "?Source |-- \<lceil>isvalidptr_int a\<rceil>\<^sub>p"
  proof -
    have lifted: "?Source |--
        \<lceil>isvalidptr_int a\<rceil>\<^sub>p \<star>\<^sub>p truep"
      unfolding store_align4_list.simps
      by (rule derivable1_sepcon_mono[OF derivable1_andp_elim1
            derivable1_truep_intros])
    show ?thesis by (rule derivable1_trans[OF lifted sepcon_left_pure])
  qed
  have associated: "?Source |-- ?A \<star>\<^sub>p (?Tail \<star>\<^sub>p ?Other)"
    by (rule derivable1_trans[OF base isabelle_sepcon_assoc_left_to_right])
  have ih_interval:
    "?Tail \<star>\<^sub>p ?Other |--
      \<lceil>interval_list 3 0 addr_max_unsigned (l1 @ l2)\<rceil>\<^sub>p"
    by (rule derivable1_trans[OF ih derivable1_andp_elim1])
  have ih_spatial: "?Tail \<star>\<^sub>p ?Other |-- ?Merged"
    by (rule derivable1_trans[OF ih derivable1_andp_elim2])
  have tail_interval_result:
    "?Source |-- \<lceil>interval_list 3 0 addr_max_unsigned (l1 @ l2)\<rceil>\<^sub>p"
  proof -
    have lifted: "?A \<star>\<^sub>p (?Tail \<star>\<^sub>p ?Other) |--
        (TT) \<star>\<^sub>p
          \<lceil>interval_list 3 0 addr_max_unsigned (l1 @ l2)\<rceil>\<^sub>p"
      by (rule derivable1_sepcon_mono[OF derivable1_truep_intros ih_interval])
    show ?thesis
      by (rule derivable1_trans[OF associated],
          rule derivable1_trans[OF lifted sepcon_right_pure])
  qed
  have spatial_result: "?Source |-- ?A \<star>\<^sub>p ?Merged"
    by (rule derivable1_trans[OF associated],
        rule derivable1_sepcon_mono[OF derivable1_refl ih_spatial])
  have cross_reorder: "?Source |-- (?Other \<star>\<^sub>p ?A) \<star>\<^sub>p ?Tail"
  proof -
    have first: "(?A \<star>\<^sub>p ?Tail) \<star>\<^sub>p ?Other |--
        ?Other \<star>\<^sub>p (?A \<star>\<^sub>p ?Tail)"
      by (rule derivable1_sepcon_comm)
    have second: "?Other \<star>\<^sub>p (?A \<star>\<^sub>p ?Tail) |--
        (?Other \<star>\<^sub>p ?A) \<star>\<^sub>p ?Tail"
      by (rule derivable1_sepcon_assoc1)
    show ?thesis
      by (rule derivable1_trans[OF base],
          rule derivable1_trans[OF first second])
  qed
  have cross:
    "?Source |-- \<lceil>list_all (\<lambda>z. a + 3 < z \<or> z + 3 < a) l2\<rceil>\<^sub>p"
  proof -
    have lifted: "(?Other \<star>\<^sub>p ?A) \<star>\<^sub>p ?Tail |--
        \<lceil>list_all (\<lambda>z. a + 3 < z \<or> z + 3 < a) l2\<rceil>\<^sub>p
          \<star>\<^sub>p truep"
      by (rule derivable1_sepcon_mono[OF storeaux_early_store_align4_valid
            derivable1_truep_intros])
    show ?thesis
      by (rule derivable1_trans[OF cross_reorder],
          rule derivable1_trans[OF lifted sepcon_left_pure])
  qed
  show ?case
  proof (unfold derivable1_def, intro allI impI)
    fix w
    assume source: "w \<in> ?Source"
    have tail_ok: "interval_list 3 0 addr_max_unsigned (l1 @ l2)"
      using tail_interval_result source unfolding derivable1_def coq_prop_def by blast
    have cross_ok: "list_all (\<lambda>z. a + 3 < z \<or> z + 3 < a) l2"
      using cross source unfolding derivable1_def coq_prop_def by blast
    have combined_sep:
      "list_all (\<lambda>z. a + 3 < z \<or> z + 3 < a) (l1 @ l2)"
      by (rule list_all_append[OF asep cross_ok])
    have combined_interval:
      "interval_list 3 0 addr_max_unsigned (a # (l1 @ l2))"
      by (rule ListLib.interval_list_cons[OF tail_ok alo ahi combined_sep])
    have spatial_member: "w \<in> ?A \<star>\<^sub>p ?Merged"
      using spatial_result source unfolding derivable1_def by blast
    have valid_a: "isvalidptr_int a"
      using valid_result source unfolding derivable1_def coq_prop_def by blast
    show "w \<in>
      \<lceil>interval_list 3 0 addr_max_unsigned ((a # l1) @ l2)\<rceil>\<^sub>p &&
        store_align4_list ((a # l1) @ l2)"
      using combined_interval spatial_member valid_a
      by (simp add: andp_def coq_prop_def store_align4_list.simps; blast)
  qed
qed

lemma storeaux_early_store_align4_merge:
  "store_align4_n n \<star>\<^sub>p store_align4_n m |-- store_align4_n (n + m)"
proof (unfold derivable1_def, intro allI impI)
  fix w
  assume source: "w \<in> store_align4_n n \<star>\<^sub>p store_align4_n m"
  obtain w1 w2 xs ys where joined: "join w1 w2 w"
    and len1: "Zlength xs = n" and int1:
      "interval_list 3 0 addr_max_unsigned xs"
    and mem1: "w1 \<in> store_align4_list xs"
    and len2: "Zlength ys = m" and int2:
      "interval_list 3 0 addr_max_unsigned ys"
    and mem2: "w2 \<in> store_align4_list ys"
    using source
    unfolding sepcon_def store_align4_n_def addr_max_unsigned_def ptr_size_def ptr_align_def exp_def andp_def coq_prop_def
    by blast
  have spatial_source:
    "w \<in> store_align4_list xs \<star>\<^sub>p store_align4_list ys"
    unfolding sepcon_def using joined mem1 mem2 by blast
  have merged:
    "w \<in> \<lceil>interval_list 3 0 addr_max_unsigned (xs @ ys)\<rceil>\<^sub>p &&
      store_align4_list (xs @ ys)"
    using store_align4_lists_merge[OF int1 int2] spatial_source
    unfolding derivable1_def by blast
  have length: "Zlength (xs @ ys) = n + m"
    using len1 len2 by (simp add: Zlength_def)
  show "w \<in> store_align4_n (n + m)"
    unfolding store_align4_n_def addr_max_unsigned_def ptr_size_def ptr_align_def exp_def andp_def coq_prop_def
    apply (simp only: mem_Collect_eq)
    apply (rule exI[of _ "xs @ ys"])
    using merged[unfolded andp_def coq_prop_def addr_max_unsigned_def] length by blast
qed

lemma storeaux_noninit8_equation:
  "store_8byte_noninit x = store_bytes_noninit x 8"
  by (simp add: store_8byte_noninit_def store_byte_noninit_def numeral_eq_Suc storeaux_sep_emp add.commute)

lemma store_bytes_noninit_split:
  "store_bytes_noninit x (m+n) |--
   store_bytes_noninit x m \<star>\<^sub>p store_bytes_noninit (x + int m) n"
proof (induction m arbitrary: x)
  case 0
  have add_emp: "store_bytes_noninit x n |--
      store_bytes_noninit x n \<star>\<^sub>p emp"
    by (rule derivable1_sepcon_emp_r)
  have commute: "store_bytes_noninit x n \<star>\<^sub>p emp |--
      emp \<star>\<^sub>p store_bytes_noninit x n"
    by (rule derivable1_sepcon_comm)
  show ?case using derivable1_trans[OF add_emp commute] by simp
next
  case (Suc m)
  have tail:
      "store_bytes_noninit (x+1) (m+n) |--
       store_bytes_noninit (x+1) m \<star>\<^sub>p
         store_bytes_noninit ((x+1) + int m) n"
    by (rule Suc.IH)
  have lifted:
      "mstore_noninit x \<star>\<^sub>p store_bytes_noninit (x+1) (m+n) |--
       mstore_noninit x \<star>\<^sub>p
        (store_bytes_noninit (x+1) m \<star>\<^sub>p
          store_bytes_noninit ((x+1) + int m) n)"
    by (rule derivable1_sepcon_mono[OF derivable1_refl tail])
  have associated:
      "mstore_noninit x \<star>\<^sub>p
        (store_bytes_noninit (x+1) m \<star>\<^sub>p
          store_bytes_noninit ((x+1) + int m) n) |--
       (mstore_noninit x \<star>\<^sub>p store_bytes_noninit (x+1) m) \<star>\<^sub>p
          store_bytes_noninit ((x+1) + int m) n"
    by (rule derivable1_sepcon_assoc1)
  show ?case
    using derivable1_trans[OF lifted associated]
    by (simp add: algebra_simps)
qed

lemma store_8byte_noninit_split:
  "store_8byte_noninit x |--
   store_4byte_noninit x \<star>\<^sub>p store_4byte_noninit (x+4)"
  using store_bytes_noninit_split[of x 4 4]
  by (simp add: storeaux_noninit8_equation storeaux_noninit4_equation)

lemma store_8byte_noninit_align4:
  assumes valid64: "isvalidptr_int64 x"
  shows "store_8byte_noninit x |-- store_align4_n 2"
proof -
  have left: "store_4byte_noninit x |-- store_align4_n 1"
    by (rule store_4byte_noninit_align4_support;
        use storeaux_isvalidptr_int64_two_ints[OF valid64] in blast)
  have right: "store_4byte_noninit (x+4) |-- store_align4_n 1"
    by (rule store_4byte_noninit_align4_support;
        use storeaux_isvalidptr_int64_two_ints[OF valid64] in blast)
  have merged:
    "store_align4_n 1 \<star>\<^sub>p store_align4_n 1 |-- store_align4_n 2"
    using storeaux_early_store_align4_merge[of 1 1] by simp
  show ?thesis
    by (rule derivable1_trans[OF store_8byte_noninit_split],
        rule derivable1_trans[OF derivable1_sepcon_mono[OF left right]],
        rule merged)
qed

lemma undef_store_int64_align4:
  "undef_store_int64 x |-- store_align4_n 2"
proof (unfold derivable1_def, intro allI impI)
  fix w
  assume source: "w \<in> undef_store_int64 x"
  have valid64: "isvalidptr_int64 x"
    using source unfolding undef_store_int64_def undef_store_uint64_def andp_def coq_prop_def by blast
  have bytes: "w \<in> store_8byte_noninit x"
    using source unfolding undef_store_int64_def undef_store_uint64_def andp_def by blast
  show "w \<in> store_align4_n 2"
    using store_8byte_noninit_align4[OF valid64] bytes
    unfolding derivable1_def by blast
qed

lemma store_int64_align4:
  "store_int64 x v |-- store_align4_n 2"
  by (rule derivable1_trans[OF store_int64_undef_store_int64
        undef_store_int64_align4])

lemma undef_store_uint64_align4:
  "undef_store_uint64 x |-- store_align4_n 2"
  using undef_store_int64_align4
  by (simp add: undef_store_int64_def undef_store_uint64_def)

lemma store_uint64_align4:
  "store_uint64 x v |-- store_align4_n 2"
  by (rule derivable1_trans[OF store_uint64_undef_store_uint64
        undef_store_uint64_align4])

lemma aligned_8_aligned_4:
  "aligned_8 x \<Longrightarrow> aligned_4 x"
  unfolding aligned_8_def aligned_4_def
  by (auto simp: mod_eq_0_iff_dvd elim: dvd_trans[where b=8])

lemma store_float_aligned4:
  "store_float x v |-- \<lceil>aligned_4 x\<rceil>\<^sub>p"
proof -
  have pure: "\<lceil>isvalidptr_float x\<rceil>\<^sub>p |-- \<lceil>aligned_4 x\<rceil>\<^sub>p"
    unfolding derivable1_def coq_prop_def isvalidptr_float_def addr_max_unsigned_def ptr_size_def ptr_align_def
      isvalidptr_int_def addr_max_unsigned_def ptr_size_def ptr_align_def by blast
  show ?thesis by (rule derivable1_trans[OF valid_store_float pure])
qed

lemma store_double_aligned8:
  "store_double x v |-- \<lceil>aligned_8 x\<rceil>\<^sub>p"
proof -
  have pure: "\<lceil>isvalidptr_double x\<rceil>\<^sub>p |-- \<lceil>aligned_8 x\<rceil>\<^sub>p"
    unfolding derivable1_def coq_prop_def isvalidptr_double_def addr_max_unsigned_def ptr_size_def ptr_align_def by blast
  show ?thesis by (rule derivable1_trans[OF valid_store_double pure])
qed

lemma store_finite_float_aligned4:
  "store_finite_float x v |-- \<lceil>aligned_4 x\<rceil>\<^sub>p"
proof -
  have pure:
      "\<lceil>fp32_isFinite v \<and> isvalidptr_float x\<rceil>\<^sub>p |--
       \<lceil>aligned_4 x\<rceil>\<^sub>p"
    unfolding derivable1_def coq_prop_def isvalidptr_float_def addr_max_unsigned_def ptr_size_def ptr_align_def
      isvalidptr_int_def addr_max_unsigned_def ptr_size_def ptr_align_def by blast
  show ?thesis by (rule derivable1_trans[OF valid_store_finite_float pure])
qed

lemma store_finite_double_aligned8:
  "store_finite_double x v |-- \<lceil>aligned_8 x\<rceil>\<^sub>p"
proof -
  have pure:
      "\<lceil>fp64_isFinite v \<and> isvalidptr_double x\<rceil>\<^sub>p |--
       \<lceil>aligned_8 x\<rceil>\<^sub>p"
    unfolding derivable1_def coq_prop_def isvalidptr_double_def addr_max_unsigned_def ptr_size_def ptr_align_def by blast
  show ?thesis by (rule derivable1_trans[OF valid_store_finite_double pure])
qed

lemma store_long_double_aligned8:
  "store_long_double x v |-- \<lceil>aligned_8 x\<rceil>\<^sub>p"
proof -
  have pure:
      "\<lceil>isvalidptr_long_double x\<rceil>\<^sub>p |-- \<lceil>aligned_8 x\<rceil>\<^sub>p"
    unfolding derivable1_def coq_prop_def isvalidptr_long_double_def addr_max_unsigned_def ptr_size_def ptr_align_def by blast
  show ?thesis by (rule derivable1_trans[OF valid_store_long_double pure])
qed

lemma store_finite_long_double_aligned8:
  "store_finite_long_double x v |-- \<lceil>aligned_8 x\<rceil>\<^sub>p"
proof -
  have pure:
      "\<lceil>fp128_isFinite v \<and> isvalidptr_long_double x\<rceil>\<^sub>p |--
       \<lceil>aligned_8 x\<rceil>\<^sub>p"
    unfolding derivable1_def coq_prop_def isvalidptr_long_double_def addr_max_unsigned_def ptr_size_def ptr_align_def by blast
  show ?thesis by (rule derivable1_trans[OF valid_store_finite_long_double pure])
qed

lemma undef_store_float_align4:
  "undef_store_float x |-- store_align4_n 1"
  using undef_store_int_align4
  by (simp add: undef_store_float_def undef_store_int_def
      isvalidptr_float_def isvalidptr_int_def)

lemma store_float_align4:
  "store_float x v |-- store_align4_n 1"
  by (rule derivable1_trans[OF store_float_undef_store_float undef_store_float_align4])

lemma isvalidptr_double_int64:
  "isvalidptr_double x \<Longrightarrow>
   isvalidptr_int64 x"
  using aligned_8_aligned_4
  unfolding isvalidptr_double_def addr_max_unsigned_def ptr_size_def ptr_align_def isvalidptr_int64_def addr_max_unsigned_def ptr_size_def ptr_align_def by blast

lemma undef_store_double_align4:
  "undef_store_double x |-- store_align4_n 2"
proof (unfold derivable1_def, intro allI impI)
  fix w
  assume source: "w \<in> undef_store_double x"
  have valid_double: "isvalidptr_double x"
    using source unfolding undef_store_double_def andp_def coq_prop_def by blast
  have bytes: "w \<in> store_8byte_noninit x"
    using source unfolding undef_store_double_def andp_def by blast
  show "w \<in> store_align4_n 2"
    using store_8byte_noninit_align4
      [OF isvalidptr_double_int64[OF valid_double]] bytes
    unfolding derivable1_def by blast
qed

lemma store_double_align4:
  "store_double x v |-- store_align4_n 2"
  by (rule derivable1_trans[OF store_double_undef_store_double
        undef_store_double_align4])

lemma undef_store_ptr_align4:
  assumes size: "ptr_size=4" and align: "4 dvd ptr_align"
  shows "undef_store_ptr x |-- store_align4_n 1"
proof -
  have valid: "isvalidptr x \<Longrightarrow> isvalidptr_int x"
    using size ptr_aligned_aligned_4[OF align]
    unfolding isvalidptr_def isvalidptr_int_def aligned_4_def
      aligned_def CArch_Operations.aligned_def ptr_size_def ptr_align_def
    by simp
  have to_scalar: "undef_store_ptr x |-- undef_store_int x"
    using valid size[unfolded ptr_size_def]
    unfolding undef_store_ptr_def undef_store_int_def
      derivable1_def andp_def coq_prop_def ptr_size_def
    by (auto simp: storeaux_noninit4_equation)
  show ?thesis by (rule derivable1_trans[OF to_scalar undef_store_int_align4])
qed


lemma store_ptr_align4:
  assumes "ptr_size=4" "4 dvd ptr_align"
  shows "store_ptr x v |-- store_align4_n 1"
  by (rule derivable1_trans[OF store_ptr_undef_store_ptr
        undef_store_ptr_align4[OF assms]])


lemma store_byte_valid:
  "store_byte_noninit x \<star>\<^sub>p store_byte_noninit y |--
    \<lceil>x < y \<or> y < x\<rceil>\<^sub>p"
proof (unfold derivable1_def, intro allI impI)
  fix w
  assume source:
    "w \<in> store_byte_noninit x \<star>\<^sub>p store_byte_noninit y"
  show "w \<in> \<lceil>x < y \<or> y < x\<rceil>\<^sub>p"
  proof (cases "x = y")
    case True
    have "w \<in> \<lceil>False\<rceil>\<^sub>p"
      using dup_store_byte_noninit source
      unfolding True derivable1_def by blast
    then show ?thesis unfolding coq_prop_def by blast
  next
    case False
    then show ?thesis unfolding coq_prop_def by (simp; linarith)
  qed
qed

lemma store_4byte_valid:
  "store_4byte_noninit x \<star>\<^sub>p store_4byte_noninit y |--
    \<lceil>x + 3 < y \<or> y + 3 < x\<rceil>\<^sub>p"
  by (rule storeaux_early_store_4byte_valid)

lemma store_align4_valid:
  "store_align4_list l \<star>\<^sub>p store_4byte_noninit x |--
    \<lceil>list_all (\<lambda>x'. x + 3 < x' \<or> x' + 3 < x) l\<rceil>\<^sub>p"
  by (rule storeaux_early_store_align4_valid)

lemma store_align4_merge:
  "store_align4_n n \<star>\<^sub>p store_align4_n m |-- store_align4_n (n + m)"
  by (rule storeaux_early_store_align4_merge)

lemma store_align4_n_valid:
  "store_align4_n n |-- \<lceil>n \<le> addr_max_unsigned div 4 + 1\<rceil>\<^sub>p"
proof (unfold derivable1_def, intro allI impI)
  fix w
  assume source: "w \<in> store_align4_n n"
  obtain xs where length: "Zlength xs = n"
    and interval: "interval_list 3 0 addr_max_unsigned xs"
    using source
    unfolding store_align4_n_def addr_max_unsigned_def ptr_size_def ptr_align_def exp_def andp_def coq_prop_def by blast
  have range: "Zlength xs * 4 \<le> addr_max_unsigned + 4"
    using ListLib.interval_list_range[OF _ _ interval]
      addr_max_unsigned_nonneg by simp
  have scaled: "n * 4 \<le> addr_max_unsigned + 4"
    using range length by simp
  have divided: "(n * 4) div 4 \<le> (addr_max_unsigned + 4) div 4"
    by (rule zdiv_mono1[OF scaled]; simp)
  show "w \<in> \<lceil>n \<le> addr_max_unsigned div 4 + 1\<rceil>\<^sub>p"
    using divided unfolding coq_prop_def by simp
qed

lemma store_align_valid:
  "store_align_list l \<star>\<^sub>p store_byte_noninit x |--
    \<lceil>list_all (\<lambda>x'. x < x' \<or> x' < x) l\<rceil>\<^sub>p"
proof (induction l)
  case Nil
  show ?case unfolding derivable1_def coq_prop_def by simp
next
  case (Cons a l)
  let ?A = "store_byte_noninit a"
  let ?L = "store_align_list l"
  let ?X = "store_byte_noninit x"
  let ?Source = "store_align_list (a # l) \<star>\<^sub>p ?X"
  have spatial: "?Source |-- (?A \<star>\<^sub>p ?L) \<star>\<^sub>p ?X"
    unfolding store_align_list.simps
    by (rule derivable1_sepcon_mono[OF derivable1_andp_elim2
          derivable1_refl])
  have reorder: "(?A \<star>\<^sub>p ?L) \<star>\<^sub>p ?X |--
      (?A \<star>\<^sub>p ?X) \<star>\<^sub>p ?L"
  proof -
    have first: "(?A \<star>\<^sub>p ?L) \<star>\<^sub>p ?X |--
        ?X \<star>\<^sub>p (?A \<star>\<^sub>p ?L)"
      by (rule derivable1_sepcon_comm)
    have second: "?X \<star>\<^sub>p (?A \<star>\<^sub>p ?L) |--
        (?X \<star>\<^sub>p ?A) \<star>\<^sub>p ?L"
      by (rule derivable1_sepcon_assoc1)
    have third: "(?X \<star>\<^sub>p ?A) \<star>\<^sub>p ?L |--
        (?A \<star>\<^sub>p ?X) \<star>\<^sub>p ?L"
      by (rule derivable1_sepcon_mono[OF derivable1_sepcon_comm
            derivable1_refl])
    show ?thesis
      by (rule derivable1_trans[OF first],
          rule derivable1_trans[OF second third])
  qed
  have head_raw: "?Source |-- \<lceil>a < x \<or> x < a\<rceil>\<^sub>p"
  proof -
    have pair: "(?A \<star>\<^sub>p ?X) \<star>\<^sub>p ?L |--
        \<lceil>a < x \<or> x < a\<rceil>\<^sub>p \<star>\<^sub>p truep"
      by (rule derivable1_sepcon_mono[OF store_byte_valid
            derivable1_truep_intros])
    show ?thesis
      by (rule derivable1_trans[OF spatial],
          rule derivable1_trans[OF reorder],
          rule derivable1_trans[OF pair sepcon_left_pure])
  qed
  have tail_raw:
    "?Source |-- \<lceil>list_all (\<lambda>x'. x < x' \<or> x' < x) l\<rceil>\<^sub>p"
  proof -
    have associated: "(?A \<star>\<^sub>p ?L) \<star>\<^sub>p ?X |--
        ?A \<star>\<^sub>p (?L \<star>\<^sub>p ?X)"
      using logic_equiv_sepcon_assoc unfolding logic_equiv_def by blast
    have lifted: "?A \<star>\<^sub>p (?L \<star>\<^sub>p ?X) |--
        (TT) \<star>\<^sub>p
          \<lceil>list_all (\<lambda>x'. x < x' \<or> x' < x) l\<rceil>\<^sub>p"
      by (rule derivable1_sepcon_mono[OF derivable1_truep_intros Cons.IH])
    show ?thesis
      by (rule derivable1_trans[OF spatial],
          rule derivable1_trans[OF associated],
          rule derivable1_trans[OF lifted sepcon_right_pure])
  qed
  show ?case
    using head_raw tail_raw
    unfolding derivable1_def coq_prop_def by auto
qed

lemma store_align_lists_merge:
  assumes h1: "interval_list 0 0 addr_max_unsigned l1"
    and h2: "interval_list 0 0 addr_max_unsigned l2"
  shows "store_align_list l1 \<star>\<^sub>p store_align_list l2 |--
    \<lceil>interval_list 0 0 addr_max_unsigned (l1 @ l2)\<rceil>\<^sub>p &&
      store_align_list (l1 @ l2)"
  using h1 h2
proof (induction l1 arbitrary: l2 rule: list.induct)
  case Nil
  have spatial: "emp \<star>\<^sub>p store_align_list l2 |-- store_align_list l2"
    using storeaux_emp_left[of "store_align_list l2"]
    unfolding logic_equiv_def by blast
  show ?case
    using Nil.prems(2) spatial
    unfolding derivable1_def andp_def coq_prop_def by simp
next
  case (Cons a l1)
  note parts = ListLib.interval_list_ConsD[OF Cons.prems(1)]
  have tail_interval: "interval_list 0 0 addr_max_unsigned l1"
    using parts by blast
  have alo: "0 \<le> a" using parts by blast
  have ahi: "a \<le> addr_max_unsigned" using parts by linarith
  have asep: "list_all (\<lambda>z. a < z \<or> z < a) l1"
    using parts by simp
  have ih:
    "store_align_list l1 \<star>\<^sub>p store_align_list l2 |--
     \<lceil>interval_list 0 0 addr_max_unsigned (l1 @ l2)\<rceil>\<^sub>p &&
       store_align_list (l1 @ l2)"
    by (rule Cons.IH[OF tail_interval Cons.prems(2)])
  let ?A = "store_byte_noninit a"
  let ?Tail = "store_align_list l1"
  let ?Other = "store_align_list l2"
  let ?Merged = "store_align_list (l1 @ l2)"
  let ?Source = "store_align_list (a # l1) \<star>\<^sub>p ?Other"
  have base: "?Source |-- (?A \<star>\<^sub>p ?Tail) \<star>\<^sub>p ?Other"
    unfolding store_align_list.simps
    by (rule derivable1_sepcon_mono[OF derivable1_andp_elim2
          derivable1_refl])
  have valid_result: "?Source |-- \<lceil>isvalidptr_char a\<rceil>\<^sub>p"
  proof -
    have lifted: "?Source |--
        \<lceil>isvalidptr_char a\<rceil>\<^sub>p \<star>\<^sub>p truep"
      unfolding store_align_list.simps
      by (rule derivable1_sepcon_mono[OF derivable1_andp_elim1
            derivable1_truep_intros])
    show ?thesis by (rule derivable1_trans[OF lifted sepcon_left_pure])
  qed
  have associated: "?Source |-- ?A \<star>\<^sub>p (?Tail \<star>\<^sub>p ?Other)"
    by (rule derivable1_trans[OF base isabelle_sepcon_assoc_left_to_right])
  have ih_interval:
    "?Tail \<star>\<^sub>p ?Other |--
      \<lceil>interval_list 0 0 addr_max_unsigned (l1 @ l2)\<rceil>\<^sub>p"
    by (rule derivable1_trans[OF ih derivable1_andp_elim1])
  have ih_spatial: "?Tail \<star>\<^sub>p ?Other |-- ?Merged"
    by (rule derivable1_trans[OF ih derivable1_andp_elim2])
  have tail_interval_result:
    "?Source |-- \<lceil>interval_list 0 0 addr_max_unsigned (l1 @ l2)\<rceil>\<^sub>p"
  proof -
    have lifted: "?A \<star>\<^sub>p (?Tail \<star>\<^sub>p ?Other) |--
        (TT) \<star>\<^sub>p
          \<lceil>interval_list 0 0 addr_max_unsigned (l1 @ l2)\<rceil>\<^sub>p"
      by (rule derivable1_sepcon_mono[OF derivable1_truep_intros ih_interval])
    show ?thesis
      by (rule derivable1_trans[OF associated],
          rule derivable1_trans[OF lifted sepcon_right_pure])
  qed
  have spatial_result: "?Source |-- ?A \<star>\<^sub>p ?Merged"
    by (rule derivable1_trans[OF associated],
        rule derivable1_sepcon_mono[OF derivable1_refl ih_spatial])
  have cross_reorder: "?Source |-- (?Other \<star>\<^sub>p ?A) \<star>\<^sub>p ?Tail"
  proof -
    have first: "(?A \<star>\<^sub>p ?Tail) \<star>\<^sub>p ?Other |--
        ?Other \<star>\<^sub>p (?A \<star>\<^sub>p ?Tail)"
      by (rule derivable1_sepcon_comm)
    have second: "?Other \<star>\<^sub>p (?A \<star>\<^sub>p ?Tail) |--
        (?Other \<star>\<^sub>p ?A) \<star>\<^sub>p ?Tail"
      by (rule derivable1_sepcon_assoc1)
    show ?thesis
      by (rule derivable1_trans[OF base],
          rule derivable1_trans[OF first second])
  qed
  have cross:
    "?Source |-- \<lceil>list_all (\<lambda>z. a < z \<or> z < a) l2\<rceil>\<^sub>p"
  proof -
    have lifted: "(?Other \<star>\<^sub>p ?A) \<star>\<^sub>p ?Tail |--
        \<lceil>list_all (\<lambda>z. a < z \<or> z < a) l2\<rceil>\<^sub>p
          \<star>\<^sub>p truep"
      by (rule derivable1_sepcon_mono[OF store_align_valid
            derivable1_truep_intros])
    show ?thesis
      by (rule derivable1_trans[OF cross_reorder],
          rule derivable1_trans[OF lifted sepcon_left_pure])
  qed
  show ?case
  proof (unfold derivable1_def, intro allI impI)
    fix w
    assume source: "w \<in> ?Source"
    have tail_ok: "interval_list 0 0 addr_max_unsigned (l1 @ l2)"
      using tail_interval_result source unfolding derivable1_def coq_prop_def by blast
    have cross_ok: "list_all (\<lambda>z. a < z \<or> z < a) l2"
      using cross source unfolding derivable1_def coq_prop_def by blast
    have combined_sep: "list_all (\<lambda>z. a < z \<or> z < a) (l1 @ l2)"
      by (rule list_all_append[OF asep cross_ok])
    have ahi0: "a + 0 \<le> addr_max_unsigned" using ahi by simp
    have combined_sep0:
      "list_all (\<lambda>z. a + 0 < z \<or> z + 0 < a) (l1 @ l2)"
      using combined_sep by simp
    have combined_interval:
      "interval_list 0 0 addr_max_unsigned (a # (l1 @ l2))"
      by (rule ListLib.interval_list_cons[OF tail_ok alo ahi0 combined_sep0])
    have spatial_member: "w \<in> ?A \<star>\<^sub>p ?Merged"
      using spatial_result source unfolding derivable1_def by blast
    have valid_a: "isvalidptr_char a"
      using valid_result source unfolding derivable1_def coq_prop_def by blast
    show "w \<in>
      \<lceil>interval_list 0 0 addr_max_unsigned ((a # l1) @ l2)\<rceil>\<^sub>p &&
        store_align_list ((a # l1) @ l2)"
      using combined_interval spatial_member valid_a
      by (simp add: andp_def coq_prop_def store_align_list.simps; blast)
  qed
qed

lemma store_align_merge:
  "store_align_n n \<star>\<^sub>p store_align_n m |-- store_align_n (n + m)"
proof (unfold derivable1_def, intro allI impI)
  fix w
  assume source: "w \<in> store_align_n n \<star>\<^sub>p store_align_n m"
  obtain w1 w2 xs ys where joined: "join w1 w2 w"
    and len1: "Zlength xs = n" and int1:
      "interval_list 0 0 addr_max_unsigned xs"
    and mem1: "w1 \<in> store_align_list xs"
    and len2: "Zlength ys = m" and int2:
      "interval_list 0 0 addr_max_unsigned ys"
    and mem2: "w2 \<in> store_align_list ys"
    using source
    unfolding sepcon_def store_align_n_def addr_max_unsigned_def ptr_size_def ptr_align_def exp_def andp_def coq_prop_def
    by blast
  have spatial_source:
    "w \<in> store_align_list xs \<star>\<^sub>p store_align_list ys"
    unfolding sepcon_def using joined mem1 mem2 by blast
  have merged:
    "w \<in> \<lceil>interval_list 0 0 addr_max_unsigned (xs @ ys)\<rceil>\<^sub>p &&
      store_align_list (xs @ ys)"
    using store_align_lists_merge[OF int1 int2] spatial_source
    unfolding derivable1_def by blast
  have length: "Zlength (xs @ ys) = n + m"
    using len1 len2 by (simp add: Zlength_def)
  show "w \<in> store_align_n (n + m)"
    unfolding store_align_n_def addr_max_unsigned_def ptr_size_def ptr_align_def exp_def andp_def coq_prop_def
    apply (simp only: mem_Collect_eq)
    apply (rule exI[of _ "xs @ ys"])
    using merged[unfolded andp_def coq_prop_def addr_max_unsigned_def] length by blast
qed

lemma storeaux_noninit2_equation:
  "store_2byte_noninit x = store_bytes_noninit x 2"
  by (simp add: store_2byte_noninit_def store_byte_noninit_def numeral_eq_Suc storeaux_sep_emp add.commute)

lemma undef_store_short_align:
  "undef_store_short x |-- store_align_n 2"
  unfolding undef_store_short_def storeaux_noninit2_equation
  using guarded_store_bytes_noninit_align
    [where G="isvalidptr_short x" and x=x and n=2]
  by (simp add: isvalidptr_short_def addr_max_unsigned_def ptr_size_def ptr_align_def)

lemma store_short_align:
  "store_short x v |-- store_align_n 2"
  by (rule derivable1_trans[OF store_short_undef_store_short undef_store_short_align])

lemma undef_store_ushort_align:
  "undef_store_ushort x |-- store_align_n 2"
  using undef_store_short_align
  by (simp add: undef_store_short_def undef_store_ushort_def)

lemma store_ushort_align:
  "store_ushort x v |-- store_align_n 2"
  by (rule derivable1_trans[OF store_ushort_undef_store_ushort undef_store_ushort_align])

lemma store_bytes_noninit_align:
  assumes "0 \<le> x" "x + int n - 1 \<le> addr_max_unsigned"
  shows "store_bytes_noninit x n |-- store_align_n (int n)"
proof -
  have introduce:
    "store_bytes_noninit x n |-- \<lceil>True\<rceil>\<^sub>p && store_bytes_noninit x n"
    unfolding derivable1_def andp_def coq_prop_def by blast
  have guarded:
    "\<lceil>True\<rceil>\<^sub>p && store_bytes_noninit x n |-- store_align_n (int n)"
    using guarded_store_bytes_noninit_align
      [where G=True and x=x and n=n] assms by simp
  show ?thesis by (rule derivable1_trans[OF introduce guarded])
qed

lemma store_align_n_valid:
  "store_align_n n |-- \<lceil>n \<le> addr_max_unsigned div 1 + 1\<rceil>\<^sub>p"
proof (unfold derivable1_def, intro allI impI)
  fix w
  assume source: "w \<in> store_align_n n"
  obtain xs where length: "Zlength xs = n"
    and interval: "interval_list 0 0 addr_max_unsigned xs"
    using source
    unfolding store_align_n_def addr_max_unsigned_def ptr_size_def ptr_align_def exp_def andp_def coq_prop_def by blast
  have range: "Zlength xs \<le> addr_max_unsigned + 1"
    using ListLib.interval_list_range[OF _ _ interval]
      addr_max_unsigned_nonneg by simp
  show "w \<in> \<lceil>n \<le> addr_max_unsigned div 1 + 1\<rceil>\<^sub>p"
    using range length unfolding coq_prop_def by simp
qed

lemma store_align4_list_to_store_align:
  "store_align4_list xs |-- store_align_n (4 * Zlength xs)"
proof (induction xs)
  case Nil
  have interval: "interval_list 0 0 addr_max_unsigned []"
    by (rule ListLib.interval_list_nil)
  show ?case
    using store_align_list_to_store_align_n[OF interval]
    by (simp add: Zlength_def)
next
  case (Cons a xs)
  show ?case
  proof (unfold derivable1_def, intro allI impI)
    fix w
    assume source: "w \<in> store_align4_list (a # xs)"
    have valid: "isvalidptr_int a"
      using source unfolding store_align4_list.simps andp_def coq_prop_def by blast
    have spatial:
      "w \<in> store_4byte_noninit a \<star>\<^sub>p store_align4_list xs"
      using source unfolding store_align4_list.simps andp_def by blast
    have head: "store_4byte_noninit a |-- store_align_n 4"
      using store_bytes_noninit_align[of a 4]
      valid unfolding storeaux_noninit4_equation isvalidptr_int_def addr_max_unsigned_def ptr_size_def ptr_align_def by simp
    have combined:
      "store_4byte_noninit a \<star>\<^sub>p store_align4_list xs |--
       store_align_n 4 \<star>\<^sub>p store_align_n (4 * Zlength xs)"
      by (rule derivable1_sepcon_mono[OF head Cons.IH])
    have merged:
      "store_align_n 4 \<star>\<^sub>p store_align_n (4 * Zlength xs) |--
       store_align_n (4 + 4 * Zlength xs)"
      by (rule store_align_merge)
    have "w \<in> store_align_n (4 + 4 * Zlength xs)"
      using combined merged spatial unfolding derivable1_def by blast
    then show "w \<in> store_align_n (4 * Zlength (a # xs))"
      by (simp add: Zlength_def algebra_simps)
  qed
qed

lemma store_align4_to_store_align:
  "store_align4_n n |-- store_align_n (4 * n)"
proof (unfold derivable1_def, intro allI impI)
  fix w
  assume source: "w \<in> store_align4_n n"
  obtain xs where length: "Zlength xs = n"
    and member: "w \<in> store_align4_list xs"
    using source
    unfolding store_align4_n_def addr_max_unsigned_def ptr_size_def ptr_align_def exp_def andp_def coq_prop_def by blast
  have "w \<in> store_align_n (4 * Zlength xs)"
    using store_align4_list_to_store_align member
    unfolding derivable1_def by blast
  then show "w \<in> store_align_n (4 * n)" using length by simp
qed

lemma undef_store_float_align:
  "undef_store_float x |-- store_align_n 4"
  unfolding undef_store_float_def storeaux_noninit4_equation
  using guarded_store_bytes_noninit_align
    [where G="isvalidptr_float x" and x=x and n=4]
  by (simp add: isvalidptr_float_def addr_max_unsigned_def ptr_size_def ptr_align_def isvalidptr_int_def addr_max_unsigned_def ptr_size_def ptr_align_def)

lemma store_float_align:
  "store_float x v |-- store_align_n 4"
  by (rule derivable1_trans[OF store_float_undef_store_float undef_store_float_align])

lemma undef_store_double_align:
  "undef_store_double x |-- store_align_n 8"
  unfolding undef_store_double_def storeaux_noninit8_equation
  using guarded_store_bytes_noninit_align
    [where G="isvalidptr_double x" and x=x and n=8]
  by (simp add: isvalidptr_double_def addr_max_unsigned_def ptr_size_def ptr_align_def)

lemma store_double_align:
  "store_double x v |-- store_align_n 8"
  by (rule derivable1_trans[OF store_double_undef_store_double undef_store_double_align])

lemma undef_store_long_double_align:
  "undef_store_long_double x |-- store_align_n 16"
  unfolding undef_store_long_double_def store_16byte_noninit_def
  using guarded_store_bytes_noninit_align
    [where G="isvalidptr_long_double x" and x=x and n=16]
  by (simp add: isvalidptr_long_double_def addr_max_unsigned_def ptr_size_def ptr_align_def)

lemma store_long_double_align:
  "store_long_double x v |-- store_align_n 16"
  by (rule derivable1_trans[OF store_long_double_undef_store_long_double
        undef_store_long_double_align])

lemma undef_store_int128_align:
  "undef_store_int128 x |-- store_align_n 16"
  unfolding undef_store_int128_def undef_store_uint128_def store_16byte_noninit_def
  using guarded_store_bytes_noninit_align
    [where G="isvalidptr_int128 x" and x=x and n=16]
  by (simp add: isvalidptr_int128_def addr_max_unsigned_def ptr_size_def ptr_align_def)

lemma store_int128_align:
  "store_int128 x v |-- store_align_n 16"
  by (rule derivable1_trans[OF store_int128_undef_store_int128 undef_store_int128_align])

lemma undef_store_uint128_align:
  "undef_store_uint128 x |-- store_align_n 16"
  using undef_store_int128_align
  by (simp add: undef_store_int128_def undef_store_uint128_def)

lemma store_uint128_align:
  "store_uint128 x v |-- store_align_n 16"
  by (rule derivable1_trans[OF store_uint128_undef_store_uint128 undef_store_uint128_align])

lemma store_finite_float_align:
  "store_finite_float x v |-- store_align_n 4"
  by (rule derivable1_trans[OF
        store_finite_float_undef_store_finite_float[unfolded undef_store_finite_float_def]
        undef_store_float_align])

lemma store_finite_double_align:
  "store_finite_double x v |-- store_align_n 8"
  by (rule derivable1_trans[OF
        store_finite_double_undef_store_finite_double[unfolded undef_store_finite_double_def]
        undef_store_double_align])

lemma store_finite_long_double_align:
  "store_finite_long_double x v |-- store_align_n 16"
  by (rule derivable1_trans[OF
        store_finite_long_double_undef_store_finite_long_double
          [unfolded undef_store_finite_long_double_def]
        undef_store_long_double_align])

lemma storeaux_early_undef_store_ptr_undef_store_int64:
  assumes size: "ptr_size=8" and align: "4 dvd ptr_align"
  shows "undef_store_ptr x |-- undef_store_int64 x"
proof -
  have valid: "isvalidptr x \<Longrightarrow> isvalidptr_int64 x"
    using size ptr_aligned_aligned_4[OF align]
    unfolding isvalidptr_def isvalidptr_int64_def aligned_4_def
      aligned_def CArch_Operations.aligned_def ptr_size_def ptr_align_def
    by simp
  have to_scalar: "undef_store_ptr x |-- undef_store_int64 x"
    using valid size[unfolded ptr_size_def]
    unfolding undef_store_ptr_def undef_store_int64_def
      derivable1_def andp_def coq_prop_def ptr_size_def
    by (auto simp: storeaux_noninit8_equation)
  show ?thesis by (rule to_scalar)
qed


lemma undef_store_ptr_undef_store_uint64:
  assumes "ptr_size=8" "4 dvd ptr_align"
  shows "undef_store_ptr x |-- undef_store_uint64 x"
  using storeaux_early_undef_store_ptr_undef_store_int64[OF assms]
  by (simp add: undef_store_int64_def undef_store_uint64_def)


lemma undef_store_ptr_undef_store_int64:
  assumes "ptr_size=8" "4 dvd ptr_align"
  shows "undef_store_ptr x |-- undef_store_int64 x"
  by (rule storeaux_early_undef_store_ptr_undef_store_int64[OF assms])


lemma undef_store_ptr_align:
  "undef_store_ptr x |-- store_align_n ptr_size_Z"
proof -
  have lower: "isvalidptr x \<Longrightarrow> 0 \<le> x"
    unfolding isvalidptr_def by blast
  have upper: "isvalidptr x \<Longrightarrow> x + int ptr_size - 1 \<le> addr_max_unsigned"
    unfolding isvalidptr_def ptr_size_def addr_max_unsigned_def by blast
  have align: "\<lceil>isvalidptr x\<rceil>\<^sub>p && store_bytes_noninit x ptr_size
      |-- store_align_n (int ptr_size)"
    using guarded_store_bytes_noninit_align[where G="isvalidptr x" and x=x and n=ptr_size,
      OF lower upper] .
  show ?thesis using align
    by (simp only: undef_store_ptr_def ptr_size_Z_def CArch_Operations.ptr_size_Z_def ptr_size_def)
qed


lemma store_ptr_align:
  "store_ptr x v |-- store_align_n ptr_size_Z"
  by (rule derivable1_trans[OF store_ptr_undef_store_ptr
        undef_store_ptr_align])

lemma store_ptr_store_uint:
  assumes size: "ptr_size=4" and align: "4 dvd ptr_align"
  shows "store_ptr x v |-- store_uint x v"
proof -
  have valid: "isvalidptr x \<Longrightarrow> isvalidptr_int x"
    using size ptr_aligned_aligned_4[OF align]
    unfolding isvalidptr_def isvalidptr_int_def aligned_4_def
      aligned_def CArch_Operations.aligned_def ptr_size_def ptr_align_def
    by simp
  have bound: "addr_max_unsigned < 2^32"
    using addr_max_unsigned_fits_ptr size by simp
  have value_range: "valid_ptr_value v \<Longrightarrow> 0 \<le> v \<and> v \<le> Int.max_unsigned"
    using bound unfolding valid_ptr_value_def Int.max_unsigned_def Int.modulus_def
    by (auto; linarith)
  show ?thesis
    using valid value_range size[unfolded ptr_size_def]
    unfolding store_ptr_def store_uint_def derivable1_def andp_def coq_prop_def ptr_size_def
    by (auto simp: store_bytes_Z_4_equation)
qed


lemma store_ptr_store_uint64:
  assumes size: "ptr_size=8" and align: "4 dvd ptr_align"
  shows "store_ptr x v |-- store_uint64 x v"
proof -
  have valid: "isvalidptr x \<Longrightarrow> isvalidptr_int64 x"
    using size ptr_aligned_aligned_4[OF align]
    unfolding isvalidptr_def isvalidptr_int64_def aligned_4_def
      aligned_def CArch_Operations.aligned_def ptr_size_def ptr_align_def
    by simp
  have bound: "addr_max_unsigned < 2^64"
    using addr_max_unsigned_fits_ptr size by simp
  have value_range: "valid_ptr_value v \<Longrightarrow> 0 \<le> v \<and> v \<le> Int64.max_unsigned"
    using bound unfolding valid_ptr_value_def Int64.max_unsigned_def Int64.modulus_def
    by (auto; linarith)
  show ?thesis
    using valid value_range size[unfolded ptr_size_def]
    unfolding store_ptr_def store_uint64_def derivable1_def andp_def coq_prop_def ptr_size_def
    by (auto simp: store_bytes_Z_8_equation)
qed


lemma store_n_bytes_empty [simp]: "store_n_bytes x 0 [] = emp"
  by (simp add: store_n_bytes_def)

lemma store_n_bytes_cons:
  "store_n_bytes x (Suc n) (b # bs) = store_byte x b \<star>\<^sub>p store_n_bytes (x + 1) n bs"
  by (simp add: store_n_bytes_def store_byte_def)

lemma store_n_bytes_noninit_length_irrelevant:
  "length xs = length ys \<Longrightarrow>
   store_n_bytes_noninit x n xs = store_n_bytes_noninit x n ys"
  by (simp add: store_n_bytes_noninit_def vector_wf_def)

definition addresses_disjoint :: "int \<Rightarrow> nat \<Rightarrow> int \<Rightarrow> nat \<Rightarrow> bool" where
  "addresses_disjoint x n y m \<longleftrightarrow>
    x + int n \<le> y \<or> y + int m \<le> x"

lemma addresses_disjoint_sym:
  "addresses_disjoint x n y m \<Longrightarrow> addresses_disjoint y m x n"
  by (auto simp: addresses_disjoint_def)

lemma duplicate_noninit_byte_false:
  "store_byte_noninit x \<star>\<^sub>p store_byte_noninit x |-- \<lceil>False\<rceil>\<^sub>p"
  by (rule dup_store_byte_noninit)

lemma storeaux_valid_store_char_address:
  "store_char x v |-- \<lceil>isvalidptr_char x\<rceil>\<^sub>p"
  unfolding store_char_def derivable1_def andp_def coq_prop_def by blast

lemma storeaux_valid_store_uchar_address:
  "store_uchar x v |-- \<lceil>isvalidptr_char x\<rceil>\<^sub>p"
  unfolding store_uchar_def derivable1_def andp_def coq_prop_def by blast

lemma storeaux_valid_store_short_address:
  "store_short x v |-- \<lceil>isvalidptr_short x\<rceil>\<^sub>p"
  unfolding store_short_def derivable1_def andp_def coq_prop_def by blast

lemma storeaux_valid_store_ushort_address:
  "store_ushort x v |-- \<lceil>isvalidptr_short x\<rceil>\<^sub>p"
  unfolding store_ushort_def derivable1_def andp_def coq_prop_def by blast

lemma storeaux_valid_store_int_address:
  "store_int x v |-- \<lceil>isvalidptr_int x\<rceil>\<^sub>p"
  unfolding store_int_def derivable1_def andp_def coq_prop_def by blast

lemma storeaux_valid_store_uint_address:
  "store_uint x v |-- \<lceil>isvalidptr_int x\<rceil>\<^sub>p"
  unfolding store_uint_def derivable1_def andp_def coq_prop_def by blast

lemma storeaux_valid_store_int64_address:
  "store_int64 x v |-- \<lceil>isvalidptr_int64 x\<rceil>\<^sub>p"
  unfolding store_int64_def derivable1_def andp_def coq_prop_def by blast

lemma storeaux_valid_store_uint64_address:
  "store_uint64 x v |-- \<lceil>isvalidptr_int64 x\<rceil>\<^sub>p"
  unfolding store_uint64_def derivable1_def andp_def coq_prop_def by blast

lemma storeaux_valid_store_int128_address:
  "store_int128 x v |-- \<lceil>isvalidptr_int128 x\<rceil>\<^sub>p"
  unfolding store_int128_def derivable1_def andp_def coq_prop_def by blast

lemma storeaux_valid_store_uint128_address:
  "store_uint128 x v |-- \<lceil>isvalidptr_int128 x\<rceil>\<^sub>p"
  unfolding store_uint128_def derivable1_def andp_def coq_prop_def by blast

lemma valid_undef_store_float:
  "undef_store_float x |-- \<lceil>isvalidptr_float x\<rceil>\<^sub>p"
  unfolding undef_store_float_def derivable1_def andp_def coq_prop_def by blast

lemma valid_undef_store_double:
  "undef_store_double x |-- \<lceil>isvalidptr_double x\<rceil>\<^sub>p"
  unfolding undef_store_double_def derivable1_def andp_def coq_prop_def by blast

lemma valid_undef_store_long_double:
  "undef_store_long_double x |-- \<lceil>isvalidptr_long_double x\<rceil>\<^sub>p"
  unfolding undef_store_long_double_def derivable1_def andp_def coq_prop_def by blast

lemma aligned_4_plus:
  "aligned_4 x \<Longrightarrow> aligned_4 (x + 4 * k)"
  by (auto simp: aligned_4_def mod_eq_0_iff_dvd)

lemma store_align_n_zero:
  "store_align_n 0 = exp (\<lambda>xs :: int list.
    \<lceil>Zlength xs = 0 \<and> interval_list 0 0 addr_max_unsigned xs\<rceil>\<^sub>p &&
      store_align_list xs)"
  by (simp add: store_align_n_def addr_max_unsigned_def ptr_size_def ptr_align_def addr_max_unsigned_def)

lemma undef_store_int_align:
  "undef_store_int x |-- store_align_n 4"
  unfolding undef_store_int_def storeaux_noninit4_equation
  using guarded_store_bytes_noninit_align
    [where G="isvalidptr_int x" and x=x and n=4]
  by (simp add: isvalidptr_int_def addr_max_unsigned_def ptr_size_def ptr_align_def)

lemma store_int_align:
  "store_int x v |-- store_align_n 4"
  by (rule derivable1_trans[OF store_int_undef_store_int undef_store_int_align])

lemma undef_store_uint_align:
  "undef_store_uint x |-- store_align_n 4"
  using undef_store_int_align
  by (simp add: undef_store_int_def undef_store_uint_def)

lemma store_uint_align:
  "store_uint x v |-- store_align_n 4"
  by (rule derivable1_trans[OF store_uint_undef_store_uint undef_store_uint_align])

lemma undef_store_int64_align:
  "undef_store_int64 x |-- store_align_n 8"
  unfolding undef_store_int64_def storeaux_noninit8_equation
  using guarded_store_bytes_noninit_align
    [where G="isvalidptr_int64 x" and x=x and n=8]
  by (simp add: isvalidptr_int64_def addr_max_unsigned_def ptr_size_def ptr_align_def)

lemma store_int64_align:
  "store_int64 x v |-- store_align_n 8"
  by (rule derivable1_trans[OF store_int64_undef_store_int64 undef_store_int64_align])

lemma undef_store_uint64_align:
  "undef_store_uint64 x |-- store_align_n 8"
  using undef_store_int64_align
  by (simp add: undef_store_int64_def undef_store_uint64_def)

lemma store_uint64_align:
  "store_uint64 x v |-- store_align_n 8"
  by (rule derivable1_trans[OF store_uint64_undef_store_uint64 undef_store_uint64_align])

lemma store_ptr_valid_value:
  "store_ptr x v |-- \<lceil>valid_ptr_value v\<rceil>\<^sub>p"
  unfolding store_ptr_def
    derivable1_def andp_def coq_prop_def by blast

end


locale StoreLib_Operations = DerivedPred_Operations arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_n_bytes_to_Z endian_Z_to_n_bytes +
  StoreLib_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit
    byte_vector_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes
    "CEndian_Operations.merge_n_bytes endian_n_bytes_to_Z"
    "CEndian_Operations.merge_short endian_n_bytes_to_Z"
    "CEndian_Operations.merge_int endian_n_bytes_to_Z"
    "CEndian_Operations.merge_int64 endian_n_bytes_to_Z"
  for arch_ptr_size :: nat and arch_ptr_align :: int and arch_addr_max_unsigned :: int
    and join :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"
    and is_unit :: "'m \<Rightarrow> bool"
    and mstore :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"
    and mstore_noninit :: "addr \<Rightarrow> 'm Model_L"
    and endian_n_bytes_to_Z :: "nat \<Rightarrow> int list \<Rightarrow> int"
    and endian_Z_to_n_bytes :: "int \<Rightarrow> nat \<Rightarrow> int list"

locale StoreLibSig = DerivedPredSig arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_n_bytes_to_Z endian_Z_to_n_bytes + StoreLib_Operations arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_n_bytes_to_Z endian_Z_to_n_bytes
  for arch_ptr_size :: nat and arch_ptr_align :: int and arch_addr_max_unsigned :: int
    and join :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"
    and is_unit :: "'m \<Rightarrow> bool"
    and mstore :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"
    and mstore_noninit :: "addr \<Rightarrow> 'm Model_L"
    and endian_n_bytes_to_Z :: "nat \<Rightarrow> int list \<Rightarrow> int"
    and endian_Z_to_n_bytes :: "int \<Rightarrow> nat \<Rightarrow> int list"
begin

sublocale retained?: StoreLibSig_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit
    byte_vector_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes
    "CEndian_Operations.merge_n_bytes endian_n_bytes_to_Z"
    "CEndian_Operations.merge_short endian_n_bytes_to_Z"
    "CEndian_Operations.merge_int endian_n_bytes_to_Z"
    "CEndian_Operations.merge_int64 endian_n_bytes_to_Z"
    CNotation.sizeof_struct_type CNotation.sizeof_union_type
    CNotation.sizeof_enum_type CNotation.sizeof_alias_type CNotation.eval_addr_expr
    CNotation.rvalue_expr_equiv CNotation.lvalue_expr_equiv
  by unfold_locales

end


end
