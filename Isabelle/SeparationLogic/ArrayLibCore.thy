theory ArrayLibCore
  imports "./StoreAux"
begin

text \<open>Rocq mirror: SeparationLogic/ArrayLibCore.v.\<close>

locale ArrayLibCoreSig_Internal = StoreLibSig_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv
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



locale ArrayLibCoreSig = StoreLibSig arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_n_bytes_to_Z endian_Z_to_n_bytes
  for arch_ptr_size :: nat
    and arch_ptr_align :: int
    and arch_addr_max_unsigned :: int
    and join :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"
    and is_unit :: "'m \<Rightarrow> bool"
    and mstore :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"
    and mstore_noninit :: "addr \<Rightarrow> 'm Model_L"
    and endian_n_bytes_to_Z :: "nat \<Rightarrow> int list \<Rightarrow> int"
    and endian_Z_to_n_bytes :: "int \<Rightarrow> nat \<Rightarrow> int list"
begin

sublocale retained?: ArrayLibCoreSig_Internal
  arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit byte_vector_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes "(CEndian_Operations.merge_n_bytes endian_n_bytes_to_Z)" "(CEndian_Operations.merge_short endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int64 endian_n_bytes_to_Z)" CNotation.sizeof_struct_type CNotation.sizeof_union_type CNotation.sizeof_enum_type CNotation.sizeof_alias_type CNotation.eval_addr_expr CNotation.rvalue_expr_equiv CNotation.lvalue_expr_equiv
  by unfold_locales

end

locale Element_Store_Operations_Internal = StoreLib_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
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
      int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" +
  fixes sizeA :: int
    and storeA :: "addr \<Rightarrow> int \<Rightarrow> 'a \<Rightarrow> 'm Model_L"
    and undefstoreA :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"



locale Element_Store_Operations = StoreLib_Operations arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_n_bytes_to_Z endian_Z_to_n_bytes
  for arch_ptr_size :: nat
    and arch_ptr_align :: int
    and arch_addr_max_unsigned :: int
    and join :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"
    and is_unit :: "'m \<Rightarrow> bool"
    and mstore :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"
    and mstore_noninit :: "addr \<Rightarrow> 'm Model_L"
    and endian_n_bytes_to_Z :: "nat \<Rightarrow> int list \<Rightarrow> int"
    and endian_Z_to_n_bytes :: "int \<Rightarrow> nat \<Rightarrow> int list" +
  fixes sizeA :: int
    and storeA :: "addr \<Rightarrow> int \<Rightarrow> 'a \<Rightarrow> 'm Model_L"
    and undefstoreA :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"
begin

sublocale retained?: Element_Store_Operations_Internal
  arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit byte_vector_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes "(CEndian_Operations.merge_n_bytes endian_n_bytes_to_Z)" "(CEndian_Operations.merge_short endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int64 endian_n_bytes_to_Z)" sizeA storeA undefstoreA
  by unfold_locales

end

locale ArrayLib_Operations_Internal = Element_Store_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeA storeA undefstoreA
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
    and sizeA :: int
    and storeA :: "addr \<Rightarrow> int \<Rightarrow> 'a \<Rightarrow> 'm Model_L"
    and undefstoreA :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"



locale ArrayLib_Operations = Element_Store_Operations arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_n_bytes_to_Z endian_Z_to_n_bytes sizeA storeA undefstoreA
  for arch_ptr_size :: nat
    and arch_ptr_align :: int
    and arch_addr_max_unsigned :: int
    and join :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"
    and is_unit :: "'m \<Rightarrow> bool"
    and mstore :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"
    and mstore_noninit :: "addr \<Rightarrow> 'm Model_L"
    and endian_n_bytes_to_Z :: "nat \<Rightarrow> int list \<Rightarrow> int"
    and endian_Z_to_n_bytes :: "int \<Rightarrow> nat \<Rightarrow> int list"
    and sizeA :: int
    and storeA :: "addr \<Rightarrow> int \<Rightarrow> 'a \<Rightarrow> 'm Model_L"
    and undefstoreA :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"
begin

sublocale retained?: ArrayLib_Operations_Internal
  arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit byte_vector_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes "(CEndian_Operations.merge_n_bytes endian_n_bytes_to_Z)" "(CEndian_Operations.merge_short endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int64 endian_n_bytes_to_Z)" sizeA storeA undefstoreA
  by unfold_locales

end

locale ELEMENT_STORE_Internal = ArrayLibCoreSig_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv +
  Element_Store_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeA storeA undefstoreA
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
    and sizeA :: int
    and storeA :: "addr \<Rightarrow> int \<Rightarrow> 'a \<Rightarrow> 'm Model_L"
    and undefstoreA :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L" +
  assumes store_to_undefstore:
      "storeA x lo a |-- undefstoreA x lo"
    and storeA_shift:
      "storeA (x+n*sizeA) lo a --||-- storeA x (lo+n) a"
    and undefstoreA_shift:
      "undefstoreA (x+n*sizeA) lo --||-- undefstoreA x (lo+n)"
    and store_to_align:
      "storeA x lo a |-- store_align_n sizeA"
    and undefstore_to_align:
      "undefstoreA x lo |-- store_align_n sizeA"



locale ELEMENT_STORE = ArrayLibCoreSig arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_n_bytes_to_Z endian_Z_to_n_bytes +
  Element_Store_Operations arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_n_bytes_to_Z endian_Z_to_n_bytes sizeA storeA undefstoreA
  for arch_ptr_size :: nat
    and arch_ptr_align :: int
    and arch_addr_max_unsigned :: int
    and join :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"
    and is_unit :: "'m \<Rightarrow> bool"
    and mstore :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"
    and mstore_noninit :: "addr \<Rightarrow> 'm Model_L"
    and endian_n_bytes_to_Z :: "nat \<Rightarrow> int list \<Rightarrow> int"
    and endian_Z_to_n_bytes :: "int \<Rightarrow> nat \<Rightarrow> int list"
    and sizeA :: int
    and storeA :: "addr \<Rightarrow> int \<Rightarrow> 'a \<Rightarrow> 'm Model_L"
    and undefstoreA :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L" +
  assumes store_to_undefstore:
      "storeA x lo a |-- undefstoreA x lo"
    and storeA_shift:
      "storeA (x+n*sizeA) lo a --||-- storeA x (lo+n) a"
    and undefstoreA_shift:
      "undefstoreA (x+n*sizeA) lo --||-- undefstoreA x (lo+n)"
    and store_to_align:
      "storeA x lo a |-- store_align_n sizeA"
    and undefstore_to_align:
      "undefstoreA x lo |-- store_align_n sizeA"
begin

sublocale retained?: ELEMENT_STORE_Internal
  arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit byte_vector_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes "(CEndian_Operations.merge_n_bytes endian_n_bytes_to_Z)" "(CEndian_Operations.merge_short endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int64 endian_n_bytes_to_Z)" CNotation.sizeof_struct_type CNotation.sizeof_union_type CNotation.sizeof_enum_type CNotation.sizeof_alias_type CNotation.eval_addr_expr CNotation.rvalue_expr_equiv CNotation.lvalue_expr_equiv sizeA storeA undefstoreA
  by unfold_locales (fact store_to_undefstore storeA_shift undefstoreA_shift store_to_align undefstore_to_align)+

end

context ArrayLibCoreSig_Internal
begin

lemma andp_member_leftD:
  "w \<in> (P && Q) \<Longrightarrow> w \<in> P"
  unfolding andp_def by auto

lemma andp_member_rightD:
  "w \<in> (P && Q) \<Longrightarrow> w \<in> Q"
  unfolding andp_def by auto

lemma sepcon_memberE:
  assumes "w \<in> (P \<star>\<^sub>p Q)"
  obtains w1 w2 where "join w1 w2 w" "w1 \<in> P" "w2 \<in> Q"
  using assms unfolding sepcon_def by auto

lemma coq_prop_memberD:
  "w \<in> (\<lceil>P\<rceil>\<^sub>p) \<Longrightarrow> P"
  unfolding coq_prop_def by (rule CollectD)

lemma coq_prop_memberI:
  "P \<Longrightarrow> w \<in> (\<lceil>P\<rceil>\<^sub>p)"
  unfolding coq_prop_def by (rule CollectI)

lemma orp_memberD:
  "w \<in> (P || Q) \<Longrightarrow> w \<in> P \<or> w \<in> Q"
  unfolding orp_def by auto

lemma derivable_coq_propD:
  assumes rule: "X |-- (\<lceil>P\<rceil>\<^sub>p)" and member: "w \<in> X"
  shows P
proof -
  have implication: "\<forall>w. w \<in> X \<longrightarrow> w \<in> (\<lceil>P\<rceil>\<^sub>p)"
    using rule unfolding derivable1_def .
  have "w \<in> (\<lceil>P\<rceil>\<^sub>p)" by (rule implication[rule_format, OF member])
  then show P by (rule coq_prop_memberD)
qed

lemma store_array_rec_length:
  "(store_array_rec storeA x lo hi l) |-- (\<lceil>(int (length l) = hi-lo)\<rceil>\<^sub>p)"
proof (induction l arbitrary:lo)
  case Nil
  show ?case
  proof (unfold derivable1_def, intro allI impI)
    fix w
    assume source: "w \<in> store_array_rec storeA x lo hi []"
    have source_expanded:
        "w \<in> ((\<lceil>(lo=hi)\<rceil>\<^sub>p) && ((\<lceil>(([]::'a list)=[])\<rceil>\<^sub>p) && emp))"
      using source by simp
    have guard: "w \<in> (\<lceil>(lo=hi)\<rceil>\<^sub>p)"
      by (rule andp_member_leftD[OF source_expanded])
    have raw: "w \<in> {w. lo=hi}" using guard unfolding coq_prop_def .
    have lo_hi: "lo=hi" by (rule CollectD[OF raw])
    show "w \<in> (\<lceil>(int (length [])=hi-lo)\<rceil>\<^sub>p)"
      unfolding coq_prop_def using lo_hi by auto
  qed
next
  case (Cons a l)
  show ?case
  proof (unfold derivable1_def coq_prop_def, intro allI impI)
    fix w
    assume source:
        "w \<in> store_array_rec storeA x lo hi (a#l)"
    have source_expanded:
        "w \<in> ((storeA x lo a) \<star>\<^sub>p (store_array_rec storeA x (lo+1) hi l))"
      using source by simp
    obtain w1 w2 where tail: "w2 \<in> store_array_rec storeA x (lo+1) hi l"
      using sepcon_memberE[OF source_expanded] by blast
    have tail_guard:
        "w2 \<in> (\<lceil>(int (length l)=hi-(lo+1))\<rceil>\<^sub>p)"
      using Cons.IH[of "lo+1"] tail unfolding derivable1_def by blast
    have length_tail: "int (length l) = hi-(lo+1)"
      by (rule coq_prop_memberD[OF tail_guard])
    show "w \<in> {w. int (length (a#l)) = hi-lo}"
      using length_tail by (simp only: Set.mem_Collect_eq list.size; linarith)
  qed
qed

lemma store_array_rec_Zlength:
  "(store_array_rec storeA x lo hi l) |-- (\<lceil>(Zlength l = hi-lo)\<rceil>\<^sub>p)"
  using store_array_rec_length[of storeA x lo hi l]
  by (simp add: Zlength_def)

lemma store_array_rec_nil:
  "(store_array_rec storeA x lo lo l) |-- ((\<lceil>(l=[])\<rceil>\<^sub>p) && emp)"
proof (cases l)
  case Nil
  show ?thesis
  proof (unfold Nil derivable1_def, intro allI impI)
    fix w
    assume source: "w \<in> store_array_rec storeA x lo lo []"
    have expanded:
        "w \<in> ((\<lceil>True\<rceil>\<^sub>p) && ((\<lceil>True\<rceil>\<^sub>p) && emp))"
      using source by simp
    have tail: "w \<in> ((\<lceil>True\<rceil>\<^sub>p) && emp)"
      by (rule andp_member_rightD[OF expanded])
    have emp_member: "w \<in> emp" by (rule andp_member_rightD[OF tail])
    have pure_member: "w \<in> (\<lceil>(([]::'a list)=[])\<rceil>\<^sub>p)"
      by (rule coq_prop_memberI) simp
    show "w \<in> ((\<lceil>(([]::'a list)=[])\<rceil>\<^sub>p) && emp)"
      unfolding andp_def
      by (rule CollectI, rule conjI, rule pure_member, rule emp_member)
  qed
next
  case (Cons a xs)
  have impossible:
      "(store_array_rec storeA x lo lo (a#xs)) |-- (\<lceil>False\<rceil>\<^sub>p)"
  proof (unfold derivable1_def coq_prop_def, intro allI impI)
    fix w
    assume source: "w \<in> store_array_rec storeA x lo lo (a#xs)"
    have length_eq: "int (length (a#xs)) = lo-lo"
      by (rule derivable_coq_propD
          [OF store_array_rec_length[of storeA x lo lo "a#xs"] source])
    then show "w \<in> {w. False}" by simp
  qed
  show ?thesis unfolding Cons
    using impossible unfolding derivable1_def coq_prop_def by auto
qed

lemma store_array_rec_valid:
  "(store_array_rec storeA x lo hi l) |-- (\<lceil>(lo \<le> hi)\<rceil>\<^sub>p)"
proof (unfold derivable1_def coq_prop_def, intro allI impI)
  fix w
  assume source: "w \<in> store_array_rec storeA x lo hi l"
  have length_eq: "int (length l)=hi-lo"
    by (rule derivable_coq_propD
        [OF store_array_rec_length[of storeA x lo hi l] source])
  show "w \<in> {w. lo \<le> hi}"
    using length_eq by (simp only: Set.mem_Collect_eq; linarith)
qed

lemma store_array_length:
  "(store_array storeA x n l) |-- (\<lceil>(int (length l)=n)\<rceil>\<^sub>p)"
  unfolding store_array_def
  using store_array_rec_length[of storeA x 0 n l] by simp

lemma store_array_Zlength:
  "(store_array storeA x n l) |-- (\<lceil>(Zlength l=n)\<rceil>\<^sub>p)"
  using store_array_length[of storeA x n l] by (simp add: Zlength_def)

lemma store_array_valid:
  "(store_array storeA x n l) |-- (\<lceil>(0 \<le> n)\<rceil>\<^sub>p)"
proof (unfold derivable1_def coq_prop_def, intro allI impI)
  fix w
  assume source: "w \<in> store_array storeA x n l"
  have length_eq: "int (length l)=n"
    by (rule derivable_coq_propD
        [OF store_array_length[of storeA x n l] source])
  show "w \<in> {w. 0 \<le> n}"
    using length_eq by (simp only: Set.mem_Collect_eq; linarith)
qed

lemma store_array_missing_i_rec_length_member:
  assumes source: "w \<in> store_array_missing_i_rec storeA x i lo hi l"
  shows "int (length l)=hi-lo"
  using source
proof (induction l arbitrary:lo w)
  case Nil
  have false_member: "w \<in> (\<lceil>False\<rceil>\<^sub>p)"
    using Nil.prems by (simp only: store_array_missing_i_rec.simps)
  have impossible: False by (rule coq_prop_memberD[OF false_member])
  show ?case by (rule FalseE[OF impossible])
next
  case (Cons a l)
  show ?case
  proof (cases "i=lo")
    case True
    have expanded:
        "w \<in> (((\<lceil>True\<rceil>\<^sub>p) && (store_array_rec storeA x (lo+1) hi l)) || ((\<lceil>False\<rceil>\<^sub>p) && ((storeA x lo a) \<star>\<^sub>p (store_array_missing_i_rec storeA x lo (lo+1) hi l))))"
      using Cons.prems True
      by (simp only: store_array_missing_i_rec.simps simp_thms less_irrefl)
    from orp_memberD[OF expanded] have tail:
        "w \<in> store_array_rec storeA x (lo+1) hi l"
    proof
      assume left_branch:
        "w \<in> ((\<lceil>True\<rceil>\<^sub>p) && (store_array_rec storeA x (lo+1) hi l))"
      show ?thesis by (rule andp_member_rightD[OF left_branch])
    next
      assume right_branch:
        "w \<in> ((\<lceil>False\<rceil>\<^sub>p) && ((storeA x lo a) \<star>\<^sub>p (store_array_missing_i_rec storeA x lo (lo+1) hi l)))"
      have false_member: "w \<in> (\<lceil>False\<rceil>\<^sub>p)"
        by (rule andp_member_leftD[OF right_branch])
      have impossible: False by (rule coq_prop_memberD[OF false_member])
      show ?thesis by (rule FalseE[OF impossible])
    qed
    have length_tail: "int (length l)=hi-(lo+1)"
      by (rule derivable_coq_propD
          [OF store_array_rec_length[of storeA x "lo+1" hi l] tail])
    show ?thesis using length_tail by (simp; linarith)
  next
    case False
    have expanded:
        "w \<in> (((\<lceil>False\<rceil>\<^sub>p) && (store_array_rec storeA x (lo+1) hi l)) || ((\<lceil>(i>lo)\<rceil>\<^sub>p) && ((storeA x lo a) \<star>\<^sub>p (store_array_missing_i_rec storeA x i (lo+1) hi l))))"
      using Cons.prems False
      by (simp only: store_array_missing_i_rec.simps simp_thms)
    from orp_memberD[OF expanded] have branch:
        "w \<in> ((\<lceil>(i>lo)\<rceil>\<^sub>p) && ((storeA x lo a) \<star>\<^sub>p (store_array_missing_i_rec storeA x i (lo+1) hi l)))"
    proof
      assume left_branch:
        "w \<in> ((\<lceil>False\<rceil>\<^sub>p) && (store_array_rec storeA x (lo+1) hi l))"
      have false_member: "w \<in> (\<lceil>False\<rceil>\<^sub>p)"
        by (rule andp_member_leftD[OF left_branch])
      have impossible: False by (rule coq_prop_memberD[OF false_member])
      show ?thesis by (rule FalseE[OF impossible])
    next
      assume right_branch:
        "w \<in> ((\<lceil>(i>lo)\<rceil>\<^sub>p) && ((storeA x lo a) \<star>\<^sub>p (store_array_missing_i_rec storeA x i (lo+1) hi l)))"
      show ?thesis by (rule right_branch)
    qed
    have sep_member:
        "w \<in> ((storeA x lo a) \<star>\<^sub>p (store_array_missing_i_rec storeA x i (lo+1) hi l))"
      by (rule andp_member_rightD[OF branch])
    obtain w1 w2 where tail:
        "w2 \<in> store_array_missing_i_rec storeA x i (lo+1) hi l"
      using sepcon_memberE[OF sep_member] by blast
    have length_tail: "int (length l)=hi-(lo+1)"
      by (rule Cons.IH[OF tail])
    show ?thesis using length_tail by (simp; linarith)
  qed
qed

lemma store_array_missing_i_rec_length:
  "(store_array_missing_i_rec storeA x i lo hi l) |-- (\<lceil>(int (length l)=hi-lo)\<rceil>\<^sub>p)"
proof (unfold derivable1_def, intro allI impI)
  fix w
  assume source: "w \<in> store_array_missing_i_rec storeA x i lo hi l"
  have length_eq: "int (length l)=hi-lo"
    by (rule store_array_missing_i_rec_length_member[OF source])
  show "w \<in> (\<lceil>(int (length l)=hi-lo)\<rceil>\<^sub>p)"
    by (rule coq_prop_memberI[OF length_eq])
qed

lemma store_array_missing_i_rec_Zlength:
  "(store_array_missing_i_rec storeA x i lo hi l) |-- (\<lceil>(Zlength l=hi-lo)\<rceil>\<^sub>p)"
  using store_array_missing_i_rec_length[of storeA x i lo hi l]
  by (simp add: Zlength_def)

lemma store_array_missing_i_rec_valid:
  "(store_array_missing_i_rec storeA x i lo hi l) |-- (\<lceil>(lo \<le> hi)\<rceil>\<^sub>p)"
proof (unfold derivable1_def coq_prop_def, intro allI impI)
  fix w
  assume source: "w \<in> store_array_missing_i_rec storeA x i lo hi l"
  have length_eq: "int (length l)=hi-lo"
    by (rule derivable_coq_propD
        [OF store_array_missing_i_rec_length[of storeA x i lo hi l] source])
  show "w \<in> {w. lo \<le> hi}"
    using length_eq by (simp only: Set.mem_Collect_eq; linarith)
qed

lemma store_array_missing_i_valid:
  "(store_array_missing_i_rec storeA x i 0 n l) |-- (\<lceil>(0 \<le> n)\<rceil>\<^sub>p)"
  using store_array_missing_i_rec_valid[of storeA x i 0 n l] by simp

lemma store_array_rec_split_to_missing_i:
  assumes bounds: "lo \<le> n" "n < hi"
  shows "store_array_rec storeA x lo hi xs |--
    storeA x n (Znth (n-lo) xs d) \<star>\<^sub>p
      store_array_missing_i_rec storeA x n lo hi xs"
  using bounds
proof (induction xs arbitrary: lo)
  case Nil
  then show ?case
    by (auto simp: store_array_rec.simps store_array_missing_i_rec.simps
          derivable1_def sepcon_def andp_def coq_prop_def;
        linarith)
next
  case (Cons a xs)
  show ?case
  proof (cases "n=lo")
    case True
    then show ?thesis
      by (auto simp: store_array_rec.simps store_array_missing_i_rec.simps
            Znth_def derivable1_def sepcon_def orp_def andp_def coq_prop_def;
          blast)
  next
    case False
    with Cons.prems have lt: "lo < n" by linarith
    have tail_bounds: "lo+1 \<le> n" "n < hi" using lt Cons.prems by linarith+
    have index:
      "Znth (n-lo) (a#xs) d = Znth (n-(lo+1)) xs d"
    proof -
      have nonnegative: "0 \<le> n-(lo+1)" using lt by linarith
      have argument: "n-lo = (n-(lo+1))+1" by linarith
      show ?thesis
        using nonnegative unfolding argument
        by (simp add: Znth_cons algebra_simps)
    qed
    let ?A = "storeA x lo a"
    let ?B = "storeA x n (Znth (n-lo) (a#xs) d)"
    let ?M = "store_array_missing_i_rec storeA x n (lo+1) hi xs"
    have ih:
      "store_array_rec storeA x (lo+1) hi xs |-- ?B \<star>\<^sub>p ?M"
      using Cons.IH[OF tail_bounds] index by simp
    have lifted:
      "?A \<star>\<^sub>p store_array_rec storeA x (lo+1) hi xs |--
        ?A \<star>\<^sub>p (?B \<star>\<^sub>p ?M)"
      by (rule derivable1_sepcon_mono[OF derivable1_refl ih])
    have assoc_back:
      "(?B \<star>\<^sub>p ?A) \<star>\<^sub>p ?M |--
        ?B \<star>\<^sub>p (?A \<star>\<^sub>p ?M)"
      using logic_equiv_sepcon_assoc[of ?B ?A ?M]
      unfolding logic_equiv_def by blast
    have middle:
      "?A \<star>\<^sub>p (?B \<star>\<^sub>p ?M) |--
        ?B \<star>\<^sub>p (?A \<star>\<^sub>p ?M)"
      by (rule derivable1_trans[OF derivable1_sepcon_assoc1
            derivable1_trans[OF
              derivable1_sepcon_mono[OF derivable1_sepcon_comm derivable1_refl]
              assoc_back]])
    have missing_intro:
      "?A \<star>\<^sub>p ?M |--
        store_array_missing_i_rec storeA x n lo hi (a#xs)"
      using lt
      by (auto simp: store_array_missing_i_rec.simps derivable1_def
            sepcon_def orp_def andp_def coq_prop_def;
          blast)
    have finish:
      "?B \<star>\<^sub>p (?A \<star>\<^sub>p ?M) |--
        ?B \<star>\<^sub>p store_array_missing_i_rec storeA x n lo hi (a#xs)"
      by (rule derivable1_sepcon_mono[OF derivable1_refl missing_intro])
    show ?thesis
      by (simp only: store_array_rec.simps;
          rule derivable1_trans[OF lifted derivable1_trans[OF middle finish]])
  qed
qed

lemma store_array_split_to_missing_i:
  assumes "0 \<le> n" "n < m"
  shows "store_array storeA x m xs |--
    storeA x n (Znth n xs d) \<star>\<^sub>p
      store_array_missing_i_rec storeA x n 0 m xs"
  using store_array_rec_split_to_missing_i[of 0 n m storeA x xs d]
    assms unfolding store_array_def by simp

lemma store_array_missing_i_merge_to_rec:
  assumes bounds: "lo \<le> n" "n < hi"
  shows "storeA x n a \<star>\<^sub>p
      store_array_missing_i_rec storeA x n lo hi xs |--
    store_array_rec storeA x lo hi (replace_Znth (n-lo) a xs)"
  using bounds
proof (induction xs arbitrary: lo)
  case Nil
  then show ?case
    by (auto simp: store_array_missing_i_rec.simps store_array_rec.simps
          replace_Znth_def replace_nth_def derivable1_def sepcon_def coq_prop_def;
        linarith)
next
  case (Cons old xs)
  show ?case
  proof (cases "n=lo")
    case True
    then show ?thesis
      by (auto simp: store_array_missing_i_rec.simps store_array_rec.simps
            replace_Znth_def replace_nth_def derivable1_def sepcon_def orp_def andp_def
            coq_prop_def;
          blast)
  next
    case False
    with Cons.prems have lt: "lo < n" by linarith
    have tail_bounds: "lo+1 \<le> n" "n < hi" using lt Cons.prems by linarith+
    have nonnegative: "0 \<le> n-(lo+1)" using lt by linarith
    have argument: "n-lo = (n-(lo+1))+1" by linarith
    have nat_argument:
      "nat (n-lo) = Suc (nat (n-(lo+1)))"
      unfolding argument using nonnegative by simp
    have replacement:
      "replace_Znth (n-lo) a (old#xs) =
        old # replace_Znth (n-(lo+1)) a xs"
      by (simp add: replace_Znth_def replace_nth_def nat_argument)
    let ?A = "storeA x lo old"
    let ?B = "storeA x n a"
    let ?M = "store_array_missing_i_rec storeA x n (lo+1) hi xs"
    have missing_elim:
      "store_array_missing_i_rec storeA x n lo hi (old#xs) |--
        ?A \<star>\<^sub>p ?M"
      using lt
      by (auto simp: store_array_missing_i_rec.simps derivable1_def
            sepcon_def orp_def andp_def coq_prop_def;
          blast)
    have exposed:
      "?B \<star>\<^sub>p store_array_missing_i_rec storeA x n lo hi (old#xs) |--
        ?B \<star>\<^sub>p (?A \<star>\<^sub>p ?M)"
      by (rule derivable1_sepcon_mono[OF derivable1_refl missing_elim])
    have assoc_back:
      "(?A \<star>\<^sub>p ?B) \<star>\<^sub>p ?M |--
        ?A \<star>\<^sub>p (?B \<star>\<^sub>p ?M)"
      using logic_equiv_sepcon_assoc[of ?A ?B ?M]
      unfolding logic_equiv_def by blast
    have reorder:
      "?B \<star>\<^sub>p (?A \<star>\<^sub>p ?M) |--
        ?A \<star>\<^sub>p (?B \<star>\<^sub>p ?M)"
      by (rule derivable1_trans[OF derivable1_sepcon_assoc1
            derivable1_trans[OF
              derivable1_sepcon_mono[OF derivable1_sepcon_comm derivable1_refl]
              assoc_back]])
    have ih:
      "?B \<star>\<^sub>p ?M |--
        store_array_rec storeA x (lo+1) hi
          (replace_Znth (n-(lo+1)) a xs)"
      by (rule Cons.IH[OF tail_bounds])
    have finish:
      "?A \<star>\<^sub>p (?B \<star>\<^sub>p ?M) |--
        ?A \<star>\<^sub>p store_array_rec storeA x (lo+1) hi
          (replace_Znth (n-(lo+1)) a xs)"
      by (rule derivable1_sepcon_mono[OF derivable1_refl ih])
    show ?thesis
      unfolding replacement
      apply (simp only: store_array_rec.simps)
      by (rule derivable1_trans[OF exposed derivable1_trans[OF reorder finish]])
  qed
qed

lemma store_array_missing_i_merge_to_array:
  assumes "0 \<le> n" "n < m"
  shows "storeA x n a \<star>\<^sub>p
      store_array_missing_i_rec storeA x n 0 m xs |--
    store_array storeA x m (replace_Znth n a xs)"
  using store_array_missing_i_merge_to_rec[of 0 n m storeA x a xs]
    assms unfolding store_array_def by simp

lemma store_undef_array_rec_append_equiv:
  "store_undef_array_rec storeF x lo hi (n1+n2) --||--
    store_undef_array_rec storeF x lo (lo+int n1) n1 \<star>\<^sub>p
      store_undef_array_rec storeF x (lo+int n1) hi n2"
proof (induction n1 arbitrary: lo)
  case 0
  have left_unit:
    "emp \<star>\<^sub>p store_undef_array_rec storeF x lo hi n2 --||--
      store_undef_array_rec storeF x lo hi n2"
    by (rule logic_equiv_trans[OF logic_equiv_sepcon_comm
          logic_equiv_sepcon_emp])
  have zero_right:
    "store_undef_array_rec storeF x lo (lo+int 0) 0 \<star>\<^sub>p
        store_undef_array_rec storeF x (lo+int 0) hi n2 --||--
      store_undef_array_rec storeF x lo hi n2"
    using left_unit
    by (simp add: andp_def coq_prop_def)
  show ?case
    using logic_equiv_symm[OF zero_right] by simp
next
  case (Suc n1)
  have tail:
    "store_undef_array_rec storeF x (lo+1) hi (n1+n2) --||--
      store_undef_array_rec storeF x (lo+1) ((lo+1)+int n1) n1 \<star>\<^sub>p
        store_undef_array_rec storeF x ((lo+1)+int n1) hi n2"
    by (rule Suc.IH)
  have sepcon_cong:
    "\<And>p p' q q'. p --||-- p' \<Longrightarrow> q --||-- q' \<Longrightarrow>
      p \<star>\<^sub>p q --||-- p' \<star>\<^sub>p q'"
    unfolding logic_equiv_def derivable1_def sepcon_def by blast
  have lifted:
    "storeF x lo \<star>\<^sub>p
        store_undef_array_rec storeF x (lo+1) hi (n1+n2) --||--
      storeF x lo \<star>\<^sub>p
        (store_undef_array_rec storeF x (lo+1) ((lo+1)+int n1) n1 \<star>\<^sub>p
          store_undef_array_rec storeF x ((lo+1)+int n1) hi n2)"
    by (rule sepcon_cong[OF logic_equiv_refl tail])
  show ?case
    apply (simp only: add_Suc store_undef_array_rec.simps)
    using logic_equiv_trans[OF lifted logic_equiv_sepcon_assoc]
    by (simp add: add.assoc)
qed

lemma store_array_rec_append_merge:
  "store_array_rec storeF x lo mid xs \<star>\<^sub>p
      store_array_rec storeF x mid hi ys |--
    store_array_rec storeF x lo hi (xs@ys)"
proof (induction xs arbitrary: lo)
  case Nil
  show ?case
    apply (simp only: append_Nil store_array_rec.simps)
    using unit_spec join_comm
    unfolding derivable1_def sepcon_def andp_def coq_prop_def emp_def
    by blast
next
  case (Cons a xs)
  let ?A = "storeF x lo a"
  let ?X = "store_array_rec storeF x (lo+1) mid xs"
  let ?Y = "store_array_rec storeF x mid hi ys"
  have assoc_back:
    "(?A \<star>\<^sub>p ?X) \<star>\<^sub>p ?Y |--
      ?A \<star>\<^sub>p (?X \<star>\<^sub>p ?Y)"
    using logic_equiv_sepcon_assoc[of ?A ?X ?Y]
    unfolding logic_equiv_def by blast
  have finish:
    "?A \<star>\<^sub>p (?X \<star>\<^sub>p ?Y) |--
      ?A \<star>\<^sub>p store_array_rec storeF x (lo+1) hi (xs@ys)"
    by (rule derivable1_sepcon_mono[OF derivable1_refl Cons.IH])
  show ?case
    by (simp only: store_array_rec.simps append_Cons;
        rule derivable1_trans[OF assoc_back finish])
qed

lemma store_array_rec_append_split:
  "store_array_rec storeF x lo hi (xs@ys) |--
    store_array_rec storeF x lo (lo+int (length xs)) xs \<star>\<^sub>p
      store_array_rec storeF x (lo+int (length xs)) hi ys"
proof (induction xs arbitrary: lo)
  case Nil
  have left_unit:
    "emp \<star>\<^sub>p store_array_rec storeF x lo hi ys --||--
      store_array_rec storeF x lo hi ys"
    by (rule logic_equiv_trans[OF logic_equiv_sepcon_comm
          logic_equiv_sepcon_emp])
  have zero_right:
    "store_array_rec storeF x lo (lo+int (length ([]::'a list))) [] \<star>\<^sub>p
        store_array_rec storeF x (lo+int (length ([]::'a list))) hi ys --||--
      store_array_rec storeF x lo hi ys"
    using left_unit by (simp add: andp_def coq_prop_def)
  have zero_forward:
    "store_array_rec storeF x lo hi ys |--
      store_array_rec storeF x lo (lo+int (length ([]::'a list))) [] \<star>\<^sub>p
        store_array_rec storeF x (lo+int (length ([]::'a list))) hi ys"
    using logic_equiv_symm[OF zero_right]
    unfolding logic_equiv_def by blast
  show ?case
    using zero_forward by simp
next
  case (Cons a xs)
  have tail:
    "store_array_rec storeF x (lo+1) hi (xs@ys) |--
      store_array_rec storeF x (lo+1) ((lo+1)+int (length xs)) xs \<star>\<^sub>p
        store_array_rec storeF x ((lo+1)+int (length xs)) hi ys"
    by (rule Cons.IH)
  have lifted:
    "storeF x lo a \<star>\<^sub>p store_array_rec storeF x (lo+1) hi (xs@ys) |--
      storeF x lo a \<star>\<^sub>p
        (store_array_rec storeF x (lo+1) ((lo+1)+int (length xs)) xs \<star>\<^sub>p
          store_array_rec storeF x ((lo+1)+int (length xs)) hi ys)"
    by (rule derivable1_sepcon_mono[OF derivable1_refl tail])
  show ?case
    apply (simp only: append_Cons store_array_rec.simps length_Cons)
    using derivable1_trans[OF lifted derivable1_sepcon_assoc1]
    by (simp add: add.assoc)
qed

lemma store_array_rec_Zsublist_split:
  assumes bounds: "lo \<le> mid" "mid \<le> hi"
  shows "store_array_rec storeF x lo hi zs |--
    store_array_rec storeF x lo mid (sublist 0 (mid-lo) zs) \<star>\<^sub>p
      store_array_rec storeF x mid hi (sublist (mid-lo) (hi-lo) zs)"
proof (unfold derivable1_def, intro allI impI)
  fix w
  assume source: "w \<in> store_array_rec storeF x lo hi zs"
  have length_eq: "int (length zs) = hi-lo"
    by (rule derivable_coq_propD[OF store_array_rec_length source])
  let ?k = "nat (mid-lo)"
  let ?p = "sublist 0 (mid-lo) zs"
  let ?q = "sublist (mid-lo) (hi-lo) zs"
  have total: "nat (hi-lo) = length zs" using length_eq by simp
  have k_bound: "?k \<le> length zs" using bounds length_eq by simp
  have p_eq: "?p = take ?k zs"
    using bounds by (simp add: sublist_def)
  have q_eq: "?q = drop ?k zs"
    using bounds total by (simp add: sublist_def)
  have decomposition: "take ?k zs @ drop ?k zs = zs"
    by (rule append_take_drop_id)
  have p_length: "int (length ?p) = mid-lo"
    using bounds k_bound unfolding p_eq by simp
  have split_point: "lo + int (length ?p) = mid" using p_length by linarith
  have split_point_take:
    "lo + int (length (take ?k zs)) = mid"
    using split_point unfolding p_eq .
  have split_rule:
    "store_array_rec storeF x lo hi (take ?k zs @ drop ?k zs) |--
      store_array_rec storeF x lo (lo+int (length (take ?k zs))) (take ?k zs)
        \<star>\<^sub>p
      store_array_rec storeF x (lo+int (length (take ?k zs))) hi (drop ?k zs)"
    by (rule store_array_rec_append_split)
  have raw_source:
    "w \<in> store_array_rec storeF x lo hi (take ?k zs @ drop ?k zs)"
    using source unfolding decomposition .
  have target:
    "w \<in> store_array_rec storeF x lo (lo+int (length (take ?k zs))) (take ?k zs)
      \<star>\<^sub>p
      store_array_rec storeF x (lo+int (length (take ?k zs))) hi (drop ?k zs)"
    using split_rule raw_source unfolding derivable1_def by blast
  show "w \<in> store_array_rec storeF x lo mid ?p \<star>\<^sub>p
      store_array_rec storeF x mid hi ?q"
    using target unfolding p_eq q_eq split_point_take .
qed

lemma store_undef_array_rec_split_missing:
  assumes count: "len = nat (hi-lo)" and bounds: "lo \<le> n" "n < hi"
  shows "store_undef_array_rec storeF x lo hi len |--
    storeF x n \<star>\<^sub>p
      store_undef_array_missing_i_rec storeF x n lo hi len"
  using count bounds
proof (induction len arbitrary: lo n hi)
  case 0
  then show ?case by simp
next
  case (Suc len)
  have lo_hi: "lo < hi" using Suc.prems by linarith
  have tail_count: "len = nat (hi-(lo+1))"
    using Suc.prems lo_hi by simp
  show ?case
  proof (cases "n=lo")
    case True
    then show ?thesis
      by (auto simp: store_undef_array_rec.simps
            store_undef_array_missing_i_rec.simps derivable1_def
            sepcon_def orp_def andp_def coq_prop_def;
          blast)
  next
    case False
    with Suc.prems have lt: "lo < n" by linarith
    have tail_bounds: "lo+1 \<le> n" "n < hi" using lt Suc.prems by linarith+
    let ?A = "storeF x lo"
    let ?B = "storeF x n"
    let ?M = "store_undef_array_missing_i_rec storeF x n (lo+1) hi len"
    have ih:
      "store_undef_array_rec storeF x (lo+1) hi len |-- ?B \<star>\<^sub>p ?M"
      by (rule Suc.IH[OF tail_count tail_bounds])
    have lifted:
      "?A \<star>\<^sub>p store_undef_array_rec storeF x (lo+1) hi len |--
        ?A \<star>\<^sub>p (?B \<star>\<^sub>p ?M)"
      by (rule derivable1_sepcon_mono[OF derivable1_refl ih])
    have assoc_back:
      "(?B \<star>\<^sub>p ?A) \<star>\<^sub>p ?M |--
        ?B \<star>\<^sub>p (?A \<star>\<^sub>p ?M)"
      using logic_equiv_sepcon_assoc[of ?B ?A ?M]
      unfolding logic_equiv_def by blast
    have reorder:
      "?A \<star>\<^sub>p (?B \<star>\<^sub>p ?M) |--
        ?B \<star>\<^sub>p (?A \<star>\<^sub>p ?M)"
      by (rule derivable1_trans[OF derivable1_sepcon_assoc1
            derivable1_trans[OF
              derivable1_sepcon_mono[OF derivable1_sepcon_comm derivable1_refl]
              assoc_back]])
    have missing_intro:
      "?A \<star>\<^sub>p ?M |--
        store_undef_array_missing_i_rec storeF x n lo hi (Suc len)"
      using lt
      by (auto simp: store_undef_array_missing_i_rec.simps derivable1_def
            sepcon_def orp_def andp_def coq_prop_def;
          blast)
    have finish:
      "?B \<star>\<^sub>p (?A \<star>\<^sub>p ?M) |--
        ?B \<star>\<^sub>p
          store_undef_array_missing_i_rec storeF x n lo hi (Suc len)"
      by (rule derivable1_sepcon_mono[OF derivable1_refl missing_intro])
    show ?thesis
      by (simp only: store_undef_array_rec.simps;
          rule derivable1_trans[OF lifted derivable1_trans[OF reorder finish]])
  qed
qed

lemma store_undef_array_missing_merge:
  assumes count: "len = nat (hi-lo)" and bounds: "lo \<le> n" "n < hi"
  shows "storeF x n \<star>\<^sub>p
      store_undef_array_missing_i_rec storeF x n lo hi len |--
    store_undef_array_rec storeF x lo hi len"
  using count bounds
proof (induction len arbitrary: lo n hi)
  case 0
  then show ?case by simp
next
  case (Suc len)
  have lo_hi: "lo < hi" using Suc.prems by linarith
  have tail_count: "len = nat (hi-(lo+1))"
    using Suc.prems lo_hi by simp
  show ?case
  proof (cases "n=lo")
    case True
    then show ?thesis
      by (auto simp: store_undef_array_rec.simps
            store_undef_array_missing_i_rec.simps derivable1_def
            sepcon_def orp_def andp_def coq_prop_def;
          blast)
  next
    case False
    with Suc.prems have lt: "lo < n" by linarith
    have tail_bounds: "lo+1 \<le> n" "n < hi" using lt Suc.prems by linarith+
    let ?A = "storeF x lo"
    let ?B = "storeF x n"
    let ?M = "store_undef_array_missing_i_rec storeF x n (lo+1) hi len"
    have missing_elim:
      "store_undef_array_missing_i_rec storeF x n lo hi (Suc len) |--
        ?A \<star>\<^sub>p ?M"
      using lt
      by (auto simp: store_undef_array_missing_i_rec.simps derivable1_def
            sepcon_def orp_def andp_def coq_prop_def;
          blast)
    have exposed:
      "?B \<star>\<^sub>p store_undef_array_missing_i_rec storeF x n lo hi (Suc len) |--
        ?B \<star>\<^sub>p (?A \<star>\<^sub>p ?M)"
      by (rule derivable1_sepcon_mono[OF derivable1_refl missing_elim])
    have assoc_back:
      "(?A \<star>\<^sub>p ?B) \<star>\<^sub>p ?M |--
        ?A \<star>\<^sub>p (?B \<star>\<^sub>p ?M)"
      using logic_equiv_sepcon_assoc[of ?A ?B ?M]
      unfolding logic_equiv_def by blast
    have reorder:
      "?B \<star>\<^sub>p (?A \<star>\<^sub>p ?M) |--
        ?A \<star>\<^sub>p (?B \<star>\<^sub>p ?M)"
      by (rule derivable1_trans[OF derivable1_sepcon_assoc1
            derivable1_trans[OF
              derivable1_sepcon_mono[OF derivable1_sepcon_comm derivable1_refl]
              assoc_back]])
    have ih:
      "?B \<star>\<^sub>p ?M |--
        store_undef_array_rec storeF x (lo+1) hi len"
      by (rule Suc.IH[OF tail_count tail_bounds])
    have finish:
      "?A \<star>\<^sub>p (?B \<star>\<^sub>p ?M) |--
        ?A \<star>\<^sub>p store_undef_array_rec storeF x (lo+1) hi len"
      by (rule derivable1_sepcon_mono[OF derivable1_refl ih])
    show ?thesis
      by (simp only: store_undef_array_rec.simps;
          rule derivable1_trans[OF exposed derivable1_trans[OF reorder finish]])
  qed
qed

lemma store_array_missing_at_end_false:
  "store_array_missing_i_rec storeF x (lo+int (length xs)) lo hi xs |--
    (\<lceil>False\<rceil>\<^sub>p)"
proof (induction xs arbitrary: lo)
  case Nil
  show ?case by (simp add: derivable1_refl)
next
  case (Cons a xs)
  show ?case
  proof (unfold derivable1_def coq_prop_def, intro allI impI)
    fix w
    assume source:
      "w \<in> store_array_missing_i_rec storeF x
        (lo+int (length (a#xs))) lo hi (a#xs)"
    have expanded:
      "w \<in> (((\<lceil>(lo+int (length (a#xs))=lo)\<rceil>\<^sub>p) && (store_array_rec storeF x (lo+1) hi xs)) || ((\<lceil>(lo+int (length (a#xs))>lo)\<rceil>\<^sub>p) && ((storeF x lo a) \<star>\<^sub>p (store_array_missing_i_rec storeF x
              (lo+int (length (a#xs))) (lo+1) hi xs))))"
      using source by simp
    from orp_memberD[OF expanded] have False
    proof
      assume left:
        "w \<in> ((\<lceil>(lo+int (length (a#xs))=lo)\<rceil>\<^sub>p) && (store_array_rec storeF x (lo+1) hi xs))"
      have equality: "lo+int (length (a#xs))=lo"
        by (rule coq_prop_memberD[OF andp_member_leftD[OF left]])
      then show False by simp
    next
      assume right:
        "w \<in> ((\<lceil>(lo+int (length (a#xs))>lo)\<rceil>\<^sub>p) && ((storeF x lo a) \<star>\<^sub>p (store_array_missing_i_rec storeF x
              (lo+int (length (a#xs))) (lo+1) hi xs)))"
      have spatial:
        "w \<in> ((storeF x lo a) \<star>\<^sub>p (store_array_missing_i_rec storeF x
            (lo+int (length (a#xs))) (lo+1) hi xs))"
        by (rule andp_member_rightD[OF right])
      from spatial obtain w1 w2 where
        join: "join w1 w2 w"
        and head: "w1 \<in> storeF x lo a"
        and tail0:
          "w2 \<in> store_array_missing_i_rec storeF x
            (lo+int (length (a#xs))) (lo+1) hi xs"
        by (rule sepcon_memberE)
      have tail:
        "w2 \<in> store_array_missing_i_rec storeF x
          ((lo+1)+int (length xs)) (lo+1) hi xs"
        using tail0 by (simp add: add.assoc)
      from Cons.IH[of "lo+1"] have ih_raw:
        "\<forall>u. u \<in> store_array_missing_i_rec storeF x
          ((lo+1)+int (length xs)) (lo+1) hi xs \<longrightarrow>
          u \<in> (\<lceil>False\<rceil>\<^sub>p)"
        unfolding derivable1_def .
      have false_member: "w2 \<in> (\<lceil>False\<rceil>\<^sub>p)"
        by (rule ih_raw[rule_format, OF tail])
      show False by (rule coq_prop_memberD[OF false_member])
    qed
    then show "w \<in> {w. False}" by simp
  qed
qed

lemma store_undef_array_missing_at_end_false:
  "store_undef_array_missing_i_rec storeF x (lo+int len) lo hi len |--
    (\<lceil>False\<rceil>\<^sub>p)"
proof (induction len arbitrary: lo)
  case 0
  show ?case by (simp add: derivable1_refl)
next
  case (Suc len)
  show ?case
  proof (unfold derivable1_def coq_prop_def, intro allI impI)
    fix w
    assume source:
      "w \<in> store_undef_array_missing_i_rec storeF x
        (lo+int (Suc len)) lo hi (Suc len)"
    have expanded:
      "w \<in> (((\<lceil>(lo+int (Suc len)=lo)\<rceil>\<^sub>p) && (store_undef_array_rec storeF x (lo+1) hi len)) || ((\<lceil>(lo+int (Suc len)>lo)\<rceil>\<^sub>p) && ((storeF x lo) \<star>\<^sub>p (store_undef_array_missing_i_rec storeF x
              (lo+int (Suc len)) (lo+1) hi len))))"
      using source by simp
    from orp_memberD[OF expanded] have False
    proof
      assume left:
        "w \<in> ((\<lceil>(lo+int (Suc len)=lo)\<rceil>\<^sub>p) && (store_undef_array_rec storeF x (lo+1) hi len))"
      have equality: "lo+int (Suc len)=lo"
        by (rule coq_prop_memberD[OF andp_member_leftD[OF left]])
      then show False by simp
    next
      assume right:
        "w \<in> ((\<lceil>(lo+int (Suc len)>lo)\<rceil>\<^sub>p) && ((storeF x lo) \<star>\<^sub>p (store_undef_array_missing_i_rec storeF x
              (lo+int (Suc len)) (lo+1) hi len)))"
      have spatial:
        "w \<in> ((storeF x lo) \<star>\<^sub>p (store_undef_array_missing_i_rec storeF x
            (lo+int (Suc len)) (lo+1) hi len))"
        by (rule andp_member_rightD[OF right])
      from spatial obtain w1 w2 where
        join: "join w1 w2 w"
        and head: "w1 \<in> storeF x lo"
        and tail0:
          "w2 \<in> store_undef_array_missing_i_rec storeF x
            (lo+int (Suc len)) (lo+1) hi len"
        by (rule sepcon_memberE)
      have tail:
        "w2 \<in> store_undef_array_missing_i_rec storeF x
          ((lo+1)+int len) (lo+1) hi len"
        using tail0 by (simp add: add.assoc)
      from Suc.IH[of "lo+1"] have ih_raw:
        "\<forall>u. u \<in> store_undef_array_missing_i_rec storeF x
          ((lo+1)+int len) (lo+1) hi len \<longrightarrow>
          u \<in> (\<lceil>False\<rceil>\<^sub>p)"
        unfolding derivable1_def .
      have false_member: "w2 \<in> (\<lceil>False\<rceil>\<^sub>p)"
        by (rule ih_raw[rule_format, OF tail])
      show False by (rule coq_prop_memberD[OF false_member])
    qed
    then show "w \<in> {w. False}" by simp
  qed
qed

end

locale ArrayLib_Internal = ELEMENT_STORE_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv sizeA storeA undefstoreA +
  ArrayLib_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeA storeA undefstoreA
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
    and sizeA :: int
    and storeA :: "addr \<Rightarrow> int \<Rightarrow> 'a \<Rightarrow> 'm Model_L"
    and undefstoreA :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"
begin

end

locale ArrayLib = ELEMENT_STORE arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_n_bytes_to_Z endian_Z_to_n_bytes sizeA storeA undefstoreA +
  ArrayLib_Operations arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_n_bytes_to_Z endian_Z_to_n_bytes sizeA storeA undefstoreA
  for arch_ptr_size :: nat
    and arch_ptr_align :: int
    and arch_addr_max_unsigned :: int
    and join :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"
    and is_unit :: "'m \<Rightarrow> bool"
    and mstore :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"
    and mstore_noninit :: "addr \<Rightarrow> 'm Model_L"
    and endian_n_bytes_to_Z :: "nat \<Rightarrow> int list \<Rightarrow> int"
    and endian_Z_to_n_bytes :: "int \<Rightarrow> nat \<Rightarrow> int list"
    and sizeA :: int
    and storeA :: "addr \<Rightarrow> int \<Rightarrow> 'a \<Rightarrow> 'm Model_L"
    and undefstoreA :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"
begin

sublocale retained?: ArrayLib_Internal
  arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit byte_vector_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes "(CEndian_Operations.merge_n_bytes endian_n_bytes_to_Z)" "(CEndian_Operations.merge_short endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int64 endian_n_bytes_to_Z)" CNotation.sizeof_struct_type CNotation.sizeof_union_type CNotation.sizeof_enum_type CNotation.sizeof_alias_type CNotation.eval_addr_expr CNotation.rvalue_expr_equiv CNotation.lvalue_expr_equiv sizeA storeA undefstoreA
  by unfold_locales

end



context ArrayLib_Operations_Internal
begin

fun mixedstoreA :: "addr \<Rightarrow> int \<Rightarrow> 'a option \<Rightarrow> 'm Model_L" where
  "mixedstoreA x lo (Some a) = storeA x lo a"
| "mixedstoreA x lo None = undefstoreA x lo"

definition seg :: "addr \<Rightarrow> int \<Rightarrow> int \<Rightarrow> 'a list \<Rightarrow> 'm Model_L" where
  "seg x lo hi xs = store_array_rec storeA x lo hi xs"

definition missing_i ::
  "addr \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> 'a list \<Rightarrow> 'm Model_L" where
  "missing_i x i lo hi xs =
    store_array_missing_i_rec storeA x i lo hi xs"

definition full :: "addr \<Rightarrow> int \<Rightarrow> 'a list \<Rightarrow> 'm Model_L" where
  "full x n xs = store_array storeA x n xs"

definition undef_seg :: "addr \<Rightarrow> int \<Rightarrow> int \<Rightarrow> 'm Model_L" where
  "undef_seg x lo hi =
    store_undef_array_rec undefstoreA x lo hi (nat (hi-lo))"

definition undef_missing_i ::
  "addr \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> 'm Model_L" where
  "undef_missing_i x i lo hi =
    store_undef_array_missing_i_rec undefstoreA x i lo hi (nat (hi-lo))"

definition undef_full :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L" where
  "undef_full x n = store_undef_array undefstoreA x n"

definition seg_shape :: "addr \<Rightarrow> int \<Rightarrow> int \<Rightarrow> 'm Model_L" where
  "seg_shape x lo hi = store_undef_array_rec
    (\<lambda>p i. exp (\<lambda>a. storeA p i a)) x lo hi (nat (hi-lo))"

definition missing_i_shape ::
  "addr \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> 'm Model_L" where
  "missing_i_shape x i lo hi = store_undef_array_missing_i_rec
    (\<lambda>p j. exp (\<lambda>a. storeA p j a)) x i lo hi (nat (hi-lo))"

definition full_shape :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L" where
  "full_shape x n = store_undef_array
    (\<lambda>p i. exp (\<lambda>a. storeA p i a)) x n"

definition mixed_seg ::
  "addr \<Rightarrow> int \<Rightarrow> int \<Rightarrow> 'a option list \<Rightarrow> 'm Model_L" where
  "mixed_seg x lo hi xs = store_array_rec mixedstoreA x lo hi xs"

definition mixed_missing_i ::
  "addr \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow>
   'a option list \<Rightarrow> 'm Model_L" where
  "mixed_missing_i x i lo hi xs =
    store_array_missing_i_rec mixedstoreA x i lo hi xs"

definition mixed_full ::
  "addr \<Rightarrow> int \<Rightarrow> 'a option list \<Rightarrow> 'm Model_L" where
  "mixed_full x n xs = store_array mixedstoreA x n xs"

end

context ArrayLib_Internal
begin

notation orp (infixr "||" 60)

lemma mixedstoreA_to_undefstoreA:
  "mixedstoreA x lo a |-- undefstoreA x lo"
  by (cases a; simp add: derivable1_refl store_to_undefstore)

lemma mixedstoreA_shift:
  "mixedstoreA (x+n*sizeA) lo a --||-- mixedstoreA x (lo+n) a"
  by (cases a; simp add: storeA_shift undefstoreA_shift)

lemma seg_length:
  "seg x lo hi xs |-- \<lceil>int (length xs) = hi-lo\<rceil>\<^sub>p"
  unfolding seg_def by (rule store_array_rec_length)

lemma seg_Zlength:
  "seg x lo hi xs |-- \<lceil>Zlength xs = hi-lo\<rceil>\<^sub>p"
  unfolding seg_def by (rule store_array_rec_Zlength)

lemma seg_nil:
  "seg x lo lo xs |-- \<lceil>xs=[]\<rceil>\<^sub>p && emp"
  unfolding seg_def by (rule store_array_rec_nil)

lemma seg_single:
  "storeA x lo a |-- seg x lo (lo+1) [a]"
proof -
  have tail: "emp |-- \<lceil>True\<rceil>\<^sub>p && (\<lceil>True\<rceil>\<^sub>p && emp)"
    unfolding derivable1_def andp_def coq_prop_def by blast
  have self: "storeA x lo a |-- storeA x lo a" by (rule derivable1_refl)
  have add_emp: "storeA x lo a |-- storeA x lo a \<star>\<^sub>p emp"
    by (rule derivable1_sepcon_emp_r)
  have lifted:
      "storeA x lo a \<star>\<^sub>p emp |-- storeA x lo a \<star>\<^sub>p
        (\<lceil>True\<rceil>\<^sub>p && (\<lceil>True\<rceil>\<^sub>p && emp))"
    by (rule derivable1_sepcon_mono[OF self tail])
  have spatial:
      "storeA x lo a |-- storeA x lo a \<star>\<^sub>p
        (\<lceil>True\<rceil>\<^sub>p && (\<lceil>True\<rceil>\<^sub>p && emp))"
    by (rule derivable1_trans[OF add_emp lifted])
  show ?thesis
    apply (simp only: seg_def store_array_rec.simps simp_thms)
    apply (rule spatial)
    done
qed

lemma mixed_seg_single:
  "mixedstoreA x lo a |-- mixed_seg x lo (lo+1) [a]"
proof -
  have tail: "emp |-- \<lceil>True\<rceil>\<^sub>p && (\<lceil>True\<rceil>\<^sub>p && emp)"
    unfolding derivable1_def andp_def coq_prop_def by blast
  have self: "mixedstoreA x lo a |-- mixedstoreA x lo a"
    by (rule derivable1_refl)
  have add_emp:
      "mixedstoreA x lo a |-- mixedstoreA x lo a \<star>\<^sub>p emp"
    by (rule derivable1_sepcon_emp_r)
  have lifted:
      "mixedstoreA x lo a \<star>\<^sub>p emp |-- mixedstoreA x lo a \<star>\<^sub>p
        (\<lceil>True\<rceil>\<^sub>p && (\<lceil>True\<rceil>\<^sub>p && emp))"
    by (rule derivable1_sepcon_mono[OF self tail])
  have spatial:
      "mixedstoreA x lo a |-- mixedstoreA x lo a \<star>\<^sub>p
        (\<lceil>True\<rceil>\<^sub>p && (\<lceil>True\<rceil>\<^sub>p && emp))"
    by (rule derivable1_trans[OF add_emp lifted])
  show ?thesis
    apply (simp only: mixed_seg_def store_array_rec.simps simp_thms)
    apply (rule spatial)
    done
qed

lemma undef_seg_single:
  "undefstoreA x lo |-- undef_seg x lo (lo+1)"
proof -
  have count: "nat (lo+1-lo) = Suc 0" by simp
  have tail: "emp |-- \<lceil>True\<rceil>\<^sub>p && emp"
    unfolding derivable1_def andp_def coq_prop_def by blast
  have self: "undefstoreA x lo |-- undefstoreA x lo"
    by (rule derivable1_refl)
  have add_emp:
      "undefstoreA x lo |-- undefstoreA x lo \<star>\<^sub>p emp"
    by (rule derivable1_sepcon_emp_r)
  have lifted:
      "undefstoreA x lo \<star>\<^sub>p emp |-- undefstoreA x lo \<star>\<^sub>p
        (\<lceil>True\<rceil>\<^sub>p && emp)"
    by (rule derivable1_sepcon_mono[OF self tail])
  have spatial:
      "undefstoreA x lo |-- undefstoreA x lo \<star>\<^sub>p
        (\<lceil>True\<rceil>\<^sub>p && emp)"
    by (rule derivable1_trans[OF add_emp lifted])
  show ?thesis
    apply (simp only: undef_seg_def count store_undef_array_rec.simps
        numeral_eq_Suc simp_thms)
    apply (rule spatial)
    done
qed

lemma seg_shape_single:
  "storeA x lo a |-- seg_shape x lo (lo+1)"
proof -
  have count: "nat (lo+1-lo) = Suc 0" by simp
  have existential: "storeA x lo a |-- exp (\<lambda>a. storeA x lo a)"
    unfolding derivable1_def exp_def by blast
  have tail: "emp |-- \<lceil>True\<rceil>\<^sub>p && emp"
    unfolding derivable1_def andp_def coq_prop_def by blast
  have add_emp:
      "storeA x lo a |-- storeA x lo a \<star>\<^sub>p emp"
    by (rule derivable1_sepcon_emp_r)
  have existential_lifted:
      "storeA x lo a \<star>\<^sub>p emp |--
       exp (\<lambda>a. storeA x lo a) \<star>\<^sub>p emp"
    by (rule derivable1_sepcon_mono[OF existential derivable1_refl])
  have tail_lifted:
      "exp (\<lambda>a. storeA x lo a) \<star>\<^sub>p emp |--
       exp (\<lambda>a. storeA x lo a) \<star>\<^sub>p (\<lceil>True\<rceil>\<^sub>p && emp)"
    by (rule derivable1_sepcon_mono[OF derivable1_refl tail])
  have spatial:
      "storeA x lo a |-- exp (\<lambda>a. storeA x lo a) \<star>\<^sub>p
        (\<lceil>True\<rceil>\<^sub>p && emp)"
    by (rule derivable1_trans[OF add_emp],
        rule derivable1_trans[OF existential_lifted tail_lifted])
  show ?thesis
    apply (simp only: seg_shape_def count store_undef_array_rec.simps
        numeral_eq_Suc simp_thms)
    apply (rule spatial)
    done
qed

lemma full_length:
  "full x n xs |-- \<lceil>int (length xs) = n\<rceil>\<^sub>p"
  unfolding full_def by (rule store_array_length)

lemma full_Zlength:
  "full x n xs |-- \<lceil>Zlength xs = n\<rceil>\<^sub>p"
  unfolding full_def by (rule store_array_Zlength)

lemma mixed_seg_length:
  "mixed_seg x lo hi xs |-- \<lceil>int (length xs) = hi-lo\<rceil>\<^sub>p"
  unfolding mixed_seg_def by (rule store_array_rec_length)

lemma mixed_seg_Zlength:
  "mixed_seg x lo hi xs |-- \<lceil>Zlength xs = hi-lo\<rceil>\<^sub>p"
  unfolding mixed_seg_def by (rule store_array_rec_Zlength)

lemma mixed_seg_nil:
  "mixed_seg x lo lo xs |-- \<lceil>xs=[]\<rceil>\<^sub>p && emp"
  unfolding mixed_seg_def by (rule store_array_rec_nil)

lemma mixed_full_length:
  "mixed_full x n xs |-- \<lceil>int (length xs) = n\<rceil>\<^sub>p"
  unfolding mixed_full_def by (rule store_array_length)

lemma mixed_full_Zlength:
  "mixed_full x n xs |-- \<lceil>Zlength xs = n\<rceil>\<^sub>p"
  unfolding mixed_full_def by (rule store_array_Zlength)

lemma mixed_missing_i_length:
  "mixed_missing_i x i lo hi xs |--
    \<lceil>int (length xs) = hi-lo\<rceil>\<^sub>p"
  unfolding mixed_missing_i_def by (rule store_array_missing_i_rec_length)

lemma mixed_missing_i_Zlength:
  "mixed_missing_i x i lo hi xs |-- \<lceil>Zlength xs = hi-lo\<rceil>\<^sub>p"
  unfolding mixed_missing_i_def by (rule store_array_missing_i_rec_Zlength)

lemma missing_i_length:
  "missing_i x i lo hi xs |-- \<lceil>int (length xs) = hi-lo\<rceil>\<^sub>p"
  unfolding missing_i_def by (rule store_array_missing_i_rec_length)

lemma missing_i_Zlength:
  "missing_i x i lo hi xs |-- \<lceil>Zlength xs = hi-lo\<rceil>\<^sub>p"
  unfolding missing_i_def by (rule store_array_missing_i_rec_Zlength)

lemma seg_valid:
  "seg x lo hi xs |-- \<lceil>lo \<le> hi\<rceil>\<^sub>p"
  unfolding seg_def by (rule store_array_rec_valid)

lemma mixed_seg_valid:
  "mixed_seg x lo hi xs |-- \<lceil>lo \<le> hi\<rceil>\<^sub>p"
  unfolding mixed_seg_def by (rule store_array_rec_valid)

lemma undef_seg_valid:
  "undef_seg x lo hi |-- \<lceil>lo \<le> hi\<rceil>\<^sub>p"
proof (cases "lo \<le> hi")
  case True
  then show ?thesis
    unfolding derivable1_def coq_prop_def by blast
next
  case False
  then have count: "nat (hi-lo) = 0" by simp
  show ?thesis unfolding undef_seg_def count
    using False
    by (simp add: derivable1_def andp_def coq_prop_def emp_def)
qed

lemma seg_shape_valid:
  "seg_shape x lo hi |-- \<lceil>lo \<le> hi\<rceil>\<^sub>p"
proof (cases "lo \<le> hi")
  case True
  then show ?thesis unfolding derivable1_def coq_prop_def by blast
next
  case False
  then have count: "nat (hi-lo) = 0" by simp
  show ?thesis unfolding seg_shape_def count
    using False
    by (simp add: derivable1_def andp_def coq_prop_def emp_def)
qed

lemma seg_empty:
  "seg x lo hi [] --||-- \<lceil>hi=lo\<rceil>\<^sub>p && emp"
proof -
  have equation:
      "seg x lo hi [] = \<lceil>lo=hi\<rceil>\<^sub>p && (\<lceil>True\<rceil>\<^sub>p && emp)"
    unfolding seg_def by (simp add: store_array_rec.simps)
  show ?thesis unfolding equation logic_equiv_def derivable1_def
    andp_def coq_prop_def by blast
qed

lemma mixed_seg_empty:
  "mixed_seg x lo hi [] --||-- \<lceil>hi=lo\<rceil>\<^sub>p && emp"
proof -
  have equation:
      "mixed_seg x lo hi [] =
       \<lceil>lo=hi\<rceil>\<^sub>p && (\<lceil>True\<rceil>\<^sub>p && emp)"
    unfolding mixed_seg_def by (simp add: store_array_rec.simps)
  show ?thesis unfolding equation logic_equiv_def derivable1_def
    andp_def coq_prop_def by blast
qed

lemma undef_seg_empty:
  "undef_seg x lo lo --||-- emp"
  unfolding undef_seg_def logic_equiv_def derivable1_def andp_def coq_prop_def
  by (simp add: store_undef_array_rec.simps andp_def coq_prop_def)

lemma seg_shape_empty:
  "seg_shape x lo lo --||-- emp"
  unfolding seg_shape_def logic_equiv_def derivable1_def andp_def coq_prop_def
  by (simp add: store_undef_array_rec.simps andp_def coq_prop_def)

lemma seg_unfold:
  "seg x lo hi (a#xs) --||-- storeA x lo a \<star>\<^sub>p seg x (lo+1) hi xs"
  unfolding seg_def logic_equiv_def by (simp add: derivable1_refl)

lemma mixed_seg_unfold:
  "mixed_seg x lo hi (a#xs) --||--
    mixedstoreA x lo a \<star>\<^sub>p mixed_seg x (lo+1) hi xs"
  unfolding mixed_seg_def logic_equiv_def by (simp add: derivable1_refl)

lemma undef_seg_unfold:
  assumes "lo < hi"
  shows "undef_seg x lo hi --||--
    undefstoreA x lo \<star>\<^sub>p undef_seg x (lo+1) hi"
proof -
  have count: "nat (hi-lo) = Suc (nat (hi-(lo+1)))"
    using assms by simp
  show ?thesis unfolding undef_seg_def count logic_equiv_def
    by (simp add: derivable1_refl)
qed

lemma seg_shape_unfold:
  assumes "lo < hi"
  shows "seg_shape x lo hi --||--
    exp (\<lambda>a. storeA x lo a \<star>\<^sub>p seg_shape x (lo+1) hi)"
proof -
  have count: "nat (hi-lo) = Suc (nat (hi-(lo+1)))"
    using assms by simp
  show ?thesis unfolding seg_shape_def count
    by (auto simp: logic_equiv_def derivable1_def sepcon_def exp_def)
qed

lemma missing_i_empty:
  "missing_i x i lo hi [] --||-- \<lceil>False\<rceil>\<^sub>p"
  unfolding missing_i_def logic_equiv_def by (simp add: derivable1_refl)

lemma mixed_missing_i_empty:
  "mixed_missing_i x i lo hi [] --||-- \<lceil>False\<rceil>\<^sub>p"
  unfolding mixed_missing_i_def logic_equiv_def by (simp add: derivable1_refl)

lemma undef_missing_i_empty:
  "undef_missing_i x i lo lo |-- \<lceil>False\<rceil>\<^sub>p"
  unfolding undef_missing_i_def by (simp add: derivable1_refl)

lemma missing_i_shape_empty:
  "missing_i_shape x i lo lo --||-- \<lceil>False\<rceil>\<^sub>p"
  unfolding missing_i_shape_def logic_equiv_def by (simp add: derivable1_refl)

lemma missing_i_unfold:
  "missing_i x i lo hi (a#xs) --||--
   (\<lceil>i=lo\<rceil>\<^sub>p && seg x (lo+1) hi xs) ||
   (\<lceil>i>lo\<rceil>\<^sub>p &&
      (storeA x lo a \<star>\<^sub>p missing_i x i (lo+1) hi xs))"
  unfolding missing_i_def seg_def logic_equiv_def
  by (simp add: derivable1_refl)

lemma mixed_missing_i_unfold:
  "mixed_missing_i x i lo hi (a#xs) --||--
   (\<lceil>i=lo\<rceil>\<^sub>p && mixed_seg x (lo+1) hi xs) ||
   (\<lceil>i>lo\<rceil>\<^sub>p &&
      (mixedstoreA x lo a \<star>\<^sub>p mixed_missing_i x i (lo+1) hi xs))"
  unfolding mixed_missing_i_def mixed_seg_def logic_equiv_def
  by (simp add: derivable1_refl)

lemma undef_missing_i_unfold:
  assumes "lo < hi"
  shows "undef_missing_i x i lo hi --||--
   (\<lceil>i=lo\<rceil>\<^sub>p && undef_seg x (lo+1) hi) ||
   (\<lceil>i>lo\<rceil>\<^sub>p &&
      (undefstoreA x lo \<star>\<^sub>p undef_missing_i x i (lo+1) hi))"
proof -
  have count: "nat (hi-lo) = Suc (nat (hi-(lo+1)))"
    using assms by simp
  show ?thesis unfolding undef_missing_i_def undef_seg_def count logic_equiv_def
    by (simp add: derivable1_refl)
qed

lemma missing_i_shape_unfold:
  assumes "lo < hi"
  shows "missing_i_shape x i lo hi --||--
   (\<lceil>i=lo\<rceil>\<^sub>p && seg_shape x (lo+1) hi) ||
   (\<lceil>i>lo\<rceil>\<^sub>p &&
      (exp (\<lambda>a. storeA x lo a) \<star>\<^sub>p
        missing_i_shape x i (lo+1) hi))"
proof -
  have count: "nat (hi-lo) = Suc (nat (hi-(lo+1)))"
    using assms by simp
  show ?thesis
    unfolding missing_i_shape_def seg_shape_def count logic_equiv_def
    by (simp add: derivable1_refl)
qed

lemma full_empty:
  "full x n [] --||-- \<lceil>n=0\<rceil>\<^sub>p && emp"
proof -
  have equation:
      "full x n [] = \<lceil>0=n\<rceil>\<^sub>p && (\<lceil>True\<rceil>\<^sub>p && emp)"
    unfolding full_def store_array_def by (simp add: store_array_rec.simps)
  show ?thesis unfolding equation logic_equiv_def derivable1_def
    andp_def coq_prop_def by blast
qed

lemma mixed_full_empty:
  "mixed_full x n [] --||-- \<lceil>n=0\<rceil>\<^sub>p && emp"
proof -
  have equation:
      "mixed_full x n [] =
       \<lceil>0=n\<rceil>\<^sub>p && (\<lceil>True\<rceil>\<^sub>p && emp)"
    unfolding mixed_full_def store_array_def by (simp add: store_array_rec.simps)
  show ?thesis unfolding equation logic_equiv_def derivable1_def
    andp_def coq_prop_def by blast
qed

lemma undef_full_empty:
  "undef_full x 0 --||-- emp"
  unfolding undef_full_def store_undef_array_def logic_equiv_def
    derivable1_def andp_def coq_prop_def
  by (simp add: store_undef_array_rec.simps andp_def coq_prop_def)

lemma full_shape_empty:
  "full_shape x 0 --||-- emp"
  unfolding full_shape_def store_undef_array_def logic_equiv_def
    derivable1_def andp_def coq_prop_def
  by (simp add: store_undef_array_rec.simps andp_def coq_prop_def)

lemma full_unfold:
  "full x n (a#xs) --||-- storeA x 0 a \<star>\<^sub>p seg x 1 n xs"
  unfolding full_def seg_def store_array_def logic_equiv_def
  by (simp add: derivable1_refl)

lemma mixed_full_unfold:
  "mixed_full x n (a#xs) --||--
    mixedstoreA x 0 a \<star>\<^sub>p mixed_seg x 1 n xs"
  unfolding mixed_full_def mixed_seg_def store_array_def logic_equiv_def
  by (simp add: derivable1_refl)

lemma undef_full_unfold:
  "\<And>l :: 'a list. 0 \<le> n \<Longrightarrow> undef_full x (n+1) --||--
    undefstoreA x 0 \<star>\<^sub>p undef_seg x 1 (n+1)"
proof -
  fix l :: "'a list"
  assume bound: "0 \<le> n"
  have count: "nat (n+1) = Suc (nat n)" using bound by simp
  show "undef_full x (n+1) --||-- undefstoreA x 0 \<star>\<^sub>p undef_seg x 1 (n+1)"
    unfolding undef_full_def undef_seg_def store_undef_array_def count
      logic_equiv_def
    by (simp add: derivable1_refl)
qed

lemma full_shape_unfold:
  "\<And>l :: 'a list. 0 \<le> n \<Longrightarrow> full_shape x (n+1) --||--
    exp (\<lambda>a. storeA x 0 a \<star>\<^sub>p seg_shape x 1 (n+1))"
proof -
  fix l :: "'a list"
  assume bound: "0 \<le> n"
  have count: "nat (n+1) = Suc (nat n)" using bound by simp
  show "full_shape x (n+1) --||-- exp (\<lambda>a. storeA x 0 a \<star>\<^sub>p seg_shape x 1 (n+1))"
    unfolding full_shape_def seg_shape_def store_undef_array_def count
    by (auto simp: logic_equiv_def derivable1_def sepcon_def exp_def)
qed

lemma full_to_seg:
  "full x n xs |-- seg x 0 n xs"
  unfolding full_def seg_def store_array_def by (rule derivable1_refl)

lemma undef_full_to_undef_seg:
  "undef_full x n |-- undef_seg x 0 n"
  unfolding undef_full_def undef_seg_def store_undef_array_def
  by (simp add: derivable1_refl)

lemma full_shape_to_seg_shape:
  "full_shape x n |-- seg_shape x 0 n"
  unfolding full_shape_def seg_shape_def store_undef_array_def
  by (simp add: derivable1_refl)

lemma mixed_full_to_mixed_seg:
  "mixed_full x n xs |-- mixed_seg x 0 n xs"
  unfolding mixed_full_def mixed_seg_def store_array_def by (rule derivable1_refl)

lemma seg_to_mixed_seg:
  "seg x lo hi xs |-- mixed_seg x lo hi (map Some xs)"
  unfolding seg_def mixed_seg_def
proof (induction xs arbitrary: lo)
  case Nil
  show ?case by (simp add: derivable1_refl)
next
  case (Cons a xs)
  show ?case
    by (simp only: list.map store_array_rec.simps mixedstoreA.simps;
        rule derivable1_sepcon_mono[OF derivable1_refl Cons.IH])
qed

lemma full_to_mixed_seg:
  "full x n xs |-- mixed_seg x 0 n (map Some xs)"
  by (rule derivable1_trans[OF full_to_seg seg_to_mixed_seg])

lemma mixed_seg_to_seg:
  "mixed_seg x lo hi (map Some xs) |-- seg x lo hi xs"
  unfolding seg_def mixed_seg_def
proof (induction xs arbitrary: lo)
  case Nil
  show ?case by (simp add: derivable1_refl)
next
  case (Cons a xs)
  show ?case
    by (simp only: list.map store_array_rec.simps mixedstoreA.simps;
        rule derivable1_sepcon_mono[OF derivable1_refl Cons.IH])
qed

lemma missing_i_to_mixed_missing_i:
  "missing_i x i lo hi xs |-- mixed_missing_i x i lo hi (map Some xs)"
  unfolding missing_i_def mixed_missing_i_def
proof (induction xs arbitrary: i lo)
  case Nil
  show ?case by (simp add: derivable1_refl)
next
  case (Cons a xs)
  note tail = Cons.IH[of i "lo+1"]
  note segment = seg_to_mixed_seg[of x "lo+1" hi xs]
  note segment_raw = segment[unfolded seg_def mixed_seg_def]
  have andp_mono:
    "\<And>p p' q q'. p |-- p' \<Longrightarrow> q |-- q' \<Longrightarrow> p && q |-- p' && q'"
    unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def by blast
  have orp_mono:
    "\<And>p p' q q'. p |-- p' \<Longrightarrow> q |-- q' \<Longrightarrow> p || q |-- p' || q'"
    unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.orp_def by blast
  show ?case
    by (simp only: list.map store_array_missing_i_rec.simps mixedstoreA.simps;
        rule orp_mono[OF andp_mono[OF derivable1_refl segment_raw]
          andp_mono[OF derivable1_refl
            derivable1_sepcon_mono[OF derivable1_refl tail]]])
qed

lemma mixed_missing_i_to_missing_i:
  "mixed_missing_i x i lo hi (map Some xs) |-- missing_i x i lo hi xs"
  unfolding missing_i_def mixed_missing_i_def
proof (induction xs arbitrary: i lo)
  case Nil
  show ?case by (simp add: derivable1_refl)
next
  case (Cons a xs)
  note tail = Cons.IH[of i "lo+1"]
  note segment = mixed_seg_to_seg[of x "lo+1" hi xs]
  note segment_raw = segment[unfolded seg_def mixed_seg_def]
  have andp_mono:
    "\<And>p p' q q'. p |-- p' \<Longrightarrow> q |-- q' \<Longrightarrow> p && q |-- p' && q'"
    unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def by blast
  have orp_mono:
    "\<And>p p' q q'. p |-- p' \<Longrightarrow> q |-- q' \<Longrightarrow> p || q |-- p' || q'"
    unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.orp_def by blast
  show ?case
    by (simp only: list.map store_array_missing_i_rec.simps mixedstoreA.simps;
        rule orp_mono[OF andp_mono[OF derivable1_refl segment_raw]
          andp_mono[OF derivable1_refl
            derivable1_sepcon_mono[OF derivable1_refl tail]]])
qed

lemma undef_seg_to_mixed_seg:
  "undef_seg x lo hi |--
    mixed_seg x lo hi (replicate (nat (hi-lo)) None)"
proof -
  have core:
    "store_undef_array_rec undefstoreA x lo hi n |--
      store_array_rec mixedstoreA x lo hi (replicate n None)" for n lo
  proof (induction n arbitrary: lo)
    case 0
    show ?case
      by (simp add: derivable1_def andp_def coq_prop_def)
  next
    case (Suc n)
    show ?case
      by (simp only: replicate_Suc store_undef_array_rec.simps
            store_array_rec.simps mixedstoreA.simps;
          rule derivable1_sepcon_mono[OF derivable1_refl Suc.IH])
  qed
  show ?thesis
    unfolding undef_seg_def mixed_seg_def by (rule core)
qed

lemma undef_full_to_mixed_seg:
  "undef_full x n |-- mixed_seg x 0 n (replicate (nat n) None)"
  using derivable1_trans[OF undef_full_to_undef_seg[of x n]
    undef_seg_to_mixed_seg[of x 0 n]] by simp

lemma seg_shift:
  "seg x (lo+mid) (lo+hi) xs --||-- seg (x+lo*sizeA) mid hi xs"
proof (induction xs arbitrary: mid)
  case Nil
  show ?case
    unfolding seg_def logic_equiv_def derivable1_def andp_def coq_prop_def
    by simp
next
  case (Cons a xs)
  have head:
    "storeA x (lo+mid) a --||-- storeA (x+lo*sizeA) mid a"
    using logic_equiv_symm[OF storeA_shift[of x lo mid a]]
    by (simp add: add.commute)
  have tail:
    "seg x (lo+(mid+1)) (lo+hi) xs --||--
      seg (x+lo*sizeA) (mid+1) hi xs"
    by (rule Cons.IH)
  have sepcon_cong:
    "\<And>p p' q q'. p --||-- p' \<Longrightarrow> q --||-- q' \<Longrightarrow>
      p \<star>\<^sub>p q --||-- p' \<star>\<^sub>p q'"
    unfolding logic_equiv_def derivable1_def sepcon_def by blast
  show ?case
    unfolding seg_def
    apply (simp only: store_array_rec.simps)
    apply (rule sepcon_cong[OF head])
    using tail unfolding seg_def by (simp add: add.assoc)
qed

lemma mixed_seg_shift:
  "mixed_seg x (lo+mid) (lo+hi) xs --||--
    mixed_seg (x+lo*sizeA) mid hi xs"
proof (induction xs arbitrary: mid)
  case Nil
  show ?case
    unfolding mixed_seg_def logic_equiv_def derivable1_def andp_def coq_prop_def
    by simp
next
  case (Cons a xs)
  have head:
    "mixedstoreA x (lo+mid) a --||--
      mixedstoreA (x+lo*sizeA) mid a"
    using logic_equiv_symm[OF mixedstoreA_shift[of x lo mid a]]
    by (simp add: add.commute)
  have tail:
    "mixed_seg x (lo+(mid+1)) (lo+hi) xs --||--
      mixed_seg (x+lo*sizeA) (mid+1) hi xs"
    by (rule Cons.IH)
  have sepcon_cong:
    "\<And>p p' q q'. p --||-- p' \<Longrightarrow> q --||-- q' \<Longrightarrow>
      p \<star>\<^sub>p q --||-- p' \<star>\<^sub>p q'"
    unfolding logic_equiv_def derivable1_def sepcon_def by blast
  show ?case
    unfolding mixed_seg_def
    apply (simp only: store_array_rec.simps)
    apply (rule sepcon_cong[OF head])
    using tail unfolding mixed_seg_def by (simp add: add.assoc)
qed

lemma seg_0_shift:
  "seg x lo hi xs --||-- seg (x+lo*sizeA) 0 (hi-lo) xs"
  using seg_shift[of x lo 0 "hi-lo" xs] by simp

lemma mixed_seg_0_shift:
  "mixed_seg x lo hi xs --||--
    mixed_seg (x+lo*sizeA) 0 (hi-lo) xs"
  using mixed_seg_shift[of x lo 0 "hi-lo" xs] by simp

lemma undef_seg_shift:
  "undef_seg x (lo+mid) (lo+hi) --||--
    undef_seg (x+lo*sizeA) mid hi"
proof -
  have sepcon_cong:
    "\<And>p p' q q'. p --||-- p' \<Longrightarrow> q --||-- q' \<Longrightarrow>
      p \<star>\<^sub>p q --||-- p' \<star>\<^sub>p q'"
    unfolding logic_equiv_def derivable1_def sepcon_def by blast
  have core:
    "store_undef_array_rec undefstoreA x (lo+mid) (lo+hi) n --||--
      store_undef_array_rec undefstoreA (x+lo*sizeA) mid hi n" for n mid
  proof (induction n arbitrary: mid)
    case 0
    show ?case
      unfolding logic_equiv_def derivable1_def andp_def coq_prop_def by simp
  next
    case (Suc n)
    have head:
      "undefstoreA x (lo+mid) --||--
        undefstoreA (x+lo*sizeA) mid"
      using logic_equiv_symm[OF undefstoreA_shift[of x lo mid]]
      by (simp add: add.commute)
    show ?case
      apply (simp only: store_undef_array_rec.simps)
      apply (rule sepcon_cong[OF head])
      using Suc.IH[of "mid+1"] by (simp add: add.assoc)
  qed
  have count: "nat ((lo+hi)-(lo+mid)) = nat (hi-mid)" by simp
  show ?thesis
    unfolding undef_seg_def count by (rule core)
qed

lemma undef_seg_0_shift:
  "undef_seg x lo hi --||-- undef_seg (x+lo*sizeA) 0 (hi-lo)"
  using undef_seg_shift[of x lo 0 "hi-lo"] by simp

lemma seg_shape_shift:
  "seg_shape x (lo+mid) (lo+hi) --||--
    seg_shape (x+lo*sizeA) mid hi"
proof -
  have sepcon_cong:
    "\<And>p p' q q'. p --||-- p' \<Longrightarrow> q --||-- q' \<Longrightarrow>
      p \<star>\<^sub>p q --||-- p' \<star>\<^sub>p q'"
    unfolding logic_equiv_def derivable1_def sepcon_def by blast
  have core:
    "store_undef_array_rec
        (\<lambda>p i. exp (\<lambda>a. storeA p i a)) x (lo+mid) (lo+hi) n --||--
      store_undef_array_rec
        (\<lambda>p i. exp (\<lambda>a. storeA p i a))
        (x+lo*sizeA) mid hi n" for n mid
  proof (induction n arbitrary: mid)
    case 0
    show ?case
      unfolding logic_equiv_def derivable1_def andp_def coq_prop_def by simp
  next
    case (Suc n)
    have stores:
      "\<And>a. storeA x (lo+mid) a --||--
        storeA (x+lo*sizeA) mid a"
      using logic_equiv_symm[OF storeA_shift[of x lo mid]]
      by (simp add: add.commute)
    have head:
      "exp (\<lambda>a. storeA x (lo+mid) a) --||--
        exp (\<lambda>a. storeA (x+lo*sizeA) mid a)"
      using stores unfolding logic_equiv_def derivable1_def exp_def by blast
    show ?case
      apply (simp only: store_undef_array_rec.simps)
      apply (rule sepcon_cong[OF head])
      using Suc.IH[of "mid+1"] by (simp add: add.assoc)
  qed
  have count: "nat ((lo+hi)-(lo+mid)) = nat (hi-mid)" by simp
  show ?thesis
    unfolding seg_shape_def count by (rule core)
qed

lemma seg_shape_0_shift:
  "seg_shape x lo hi --||--
    seg_shape (x+lo*sizeA) 0 (hi-lo)"
  using seg_shape_shift[of x lo 0 "hi-lo"] by simp

lemma seg_to_full:
  "seg x lo hi xs |-- full (x+lo*sizeA) (hi-lo) xs"
  using seg_0_shift[of x lo hi xs]
  unfolding logic_equiv_def full_def seg_def store_array_def by blast

lemma mixed_seg_to_mixed_full:
  "mixed_seg x lo hi xs |-- mixed_full (x+lo*sizeA) (hi-lo) xs"
  using mixed_seg_0_shift[of x lo hi xs]
  unfolding logic_equiv_def mixed_full_def mixed_seg_def store_array_def by blast

lemma mixed_full_to_full:
  "mixed_full x n (map Some xs) |-- full x n xs"
  unfolding mixed_full_def full_def store_array_def
  using mixed_seg_to_seg[of x 0 n xs]
  unfolding mixed_seg_def seg_def .

lemma full_to_mixed_full:
  "full x n xs |-- mixed_full x n (map Some xs)"
  unfolding full_def mixed_full_def store_array_def
  using seg_to_mixed_seg[of x 0 n xs]
  unfolding seg_def mixed_seg_def .

lemma undef_full_to_mixed_full:
  "undef_full x n |-- mixed_full x n (replicate (nat n) None)"
  using derivable1_trans[OF undef_full_to_mixed_seg[of x n]
    mixed_seg_to_mixed_full[of x 0 n "replicate (nat n) None"]] by simp

lemma seg_to_undef_seg:
  "seg x lo hi xs |-- undef_seg x lo hi"
proof -
  have core:
    "\<And>lo. store_array_rec storeA x lo hi xs |--
      store_undef_array_rec undefstoreA x lo hi (length xs)"
  proof (induction xs)
    case Nil
    show ?case
      by (simp add: derivable1_def andp_def coq_prop_def)
  next
    case (Cons a xs)
    show ?case
      by (simp only: store_array_rec.simps store_undef_array_rec.simps length_Cons;
          rule derivable1_sepcon_mono[OF store_to_undefstore Cons.IH])
  qed
  show ?thesis
  proof (unfold derivable1_def, intro allI impI)
    fix w
    assume source: "w \<in> seg x lo hi xs"
    have length_eq: "int (length xs) = hi-lo"
      by (rule derivable_coq_propD[OF seg_length source])
    have count: "nat (hi-lo) = length xs" using length_eq by simp
    have raw_source: "w \<in> store_array_rec storeA x lo hi xs"
      using source unfolding seg_def .
    have target:
      "w \<in> store_undef_array_rec undefstoreA x lo hi (length xs)"
      using core[of lo] raw_source unfolding derivable1_def by blast
    show "w \<in> undef_seg x lo hi"
      using target unfolding undef_seg_def count .
  qed
qed

lemma mixed_seg_to_undef_seg:
  "mixed_seg x lo hi xs |-- undef_seg x lo hi"
proof -
  have core:
    "\<And>lo. store_array_rec mixedstoreA x lo hi xs |--
      store_undef_array_rec undefstoreA x lo hi (length xs)"
  proof (induction xs)
    case Nil
    show ?case
      by (simp add: derivable1_def andp_def coq_prop_def)
  next
    case (Cons a xs)
    show ?case
      by (simp only: store_array_rec.simps store_undef_array_rec.simps length_Cons;
          rule derivable1_sepcon_mono[OF mixedstoreA_to_undefstoreA Cons.IH])
  qed
  show ?thesis
  proof (unfold derivable1_def, intro allI impI)
    fix w
    assume source: "w \<in> mixed_seg x lo hi xs"
    have length_eq: "int (length xs) = hi-lo"
      by (rule derivable_coq_propD[OF mixed_seg_length source])
    have count: "nat (hi-lo) = length xs" using length_eq by simp
    have raw_source: "w \<in> store_array_rec mixedstoreA x lo hi xs"
      using source unfolding mixed_seg_def .
    have target:
      "w \<in> store_undef_array_rec undefstoreA x lo hi (length xs)"
      using core[of lo] raw_source unfolding derivable1_def by blast
    show "w \<in> undef_seg x lo hi"
      using target unfolding undef_seg_def count .
  qed
qed

lemma seg_to_seg_shape:
  "seg x lo hi xs |-- seg_shape x lo hi"
proof -
  have head:
    "\<And>x lo a. storeA x lo a |-- exp (\<lambda>a. storeA x lo a)"
    unfolding derivable1_def exp_def by blast
  have core:
    "\<And>lo. store_array_rec storeA x lo hi xs |--
      store_undef_array_rec (\<lambda>p i. exp (\<lambda>a. storeA p i a))
        x lo hi (length xs)"
  proof (induction xs)
    case Nil
    show ?case
      by (simp add: derivable1_def andp_def coq_prop_def)
  next
    case (Cons a xs)
    show ?case
      by (simp only: store_array_rec.simps store_undef_array_rec.simps length_Cons;
          rule derivable1_sepcon_mono[OF head Cons.IH])
  qed
  show ?thesis
  proof (unfold derivable1_def, intro allI impI)
    fix w
    assume source: "w \<in> seg x lo hi xs"
    have length_eq: "int (length xs) = hi-lo"
      by (rule derivable_coq_propD[OF seg_length source])
    have count: "nat (hi-lo) = length xs" using length_eq by simp
    have raw_source: "w \<in> store_array_rec storeA x lo hi xs"
      using source unfolding seg_def .
    have target:
      "w \<in> store_undef_array_rec
        (\<lambda>p i. exp (\<lambda>a. storeA p i a)) x lo hi (length xs)"
      using core[of lo] raw_source unfolding derivable1_def by blast
    show "w \<in> seg_shape x lo hi"
      using target unfolding seg_shape_def count .
  qed
qed

lemma undef_seg_to_undef_full:
  "undef_seg x lo hi |-- undef_full (x+lo*sizeA) (hi-lo)"
  using undef_seg_0_shift[of x lo hi]
  unfolding logic_equiv_def undef_full_def undef_seg_def
    store_undef_array_def by simp

lemma seg_shape_to_full_shape:
  "seg_shape x lo hi |-- full_shape (x+lo*sizeA) (hi-lo)"
  using seg_shape_0_shift[of x lo hi]
  unfolding logic_equiv_def full_shape_def seg_shape_def
    store_undef_array_def by simp

lemma missing_i_to_seg_head:
  "missing_i x lo lo hi (a#xs) |-- seg x (lo+1) hi xs"
  unfolding missing_i_def seg_def
  by (simp add: derivable1_def orp_def andp_def coq_prop_def)

lemma mixed_missing_i_to_mixed_seg_head:
  "mixed_missing_i x lo lo hi (a#xs) |-- mixed_seg x (lo+1) hi xs"
  unfolding mixed_missing_i_def mixed_seg_def
  by (simp add: derivable1_def orp_def andp_def coq_prop_def)

lemma undef_missing_i_to_undef_seg_head:
  assumes "lo < hi"
  shows "undef_missing_i x lo lo hi |-- undef_seg x (lo+1) hi"
proof -
  have count: "nat (hi-lo) = Suc (nat (hi-(lo+1)))"
    using assms by simp
  show ?thesis
    unfolding undef_missing_i_def undef_seg_def count
    by (simp add: derivable1_def orp_def andp_def coq_prop_def)
qed

lemma missing_i_shape_to_seg_shape_head:
  assumes "lo < hi"
  shows "missing_i_shape x lo lo hi |-- seg_shape x (lo+1) hi"
proof -
  have count: "nat (hi-lo) = Suc (nat (hi-(lo+1)))"
    using assms by simp
  show ?thesis
    unfolding missing_i_shape_def seg_shape_def count
    by (simp add: derivable1_def orp_def andp_def coq_prop_def exp_def)
qed

lemma missing_i_to_seg_tail:
  "missing_i x hi lo hi (xs@[a]) |-- seg x lo (hi-1) xs"
proof -
  have false_rule: "missing_i x hi lo hi (xs@[a]) |-- (\<lceil>False\<rceil>\<^sub>p)"
  proof (unfold derivable1_def, intro allI impI)
    fix w
    assume source: "w \<in> missing_i x hi lo hi (xs@[a])"
    have length_eq: "int (length (xs@[a])) = hi-lo"
      by (rule derivable_coq_propD[OF missing_i_length source])
    have end_eq: "hi = lo + int (length (xs@[a]))" using length_eq by linarith
    have generic:
      "store_array_missing_i_rec storeA x (lo+int (length (xs@[a]))) lo hi
        (xs@[a]) |-- (\<lceil>False\<rceil>\<^sub>p)"
      by (rule store_array_missing_at_end_false)
    show "w \<in> (\<lceil>False\<rceil>\<^sub>p)"
      using generic source unfolding missing_i_def end_eq derivable1_def by blast
  qed
  have impossible: "(\<lceil>False\<rceil>\<^sub>p) |-- seg x lo (hi-1) xs"
    unfolding derivable1_def coq_prop_def by blast
  show ?thesis by (rule derivable1_trans[OF false_rule impossible])
qed

lemma mixed_missing_i_to_mixed_seg_tail:
  "mixed_missing_i x hi lo hi (xs@[a]) |-- mixed_seg x lo (hi-1) xs"
proof -
  have false_rule: "mixed_missing_i x hi lo hi (xs@[a]) |-- (\<lceil>False\<rceil>\<^sub>p)"
  proof (unfold derivable1_def, intro allI impI)
    fix w
    assume source: "w \<in> mixed_missing_i x hi lo hi (xs@[a])"
    have length_eq: "int (length (xs@[a])) = hi-lo"
      by (rule derivable_coq_propD[OF mixed_missing_i_length source])
    have end_eq: "hi = lo + int (length (xs@[a]))" using length_eq by linarith
    have generic:
      "store_array_missing_i_rec mixedstoreA x (lo+int (length (xs@[a]))) lo hi
        (xs@[a]) |-- (\<lceil>False\<rceil>\<^sub>p)"
      by (rule store_array_missing_at_end_false)
    show "w \<in> (\<lceil>False\<rceil>\<^sub>p)"
      using generic source unfolding mixed_missing_i_def end_eq derivable1_def by blast
  qed
  have impossible: "(\<lceil>False\<rceil>\<^sub>p) |-- mixed_seg x lo (hi-1) xs"
    unfolding derivable1_def coq_prop_def by blast
  show ?thesis by (rule derivable1_trans[OF false_rule impossible])
qed

lemma undef_missing_i_to_undef_seg_tail:
  assumes "lo < hi"
  shows "undef_missing_i x hi lo hi |-- undef_seg x lo (hi-1)"
proof -
  have end_rev: "lo + int (nat (hi-lo)) = hi" using assms by simp
  have generic:
    "store_undef_array_missing_i_rec undefstoreA x
      (lo+int (nat (hi-lo))) lo hi (nat (hi-lo)) |-- (\<lceil>False\<rceil>\<^sub>p)"
    by (rule store_undef_array_missing_at_end_false)
  have false_rule: "undef_missing_i x hi lo hi |-- (\<lceil>False\<rceil>\<^sub>p)"
    using generic unfolding undef_missing_i_def by (simp only: end_rev)
  have impossible: "(\<lceil>False\<rceil>\<^sub>p) |-- undef_seg x lo (hi-1)"
    unfolding derivable1_def coq_prop_def by blast
  show ?thesis by (rule derivable1_trans[OF false_rule impossible])
qed

lemma missing_i_shape_to_seg_shape_tail:
  assumes "lo < hi"
  shows "missing_i_shape x hi lo hi |-- seg_shape x lo (hi-1)"
proof -
  have end_rev: "lo + int (nat (hi-lo)) = hi" using assms by simp
  have generic:
    "store_undef_array_missing_i_rec
      (\<lambda>p j. exp (\<lambda>a. storeA p j a)) x
      (lo+int (nat (hi-lo))) lo hi (nat (hi-lo)) |-- (\<lceil>False\<rceil>\<^sub>p)"
    by (rule store_undef_array_missing_at_end_false)
  have false_rule: "missing_i_shape x hi lo hi |-- (\<lceil>False\<rceil>\<^sub>p)"
    using generic unfolding missing_i_shape_def by (simp only: end_rev)
  have impossible: "(\<lceil>False\<rceil>\<^sub>p) |-- seg_shape x lo (hi-1)"
    unfolding derivable1_def coq_prop_def by blast
  show ?thesis by (rule derivable1_trans[OF false_rule impossible])
qed

lemma missing_i_to_undef_missing_i:
  "missing_i x i lo hi xs |-- undef_missing_i x i lo hi"
proof -
  have array_core:
    "store_array_rec storeA x lo hi ys |--
      store_undef_array_rec undefstoreA x lo hi (length ys)" for ys lo
  proof (induction ys arbitrary: lo)
    case Nil
    show ?case by (simp add: derivable1_def andp_def coq_prop_def)
  next
    case (Cons a ys)
    show ?case
      by (simp only: store_array_rec.simps store_undef_array_rec.simps length_Cons;
          rule derivable1_sepcon_mono[OF store_to_undefstore Cons.IH])
  qed
  have andp_mono:
    "\<And>p p' q q'. p |-- p' \<Longrightarrow> q |-- q' \<Longrightarrow>
      p && q |-- p' && q'"
    unfolding derivable1_def andp_def by blast
  have orp_mono:
    "\<And>p p' q q'. p |-- p' \<Longrightarrow> q |-- q' \<Longrightarrow>
      p || q |-- p' || q'"
    unfolding derivable1_def orp_def by blast
  have core:
    "store_array_missing_i_rec storeA x i lo hi ys |--
      store_undef_array_missing_i_rec undefstoreA x i lo hi (length ys)"
    for ys lo
  proof (induction ys arbitrary: lo)
    case Nil
    show ?case by (simp add: derivable1_refl)
  next
    case (Cons a ys)
    show ?case
      by (simp only: store_array_missing_i_rec.simps
            store_undef_array_missing_i_rec.simps length_Cons;
          rule orp_mono[OF andp_mono[OF derivable1_refl array_core]
            andp_mono[OF derivable1_refl
              derivable1_sepcon_mono[OF store_to_undefstore Cons.IH]]])
  qed
  show ?thesis
  proof (unfold derivable1_def, intro allI impI)
    fix w
    assume source: "w \<in> missing_i x i lo hi xs"
    have length_eq: "int (length xs) = hi-lo"
      by (rule derivable_coq_propD[OF missing_i_length source])
    have count: "nat (hi-lo) = length xs" using length_eq by simp
    have raw_source:
      "w \<in> store_array_missing_i_rec storeA x i lo hi xs"
      using source unfolding missing_i_def .
    have target:
      "w \<in> store_undef_array_missing_i_rec undefstoreA x i lo hi
        (length xs)"
      using core[of lo xs] raw_source unfolding derivable1_def by blast
    show "w \<in> undef_missing_i x i lo hi"
      using target unfolding undef_missing_i_def count .
  qed
qed

lemma mixed_missing_i_to_undef_missing_i:
  "mixed_missing_i x i lo hi xs |-- undef_missing_i x i lo hi"
proof -
  have array_core:
    "store_array_rec mixedstoreA x lo hi ys |--
      store_undef_array_rec undefstoreA x lo hi (length ys)" for ys lo
  proof (induction ys arbitrary: lo)
    case Nil
    show ?case by (simp add: derivable1_def andp_def coq_prop_def)
  next
    case (Cons a ys)
    show ?case
      by (simp only: store_array_rec.simps store_undef_array_rec.simps length_Cons;
          rule derivable1_sepcon_mono[OF mixedstoreA_to_undefstoreA Cons.IH])
  qed
  have andp_mono:
    "\<And>p p' q q'. p |-- p' \<Longrightarrow> q |-- q' \<Longrightarrow>
      p && q |-- p' && q'"
    unfolding derivable1_def andp_def by blast
  have orp_mono:
    "\<And>p p' q q'. p |-- p' \<Longrightarrow> q |-- q' \<Longrightarrow>
      p || q |-- p' || q'"
    unfolding derivable1_def orp_def by blast
  have core:
    "store_array_missing_i_rec mixedstoreA x i lo hi ys |--
      store_undef_array_missing_i_rec undefstoreA x i lo hi (length ys)"
    for ys lo
  proof (induction ys arbitrary: lo)
    case Nil
    show ?case by (simp add: derivable1_refl)
  next
    case (Cons a ys)
    show ?case
      by (simp only: store_array_missing_i_rec.simps
            store_undef_array_missing_i_rec.simps length_Cons;
          rule orp_mono[OF andp_mono[OF derivable1_refl array_core]
            andp_mono[OF derivable1_refl
              derivable1_sepcon_mono[OF mixedstoreA_to_undefstoreA Cons.IH]]])
  qed
  show ?thesis
  proof (unfold derivable1_def, intro allI impI)
    fix w
    assume source: "w \<in> mixed_missing_i x i lo hi xs"
    have length_eq: "int (length xs) = hi-lo"
      by (rule derivable_coq_propD[OF mixed_missing_i_length source])
    have count: "nat (hi-lo) = length xs" using length_eq by simp
    have raw_source:
      "w \<in> store_array_missing_i_rec mixedstoreA x i lo hi xs"
      using source unfolding mixed_missing_i_def .
    have target:
      "w \<in> store_undef_array_missing_i_rec undefstoreA x i lo hi
        (length xs)"
      using core[of lo xs] raw_source unfolding derivable1_def by blast
    show "w \<in> undef_missing_i x i lo hi"
      using target unfolding undef_missing_i_def count .
  qed
qed

lemma undef_missing_i_to_mixed_missing_i:
  "undef_missing_i x i lo hi |--
    mixed_missing_i x i lo hi (replicate (nat (hi-lo)) None)"
proof -
  have array_core:
    "store_undef_array_rec undefstoreA x lo hi n |--
      store_array_rec mixedstoreA x lo hi (replicate n None)" for n lo
  proof (induction n arbitrary: lo)
    case 0
    show ?case by (simp add: derivable1_def andp_def coq_prop_def)
  next
    case (Suc n)
    show ?case
      by (simp only: replicate_Suc store_undef_array_rec.simps
            store_array_rec.simps mixedstoreA.simps;
          rule derivable1_sepcon_mono[OF derivable1_refl Suc.IH])
  qed
  have andp_mono:
    "\<And>p p' q q'. p |-- p' \<Longrightarrow> q |-- q' \<Longrightarrow>
      p && q |-- p' && q'"
    unfolding derivable1_def andp_def by blast
  have orp_mono:
    "\<And>p p' q q'. p |-- p' \<Longrightarrow> q |-- q' \<Longrightarrow>
      p || q |-- p' || q'"
    unfolding derivable1_def orp_def by blast
  have core:
    "store_undef_array_missing_i_rec undefstoreA x i lo hi n |--
      store_array_missing_i_rec mixedstoreA x i lo hi (replicate n None)"
    for n lo
  proof (induction n arbitrary: lo)
    case 0
    show ?case by (simp add: derivable1_refl)
  next
    case (Suc n)
    show ?case
      by (simp only: replicate_Suc store_undef_array_missing_i_rec.simps
            store_array_missing_i_rec.simps mixedstoreA.simps;
          rule orp_mono[OF andp_mono[OF derivable1_refl array_core]
            andp_mono[OF derivable1_refl
              derivable1_sepcon_mono[OF derivable1_refl Suc.IH]]])
  qed
  show ?thesis
    unfolding undef_missing_i_def mixed_missing_i_def by (rule core)
qed

lemma missing_i_to_missing_i_shape:
  "missing_i x i lo hi xs |-- missing_i_shape x i lo hi"
proof -
  have head:
    "\<And>x lo a. storeA x lo a |-- exp (\<lambda>a. storeA x lo a)"
    unfolding derivable1_def exp_def by blast
  have array_core:
    "store_array_rec storeA x lo hi ys |--
      store_undef_array_rec (\<lambda>p j. exp (\<lambda>a. storeA p j a))
        x lo hi (length ys)" for ys lo
  proof (induction ys arbitrary: lo)
    case Nil
    show ?case by (simp add: derivable1_def andp_def coq_prop_def)
  next
    case (Cons a ys)
    show ?case
      by (simp only: store_array_rec.simps store_undef_array_rec.simps length_Cons;
          rule derivable1_sepcon_mono[OF head Cons.IH])
  qed
  have andp_mono:
    "\<And>p p' q q'. p |-- p' \<Longrightarrow> q |-- q' \<Longrightarrow>
      p && q |-- p' && q'"
    unfolding derivable1_def andp_def by blast
  have orp_mono:
    "\<And>p p' q q'. p |-- p' \<Longrightarrow> q |-- q' \<Longrightarrow>
      p || q |-- p' || q'"
    unfolding derivable1_def orp_def by blast
  have core:
    "store_array_missing_i_rec storeA x i lo hi ys |--
      store_undef_array_missing_i_rec
        (\<lambda>p j. exp (\<lambda>a. storeA p j a)) x i lo hi (length ys)"
    for ys lo
  proof (induction ys arbitrary: lo)
    case Nil
    show ?case by (simp add: derivable1_refl)
  next
    case (Cons a ys)
    show ?case
      by (simp only: store_array_missing_i_rec.simps
            store_undef_array_missing_i_rec.simps length_Cons;
          rule orp_mono[OF andp_mono[OF derivable1_refl array_core]
            andp_mono[OF derivable1_refl
              derivable1_sepcon_mono[OF head Cons.IH]]])
  qed
  show ?thesis
  proof (unfold derivable1_def, intro allI impI)
    fix w
    assume source: "w \<in> missing_i x i lo hi xs"
    have length_eq: "int (length xs) = hi-lo"
      by (rule derivable_coq_propD[OF missing_i_length source])
    have count: "nat (hi-lo) = length xs" using length_eq by simp
    have raw_source:
      "w \<in> store_array_missing_i_rec storeA x i lo hi xs"
      using source unfolding missing_i_def .
    have target:
      "w \<in> store_undef_array_missing_i_rec
        (\<lambda>p j. exp (\<lambda>a. storeA p j a)) x i lo hi (length xs)"
      using core[of lo xs] raw_source unfolding derivable1_def by blast
    show "w \<in> missing_i_shape x i lo hi"
      using target unfolding missing_i_shape_def count .
  qed
qed

lemma full_to_undef_full:
  "full x n xs |-- undef_full x n"
  using derivable1_trans[OF full_to_seg[of x n xs]
    derivable1_trans[OF seg_to_undef_seg[of x 0 n xs]
      undef_seg_to_undef_full[of x 0 n]]] by simp

lemma mixed_seg_to_undef_full:
  "mixed_seg x lo hi xs |-- undef_full (x+lo*sizeA) (hi-lo)"
  by (rule derivable1_trans[OF mixed_seg_to_undef_seg
        undef_seg_to_undef_full])

lemma mixed_full_to_undef_seg:
  "mixed_full x n xs |-- undef_seg x 0 n"
  by (rule derivable1_trans[OF mixed_full_to_mixed_seg
        mixed_seg_to_undef_seg])

lemma mixed_full_to_undef_full:
  "mixed_full x n xs |-- undef_full x n"
  using derivable1_trans[OF mixed_full_to_undef_seg[of x n xs]
    undef_seg_to_undef_full[of x 0 n]] by simp

lemma full_to_full_shape:
  "full x n xs |-- full_shape x n"
  using derivable1_trans[OF full_to_seg[of x n xs]
    derivable1_trans[OF seg_to_seg_shape[of x 0 n xs]
      seg_shape_to_full_shape[of x 0 n]]] by simp

lemma seg_split_to_missing_i:
  assumes "lo \<le> n" "n < m"
  shows "seg x lo m xs |--
    storeA x n (Znth (n-lo) xs d) \<star>\<^sub>p missing_i x n lo m xs"
  unfolding seg_def missing_i_def
  by (rule store_array_rec_split_to_missing_i[OF assms])

lemma full_split_to_missing_i:
  assumes "0 \<le> n" "n < m"
  shows "full x m xs |--
    storeA x n (Znth n xs d) \<star>\<^sub>p missing_i x n 0 m xs"
  unfolding full_def missing_i_def
  by (rule store_array_split_to_missing_i[OF assms])

lemma mixed_seg_split_to_mixed_missing_i:
  assumes "lo \<le> n" "n < m"
  shows "mixed_seg x lo m xs |--
    mixedstoreA x n (Znth (n-lo) xs d) \<star>\<^sub>p
      mixed_missing_i x n lo m xs"
  unfolding mixed_seg_def mixed_missing_i_def
  by (rule store_array_rec_split_to_missing_i[OF assms])

lemma mixed_full_split_to_mixed_missing_i:
  assumes "0 \<le> n" "n < m"
  shows "mixed_full x m xs |--
    mixedstoreA x n (Znth n xs d) \<star>\<^sub>p
      mixed_missing_i x n 0 m xs"
  unfolding mixed_full_def mixed_missing_i_def
  by (rule store_array_split_to_missing_i[OF assms])

lemma missing_i_merge_to_seg:
  assumes "lo \<le> n" "n < m"
  shows "storeA x n a \<star>\<^sub>p missing_i x n lo m xs |--
    seg x lo m (replace_Znth (n-lo) a xs)"
  unfolding missing_i_def seg_def
  by (rule store_array_missing_i_merge_to_rec[OF assms])

lemma missing_i_merge_to_full:
  assumes "0 \<le> n" "n < m"
  shows "storeA x n a \<star>\<^sub>p missing_i x n 0 m xs |--
    full x m (replace_Znth n a xs)"
  unfolding missing_i_def full_def
  by (rule store_array_missing_i_merge_to_array[OF assms])

lemma mixed_missing_i_merge_to_mixed_seg:
  assumes "lo \<le> n" "n < m"
  shows "mixedstoreA x n a \<star>\<^sub>p mixed_missing_i x n lo m xs |--
    mixed_seg x lo m (replace_Znth (n-lo) a xs)"
  unfolding mixed_missing_i_def mixed_seg_def
  by (rule store_array_missing_i_merge_to_rec[OF assms])

lemma mixed_missing_i_merge_to_mixed_full:
  assumes "0 \<le> n" "n < m"
  shows "mixedstoreA x n a \<star>\<^sub>p mixed_missing_i x n 0 m xs |--
    mixed_full x m (replace_Znth n a xs)"
  unfolding mixed_missing_i_def mixed_full_def
  by (rule store_array_missing_i_merge_to_array[OF assms])

lemma undef_seg_split_to_undef_missing_i:
  assumes bounds: "lo \<le> n" "n < m"
  shows "undef_seg x lo m |--
    undefstoreA x n \<star>\<^sub>p undef_missing_i x n lo m"
proof -
  let ?xs = "replicate (nat (m-lo)) None"
  have represented: "undef_seg x lo m |-- mixed_seg x lo m ?xs"
    by (rule undef_seg_to_mixed_seg)
  have split:
    "mixed_seg x lo m ?xs |--
      mixedstoreA x n (Znth (n-lo) ?xs None) \<star>\<^sub>p
        mixed_missing_i x n lo m ?xs"
    by (rule mixed_seg_split_to_mixed_missing_i[OF bounds])
  have znth_none: "Znth k (replicate len None) None = None" for k len
    by (simp add: Znth_def nth_replicate)
  have first:
    "undef_seg x lo m |--
      undefstoreA x n \<star>\<^sub>p mixed_missing_i x n lo m ?xs"
    using derivable1_trans[OF represented split]
    by (simp add: znth_none)
  have finish:
    "undefstoreA x n \<star>\<^sub>p mixed_missing_i x n lo m ?xs |--
      undefstoreA x n \<star>\<^sub>p undef_missing_i x n lo m"
    by (rule derivable1_sepcon_mono[OF derivable1_refl
          mixed_missing_i_to_undef_missing_i])
  show ?thesis by (rule derivable1_trans[OF first finish])
qed

lemma undef_full_split_to_undef_missing_i:
  assumes "0 \<le> n" "n < m"
  shows "undef_full x m |--
    undefstoreA x n \<star>\<^sub>p undef_missing_i x n 0 m"
  by (rule derivable1_trans[OF undef_full_to_undef_seg
        undef_seg_split_to_undef_missing_i[OF assms]])

lemma undef_missing_i_merge_to_undef_seg:
  assumes bounds: "lo \<le> n" "n < m"
  shows "undefstoreA x n \<star>\<^sub>p undef_missing_i x n lo m |--
    undef_seg x lo m"
proof -
  let ?xs = "replicate (nat (m-lo)) None"
  have expose:
    "undefstoreA x n \<star>\<^sub>p undef_missing_i x n lo m |--
      mixedstoreA x n None \<star>\<^sub>p mixed_missing_i x n lo m ?xs"
    by (simp only: mixedstoreA.simps;
        rule derivable1_sepcon_mono[OF derivable1_refl
          undef_missing_i_to_mixed_missing_i])
  have merged:
    "mixedstoreA x n None \<star>\<^sub>p mixed_missing_i x n lo m ?xs |--
      mixed_seg x lo m (replace_Znth (n-lo) None ?xs)"
    by (rule mixed_missing_i_merge_to_mixed_seg[OF bounds])
  have replace_same:
    "replace_Znth k None (replicate len None) = replicate len None"
    for k len
  proof -
    have "(replicate len None)[q := None] = replicate len None" for q
    proof (induction len arbitrary: q)
      case 0
      show ?case by simp
    next
      case (Suc len)
      show ?case by (cases q; simp add: Suc.IH)
    qed
    then show ?thesis unfolding replace_Znth_def replace_nth_def .
  qed
  have middle:
    "undefstoreA x n \<star>\<^sub>p undef_missing_i x n lo m |--
      mixed_seg x lo m ?xs"
    using derivable1_trans[OF expose merged]
    by (simp add: replace_same)
  show ?thesis
    by (rule derivable1_trans[OF middle mixed_seg_to_undef_seg])
qed

lemma undef_missing_i_merge_to_undef_full:
  assumes "0 \<le> n" "n < m"
  shows "undefstoreA x n \<star>\<^sub>p undef_missing_i x n 0 m |--
    undef_full x m"
  using derivable1_trans[OF
      undef_missing_i_merge_to_undef_seg[OF assms]
      undef_seg_to_undef_full[of x 0 m]]
  by simp

lemma mixed_seg_split_to_undef_missing_i:
  assumes "lo \<le> n" "n < m"
  shows "mixed_seg x lo m xs |--
    undefstoreA x n \<star>\<^sub>p undef_missing_i x n lo m"
  by (rule derivable1_trans[OF mixed_seg_to_undef_seg
        undef_seg_split_to_undef_missing_i[OF assms]])

lemma mixed_full_split_to_undef_missing_i:
  assumes "0 \<le> n" "n < m"
  shows "mixed_full x m xs |--
    undefstoreA x n \<star>\<^sub>p undef_missing_i x n 0 m"
  by (rule derivable1_trans[OF mixed_full_to_undef_full
        undef_full_split_to_undef_missing_i[OF assms]])

lemma mixed_missing_i_merge_to_undef_seg:
  assumes "lo \<le> n" "n < m"
  shows "mixedstoreA x n a \<star>\<^sub>p mixed_missing_i x n lo m xs |--
    undef_seg x lo m"
proof -
  have forget:
    "mixedstoreA x n a \<star>\<^sub>p mixed_missing_i x n lo m xs |--
      undefstoreA x n \<star>\<^sub>p undef_missing_i x n lo m"
    by (rule derivable1_sepcon_mono[OF mixedstoreA_to_undefstoreA
          mixed_missing_i_to_undef_missing_i])
  show ?thesis
    by (rule derivable1_trans[OF forget
          undef_missing_i_merge_to_undef_seg[OF assms]])
qed

lemma mixed_missing_i_merge_to_undef_full:
  assumes "0 \<le> n" "n < m"
  shows "mixedstoreA x n a \<star>\<^sub>p mixed_missing_i x n 0 m xs |--
    undef_full x m"
  using derivable1_trans[OF
      mixed_missing_i_merge_to_undef_seg[OF assms]
      undef_seg_to_undef_full[of x 0 m]]
  by simp

lemma seg_shape_split_to_missing_i_shape:
  assumes bounds: "lo \<le> n" "n < m"
  shows "seg_shape x lo m |--
    exp (\<lambda>a. storeA x n a \<star>\<^sub>p missing_i_shape x n lo m)"
proof -
  have extracted:
    "seg_shape x lo m |--
      exp (\<lambda>a. storeA x n a) \<star>\<^sub>p missing_i_shape x n lo m"
    unfolding seg_shape_def missing_i_shape_def
    by (rule store_undef_array_rec_split_missing[OF refl bounds])
  have distribute:
    "exp (\<lambda>a. storeA x n a) \<star>\<^sub>p missing_i_shape x n lo m |--
      exp (\<lambda>a. storeA x n a \<star>\<^sub>p missing_i_shape x n lo m)"
    by (rule derivable1_exp_sepcon_l)
  show ?thesis by (rule derivable1_trans[OF extracted distribute])
qed

lemma full_shape_split_to_missing_i_shape:
  assumes "0 \<le> n" "n < m"
  shows "full_shape x m |--
    exp (\<lambda>a. storeA x n a \<star>\<^sub>p missing_i_shape x n 0 m)"
  by (rule derivable1_trans[OF full_shape_to_seg_shape
        seg_shape_split_to_missing_i_shape[OF assms]])

lemma missing_i_shape_merge_to_seg_shape:
  assumes bounds: "lo \<le> n" "n < m"
  shows "storeA x n a \<star>\<^sub>p missing_i_shape x n lo m |--
    seg_shape x lo m"
proof -
  have inject: "storeA x n a |-- exp (\<lambda>a. storeA x n a)"
    unfolding derivable1_def exp_def by blast
  have lifted:
    "storeA x n a \<star>\<^sub>p missing_i_shape x n lo m |--
      exp (\<lambda>a. storeA x n a) \<star>\<^sub>p missing_i_shape x n lo m"
    by (rule derivable1_sepcon_mono[OF inject derivable1_refl])
  have merged:
    "exp (\<lambda>a. storeA x n a) \<star>\<^sub>p missing_i_shape x n lo m |--
      seg_shape x lo m"
    unfolding missing_i_shape_def seg_shape_def
    by (rule store_undef_array_missing_merge[OF refl bounds])
  show ?thesis by (rule derivable1_trans[OF lifted merged])
qed

lemma missing_i_shape_merge_to_full_shape:
  assumes "0 \<le> n" "n < m"
  shows "storeA x n a \<star>\<^sub>p missing_i_shape x n 0 m |--
    full_shape x m"
  using derivable1_trans[OF
      missing_i_shape_merge_to_seg_shape[OF assms]
      seg_shape_to_full_shape[of x 0 m]]
  by simp

lemma seg_split_to_seg:
  assumes "lo \<le> mid" "mid \<le> hi"
  shows "seg x lo hi xs |--
    seg x lo mid (sublist 0 (mid-lo) xs) \<star>\<^sub>p
      seg x mid hi (sublist (mid-lo) (hi-lo) xs)"
  unfolding seg_def by (rule store_array_rec_Zsublist_split[OF assms])

lemma undef_seg_split_to_undef_seg:
  assumes bounds: "lo \<le> mid" "mid \<le> hi"
  shows "undef_seg x lo hi |--
    undef_seg x lo mid \<star>\<^sub>p undef_seg x mid hi"
proof -
  let ?n1 = "nat (mid-lo)"
  let ?n2 = "nat (hi-mid)"
  have count: "nat (hi-lo) = ?n1+?n2" using bounds by simp
  have split: "mid = lo + int ?n1" using bounds by simp
  have split_rev: "lo + int ?n1 = mid" using split by simp
  have eq:
    "store_undef_array_rec undefstoreA x lo hi (?n1+?n2) --||--
      store_undef_array_rec undefstoreA x lo (lo+int ?n1) ?n1 \<star>\<^sub>p
        store_undef_array_rec undefstoreA x (lo+int ?n1) hi ?n2"
    by (rule store_undef_array_rec_append_equiv)
  have forward:
    "store_undef_array_rec undefstoreA x lo hi (?n1+?n2) |--
      store_undef_array_rec undefstoreA x lo (lo+int ?n1) ?n1 \<star>\<^sub>p
        store_undef_array_rec undefstoreA x (lo+int ?n1) hi ?n2"
    using eq unfolding logic_equiv_def by blast
  from forward show ?thesis
    unfolding undef_seg_def count split_rev .
qed

lemma seg_shape_split_to_seg_shape:
  assumes bounds: "lo \<le> mid" "mid \<le> hi"
  shows "seg_shape x lo hi |--
    seg_shape x lo mid \<star>\<^sub>p seg_shape x mid hi"
proof -
  let ?storeF = "\<lambda>p i. exp (\<lambda>a. storeA p i a)"
  let ?n1 = "nat (mid-lo)"
  let ?n2 = "nat (hi-mid)"
  have count: "nat (hi-lo) = ?n1+?n2" using bounds by simp
  have split: "mid = lo + int ?n1" using bounds by simp
  have split_rev: "lo + int ?n1 = mid" using split by simp
  have eq:
    "store_undef_array_rec ?storeF x lo hi (?n1+?n2) --||--
      store_undef_array_rec ?storeF x lo (lo+int ?n1) ?n1 \<star>\<^sub>p
        store_undef_array_rec ?storeF x (lo+int ?n1) hi ?n2"
    by (rule store_undef_array_rec_append_equiv)
  have forward:
    "store_undef_array_rec ?storeF x lo hi (?n1+?n2) |--
      store_undef_array_rec ?storeF x lo (lo+int ?n1) ?n1 \<star>\<^sub>p
        store_undef_array_rec ?storeF x (lo+int ?n1) hi ?n2"
    using eq unfolding logic_equiv_def by blast
  from forward show ?thesis
    unfolding seg_shape_def count split_rev .
qed

lemma mixed_seg_split_to_mixed_seg:
  assumes "lo \<le> mid" "mid \<le> hi"
  shows "mixed_seg x lo hi xs |--
    mixed_seg x lo mid (sublist 0 (mid-lo) xs) \<star>\<^sub>p
      mixed_seg x mid hi (sublist (mid-lo) (hi-lo) xs)"
  unfolding mixed_seg_def
  by (rule store_array_rec_Zsublist_split[OF assms])

lemma full_split_to_seg:
  assumes "0 \<le> n" "n \<le> m"
  shows "full x m xs |--
    seg x 0 n (sublist 0 n xs) \<star>\<^sub>p
      seg x n m (sublist n m xs)"
  using derivable1_trans[OF full_to_seg
    seg_split_to_seg[of 0 n m x xs]] assms by simp

lemma mixed_full_split_to_mixed_seg:
  assumes "0 \<le> n" "n \<le> m"
  shows "mixed_full x m xs |--
    mixed_seg x 0 n (sublist 0 n xs) \<star>\<^sub>p
      mixed_seg x n m (sublist n m xs)"
  using derivable1_trans[OF mixed_full_to_mixed_seg
    mixed_seg_split_to_mixed_seg[of 0 n m x xs]] assms by simp

lemma full_split_to_full:
  assumes "0 \<le> n" "n \<le> m"
  shows "full x m xs |--
    full x n (sublist 0 n xs) \<star>\<^sub>p
      full (x+n*sizeA) (m-n) (sublist n m xs)"
proof -
  have split:
    "full x m xs |-- seg x 0 n (sublist 0 n xs) \<star>\<^sub>p
      seg x n m (sublist n m xs)"
    by (rule full_split_to_seg[OF assms])
  have left: "seg x 0 n (sublist 0 n xs) |-- full x n (sublist 0 n xs)"
    using seg_to_full[of x 0 n "sublist 0 n xs"] by simp
  have right: "seg x n m (sublist n m xs) |--
      full (x+n*sizeA) (m-n) (sublist n m xs)"
    by (rule seg_to_full)
  show ?thesis
    by (rule derivable1_trans[OF split derivable1_sepcon_mono[OF left right]])
qed

lemma mixed_full_split_to_mixed_full:
  assumes "0 \<le> n" "n \<le> m"
  shows "mixed_full x m xs |--
    mixed_full x n (sublist 0 n xs) \<star>\<^sub>p
      mixed_full (x+n*sizeA) (m-n) (sublist n m xs)"
proof -
  have split:
    "mixed_full x m xs |-- mixed_seg x 0 n (sublist 0 n xs) \<star>\<^sub>p
      mixed_seg x n m (sublist n m xs)"
    by (rule mixed_full_split_to_mixed_seg[OF assms])
  have left: "mixed_seg x 0 n (sublist 0 n xs) |--
      mixed_full x n (sublist 0 n xs)"
    using mixed_seg_to_mixed_full[of x 0 n "sublist 0 n xs"] by simp
  have right: "mixed_seg x n m (sublist n m xs) |--
      mixed_full (x+n*sizeA) (m-n) (sublist n m xs)"
    by (rule mixed_seg_to_mixed_full)
  show ?thesis
    by (rule derivable1_trans[OF split derivable1_sepcon_mono[OF left right]])
qed

lemma undef_full_split_to_undef_seg:
  assumes "0 \<le> n" "n \<le> m"
  shows "undef_full x m |--
    undef_seg x 0 n \<star>\<^sub>p undef_seg x n m"
  by (rule derivable1_trans[OF undef_full_to_undef_seg
        undef_seg_split_to_undef_seg[OF assms]])

lemma undef_full_split_to_undef_full:
  assumes "0 \<le> n" "n \<le> m"
  shows "undef_full x m |--
    undef_full x n \<star>\<^sub>p undef_full (x+n*sizeA) (m-n)"
proof -
  have split:
    "undef_full x m |-- undef_seg x 0 n \<star>\<^sub>p undef_seg x n m"
    by (rule undef_full_split_to_undef_seg[OF assms])
  have left: "undef_seg x 0 n |-- undef_full x n"
    using undef_seg_to_undef_full[of x 0 n] by simp
  have right: "undef_seg x n m |-- undef_full (x+n*sizeA) (m-n)"
    by (rule undef_seg_to_undef_full)
  show ?thesis
    by (rule derivable1_trans[OF split derivable1_sepcon_mono[OF left right]])
qed

lemma full_shape_split_to_seg_shape:
  assumes "0 \<le> n" "n \<le> m"
  shows "full_shape x m |--
    seg_shape x 0 n \<star>\<^sub>p seg_shape x n m"
  by (rule derivable1_trans[OF full_shape_to_seg_shape
        seg_shape_split_to_seg_shape[OF assms]])

lemma full_shape_split_to_full_shape:
  assumes "0 \<le> n" "n \<le> m"
  shows "full_shape x m |--
    full_shape x n \<star>\<^sub>p full_shape (x+n*sizeA) (m-n)"
proof -
  have split:
    "full_shape x m |-- seg_shape x 0 n \<star>\<^sub>p seg_shape x n m"
    by (rule full_shape_split_to_seg_shape[OF assms])
  have left: "seg_shape x 0 n |-- full_shape x n"
    using seg_shape_to_full_shape[of x 0 n] by simp
  have right: "seg_shape x n m |-- full_shape (x+n*sizeA) (m-n)"
    by (rule seg_shape_to_full_shape)
  show ?thesis
    by (rule derivable1_trans[OF split derivable1_sepcon_mono[OF left right]])
qed

lemma seg_merge_to_seg:
  assumes "lo \<le> mid" "mid \<le> hi"
  shows "seg x lo mid xs \<star>\<^sub>p seg x mid hi ys |--
    seg x lo hi (xs@ys)"
  unfolding seg_def by (rule store_array_rec_append_merge)

lemma mixed_seg_merge_to_mixed_seg:
  assumes "lo \<le> mid" "mid \<le> hi"
  shows "mixed_seg x lo mid xs \<star>\<^sub>p mixed_seg x mid hi ys |--
    mixed_seg x lo hi (xs@ys)"
  unfolding mixed_seg_def by (rule store_array_rec_append_merge)

lemma undef_seg_merge_to_undef_seg:
  assumes bounds: "lo \<le> mid" "mid \<le> hi"
  shows "undef_seg x lo mid \<star>\<^sub>p undef_seg x mid hi |--
    undef_seg x lo hi"
proof -
  let ?n1 = "nat (mid-lo)"
  let ?n2 = "nat (hi-mid)"
  have count: "nat (hi-lo) = ?n1+?n2" using bounds by simp
  have split: "mid = lo + int ?n1" using bounds by simp
  have split_rev: "lo + int ?n1 = mid" using split by simp
  have eq:
    "store_undef_array_rec undefstoreA x lo hi (?n1+?n2) --||--
      store_undef_array_rec undefstoreA x lo (lo+int ?n1) ?n1 \<star>\<^sub>p
        store_undef_array_rec undefstoreA x (lo+int ?n1) hi ?n2"
    by (rule store_undef_array_rec_append_equiv)
  have backward:
    "store_undef_array_rec undefstoreA x lo (lo+int ?n1) ?n1 \<star>\<^sub>p
        store_undef_array_rec undefstoreA x (lo+int ?n1) hi ?n2 |--
      store_undef_array_rec undefstoreA x lo hi (?n1+?n2)"
    using eq unfolding logic_equiv_def by blast
  from backward show ?thesis
    unfolding undef_seg_def count split_rev .
qed

lemma seg_shape_merge_to_seg_shape:
  assumes bounds: "lo \<le> mid" "mid \<le> hi"
  shows "seg_shape x lo mid \<star>\<^sub>p seg_shape x mid hi |--
    seg_shape x lo hi"
proof -
  let ?storeF = "\<lambda>p i. exp (\<lambda>a. storeA p i a)"
  let ?n1 = "nat (mid-lo)"
  let ?n2 = "nat (hi-mid)"
  have count: "nat (hi-lo) = ?n1+?n2" using bounds by simp
  have split: "mid = lo + int ?n1" using bounds by simp
  have split_rev: "lo + int ?n1 = mid" using split by simp
  have eq:
    "store_undef_array_rec ?storeF x lo hi (?n1+?n2) --||--
      store_undef_array_rec ?storeF x lo (lo+int ?n1) ?n1 \<star>\<^sub>p
        store_undef_array_rec ?storeF x (lo+int ?n1) hi ?n2"
    by (rule store_undef_array_rec_append_equiv)
  have backward:
    "store_undef_array_rec ?storeF x lo (lo+int ?n1) ?n1 \<star>\<^sub>p
        store_undef_array_rec ?storeF x (lo+int ?n1) hi ?n2 |--
      store_undef_array_rec ?storeF x lo hi (?n1+?n2)"
    using eq unfolding logic_equiv_def by blast
  from backward show ?thesis
    unfolding seg_shape_def count split_rev .
qed

lemma seg_merge_to_full:
  assumes "lo \<le> mid" "mid \<le> hi"
  shows "seg x lo mid xs \<star>\<^sub>p seg x mid hi ys |--
    full (x+lo*sizeA) (hi-lo) (xs@ys)"
  by (rule derivable1_trans[OF seg_merge_to_seg[OF assms]
        seg_to_full])

lemma mixed_seg_merge_to_mixed_full:
  assumes "lo \<le> mid" "mid \<le> hi"
  shows "mixed_seg x lo mid xs \<star>\<^sub>p mixed_seg x mid hi ys |--
    mixed_full (x+lo*sizeA) (hi-lo) (xs@ys)"
  by (rule derivable1_trans[OF mixed_seg_merge_to_mixed_seg[OF assms]
        mixed_seg_to_mixed_full])

lemma full_merge_to_full:
  assumes bounds: "0 \<le> n" "n \<le> m"
  shows "full x n xs \<star>\<^sub>p full (x+n*sizeA) (m-n) ys |--
    full x m (xs@ys)"
proof -
  have left: "full x n xs |-- seg x 0 n xs" by (rule full_to_seg)
  have shifted: "full (x+n*sizeA) (m-n) ys |--
      seg (x+n*sizeA) 0 (m-n) ys"
    by (rule full_to_seg)
  have shift_back:
    "seg (x+n*sizeA) 0 (m-n) ys |-- seg x n m ys"
  proof -
    have backward_shift:
      "seg (x+n*sizeA) 0 (m-n) ys |--
        seg x (n+0) (n+(m-n)) ys"
      using seg_shift[of x n 0 "m-n" ys]
      unfolding logic_equiv_def by blast
    from backward_shift show ?thesis using bounds by (simp; linarith)
  qed
  have right: "full (x+n*sizeA) (m-n) ys |-- seg x n m ys"
    by (rule derivable1_trans[OF shifted shift_back])
  have exposed:
    "full x n xs \<star>\<^sub>p full (x+n*sizeA) (m-n) ys |--
      seg x 0 n xs \<star>\<^sub>p seg x n m ys"
    by (rule derivable1_sepcon_mono[OF left right])
  show ?thesis
    using derivable1_trans[OF exposed
      seg_merge_to_full[of 0 n m x xs ys]] bounds by simp
qed

lemma mixed_full_merge_to_mixed_full:
  assumes bounds: "0 \<le> n" "n \<le> m"
  shows "mixed_full x n xs \<star>\<^sub>p mixed_full (x+n*sizeA) (m-n) ys |--
    mixed_full x m (xs@ys)"
proof -
  have left: "mixed_full x n xs |-- mixed_seg x 0 n xs"
    by (rule mixed_full_to_mixed_seg)
  have shifted: "mixed_full (x+n*sizeA) (m-n) ys |--
      mixed_seg (x+n*sizeA) 0 (m-n) ys"
    by (rule mixed_full_to_mixed_seg)
  have shift_back:
    "mixed_seg (x+n*sizeA) 0 (m-n) ys |-- mixed_seg x n m ys"
  proof -
    have backward_shift:
      "mixed_seg (x+n*sizeA) 0 (m-n) ys |--
        mixed_seg x (n+0) (n+(m-n)) ys"
      using mixed_seg_shift[of x n 0 "m-n" ys]
      unfolding logic_equiv_def by blast
    from backward_shift show ?thesis using bounds by (simp; linarith)
  qed
  have right:
    "mixed_full (x+n*sizeA) (m-n) ys |-- mixed_seg x n m ys"
    by (rule derivable1_trans[OF shifted shift_back])
  have exposed:
    "mixed_full x n xs \<star>\<^sub>p mixed_full (x+n*sizeA) (m-n) ys |--
      mixed_seg x 0 n xs \<star>\<^sub>p mixed_seg x n m ys"
    by (rule derivable1_sepcon_mono[OF left right])
  show ?thesis
    using derivable1_trans[OF exposed
      mixed_seg_merge_to_mixed_full[of 0 n m x xs ys]] bounds by simp
qed

lemma undef_seg_merge_to_undef_full:
  assumes "lo \<le> mid" "mid \<le> hi"
  shows "undef_seg x lo mid \<star>\<^sub>p undef_seg x mid hi |--
    undef_full (x+lo*sizeA) (hi-lo)"
  by (rule derivable1_trans[OF undef_seg_merge_to_undef_seg[OF assms]
        undef_seg_to_undef_full])

lemma undef_full_merge_to_undef_full:
  assumes bounds: "0 \<le> n" "n \<le> m"
  shows "undef_full x n \<star>\<^sub>p undef_full (x+n*sizeA) (m-n) |--
    undef_full x m"
proof -
  have left: "undef_full x n |-- undef_seg x 0 n"
    by (rule undef_full_to_undef_seg)
  have shifted: "undef_full (x+n*sizeA) (m-n) |--
      undef_seg (x+n*sizeA) 0 (m-n)"
    by (rule undef_full_to_undef_seg)
  have shift_back:
    "undef_seg (x+n*sizeA) 0 (m-n) |-- undef_seg x n m"
  proof -
    have backward_shift:
      "undef_seg (x+n*sizeA) 0 (m-n) |--
        undef_seg x (n+0) (n+(m-n))"
      using undef_seg_shift[of x n 0 "m-n"]
      unfolding logic_equiv_def by blast
    from backward_shift show ?thesis using bounds by (simp; linarith)
  qed
  have right: "undef_full (x+n*sizeA) (m-n) |-- undef_seg x n m"
    by (rule derivable1_trans[OF shifted shift_back])
  have exposed:
    "undef_full x n \<star>\<^sub>p undef_full (x+n*sizeA) (m-n) |--
      undef_seg x 0 n \<star>\<^sub>p undef_seg x n m"
    by (rule derivable1_sepcon_mono[OF left right])
  have merged: "undef_seg x 0 n \<star>\<^sub>p undef_seg x n m |--
      undef_seg x 0 m"
    by (rule undef_seg_merge_to_undef_seg[OF bounds])
  show ?thesis
    using derivable1_trans[OF exposed derivable1_trans[OF merged
      undef_seg_to_undef_full[of x 0 m]]] by simp
qed

lemma seg_shape_merge_to_full_shape:
  assumes "lo \<le> mid" "mid \<le> hi"
  shows "seg_shape x lo mid \<star>\<^sub>p seg_shape x mid hi |--
    full_shape (x+lo*sizeA) (hi-lo)"
  by (rule derivable1_trans[OF seg_shape_merge_to_seg_shape[OF assms]
        seg_shape_to_full_shape])

lemma full_shape_merge_to_full_shape:
  assumes bounds: "0 \<le> n" "n \<le> m"
  shows "full_shape x n \<star>\<^sub>p full_shape (x+n*sizeA) (m-n) |--
    full_shape x m"
proof -
  have left: "full_shape x n |-- seg_shape x 0 n"
    by (rule full_shape_to_seg_shape)
  have shifted: "full_shape (x+n*sizeA) (m-n) |--
      seg_shape (x+n*sizeA) 0 (m-n)"
    by (rule full_shape_to_seg_shape)
  have shift_back:
    "seg_shape (x+n*sizeA) 0 (m-n) |-- seg_shape x n m"
  proof -
    have backward_shift:
      "seg_shape (x+n*sizeA) 0 (m-n) |--
        seg_shape x (n+0) (n+(m-n))"
      using seg_shape_shift[of x n 0 "m-n"]
      unfolding logic_equiv_def by blast
    from backward_shift show ?thesis using bounds by (simp; linarith)
  qed
  have right: "full_shape (x+n*sizeA) (m-n) |-- seg_shape x n m"
    by (rule derivable1_trans[OF shifted shift_back])
  have exposed:
    "full_shape x n \<star>\<^sub>p full_shape (x+n*sizeA) (m-n) |--
      seg_shape x 0 n \<star>\<^sub>p seg_shape x n m"
    by (rule derivable1_sepcon_mono[OF left right])
  have merged: "seg_shape x 0 n \<star>\<^sub>p seg_shape x n m |--
      seg_shape x 0 m"
    by (rule seg_shape_merge_to_seg_shape[OF bounds])
  show ?thesis
    using derivable1_trans[OF exposed derivable1_trans[OF merged
      seg_shape_to_full_shape[of x 0 m]]] by simp
qed

lemma seg_shape_to_undef_seg:
  "seg_shape x lo hi |-- undef_seg x lo hi"
proof -
  have head:
    "\<And>x lo. exp (\<lambda>a. storeA x lo a) |-- undefstoreA x lo"
    using store_to_undefstore
    unfolding derivable1_def exp_def by blast
  have core:
    "store_undef_array_rec
        (\<lambda>p i. exp (\<lambda>a. storeA p i a)) x lo hi n |--
      store_undef_array_rec undefstoreA x lo hi n" for n lo
  proof (induction n arbitrary: lo)
    case 0
    show ?case by (simp add: derivable1_refl)
  next
    case (Suc n)
    show ?case
      by (simp only: store_undef_array_rec.simps;
          rule derivable1_sepcon_mono[OF head Suc.IH])
  qed
  show ?thesis
    unfolding seg_shape_def undef_seg_def by (rule core)
qed

lemma full_shape_to_undef_full:
  "full_shape x n |-- undef_full x n"
  using derivable1_trans[OF full_shape_to_seg_shape[of x n]
    derivable1_trans[OF seg_shape_to_undef_seg[of x 0 n]
      undef_seg_to_undef_full[of x 0 n]]] by simp

lemma store_undef_array_rec_to_align:
  "store_undef_array_rec undefstoreA x lo hi n |--
   store_align_n (int n * sizeA)"
proof (induction n arbitrary: lo)
  case 0
  have erase:
    "store_undef_array_rec undefstoreA x lo hi 0 |-- emp"
    by (simp only: store_undef_array_rec.simps;
        rule derivable1_andp_elim2)
  have interval: "interval_list 0 0 addr_max_unsigned []"
    by (rule ListLib.interval_list_nil)
  have empty: "emp |-- store_align_n 0"
    using store_align_list_to_store_align_n[OF interval]
    by (simp add: Zlength_def)
  show ?case using derivable1_trans[OF erase empty] by simp
next
  case (Suc n)
  have combined:
    "undefstoreA x lo \<star>\<^sub>p
       store_undef_array_rec undefstoreA x (lo+1) hi n |--
     store_align_n sizeA \<star>\<^sub>p store_align_n (int n * sizeA)"
    by (rule derivable1_sepcon_mono[OF undefstore_to_align Suc.IH])
  have merged:
    "store_align_n sizeA \<star>\<^sub>p store_align_n (int n * sizeA) |--
     store_align_n (sizeA + int n * sizeA)"
    by (rule store_align_merge)
  have result:
    "undefstoreA x lo \<star>\<^sub>p
       store_undef_array_rec undefstoreA x (lo+1) hi n |--
     store_align_n (sizeA + int n * sizeA)"
    by (rule derivable1_trans[OF combined merged])
  show ?case using result by (simp add: algebra_simps)
qed

lemma undef_seg_to_align:
  "undef_seg x lo hi |-- store_align_n ((hi-lo) * sizeA)"
proof (cases "lo \<le> hi")
  case True
  have count: "int (nat (hi-lo)) = hi-lo" using True by simp
  have core:
    "store_undef_array_rec undefstoreA x lo hi (nat (hi-lo)) |--
     store_align_n (int (nat (hi-lo)) * sizeA)"
    by (rule store_undef_array_rec_to_align)
  show ?thesis unfolding undef_seg_def using core count by simp
next
  case False
  then have count: "nat (hi-lo) = 0" by simp
  show ?thesis
    unfolding undef_seg_def count store_undef_array_rec.simps
      derivable1_def andp_def coq_prop_def
    using False by simp
qed

lemma seg_to_align:
  "seg x lo hi xs |-- store_align_n ((hi-lo) * sizeA)"
  by (rule derivable1_trans[OF seg_to_undef_seg undef_seg_to_align])

lemma mixed_seg_to_align:
  "mixed_seg x lo hi xs |-- store_align_n ((hi-lo) * sizeA)"
  by (rule derivable1_trans[OF mixed_seg_to_undef_seg undef_seg_to_align])

lemma seg_shape_to_align:
  "seg_shape x lo hi |-- store_align_n ((hi-lo) * sizeA)"
  by (rule derivable1_trans[OF seg_shape_to_undef_seg undef_seg_to_align])

lemma full_to_align:
  "full x n xs |-- store_align_n (n * sizeA)"
  using derivable1_trans[OF full_to_seg seg_to_align[of x 0 n xs]]
  by simp

lemma mixed_full_to_align:
  "mixed_full x n xs |-- store_align_n (n * sizeA)"
  using derivable1_trans[OF mixed_full_to_mixed_seg
      mixed_seg_to_align[of x 0 n xs]]
  by simp

lemma undef_full_to_align:
  "undef_full x n |-- store_align_n (n * sizeA)"
  using derivable1_trans[OF undef_full_to_undef_seg
      undef_seg_to_align[of x 0 n]]
  by simp

lemma full_shape_to_align:
  "full_shape x n |-- store_align_n (n * sizeA)"
  using derivable1_trans[OF full_shape_to_seg_shape
      seg_shape_to_align[of x 0 n]]
  by simp

lemma undef_full_valid:
  "undef_full x n |-- \<lceil>0 \<le> n\<rceil>\<^sub>p"
proof (cases "0 \<le> n")
  case True
  then show ?thesis
    unfolding derivable1_def coq_prop_def by blast
next
  case False
  then have count: "nat n = 0" by simp
  show ?thesis
    unfolding undef_full_def store_undef_array_def count
    using False by (simp add: derivable1_def andp_def coq_prop_def emp_def)
qed

lemma full_shape_valid:
  "full_shape x n |-- \<lceil>0 \<le> n\<rceil>\<^sub>p"
proof (cases "0 \<le> n")
  case True
  then show ?thesis
    unfolding derivable1_def coq_prop_def by blast
next
  case False
  then have count: "nat n = 0" by simp
  show ?thesis
    unfolding full_shape_def store_undef_array_def count
    using False by (simp add: derivable1_def andp_def coq_prop_def emp_def)
qed

lemma array_predicate_length_range:
  assumes nonnegative: "P |-- \<lceil>0 \<le> q\<rceil>\<^sub>p"
    and aligned: "P |-- store_align_n (q * sizeA)"
  shows "P |-- \<lceil>0 \<le> q * sizeA \<and>
    q * sizeA \<le> addr_max_unsigned + 1\<rceil>\<^sub>p"
proof (unfold derivable1_def, intro allI impI)
  fix w
  assume source: "w \<in> P"
  have q_nonnegative: "0 \<le> q"
    using nonnegative source unfolding derivable1_def coq_prop_def by blast
  have upper_rule: "P |-- \<lceil>q * sizeA \<le> addr_max_unsigned + 1\<rceil>\<^sub>p"
    using derivable1_trans[OF aligned store_align_n_valid] by simp
  have upper: "q * sizeA \<le> addr_max_unsigned + 1"
    using upper_rule source unfolding derivable1_def coq_prop_def by blast
  have product_nonnegative: "0 \<le> q * sizeA"
  proof -
    have membership: "w \<in> store_align_n (q * sizeA)"
      using aligned source unfolding derivable1_def by blast
    obtain xs :: "int list" where count: "Zlength xs = q * sizeA"
      using membership
      unfolding store_align_n_def exp_def andp_def coq_prop_def
      by (fastforce split: if_splits)
    have "0 \<le> Zlength xs" by (simp add: Zlength_def)
    with count show ?thesis by linarith
  qed
  show "w \<in> \<lceil>0 \<le> q * sizeA \<and>
      q * sizeA \<le> addr_max_unsigned + 1\<rceil>\<^sub>p"
    using product_nonnegative upper
    unfolding coq_prop_def by simp
qed

lemma seg_length_range:
  "seg x lo hi xs |--
    \<lceil>0 \<le> (hi-lo) * sizeA \<and>
      (hi-lo) * sizeA \<le> addr_max_unsigned + 1\<rceil>\<^sub>p"
proof -
  have nonnegative: "seg x lo hi xs |-- \<lceil>0 \<le> hi-lo\<rceil>\<^sub>p"
    using seg_valid unfolding derivable1_def coq_prop_def by auto
  show ?thesis by (rule array_predicate_length_range
      [OF nonnegative seg_to_align])
qed

lemma mixed_seg_length_range:
  "mixed_seg x lo hi xs |--
    \<lceil>0 \<le> (hi-lo) * sizeA \<and>
      (hi-lo) * sizeA \<le> addr_max_unsigned + 1\<rceil>\<^sub>p"
proof -
  have nonnegative: "mixed_seg x lo hi xs |-- \<lceil>0 \<le> hi-lo\<rceil>\<^sub>p"
    using mixed_seg_valid unfolding derivable1_def coq_prop_def by auto
  show ?thesis by (rule array_predicate_length_range
      [OF nonnegative mixed_seg_to_align])
qed

lemma undef_seg_length_range:
  "undef_seg x lo hi |--
    \<lceil>0 \<le> (hi-lo) * sizeA \<and>
      (hi-lo) * sizeA \<le> addr_max_unsigned + 1\<rceil>\<^sub>p"
proof -
  have nonnegative: "undef_seg x lo hi |-- \<lceil>0 \<le> hi-lo\<rceil>\<^sub>p"
    using undef_seg_valid unfolding derivable1_def coq_prop_def by auto
  show ?thesis by (rule array_predicate_length_range
      [OF nonnegative undef_seg_to_align])
qed

lemma seg_shape_length_range:
  "seg_shape x lo hi |--
    \<lceil>0 \<le> (hi-lo) * sizeA \<and>
      (hi-lo) * sizeA \<le> addr_max_unsigned + 1\<rceil>\<^sub>p"
proof -
  have nonnegative: "seg_shape x lo hi |-- \<lceil>0 \<le> hi-lo\<rceil>\<^sub>p"
    using seg_shape_valid unfolding derivable1_def coq_prop_def by auto
  show ?thesis by (rule array_predicate_length_range
      [OF nonnegative seg_shape_to_align])
qed

lemma full_length_range:
  "full x n xs |--
    \<lceil>0 \<le> n * sizeA \<and> n * sizeA \<le> addr_max_unsigned + 1\<rceil>\<^sub>p"
proof -
  have nonnegative: "full x n xs |-- \<lceil>0 \<le> n\<rceil>\<^sub>p"
  proof (unfold derivable1_def, intro allI impI)
    fix w
    assume source: "w \<in> full x n xs"
    have "int (length xs) = n"
      using full_length source unfolding derivable1_def coq_prop_def by blast
    then show "w \<in> \<lceil>0 \<le> n\<rceil>\<^sub>p"
      unfolding coq_prop_def by simp
  qed
  show ?thesis by (rule array_predicate_length_range
      [OF nonnegative full_to_align])
qed

lemma mixed_full_length_range:
  "mixed_full x n xs |--
    \<lceil>0 \<le> n * sizeA \<and> n * sizeA \<le> addr_max_unsigned + 1\<rceil>\<^sub>p"
proof -
  have nonnegative: "mixed_full x n xs |-- \<lceil>0 \<le> n\<rceil>\<^sub>p"
  proof (unfold derivable1_def, intro allI impI)
    fix w
    assume source: "w \<in> mixed_full x n xs"
    have "int (length xs) = n"
      using mixed_full_length source unfolding derivable1_def coq_prop_def by blast
    then show "w \<in> \<lceil>0 \<le> n\<rceil>\<^sub>p"
      unfolding coq_prop_def by simp
  qed
  show ?thesis by (rule array_predicate_length_range
      [OF nonnegative mixed_full_to_align])
qed

lemma undef_full_length_range:
  "undef_full x n |--
    \<lceil>0 \<le> n * sizeA \<and> n * sizeA \<le> addr_max_unsigned + 1\<rceil>\<^sub>p"
  by (rule array_predicate_length_range
      [OF undef_full_valid undef_full_to_align])

lemma full_shape_length_range:
  "full_shape x n |--
    \<lceil>0 \<le> n * sizeA \<and> n * sizeA \<le> addr_max_unsigned + 1\<rceil>\<^sub>p"
  by (rule array_predicate_length_range
      [OF full_shape_valid full_shape_to_align])

end

definition repeat_Z :: "'a \<Rightarrow> int \<Rightarrow> 'a list" where
  "repeat_Z a n = replicate (nat n) a"

lemma repeat_Z_tail:
  assumes "0 \<le> n"
  shows "repeat_Z a (n+1) = repeat_Z a n @ [a]"
proof -
  have count: "nat (n+1) = Suc (nat n)" using assms by simp
  have append_tail: "replicate (Suc k) a = replicate k a @ [a]" for k
    by (induction k) simp_all
  show ?thesis unfolding repeat_Z_def count
    by (rule append_tail[of "nat n"])
qed

definition SingleSome :: "'a option list \<Rightarrow> int \<Rightarrow> 'a \<Rightarrow> bool" where
  "SingleSome xs n a \<longleftrightarrow>
    Znth n xs None = Some a \<and>
    (\<forall>m. 0 \<le> m \<and> m < Zlength xs \<longrightarrow> m \<noteq> n \<longrightarrow>
      Znth m xs None = None)"


end
