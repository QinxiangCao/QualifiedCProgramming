theory Array2LibCore
  imports "./ArrayLib"
begin

text \<open>Rocq mirror: SeparationLogic/Array2LibCore.v.\<close>

locale Array2LibCoreSig_Internal = ArrayLibSig_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv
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



locale Array2LibCoreSig = ArrayLibSig arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_n_bytes_to_Z endian_Z_to_n_bytes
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

sublocale retained?: Array2LibCoreSig_Internal
  arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit byte_vector_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes "(CEndian_Operations.merge_n_bytes endian_n_bytes_to_Z)" "(CEndian_Operations.merge_short endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int64 endian_n_bytes_to_Z)" CNotation.sizeof_struct_type CNotation.sizeof_union_type CNotation.sizeof_enum_type CNotation.sizeof_alias_type CNotation.eval_addr_expr CNotation.rvalue_expr_equiv CNotation.lvalue_expr_equiv
  by unfold_locales

end

context Array2LibCoreSig_Internal
begin

notation orp (infixr "||" 60)

lemma store_array_rec_to_undef_array_rec_with_length:
  assumes weaken: "\<And>x lo b. storeB x lo b |-- undefB x lo"
    and length: "int (length l) = hi - lo"
  shows "store_array_rec storeB x lo hi l |--
    store_undef_array_rec undefB x lo hi (nat (hi - lo))"
  using length
proof (induction l arbitrary: lo)
  case Nil
  then show ?case
    by (simp add: derivable1_def andp_def coq_prop_def)
next
  case (Cons b bs)
  have tail_length: "int (length bs) = hi - (lo + 1)"
    using Cons.prems by simp
  have count: "nat (hi - lo) = Suc (nat (hi - (lo + 1)))"
    using Cons.prems tail_length by simp
  show ?case
    unfolding store_array_rec.simps count store_undef_array_rec.simps
    by (rule derivable1_sepcon_mono[OF weaken Cons.IH[OF tail_length]])
qed

lemma store_array_rec_to_undef_array_rec:
  assumes weaken: "\<And>x lo b. storeB x lo b |-- undefB x lo"
  shows "store_array_rec storeB x lo hi l |--
    store_undef_array_rec undefB x lo hi (nat (hi - lo))"
proof (unfold derivable1_def, intro allI impI)
  fix w
  assume source: "w \<in> store_array_rec storeB x lo hi l"
  have length: "int (length l) = hi - lo"
    by (rule derivable_coq_propD
        [OF store_array_rec_length[of storeB x lo hi l] source])
  have implication:
      "\<forall>w. w \<in> store_array_rec storeB x lo hi l \<longrightarrow>
        w \<in> store_undef_array_rec undefB x lo hi (nat (hi-lo))"
    using store_array_rec_to_undef_array_rec_with_length
      [OF weaken length] unfolding derivable1_def .
  show "w \<in> store_undef_array_rec undefB x lo hi (nat (hi-lo))"
    by (rule implication[rule_format, OF source])
qed

lemma store_array_to_undef_array:
  assumes weaken: "\<And>x lo b. storeB x lo b |-- undefB x lo"
  shows "store_array storeB x n l |-- store_undef_array undefB x n"
proof -
  have rec:
    "store_array_rec storeB x 0 n l |--
      store_undef_array_rec undefB x 0 n (nat (n - 0))"
    by (rule store_array_rec_to_undef_array_rec, rule weaken)
  show ?thesis
    unfolding store_array_def store_undef_array_def
    using rec by simp
qed

lemma store_undef_array_rec_split_to_missing_i_aux:
  assumes length: "len = nat (hi-lo)" and range: "lo \<le> i" "i < hi"
  shows "store_undef_array_rec undefB x lo hi len |--
    undefB x i \<star>\<^sub>p
      store_undef_array_missing_i_rec undefB x i lo hi len"
  using length range
proof (induction len arbitrary: lo)
  case 0
  then show ?case by simp
next
  case (Suc len)
  have tail_count: "len = nat (hi-(lo+1))"
    using Suc.prems by simp
  show ?case
  proof (cases "i=lo")
    case True
    have right_intro:
      "store_undef_array_rec undefB x (lo+1) hi len |--
       (\<lceil>i=lo\<rceil>\<^sub>p && store_undef_array_rec undefB x (lo+1) hi len) ||
       ((\<lceil>(i>lo)\<rceil>\<^sub>p) && ((undefB x lo) \<star>\<^sub>p (store_undef_array_missing_i_rec undefB x i (lo+1) hi len)))"
      unfolding derivable1_def coq_prop_def andp_def orp_def
      using True by blast
    have lifted_right_intro:
      "undefB x lo \<star>\<^sub>p store_undef_array_rec undefB x (lo+1) hi len |--
       undefB x lo \<star>\<^sub>p
         ((\<lceil>i=lo\<rceil>\<^sub>p && store_undef_array_rec undefB x (lo+1) hi len) ||
          ((\<lceil>(i>lo)\<rceil>\<^sub>p) && ((undefB x lo) \<star>\<^sub>p (store_undef_array_missing_i_rec undefB x i (lo+1) hi len))))"
      by (rule derivable1_sepcon_mono[OF derivable1_refl right_intro])
    have false_branch_reassociate:
      "\<lceil>i>lo\<rceil>\<^sub>p &&
          (undefB x lo \<star>\<^sub>p
            store_undef_array_missing_i_rec undefB x i (lo+1) hi len) |--
       (\<lceil>i>lo\<rceil>\<^sub>p && undefB x lo) \<star>\<^sub>p
          store_undef_array_missing_i_rec undefB x i (lo+1) hi len"
      using logic_equiv_coq_prop_andp_sepcon
      unfolding logic_equiv_def by blast
    have branches_reassociate:
      "(\<lceil>i=lo\<rceil>\<^sub>p && store_undef_array_rec undefB x (lo+1) hi len) ||
         (\<lceil>i>lo\<rceil>\<^sub>p &&
           undefB x lo \<star>\<^sub>p
             store_undef_array_missing_i_rec undefB x i (lo+1) hi len) |--
       (\<lceil>i=lo\<rceil>\<^sub>p && store_undef_array_rec undefB x (lo+1) hi len) ||
         ((\<lceil>i>lo\<rceil>\<^sub>p && undefB x lo) \<star>\<^sub>p
           store_undef_array_missing_i_rec undefB x i (lo+1) hi len)"
      by (rule derivable1_refl)
    have lifted_reassociation:
      "undefB x lo \<star>\<^sub>p
          ((\<lceil>i=lo\<rceil>\<^sub>p && store_undef_array_rec undefB x (lo+1) hi len) ||
           (\<lceil>i>lo\<rceil>\<^sub>p &&
             undefB x lo \<star>\<^sub>p
               store_undef_array_missing_i_rec undefB x i (lo+1) hi len)) |--
       undefB x lo \<star>\<^sub>p
          ((\<lceil>i=lo\<rceil>\<^sub>p && store_undef_array_rec undefB x (lo+1) hi len) ||
           ((\<lceil>i>lo\<rceil>\<^sub>p && undefB x lo) \<star>\<^sub>p
             store_undef_array_missing_i_rec undefB x i (lo+1) hi len))"
      by (rule derivable1_sepcon_mono[OF derivable1_refl branches_reassociate])
    show ?thesis
      using lifted_right_intro True
      by (simp only: store_undef_array_rec.simps
          store_undef_array_missing_i_rec.simps)
  next
    case False
    have greater: "i > lo" using Suc.prems False by linarith
    have split_tail:
      "store_undef_array_rec undefB x (lo+1) hi len |--
       undefB x i \<star>\<^sub>p
         store_undef_array_missing_i_rec undefB x i (lo+1) hi len"
      by (rule Suc.IH[OF tail_count]; use Suc.prems greater in linarith)
    have descend:
      "undefB x lo \<star>\<^sub>p store_undef_array_rec undefB x (lo+1) hi len |--
       undefB x lo \<star>\<^sub>p
         (undefB x i \<star>\<^sub>p
           store_undef_array_missing_i_rec undefB x i (lo+1) hi len)"
      by (rule derivable1_sepcon_mono[OF derivable1_refl split_tail])
    have swap:
      "undefB x lo \<star>\<^sub>p
         (undefB x i \<star>\<^sub>p
           store_undef_array_missing_i_rec undefB x i (lo+1) hi len) |--
       undefB x i \<star>\<^sub>p
         (undefB x lo \<star>\<^sub>p
           store_undef_array_missing_i_rec undefB x i (lo+1) hi len)"
      using logic_equiv_sepcon_swap unfolding logic_equiv_def by blast
    have missing_intro:
      "undefB x lo \<star>\<^sub>p
          store_undef_array_missing_i_rec undefB x i (lo+1) hi len |--
       (\<lceil>i=lo\<rceil>\<^sub>p && store_undef_array_rec undefB x (lo+1) hi len) ||
       ((\<lceil>(i>lo)\<rceil>\<^sub>p) && ((undefB x lo) \<star>\<^sub>p (store_undef_array_missing_i_rec undefB x i (lo+1) hi len)))"
      unfolding derivable1_def coq_prop_def andp_def orp_def
      using greater by blast
    show ?thesis
      unfolding store_undef_array_rec.simps
        store_undef_array_missing_i_rec.simps
      by (rule derivable1_trans[OF descend],
          rule derivable1_trans[OF swap],
          rule derivable1_sepcon_mono[OF derivable1_refl missing_intro])
  qed
qed

lemma store_undef_array_rec_split_to_missing_i:
  assumes "lo \<le> i" "i < hi"
  shows "store_undef_array_rec undefB x lo hi (nat (hi-lo)) |--
    undefB x i \<star>\<^sub>p
      store_undef_array_missing_i_rec undefB x i lo hi (nat (hi-lo))"
  by (rule store_undef_array_rec_split_to_missing_i_aux[OF refl assms])

lemma store_undef_array_split_to_missing_i:
  assumes "0 \<le> i" "i < n"
  shows "store_undef_array undefB x n |--
    undefB x i \<star>\<^sub>p
      store_undef_array_missing_i_rec undefB x i 0 n (nat n)"
  unfolding store_undef_array_def
  using store_undef_array_rec_split_to_missing_i[OF assms, of undefB x]
  by simp

lemma store_array_rec_split_to_missing_i_aux:
  assumes "lo \<le> i" "i < hi"
  shows "store_array_rec storeB x lo hi xs |--
    storeB x i (Znth (i-lo) xs d) \<star>\<^sub>p
      store_array_missing_i_rec storeB x i lo hi xs"
  using assms
proof (induction xs arbitrary: lo)
  case Nil
  then show ?case
    by (simp add: derivable1_def andp_def coq_prop_def)
next
  case (Cons a xs)
  show ?case
  proof (cases "i=lo")
    case True
    have missing_intro:
      "store_array_rec storeB x (lo+1) hi xs |--
       (\<lceil>i=lo\<rceil>\<^sub>p && store_array_rec storeB x (lo+1) hi xs) ||
       ((\<lceil>(i>lo)\<rceil>\<^sub>p) && ((storeB x lo a) \<star>\<^sub>p (store_array_missing_i_rec storeB x i (lo+1) hi xs)))"
      unfolding derivable1_def coq_prop_def andp_def orp_def
      using True by blast
    have lifted_missing_intro:
      "storeB x lo a \<star>\<^sub>p store_array_rec storeB x (lo+1) hi xs |--
       storeB x lo a \<star>\<^sub>p
         ((\<lceil>i=lo\<rceil>\<^sub>p && store_array_rec storeB x (lo+1) hi xs) ||
          ((\<lceil>(i>lo)\<rceil>\<^sub>p) && ((storeB x lo a) \<star>\<^sub>p (store_array_missing_i_rec storeB x i (lo+1) hi xs))))"
      by (rule derivable1_sepcon_mono[OF derivable1_refl missing_intro])
    show ?thesis
      using lifted_missing_intro True
      by (simp add: Znth_def)
  next
    case False
    have greater: "i > lo" using Cons.prems False by linarith
    have tail:
      "store_array_rec storeB x (lo+1) hi xs |--
       storeB x i (Znth (i-(lo+1)) xs d) \<star>\<^sub>p
         store_array_missing_i_rec storeB x i (lo+1) hi xs"
      by (rule Cons.IH; use Cons.prems greater in linarith)
    have descend:
      "storeB x lo a \<star>\<^sub>p store_array_rec storeB x (lo+1) hi xs |--
       storeB x lo a \<star>\<^sub>p
         (storeB x i (Znth (i-(lo+1)) xs d) \<star>\<^sub>p
           store_array_missing_i_rec storeB x i (lo+1) hi xs)"
      by (rule derivable1_sepcon_mono[OF derivable1_refl tail])
    have swap:
      "storeB x lo a \<star>\<^sub>p
         (storeB x i (Znth (i-(lo+1)) xs d) \<star>\<^sub>p
           store_array_missing_i_rec storeB x i (lo+1) hi xs) |--
       storeB x i (Znth (i-(lo+1)) xs d) \<star>\<^sub>p
         (storeB x lo a \<star>\<^sub>p
           store_array_missing_i_rec storeB x i (lo+1) hi xs)"
      using logic_equiv_sepcon_swap unfolding logic_equiv_def by blast
    have missing_intro:
      "storeB x lo a \<star>\<^sub>p
          store_array_missing_i_rec storeB x i (lo+1) hi xs |--
       (\<lceil>i=lo\<rceil>\<^sub>p && store_array_rec storeB x (lo+1) hi xs) ||
       ((\<lceil>(i>lo)\<rceil>\<^sub>p) && ((storeB x lo a) \<star>\<^sub>p (store_array_missing_i_rec storeB x i (lo+1) hi xs)))"
      unfolding derivable1_def coq_prop_def andp_def orp_def
      using greater by blast
    have index:
      "Znth (i-lo) (a#xs) d = Znth (i-(lo+1)) xs d"
    proof -
      have nonneg: "0 \<le> i-(lo+1)" using greater by linarith
      have left_nonneg: "0 \<le> i-lo" using greater by linarith
      have shift: "nat (i-lo) = Suc (nat (i-(lo+1)))"
        using nonneg by (subgoal_tac "i-lo = (i-(lo+1))+1"; simp; linarith)
      show ?thesis
      proof (cases "nat (i-(lo+1)) < length xs")
        case True
        have left_bound: "nat (i-lo) < length (a#xs)" using True shift by simp
        show ?thesis unfolding Znth_def
          using True left_bound nonneg left_nonneg shift by simp
      next
        case False
        have not_left_bound: "\<not> nat (i-lo) < length (a#xs)"
          using False shift by simp
        show ?thesis unfolding Znth_def
          using False not_left_bound nonneg left_nonneg by simp
      qed
    qed
    show ?thesis
      unfolding store_array_rec.simps store_array_missing_i_rec.simps index
      by (rule derivable1_trans[OF descend],
          rule derivable1_trans[OF swap],
          rule derivable1_sepcon_mono[OF derivable1_refl missing_intro])
  qed
qed

lemma store_array_split_to_missing_i_aux:
  assumes "0 \<le> i" "i < n"
  shows "store_array storeB x n xs |--
    storeB x i (Znth i xs d) \<star>\<^sub>p
      store_array_missing_i_rec storeB x i 0 n xs"
  unfolding store_array_def
  using store_array_rec_split_to_missing_i_aux[OF assms, of storeB x xs d]
  by simp

lemma store_array_missing_i_rec_merge_to_array_aux:
  assumes "lo \<le> i" "i < hi"
  shows "storeB x i a \<star>\<^sub>p
      store_array_missing_i_rec storeB x i lo hi xs |--
    store_array_rec storeB x lo hi (replace_Znth (i-lo) a xs)"
  using assms
proof (induction xs arbitrary: lo)
  case Nil
  then show ?case
    by (simp add: derivable1_def sepcon_def coq_prop_def)
next
  case (Cons b xs)
  show ?case
  proof (cases "i=lo")
    case True
    have missing_elim:
      "(((\<lceil>(i=lo)\<rceil>\<^sub>p) && (store_array_rec storeB x (lo+1) hi xs)) || ((\<lceil>(i>lo)\<rceil>\<^sub>p) && ((storeB x lo b) \<star>\<^sub>p (store_array_missing_i_rec storeB x i (lo+1) hi xs)))) |--
       store_array_rec storeB x (lo+1) hi xs"
      unfolding derivable1_def coq_prop_def andp_def orp_def
      using True by blast
    have index: "replace_Znth (i-lo) a (b#xs) = a#xs"
      using True by (simp add: replace_Znth_def replace_nth_def)
    note missing_elim_true = missing_elim[unfolded True]
    show ?thesis
      apply (subst index)
      unfolding True store_array_missing_i_rec.simps store_array_rec.simps
      by (rule derivable1_sepcon_mono[OF derivable1_refl missing_elim_true])
  next
    case False
    have greater: "i>lo" using Cons.prems False by linarith
    have missing_elim:
      "(((\<lceil>(i=lo)\<rceil>\<^sub>p) && (store_array_rec storeB x (lo+1) hi xs)) || ((\<lceil>(i>lo)\<rceil>\<^sub>p) && ((storeB x lo b) \<star>\<^sub>p (store_array_missing_i_rec storeB x i (lo+1) hi xs)))) |--
       ((storeB x lo b) \<star>\<^sub>p (store_array_missing_i_rec storeB x i (lo+1) hi xs))"
      unfolding derivable1_def coq_prop_def andp_def orp_def
      using False by blast
    have strip:
      "((storeB x i a) \<star>\<^sub>p (((\<lceil>(i=lo)\<rceil>\<^sub>p) && (store_array_rec storeB x (lo+1) hi xs)) || ((\<lceil>(i>lo)\<rceil>\<^sub>p) && ((storeB x lo b) \<star>\<^sub>p (store_array_missing_i_rec storeB x i (lo+1) hi xs))))) |--
       ((storeB x i a) \<star>\<^sub>p ((storeB x lo b) \<star>\<^sub>p (store_array_missing_i_rec storeB x i (lo+1) hi xs)))"
      by (rule derivable1_sepcon_mono[OF derivable1_refl missing_elim])
    have swap:
      "storeB x i a \<star>\<^sub>p
         (storeB x lo b \<star>\<^sub>p
           store_array_missing_i_rec storeB x i (lo+1) hi xs) |--
       storeB x lo b \<star>\<^sub>p
         (storeB x i a \<star>\<^sub>p
           store_array_missing_i_rec storeB x i (lo+1) hi xs)"
      using logic_equiv_sepcon_swap unfolding logic_equiv_def by blast
    have merge_tail:
      "storeB x i a \<star>\<^sub>p
          store_array_missing_i_rec storeB x i (lo+1) hi xs |--
       store_array_rec storeB x (lo+1) hi
         (replace_Znth (i-(lo+1)) a xs)"
      by (rule Cons.IH; use Cons.prems greater in linarith)
    have descend:
      "storeB x lo b \<star>\<^sub>p
         (storeB x i a \<star>\<^sub>p
           store_array_missing_i_rec storeB x i (lo+1) hi xs) |--
       storeB x lo b \<star>\<^sub>p
         store_array_rec storeB x (lo+1) hi
           (replace_Znth (i-(lo+1)) a xs)"
      by (rule derivable1_sepcon_mono[OF derivable1_refl merge_tail])
    have index:
      "replace_Znth (i-lo) a (b#xs) =
        b # replace_Znth (i-(lo+1)) a xs"
    proof -
      have nonneg: "0 \<le> i-(lo+1)" using greater by linarith
      have shift: "nat (i-lo) = Suc (nat (i-(lo+1)))"
        using nonneg by (subgoal_tac "i-lo = (i-(lo+1))+1"; simp; linarith)
      show ?thesis unfolding replace_Znth_def replace_nth_def shift by simp
    qed
    show ?thesis
      unfolding index store_array_missing_i_rec.simps store_array_rec.simps
      by (rule derivable1_trans[OF strip],
          rule derivable1_trans[OF swap descend])
  qed
qed

lemma store_array_missing_i_merge_to_array_aux:
  assumes "0 \<le> i" "i<n"
  shows "storeB x i a \<star>\<^sub>p
      store_array_missing_i_rec storeB x i 0 n xs |--
    store_array storeB x n (replace_Znth i a xs)"
  unfolding store_array_def
  using store_array_missing_i_rec_merge_to_array_aux[OF assms, of storeB x a xs]
  by simp

end

locale Array2Lib_Operations_Internal = Element_Store_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeA storeA undefstoreA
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
begin

sublocale ElemArray: ArrayLib_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeA storeA undefstoreA
  by unfold_locales

end

locale Array2Lib_Operations = Element_Store_Operations arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_n_bytes_to_Z endian_Z_to_n_bytes sizeA storeA undefstoreA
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

sublocale retained?: Array2Lib_Operations_Internal
  arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit byte_vector_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes "(CEndian_Operations.merge_n_bytes endian_n_bytes_to_Z)" "(CEndian_Operations.merge_short endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int64 endian_n_bytes_to_Z)" sizeA storeA undefstoreA
  by unfold_locales

end



locale Array2Lib_Internal = Array2LibCoreSig_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv +
  ELEMENT_STORE_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv sizeA storeA undefstoreA +
  Array2Lib_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeA storeA undefstoreA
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

sublocale ElemArray: ArrayLib_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv sizeA storeA undefstoreA
  by unfold_locales

end

locale Array2Lib = Array2LibCoreSig arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_n_bytes_to_Z endian_Z_to_n_bytes +
  ELEMENT_STORE arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_n_bytes_to_Z endian_Z_to_n_bytes sizeA storeA undefstoreA +
  Array2Lib_Operations arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_n_bytes_to_Z endian_Z_to_n_bytes sizeA storeA undefstoreA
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

sublocale retained?: Array2Lib_Internal
  arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit byte_vector_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes "(CEndian_Operations.merge_n_bytes endian_n_bytes_to_Z)" "(CEndian_Operations.merge_short endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int64 endian_n_bytes_to_Z)" CNotation.sizeof_struct_type CNotation.sizeof_union_type CNotation.sizeof_enum_type CNotation.sizeof_alias_type CNotation.eval_addr_expr CNotation.rvalue_expr_equiv CNotation.lvalue_expr_equiv sizeA storeA undefstoreA
  by unfold_locales

end



context Array2Lib_Operations_Internal
begin

definition row_addr :: "addr \<Rightarrow> int \<Rightarrow> int \<Rightarrow> addr" where
  "row_addr x m i = x + i*m*sizeA"

definition row_store :: "int \<Rightarrow> addr \<Rightarrow> int \<Rightarrow> 'a list \<Rightarrow> 'm Model_L" where
  "row_store m x i row = ElemArray.full (row_addr x m i) m row"

definition mixed_row_store ::
  "int \<Rightarrow> addr \<Rightarrow> int \<Rightarrow> 'a option list \<Rightarrow> 'm Model_L" where
  "mixed_row_store m x i row =
    ElemArray.mixed_full (row_addr x m i) m row"

definition undef_row_store :: "int \<Rightarrow> addr \<Rightarrow> int \<Rightarrow> 'm Model_L" where
  "undef_row_store m x i = ElemArray.undef_full (row_addr x m i) m"

definition full :: "addr \<Rightarrow> int \<Rightarrow> int \<Rightarrow> 'a list list \<Rightarrow> 'm Model_L" where
  "full x n m rows = store_array (row_store m) x n rows"

definition missing_i ::
  "addr \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> 'a list list \<Rightarrow> 'm Model_L" where
  "missing_i x i lo hi m rows =
    store_array_missing_i_rec (row_store m) x i lo hi rows"

definition mixed_full ::
  "addr \<Rightarrow> int \<Rightarrow> int \<Rightarrow> 'a option list list \<Rightarrow> 'm Model_L" where
  "mixed_full x n m rows = store_array (mixed_row_store m) x n rows"

definition mixed_missing_i ::
  "addr \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow>
    'a option list list \<Rightarrow> 'm Model_L" where
  "mixed_missing_i x i lo hi m rows =
    store_array_missing_i_rec (mixed_row_store m) x i lo hi rows"

definition undef_full :: "addr \<Rightarrow> int \<Rightarrow> int \<Rightarrow> 'm Model_L" where
  "undef_full x n m = store_undef_array (undef_row_store m) x n"

definition undef_missing_i ::
  "addr \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> 'm Model_L" where
  "undef_missing_i x i lo hi m =
    store_undef_array_missing_i_rec (undef_row_store m) x i lo hi (nat (hi-lo))"

end

context Array2Lib_Internal
begin

notation orp (infixr "||" 60)

lemma full_Zlength:
  "full x n m rows |-- \<lceil>Zlength rows=n\<rceil>\<^sub>p"
  unfolding full_def by (rule store_array_Zlength)

lemma mixed_full_Zlength:
  "mixed_full x n m rows |-- \<lceil>Zlength rows=n\<rceil>\<^sub>p"
  unfolding mixed_full_def by (rule store_array_Zlength)

lemma missing_i_Zlength:
  "missing_i x i lo hi m rows |-- \<lceil>Zlength rows=hi-lo\<rceil>\<^sub>p"
  unfolding missing_i_def by (rule store_array_missing_i_rec_Zlength)

lemma mixed_missing_i_Zlength:
  "mixed_missing_i x i lo hi m rows |-- \<lceil>Zlength rows=hi-lo\<rceil>\<^sub>p"
  unfolding mixed_missing_i_def by (rule store_array_missing_i_rec_Zlength)

lemma full_valid: "full x n m rows |-- \<lceil>0 \<le> n\<rceil>\<^sub>p"
  unfolding full_def by (rule store_array_valid)

lemma mixed_full_valid: "mixed_full x n m rows |-- \<lceil>0 \<le> n\<rceil>\<^sub>p"
  unfolding mixed_full_def by (rule store_array_valid)

lemma row_store_to_undef_row_store:
  "row_store m x i row |-- undef_row_store m x i"
  unfolding row_store_def undef_row_store_def
  by (rule ElemArray.full_to_undef_full)

lemma mixed_row_store_to_undef_row_store:
  "mixed_row_store m x i row |-- undef_row_store m x i"
  unfolding mixed_row_store_def undef_row_store_def
  by (rule ElemArray.mixed_full_to_undef_full)

lemma full_split_to_missing_i:
  assumes "0 \<le> i" "i<n"
  shows "full x n m rows |--
    ElemArray.full (row_addr x m i) m (Znth i rows []) \<star>\<^sub>p
      missing_i x i 0 n m rows"
  unfolding full_def row_store_def missing_i_def
  by (rule store_array_split_to_missing_i_aux[OF assms])

lemma missing_i_merge_to_full:
  assumes "0 \<le> i" "i<n"
  shows "ElemArray.full (row_addr x m i) m row \<star>\<^sub>p
      missing_i x i 0 n m rows |--
    full x n m (replace_Znth i row rows)"
  unfolding full_def row_store_def missing_i_def
  by (rule store_array_missing_i_merge_to_array_aux[OF assms])

lemma mixed_full_split_to_mixed_missing_i:
  assumes "0 \<le> i" "i<n"
  shows "mixed_full x n m rows |--
    ElemArray.mixed_full (row_addr x m i) m (Znth i rows []) \<star>\<^sub>p
      mixed_missing_i x i 0 n m rows"
  unfolding mixed_full_def mixed_row_store_def mixed_missing_i_def
  by (rule store_array_split_to_missing_i_aux[OF assms])

lemma mixed_missing_i_merge_to_mixed_full:
  assumes "0 \<le> i" "i<n"
  shows "ElemArray.mixed_full (row_addr x m i) m row \<star>\<^sub>p
      mixed_missing_i x i 0 n m rows |--
    mixed_full x n m (replace_Znth i row rows)"
  unfolding mixed_full_def mixed_row_store_def mixed_missing_i_def
  by (rule store_array_missing_i_merge_to_array_aux[OF assms])

lemma undef_full_split_to_undef_missing_i:
  assumes "0 \<le> i" "i < n"
  shows "undef_full x n m |--
    ElemArray.undef_full (row_addr x m i) m \<star>\<^sub>p
      undef_missing_i x i 0 n m"
  unfolding undef_full_def undef_row_store_def undef_missing_i_def
  using store_undef_array_split_to_missing_i
    [OF assms, of "undef_row_store m" x, unfolded undef_row_store_def]
  by simp

lemma full_to_undef_full: "full x n m rows |-- undef_full x n m"
  unfolding full_def undef_full_def
  by (rule store_array_to_undef_array,
      rule row_store_to_undef_row_store)

lemma mixed_full_to_undef_full:
  "mixed_full x n m rows |-- undef_full x n m"
  unfolding mixed_full_def undef_full_def
  by (rule store_array_to_undef_array,
      rule mixed_row_store_to_undef_row_store)

lemma undef_full_valid: "undef_full x n m |-- \<lceil>0 \<le> n\<rceil>\<^sub>p"
proof (unfold undef_full_def store_undef_array_def derivable1_def coq_prop_def,
    intro allI impI)
  fix w
  assume source:
    "w \<in> store_undef_array_rec (undef_row_store m) x 0 n (nat n)"
  show "w \<in> {w. 0 \<le> n}"
  proof (cases "0 \<le> n")
    case True
    then show ?thesis by simp
  next
    case False
    have nat_zero: "nat n=0" using False by simp
    have neq: "0 \<noteq> n" using False by linarith
    have contradiction: False
      using source neq
      unfolding nat_zero store_undef_array_rec.simps andp_def coq_prop_def
      by simp
    then show ?thesis by (rule FalseE)
  qed
qed

end

end
