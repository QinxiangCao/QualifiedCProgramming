theory Mutation_Guards_Test
  imports SimpleC_SL.StoreAux SimpleC_SL.ConAssertion
begin

lemma noninit_update_preserves_old_outside:
  "q \<noteq> p \<Longrightarrow> mem_noninit_update m p q = m q"
  by (simp add: mem_noninit_update_def)

lemma noninit_update_does_not_clear_owned_outside:
  assumes "q \<noteq> p" "m q = MValue v"
  shows "mem_noninit_update m p q = MValue v \<and>
    mem_noninit_update m p q \<noteq> Noperm"
  using assms by (simp add: mem_noninit_update_def)

lemma mem_incl_is_pointwise:
  "mem_incl a b \<longleftrightarrow> (\<forall>p. a p \<noteq> Noperm \<longrightarrow> b p = a p)"
  by (simp add: mem_incl_def)

lemma big_endian_byte_order:
  "BigEndian.merge_int 1 2 3 4 0x01020304"
  by (simp add: BigEndian.merge_int_def)

lemma vector_guard_is_not_erased:
  "BigEndian.merge_n_bytes 2 [1,2] 258 \<and>
   \<not> BigEndian.merge_n_bytes 3 [1,2] 258"
proof
  show "BigEndian.merge_n_bytes 2 [1,2] 258"
    using BigEndian.merge_short_equiv_merge_n_bytes[of 1 2 258]
    by (simp add: BigEndian.merge_short_def)
  show "\<not> BigEndian.merge_n_bytes 3 [1,2] 258"
    by (simp add: BigEndian.merge_n_bytes_def vector_wf_def)
qed

lemma signed_unsigned_are_distinct:
  "signed_last_nbits 255 8 = -1 \<and> unsigned_last_nbits 255 8 = 255"
  by (simp add: signed_last_nbits_def unsigned_last_nbits_def pow2_def zpow_def)

context DerivedPredSig_Internal
begin

lemma poly_store_keeps_type_tag:
  "poly_store FET_bool p v = store_bool p v \<and>
   poly_store FET_char p v = store_char p v \<and>
   poly_store FET_int p v = store_int p v"
  by (simp add: poly_store_def)

lemma bool_guard_cannot_be_erased_or_widened:
  "store_bool p 0 =
      \<lceil>isvalidptr_char addr_max_unsigned p\<rceil>\<^sub>p && store_byte p 0 \<and>
   store_bool p 1 =
      \<lceil>isvalidptr_char addr_max_unsigned p\<rceil>\<^sub>p && store_byte p 1 \<and>
   store_bool p 2 |-- \<lceil>False\<rceil>\<^sub>p"
  unfolding store_bool_def derivable1_def andp_def coq_prop_def by auto

lemma bool_alignment_remains_one_byte:
  "store_bool p v |-- store_align_n 1"
  by (rule store_bool_align)

end

definition token_transition :: "(nat \<times> bool set) \<Rightarrow> (nat \<times> bool set) \<Rightarrow> bool" where
  "token_transition a b \<longleftrightarrow> a = b"

interpretation typed_sts: sts token_transition "\<lambda>_ :: nat. {True}" .

lemma sts_preserves_separate_token_and_state_types:
  "typed_sts.valid_Lstate
    (\<lparr>s_mem = empty_mem, s_STS = {0::nat}, s_token = {False::bool}\<rparr>)"
  by (simp add: typed_sts.valid_Lstate_def)

end
