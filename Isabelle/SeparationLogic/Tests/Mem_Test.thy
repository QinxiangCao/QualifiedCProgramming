theory Mem_Test
  imports SimpleC_SL.Mem
begin

lemma update_read [simp]: "mem_byte_update m p v p = MValue v"
  by (simp add: mem_byte_update_def)

lemma update_other:
  "q \<noteq> p \<Longrightarrow> mem_byte_update m p v q = m q"
  by (simp add: mem_byte_update_def)

lemma unit_and_conflict:
  "mem_join m empty_mem m \<and> \<not> mem_join (single_Noninit_mem p) (single_Noninit_mem p) r"
  using incompatible_same_address by simp

end
