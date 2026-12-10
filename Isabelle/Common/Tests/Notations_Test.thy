theory Notations_Test
  imports SimpleC_Common.Notations
begin

unbundle option_monad_scope

lemma option_bind_success:
  "do { x \<leftarrow> Some a; Some x } = Some a"
  by simp

lemma option_bind_failure:
  "do { x \<leftarrow> (None :: 'a option); Some x } = None"
  by simp

lemma option_bind_pairs:
  "do { (x, y) \<leftarrow> Some (a, b); Some (x, y) } = Some (a, b)"
  "do { (x, y, z) \<leftarrow> Some (a, b, c); Some (x, y, z) } = Some (a, b, c)"
  "do { (x, y, z, w) \<leftarrow> Some (a, b, c, d); Some (x, y, z, w) } =
    Some (a, b, c, d)"
  by simp_all

lemma option_check_behavior:
  "check True ; Some x = Some x"
  "check False ; Some x = None"
  by simp_all

end
