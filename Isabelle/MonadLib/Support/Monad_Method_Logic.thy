theory Monad_Method_Logic
  imports MonadLib.Monad
begin

lemma source_fact_case:
  assumes transfer: "A \<Longrightarrow> B" and original: A and main: "B \<Longrightarrow> PROP R"
  shows "PROP R"
  by (rule main[OF transfer[OF original]])

lemma source_guard_case:
  assumes transfer: "PROP Guard \<Longrightarrow> A \<Longrightarrow> B"
    and original: A and main: "B \<Longrightarrow> PROP R" and guard: "A \<Longrightarrow> PROP Guard"
  shows "PROP R"
proof -
  have condition: "PROP Guard" by (rule guard[OF original])
  have result: B by (rule transfer[OF condition original])
  show "PROP R" by (rule main[OF result])
qed

lemma source_assert_case:
  assumes transfer: "A \<Longrightarrow> B \<and> C" and original: A
    and main: "B \<Longrightarrow> C \<Longrightarrow> PROP R"
  shows "PROP R"
proof -
  have both: "B \<and> C" by (rule transfer[OF original])
  show "PROP R" by (rule main[OF conjunct1[OF both] conjunct2[OF both]])
qed

ML_file "Safe_Methods.ML"
end
