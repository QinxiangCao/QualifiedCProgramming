theory P018_1146B_hate_a_lib
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "SpecHelpers"
begin

definition GeneratesHatedAString :: "int list \<Rightarrow> int list \<Rightarrow> bool" where
  "GeneratesHatedAString source given \<longleftrightarrow>
    given = source @ filter (\<lambda>c. c \<noteq> 97) source"

definition Pre :: "int list \<Rightarrow> bool" where
  "Pre given \<longleftrightarrow> 1 \<le> Zlength given \<and> Zlength given \<le> 100000 \<and>
    list_all (\<lambda>c. 97 \<le> c \<and> c \<le> 122) given"

definition Spec :: "int list \<Rightarrow> int list option \<Rightarrow> bool" where
  "Spec given out \<longleftrightarrow>
    (\<exists>source. out = Some source \<and> GeneratesHatedAString source given) \<or>
    (out = None \<and> (\<forall>source. \<not> GeneratesHatedAString source given))"

definition FilteredPrefix :: "int list \<Rightarrow> int \<Rightarrow> int list \<Rightarrow> bool" where
  "FilteredPrefix given i filtered \<longleftrightarrow>
    filtered = filter (\<lambda>c. c \<noteq> 97) (sublist 0 i given)"

definition NoAInterval :: "int list \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "NoAInterval given lo hi \<longleftrightarrow>
    (\<forall>j. lo \<le> j \<and> j < hi \<longrightarrow> Znth j given 0 \<noteq> 97)"

definition MatchedSuffixPrefix :: "int list \<Rightarrow> int list \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "MatchedSuffixPrefix filtered given prefix matched \<longleftrightarrow>
    (\<forall>j. 0 \<le> j \<and> j < matched \<longrightarrow>
      Znth j filtered 0 = Znth (prefix + j) given 0)"

lemma filtered_prefix_step_non_a__filter_update:
  assumes "0 \<le> i \<and> i < Zlength given" "Znth i given 0 \<noteq> 97"
    "FilteredPrefix given i filtered"
  shows "FilteredPrefix given (i+1) (filtered @ [Znth i given 0])"
proof -
  have split: "sublist 0 (i+1) given = sublist 0 i given @ sublist i (i+1) given"
    by (rule sublist_split) (use assms in \<open>linarith+\<close>)
  show ?thesis using assms sublist_single[of i given 0]
    by (simp add: FilteredPrefix_def split)
qed

lemma filtered_prefix_step_a__filter_update:
  assumes "0 \<le> i \<and> i < Zlength given" "Znth i given 0 = 97"
    "FilteredPrefix given i filtered"
  shows "FilteredPrefix given (i+1) filtered"
proof -
  have split: "sublist 0 (i+1) given = sublist 0 i given @ sublist i (i+1) given"
    by (rule sublist_split) (use assms in \<open>linarith+\<close>)
  show ?thesis using assms sublist_single[of i given 0]
    by (simp add: FilteredPrefix_def split)
qed

lemma nonnegative_land_one_zero_div2__parity_setup:
  fixes k :: int
  assumes "0 \<le> k" "qcp_land k 1 = 0"
  shows "0 \<le> zquot k 2 \<and> k = 2 * zquot k 2 \<and> zquot k 2 \<le> k"
proof -
  have quot: "zquot k 2 = k div 2"
    using Zbits.Zquot_Zdiv[of 2 k] assms(1) by simp
  have mask: "qcp_land k 1 = k mod 2"
    by (simp add: and_one_eq)
  have rem: "k mod 2 = 0" using assms mask by simp
  have decomp: "k = 2 * (k div 2)" using rem by presburger
  have nonneg: "0 \<le> k div 2" using assms(1) by simp
  show ?thesis using quot decomp nonneg by linarith
qed

lemma generates_filter_twice__result_spec:
  assumes "GeneratesHatedAString source given"
  shows "filter (\<lambda>c. c \<noteq> 97) given =
      filter (\<lambda>c. c \<noteq> 97) source @ filter (\<lambda>c. c \<noteq> 97) source \<and>
    Zlength (filter (\<lambda>c. c \<noteq> 97) given) =
      2 * Zlength (filter (\<lambda>c. c \<noteq> 97) source)"
  using assms unfolding GeneratesHatedAString_def by (simp add: filter_filter)

lemma filter_contains_no_a__result_spec:
  fixes l :: "int list"
  assumes "0 \<le> j \<and> j < Zlength (filter (\<lambda>c. c \<noteq> 97) l)"
  shows "Znth j (filter (\<lambda>c. c \<noteq> 97) l) 0 \<noteq> 97"
proof -
  have nonneg: "0 \<le> j" using assms by simp
  have bound: "nat j < length (filter (\<lambda>c. c \<noteq> 97) l)"
    using assms nonneg by (simp add: nat_less_iff)
  have "filter (\<lambda>c. c \<noteq> 97) l ! nat j \<in> set (filter (\<lambda>c. c \<noteq> 97) l)"
    by (rule nth_mem[OF bound])
  then show ?thesis using bound by (simp add: Znth_def)
qed

lemma generates_prefix_suffix_shape__result_spec:
  assumes "GeneratesHatedAString source given"
  shows "let fs = filter (\<lambda>c. c \<noteq> 97) source in
    Zlength given = Zlength source + Zlength fs \<and>
    (\<forall>j. 0 \<le> j \<and> j < Zlength fs \<longrightarrow>
      Znth (Zlength source + j) given 0 = Znth j fs 0) \<and>
    (\<forall>j. 0 \<le> j \<and> j < Zlength fs \<longrightarrow>
      Znth j (filter (\<lambda>c. c \<noteq> 97) given) 0 = Znth j fs 0)"
  using assms unfolding GeneratesHatedAString_def
  by (auto simp: Let_def filter_filter app_Znth1 app_Znth2)

lemma filter_no_a_interval__result_spec:
  assumes "0 \<le> lo \<and> lo \<le> hi" "hi \<le> Zlength given" "NoAInterval given lo hi"
  shows "filter (\<lambda>c. c \<noteq> 97) (sublist lo hi given) = sublist lo hi given"
proof (rule filter_True, intro ballI)
  fix x assume "x \<in> set (sublist lo hi given)"
  then obtain m where m: "m < length (sublist lo hi given)" "sublist lo hi given ! m = x"
    by (auto simp: in_set_conv_nth)
  have len: "Zlength (sublist lo hi given) = hi-lo"
    by (rule Zlength_sublist) (use assms in auto)
  have range: "0 \<le> int m" "int m < hi-lo" using len m(1) by simp_all
  have read: "Znth (int m) (sublist lo hi given) 0 = x"
    using m by (simp add: Znth_def)
  have outside: "Znth (int m+lo) given 0 \<noteq> 97"
    using assms(3) range unfolding NoAInterval_def by (auto; linarith)
  have slice: "Znth (int m) (sublist lo hi given) 0 = Znth (int m+lo) given 0"
    by (rule Znth_sublist) (use assms range in auto)
  show "x \<noteq> 97" using read outside slice by simp
qed

lemma matched_result_shape__result_spec:
  assumes "n = Zlength given" "0 \<le> prefix \<and> prefix \<le> n" "0 \<le> suffix"
    "prefix = n-suffix" "Zlength filtered = 2*suffix"
    "FilteredPrefix given n filtered" "NoAInterval given prefix n"
    "MatchedSuffixPrefix filtered given prefix suffix"
  shows "given = sublist 0 prefix given @ filter (\<lambda>c. c \<noteq> 97) (sublist 0 prefix given)"
proof -
  let ?result = "sublist 0 prefix given"
  let ?tail = "sublist prefix n given"
  have split: "given = ?result @ ?tail"
    using sublist_split[of 0 prefix n given] assms(1,2) by (simp add: sublist_self)
  have tail_len: "Zlength ?tail = suffix"
    using Zlength_sublist[of prefix n given] assms(1-4) by simp
  have tail_filter: "filter (\<lambda>c. c \<noteq> 97) ?tail = ?tail"
    by (rule filter_no_a_interval__result_spec) (use assms in auto)
  have filtered_eq: "filtered = filter (\<lambda>c. c \<noteq> 97) given"
    using assms(1,6) by (simp add: FilteredPrefix_def sublist_self)
  have decomp: "filtered = filter (\<lambda>c. c \<noteq> 97) ?result @ ?tail"
    using filtered_eq split tail_filter by (metis filter_append)
  have flen: "Zlength (filter (\<lambda>c. c \<noteq> 97) ?result) = suffix"
    using assms(5) tail_len by (simp add: decomp)
  have eq: "filter (\<lambda>c. c \<noteq> 97) ?result = ?tail"
  proof (rule iffD2[OF list_eq_ext[where d=0]], intro conjI)
    show "Zlength (filter (\<lambda>c. c \<noteq> 97) ?result) = Zlength ?tail" using flen tail_len by simp
    show "\<forall>j. 0 \<le> j \<and> j < Zlength (filter (\<lambda>c. c \<noteq> 97) ?result) \<longrightarrow>
      Znth j (filter (\<lambda>c. c \<noteq> 97) ?result) 0 = Znth j ?tail 0"
    proof (intro allI impI)
      fix j assume r: "0 \<le> j \<and> j < Zlength (filter (\<lambda>c. c \<noteq> 97) ?result)"
      have match: "Znth j filtered 0 = Znth (prefix+j) given 0"
        using assms(8) r flen unfolding MatchedSuffixPrefix_def by auto
      have first: "Znth j filtered 0 = Znth j (filter (\<lambda>c. c \<noteq> 97) ?result) 0"
        unfolding decomp by (rule app_Znth1) (use r in auto)
      have last: "Znth j ?tail 0 = Znth (prefix+j) given 0"
        using Znth_sublist[of prefix j n given 0] assms(2,4) r flen by (simp add: add.commute)
      show "Znth j (filter (\<lambda>c. c \<noteq> 97) ?result) 0 = Znth j ?tail 0" using match first last by simp
    qed
  qed
  show ?thesis using split eq by simp
qed

lemma even_land_one__result_spec:
  fixes z :: int
  shows "qcp_land (2*z) 1 = 0"
  by (simp add: and_one_eq)

lemma Zlength_replace_Znth__result_spec:
  fixes l :: "'a list" and n :: int and v :: 'a
  shows "Zlength (replace_Znth n v l) = Zlength l"
  by (simp add: replace_Znth_def replace_nth_def)

lemma written_prefix__result_spec:
  assumes "0 \<le> prefix \<and> prefix \<le> Zlength given" "prefix = Zlength result"
    "given = result @ filter (\<lambda>c. c \<noteq> 97) result"
  shows "sublist 0 (Zlength result+1) (replace_Znth prefix 0 (given @ [0])) = result @ [0]"
proof -
  have plen: "nat prefix = length result" using assms(2) by simp
  have count: "nat (Zlength result+1) = Suc (length result)"
    by (simp add: nat_add_distrib)
  have update: "replace_Znth prefix 0 (given @ [0]) =
    result @ ((filter (\<lambda>c. c \<noteq> 97) result @ [0])[0 := 0])"
    by (simp add: assms(3) replace_Znth_def replace_nth_def plen list_update_append append_assoc)
  show ?thesis
    by (cases "filter (\<lambda>c. c \<noteq> 97) result")
       (simp_all add: sublist_def count update nat_add_distrib)
qed

end
