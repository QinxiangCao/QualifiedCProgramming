theory P023_765B_code_obfuscation_lib
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "MaxMinLib.MaxMin_Interface"
begin

definition FirstOccurrence :: "int list \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "FirstOccurrence s c i \<longleftrightarrow> MaxMin.min_value_of_subset (\<le>)
    (\<lambda>candidate. 0 \<le> candidate \<and> candidate < Zlength s \<and> Znth candidate s 0 = c)
    (\<lambda>candidate. candidate) i"

definition ValidObfuscatedNames :: "int list \<Rightarrow> bool" where
  "ValidObfuscatedNames s \<longleftrightarrow> list_all (\<lambda>c. 97 \<le> c \<and> c \<le> 122) s \<and>
    (\<forall>c d j. 97 \<le> c \<longrightarrow> c < d \<longrightarrow> d \<le> 122 \<longrightarrow>
      FirstOccurrence s d j \<longrightarrow> (\<exists>i. FirstOccurrence s c i \<and> i < j))"

definition Pre :: "int list \<Rightarrow> bool" where
  "Pre s \<longleftrightarrow> (1 \<le> Zlength s \<and> Zlength s \<le> 500) \<and>
    list_all (\<lambda>c. 97 \<le> c \<and> c \<le> 122) s"

definition Spec :: "int list \<Rightarrow> int \<Rightarrow> bool" where
  "Spec s out \<longleftrightarrow> (out = 0 \<or> out = 1) \<and> (out = 1 \<longleftrightarrow> ValidObfuscatedNames s)"

definition ObfuscationPrefixState :: "int list \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "ObfuscationPrefixState s processed next \<longleftrightarrow>
    (0 \<le> processed \<and> processed \<le> Zlength s) \<and>
    (97 \<le> next \<and> next \<le> 122) \<and>
    (\<forall>c d j. 97 \<le> c \<longrightarrow> c < d \<longrightarrow> d \<le> 122 \<longrightarrow>
      FirstOccurrence s d j \<longrightarrow> j < processed \<longrightarrow>
      (\<exists>k. FirstOccurrence s c k \<and> k < j)) \<and>
    (\<forall>k. 0 \<le> k \<and> k < processed \<longrightarrow> Znth k s 0 \<le> next) \<and>
    (\<forall>c. 97 \<le> c \<and> c < next \<longrightarrow>
      (\<exists>k. FirstOccurrence s c k \<and> k < processed)) \<and>
    (next < 122 \<longrightarrow> (\<forall>k. 0 \<le> k \<and> k < processed \<longrightarrow> Znth k s 0 \<noteq> next))"

lemma obfuscation_prefix_init__initialization:
  assumes "1 \<le> Zlength text"
    "\<forall>i. 0 \<le> i \<and> i < Zlength text \<longrightarrow> 97 \<le> Znth i text 0 \<and> Znth i text 0 \<le> 122"
  shows "ObfuscationPrefixState text 0 97"
  using assms unfolding ObfuscationPrefixState_def FirstOccurrence_def
    MaxMin.min_value_of_subset_def MaxMin.min_object_of_subset_def by auto

lemma app_zero_nonzero_index_lt_length__prefix_transitions:
  fixes "text" :: "int list" and i :: int
  assumes B: "0 \<le> i \<and> i \<le> Zlength text"
    and N: "Znth i (text @ [0]) 0 \<noteq> 0"
  shows "i < Zlength text"
proof (rule ccontr)
  assume "\<not> i < Zlength text"
  then have "i = Zlength text" using B by linarith
  then show False using N by (simp add: app_Znth2 Znth0_cons)
qed

lemma obfuscation_prefix_step_equal_increment__prefix_transitions:
  assumes B: "0 \<le> i \<and> i < Zlength text"
    and C: "Znth i text 0 = next" and N: "next < 122"
    and S: "ObfuscationPrefixState text i next"
  shows "ObfuscationPrefixState text (i + 1) (next + 1)"
proof -
  have bounds: "0 \<le> i" "i < Zlength text" "97 \<le> next" "next \<le> 122"
    using B S unfolding ObfuscationPrefixState_def by auto
  have order: "\<exists>k. FirstOccurrence text c k \<and> k < j"
    if H: "97 \<le> c" "c < d" "d \<le> 122" "FirstOccurrence text d j" "j < i + 1" for c d j
  proof (cases "j < i")
    case True
    show ?thesis using S H True unfolding ObfuscationPrefixState_def by blast
  next
    case False
    have J: "j = i" using False H by linarith
    have D: "d = next" using H(4) C J unfolding FirstOccurrence_def
      MaxMin.min_value_of_subset_def MaxMin.min_object_of_subset_def by auto
    obtain k where "FirstOccurrence text c k" "k < i"
      using S H(1,2) D unfolding ObfuscationPrefixState_def by blast
    then show ?thesis using J by auto
  qed
  have prefix: "Znth k text 0 \<le> next + 1" if "0 \<le> k \<and> k < i + 1" for k
  proof (cases "k < i")
    case True
    have "Znth k text 0 \<le> next" using S that True unfolding ObfuscationPrefixState_def by blast
    then show ?thesis by linarith
  next
    case False
    then have "k = i" using that by linarith
    then show ?thesis using C by simp
  qed
  have first: "FirstOccurrence text next i"
    using S B C N unfolding ObfuscationPrefixState_def FirstOccurrence_def
      MaxMin.min_value_of_subset_def MaxMin.min_object_of_subset_def
    by (auto; fastforce)
  have complete: "\<exists>k. FirstOccurrence text c k \<and> k < i + 1"
    if H: "97 \<le> c \<and> c < next + 1" for c
  proof (cases "c < next")
    case True
    obtain k where K: "FirstOccurrence text c k" "k < i"
      using S H True unfolding ObfuscationPrefixState_def by blast
    have "k < i + 1" using K(2) by linarith
    then show ?thesis using K(1) by blast
  next
    case False
    then have "c = next" using H by linarith
    then show ?thesis using first by auto
  qed
  have absent: "Znth k text 0 \<noteq> next + 1" if "0 \<le> k \<and> k < i + 1" for k
  proof (cases "k < i")
    case True
    have "Znth k text 0 \<le> next" using S that True unfolding ObfuscationPrefixState_def by blast
    then show ?thesis by linarith
  next
    case False
    then have "k = i" using that by linarith
    then show ?thesis using C by simp
  qed
  show ?thesis unfolding ObfuscationPrefixState_def
    using bounds N order prefix complete absent by auto
qed

lemma obfuscation_prefix_step_below__prefix_transitions:
  assumes B: "0 \<le> i \<and> i < Zlength text"
    and L: "97 \<le> Znth i text 0" and U: "Znth i text 0 \<le> next"
    and C: "Znth i text 0 \<noteq> next"
    and S: "ObfuscationPrefixState text i next"
  shows "ObfuscationPrefixState text (i + 1) next"
proof -
  have order: "\<exists>k. FirstOccurrence text c k \<and> k < j"
    if H: "97 \<le> c" "c < d" "d \<le> 122" "FirstOccurrence text d j" "j < i + 1" for c d j
  proof (cases "j < i")
    case True
    show ?thesis using S H True unfolding ObfuscationPrefixState_def by blast
  next
    case False
    have J: "j = i" using False H by linarith
    have D: "d = Znth i text 0" using H(4) J unfolding FirstOccurrence_def
      MaxMin.min_value_of_subset_def MaxMin.min_object_of_subset_def by auto
    have "97 \<le> c \<and> c < next" using H D U by linarith
    then obtain k where "FirstOccurrence text c k" "k < i"
      using S unfolding ObfuscationPrefixState_def by blast
    then show ?thesis using J by auto
  qed
  have step: "\<And>k. 0 \<le> k \<and> k < i + 1 \<Longrightarrow> k < i \<or> k = i" by linarith
  show ?thesis using S B U C order step unfolding ObfuscationPrefixState_def
    by (auto; fastforce)
qed

lemma obfuscation_prefix_step_max__prefix_transitions:
  assumes B: "0 \<le> i \<and> i < Zlength text"
    and C: "Znth i text 0 = next" and L: "next \<ge> 122" and U: "next \<le> 122"
    and S: "ObfuscationPrefixState text i next"
  shows "ObfuscationPrefixState text (i + 1) next"
proof -
  have N: "next = 122" using L U by linarith
  have order: "\<exists>k. FirstOccurrence text c k \<and> k < j"
    if H: "97 \<le> c" "c < d" "d \<le> 122" "FirstOccurrence text d j" "j < i + 1" for c d j
  proof (cases "j < i")
    case True
    show ?thesis using S H True unfolding ObfuscationPrefixState_def by blast
  next
    case False
    have J: "j = i" using False H by linarith
    have D: "d = next" using H(4) J C unfolding FirstOccurrence_def
      MaxMin.min_value_of_subset_def MaxMin.min_object_of_subset_def by auto
    obtain k where "FirstOccurrence text c k" "k < i"
      using S H(1,2) D unfolding ObfuscationPrefixState_def by blast
    then show ?thesis using J by auto
  qed
  have step: "\<And>k. 0 \<le> k \<and> k < i + 1 \<Longrightarrow> k < i \<or> k = i" by linarith
  show ?thesis using S B C N order step unfolding ObfuscationPrefixState_def
    by (auto; fastforce)
qed

lemma app_zero_terminator_index_eq_length__final_results:
  fixes "text" :: "int list" and i :: int
  assumes L: "\<forall>k. 0 \<le> k \<and> k < Zlength text \<longrightarrow> 97 \<le> Znth k text 0"
    and B: "0 \<le> i \<and> i \<le> Zlength text"
    and Z: "Znth i (text @ [0]) 0 = 0"
  shows "i = Zlength text"
proof (cases "i < Zlength text")
  case True
  have "Znth i text 0 = 0" using Z B True by (simp add: app_Znth1)
  then show ?thesis using L B True by force
next
  case False
  then show ?thesis using B by linarith
qed

lemma obfuscation_prefix_success_spec__final_results:
  assumes B: "\<forall>k. 0 \<le> k \<and> k < Zlength text \<longrightarrow> 97 \<le> Znth k text 0 \<and> Znth k text 0 \<le> 122"
    and S: "ObfuscationPrefixState text (Zlength text) next"
  shows "Spec text 1"
proof -
  have chars: "list_all (\<lambda>c. 97 \<le> c \<and> c \<le> 122) text"
  proof (unfold list_all_length, intro allI impI)
    fix n
    assume LT: "n < length text"
    have IB: "0 \<le> int n \<and> int n < Zlength text" using LT by simp
    have "97 \<le> Znth (int n) text 0 \<and> Znth (int n) text 0 \<le> 122"
      using B IB by blast
    then show "97 \<le> text ! n \<and> text ! n \<le> 122" using LT by (simp add: Znth_def)
  qed
  have order: "\<exists>i. FirstOccurrence text c i \<and> i < j"
    if "97 \<le> c" "c < d" "d \<le> 122" "FirstOccurrence text d j" for c d j
  proof -
    have "j < Zlength text" using that(4) unfolding FirstOccurrence_def
      MaxMin.min_value_of_subset_def MaxMin.min_object_of_subset_def by auto
    then show ?thesis using S that unfolding ObfuscationPrefixState_def by blast
  qed
  show ?thesis using chars order unfolding Spec_def ValidObfuscatedNames_def by auto
qed

lemma obfuscation_prefix_failure_spec__final_results:
  assumes G: "Znth i (text @ [0]) 0 > next"
    and B: "\<forall>k. 0 \<le> k \<and> k < Zlength text \<longrightarrow> 97 \<le> Znth k text 0 \<and> Znth k text 0 \<le> 122"
    and I: "0 \<le> i \<and> i \<le> Zlength text"
    and N: "97 \<le> next \<and> next \<le> 122"
    and S: "ObfuscationPrefixState text i next"
    and NZ: "Znth i (text @ [0]) 0 \<noteq> 0"
  shows "Spec text 0"
proof -
  have ilt: "i < Zlength text"
    by (rule app_zero_nonzero_index_lt_length__prefix_transitions[OF I NZ])
  have greater: "next < Znth i text 0" using G I ilt by (simp add: app_Znth1)
  have current: "97 \<le> Znth i text 0 \<and> Znth i text 0 \<le> 122" using B I ilt by blast
  have invalid: "\<not> ValidObfuscatedNames text"
  proof
    assume V: "ValidObfuscatedNames text"
    obtain j where J: "Znth j text 0 = Znth i text 0" "0 \<le> j \<and> j \<le> i"
      "\<forall>k. 0 \<le> k \<and> k \<le> i \<longrightarrow> Znth k text 0 = Znth i text 0 \<longrightarrow> j \<le> k"
      using min_n_in_range[of i "\<lambda>k. Znth k text 0 = Znth i text 0"] I by auto
    have first: "FirstOccurrence text (Znth i text 0) j"
      unfolding FirstOccurrence_def MaxMin.min_value_of_subset_def MaxMin.min_object_of_subset_def
      using J ilt by (auto; fastforce)
    obtain k where K: "FirstOccurrence text next k" "k < j"
      using V N greater current first unfolding ValidObfuscatedNames_def by blast
    have KB: "0 \<le> k" "Znth k text 0 = next"
      using K(1) unfolding FirstOccurrence_def MaxMin.min_value_of_subset_def
        MaxMin.min_object_of_subset_def by auto
    have "next < 122" using greater current by linarith
    then show False using S J K KB unfolding ObfuscationPrefixState_def by auto
  qed
  show ?thesis using invalid unfolding Spec_def by simp
qed

end
