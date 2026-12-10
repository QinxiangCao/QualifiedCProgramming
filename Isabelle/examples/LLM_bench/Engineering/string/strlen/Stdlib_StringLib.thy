theory Stdlib_StringLib
  imports "SimpleC_SL.SimpleCSeparationLogic" "ListLib.Length"
begin

text \<open>对应 Rocq/stdlib/string_lib.v。这里的 store_string 仅表示末尾补零后的
字符数组，不包含 SeparationLogic/StringLib.v 中额外的 valid_string 条件。
其隐式数组实例表示为可传递的 full operation；调用者绑定实际 CharArray.full。\<close>

definition all_ascii :: "int list \<Rightarrow> bool" where
  "all_ascii s \<longleftrightarrow> (\<forall>i. 0 \<le> i \<and> i < Zlength s \<longrightarrow> 0 \<le> Znth i s 0 \<and> Znth i s 0 \<le> 127)"

definition no_inner_nul :: "int list \<Rightarrow> bool" where
  "no_inner_nul s \<longleftrightarrow> (\<forall>i. 0 \<le> i \<and> i < Zlength s \<longrightarrow> Znth i s 0 \<noteq> 0)"

definition valid_string :: "int list \<Rightarrow> bool" where
  "valid_string s \<longleftrightarrow> all_ascii s \<and> no_inner_nul s"

definition c_string :: "int list \<Rightarrow> int list" where
  "c_string s = s @ [0]"

definition string_length :: "int list \<Rightarrow> int" where
  "string_length s = Zlength s"

definition store_string ::
  "(addr \<Rightarrow> int \<Rightarrow> int list \<Rightarrow> 'm Model_L) \<Rightarrow> addr \<Rightarrow> int list \<Rightarrow> 'm Model_L" where
  "store_string full p s = full p (string_length s + 1) (c_string s)"

definition memchr_result :: "int list \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "memchr_result bytes c n ret s \<longleftrightarrow>
    (\<exists>i. 0 \<le> i \<and> i < n \<and> Znth i bytes 0 = c \<and>
      (\<forall>k. 0 \<le> k \<and> k < i \<longrightarrow> Znth k bytes 0 \<noteq> c) \<and> ret = s + i) \<or>
    ((\<forall>k. 0 \<le> k \<and> k < n \<longrightarrow> Znth k bytes 0 \<noteq> c) \<and> ret = 0)" for bytes c n ret s

definition strchr_result :: "int list \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "strchr_result str c ret s \<longleftrightarrow>
    (\<exists>i. 0 \<le> i \<and> i < string_length str \<and> Znth i str 0 = c \<and>
      (\<forall>k. 0 \<le> k \<and> k < i \<longrightarrow> Znth k str 0 \<noteq> c) \<and> ret = s + i) \<or>
    ((\<forall>k. 0 \<le> k \<and> k < string_length str \<longrightarrow> Znth k str 0 \<noteq> c) \<and>
      ((c = 0 \<and> ret = s + string_length str) \<or> (c \<noteq> 0 \<and> ret = 0)))" for str c ret s

definition strcmp_result :: "int list \<Rightarrow> int list \<Rightarrow> int \<Rightarrow> bool" where
  "strcmp_result str1 str2 ret \<longleftrightarrow>
    (\<exists>i. 0 \<le> i \<and> i \<le> string_length str1 \<and> i \<le> string_length str2 \<and>
      (\<forall>k. 0 \<le> k \<and> k < i \<longrightarrow> Znth k (c_string str1) 0 = Znth k (c_string str2) 0) \<and>
      ret = Znth i (c_string str1) 0 - Znth i (c_string str2) 0 \<and>
      (Znth i (c_string str1) 0 = 0 \<or> Znth i (c_string str1) 0 \<noteq> Znth i (c_string str2) 0))" for str1 str2 ret

definition strncmp_result :: "int list \<Rightarrow> int list \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "strncmp_result str1 str2 n ret \<longleftrightarrow>
    (\<exists>i. 0 \<le> i \<and> i \<le> n \<and> i \<le> string_length str1 \<and> i \<le> string_length str2 \<and>
      (\<forall>k. 0 \<le> k \<and> k < i \<longrightarrow> Znth k (c_string str1) 0 = Znth k (c_string str2) 0) \<and>
      ((i = n \<and> ret = 0) \<or>
       (i < n \<and> ret = Znth i (c_string str1) 0 - Znth i (c_string str2) 0 \<and>
        (Znth i (c_string str1) 0 = 0 \<or> Znth i (c_string str1) 0 \<noteq> Znth i (c_string str2) 0))))" for str1 str2 n ret

definition strncpy_content :: "int list \<Rightarrow> int \<Rightarrow> int list \<Rightarrow> bool" where
  "strncpy_content src n out \<longleftrightarrow> 0 \<le> n \<and>
    ((n \<le> string_length src \<and> out = sublist 0 n src) \<or>
     (string_length src < n \<and> out = src @ replicate (nat (n - string_length src)) 0))"

definition strncat_result :: "int list \<Rightarrow> int list \<Rightarrow> int \<Rightarrow> int list \<Rightarrow> bool" where
  "strncat_result dst src n out \<longleftrightarrow> 0 \<le> n \<and>
    ((string_length src \<le> n \<and> out = dst @ src) \<or>
     (n < string_length src \<and> out = dst @ sublist 0 n src))"

lemma string_length_nonneg: "0 \<le> string_length str"
  by (simp add: string_length_def)

lemma c_string_Znth_inside:
  assumes "0 \<le> i" "i < string_length str"
  shows "Znth i (c_string str) d = Znth i str d"
  using assms unfolding c_string_def string_length_def by (rule app_Znth1)

lemma c_string_Znth_terminator: "Znth (string_length str) (c_string str) d = 0"
  by (simp add: string_length_def c_string_def app_Znth2 Znth_def)

lemma c_string_nonzero_index_lt:
  assumes "0 \<le> i" "i \<le> string_length str" "Znth i (c_string str) 0 \<noteq> 0"
  shows "i < string_length str"
  using assms c_string_Znth_terminator[of str 0] by (cases "i = string_length str") auto

lemma c_string_zero_index_eq_length:
  assumes "valid_string str" "0 \<le> i" "i \<le> string_length str" "Znth i (c_string str) 0 = 0"
  shows "i = string_length str"
proof (rule ccontr)
  assume "i \<noteq> string_length str"
  then have less: "i < string_length str" using assms by linarith
  have "Znth i str 0 \<noteq> 0"
    using assms(1,2) less unfolding valid_string_def no_inner_nul_def string_length_def by blast
  then show False using c_string_Znth_inside[OF assms(2) less, of 0] assms by simp
qed

lemma c_string_char_bound:
  assumes "valid_string s" "0 \<le> i" "i \<le> string_length s"
  shows "0 \<le> Znth i (c_string s) 0 \<and> Znth i (c_string s) 0 \<le> 127"
proof (cases "i = string_length s")
  case True then show ?thesis by (simp add: c_string_Znth_terminator)
next
  case False
  have less: "i < string_length s" using assms False by linarith
  have ascii: "all_ascii s" using assms(1) unfolding valid_string_def by (rule conjunct1)
  have in_range: "0 \<le> i \<and> i < Zlength s"
    using assms(2) less unfolding string_length_def by simp
  have bound: "0 \<le> Znth i s 0 \<and> Znth i s 0 \<le> 127"
    using ascii[unfolded all_ascii_def, THEN spec, of i] in_range by (rule mp)
  show ?thesis using bound c_string_Znth_inside[OF assms(2) less, of 0] by simp
qed

lemma c_string_nonzero_lt_length:
  assumes "valid_string s" "0 \<le> i" "i \<le> string_length s" "Znth i (c_string s) 0 \<noteq> 0"
  shows "i < string_length s"
  by (rule c_string_nonzero_index_lt[OF assms(2-4)])

lemma prefix_eq_extend:
  assumes "\<forall>k. 0 \<le> k \<and> k < i \<longrightarrow> Znth k (c_string str1) 0 = Znth k (c_string str2) 0"
    "Znth i (c_string str1) 0 = Znth i (c_string str2) 0"
  shows "\<forall>k. 0 \<le> k \<and> k < i+1 \<longrightarrow> Znth k (c_string str1) 0 = Znth k (c_string str2) 0"
proof (intro allI impI)
  fix k :: int assume bounds: "0 \<le> k \<and> k < i+1"
  show "Znth k (c_string str1) 0 = Znth k (c_string str2) 0"
  proof (cases "k=i")
    case True then show ?thesis using assms(2) by simp
  next
    case False
    have before: "0 \<le> k \<and> k < i" using False bounds by linarith
    show ?thesis using assms(1)[THEN spec, of k] before by (rule mp)
  qed
qed

context ArrayLibSig_Internal
begin

lemma strncpy_undef_seg_empty_to_full_nil:
  "CharArray.undef_seg x 0 0 |-- CharArray.full x 0 []"
  using CharArray.undef_seg_empty[of x 0] CharArray.full_empty[of x 0]
  unfolding logic_equiv_def derivable1_def andp_def coq_prop_def by blast

end

lemma strncpy_c_string_nonzero_lt:
  assumes "Znth i (c_string src) 0 \<noteq> 0" "0 \<le> i" "i \<le> string_length src"
  shows "i < string_length src"
  by (rule c_string_nonzero_index_lt[OF assms(2,3,1)])

lemma strncpy_sublist_succ:
  assumes "Znth i (c_string src) 0 \<noteq> 0" "0 \<le> i" "i \<le> string_length src"
  shows "sublist 0 i src @ [Znth i (c_string src) 0] = sublist 0 (i+1) src"
proof -
  have less: "i < Zlength src"
    using strncpy_c_string_nonzero_lt[OF assms] unfolding string_length_def .
  have split: "sublist 0 (i+1) src = sublist 0 i src @ sublist i (i+1) src"
    by (rule sublist_split) (use assms less in \<open>linarith+\<close>)
  show ?thesis using split sublist_single[of i src 0] assms less
    c_string_Znth_inside[OF assms(2) strncpy_c_string_nonzero_lt[OF assms], of 0] by simp
qed

lemma strncpy_c_string_zero_ge_length:
  assumes "valid_string src" "Znth i (c_string src) 0 = 0" "0 \<le> i" "i \<le> string_length src"
  shows "string_length src \<le> i"
  using c_string_zero_index_eq_length[OF assms(1,3,4,2)] by simp

lemma strncpy_content_pad_zero_step:
  assumes "0 \<le> i" "string_length src \<le> i" "strncpy_content src i out"
  shows "strncpy_content src (i+1) (out @ [0])"
proof (cases "i = string_length src")
  case True
  have "out = src" using assms True unfolding strncpy_content_def string_length_def
    by (simp add: sublist_self)
  with True show ?thesis
    by (simp add: strncpy_content_def string_length_nonneg)
next
  case False
  have less: "string_length src < i" using assms False by linarith
  have pad: "replicate k (0::int) @ [0] = 0 # replicate k 0" for k
    by (induction k) auto
  have out: "out = src @ replicate (nat (i-string_length src)) 0"
    using assms less unfolding strncpy_content_def by auto
  have step: "nat (i+1-string_length src) = nat (i-string_length src) + 1" using less by simp
  show ?thesis using assms less
    by (simp add: strncpy_content_def out step replicate_add append_assoc pad)
qed

lemma helper_sublist_snoc_Z:
  fixes l :: "int list"
  assumes "0 \<le> j" "j < Zlength l"
  shows "sublist 0 (j+1) l = sublist 0 j l @ [Znth j l d]"
  using sublist_split[of 0 j "j+1" l] sublist_single[of j l d] assms by auto

lemma helper_replace_Znth_last_Z:
  fixes l :: "int list"
  shows "replace_Znth (Zlength l) a (l @ [0]) = l @ [a]"
  by (simp add: replace_Znth_def replace_nth_def list_update_append)

lemma helper_strncat_step_list:
  fixes dst src :: "int list"
  assumes "0 \<le> j" "j < Zlength src"
  shows "replace_Znth (Zlength dst+j) (Znth j (src@[0]) 0)
    ((dst @ sublist 0 j src) @ [0]) = dst @ sublist 0 (j+1) src"
proof -
  have len: "Zlength (dst @ sublist 0 j src) = Zlength dst+j"
    using Zlength_sublist0[of j src] assms by simp
  have nth: "Znth j (src@[0]) 0 = Znth j src 0" by (rule app_Znth1[OF assms])
  show ?thesis using helper_replace_Znth_last_Z[of "dst @ sublist 0 j src" "Znth j src 0"]
    len nth helper_sublist_snoc_Z[OF assms, of 0] by (simp add: append_assoc)
qed

lemma helper_sublist_app_last_Z:
  fixes l :: "int list"
  shows "sublist (Zlength l) (Zlength l+1) (l@[a]) = [a]"
  by (simp add: sublist_def take_append)

context ArrayLibSig_Internal
begin

text \<open>下面的单元素等式是存储证明的辅助事实，不对应源声明。\<close>
lemma stdlib_char_singleton:
  "CharArray.full p 1 [a] = store_char p a"
proof -
  have tail: "CharArray.seg p 1 1 [] = emp"
    using CharArray.seg_empty[of p 1 1]
    unfolding logic_equiv_def derivable1_def andp_def coq_prop_def by auto
  have unfold: "CharArray.full p 1 [a] = sepcon (store_char p a) emp"
    using CharArray.full_unfold[of p 1 a "[]", simplified tail]
    unfolding logic_equiv_def derivable1_def StoreCharAsElement_Internal.storeA_def
    by auto
  show ?thesis using logic_equiv_sepcon_emp[of "store_char p a"]
    unfolding logic_equiv_def derivable1_def by (auto simp: unfold)
qed

lemma helper_chararray_full_single_point:
  "CharArray.full p 1 [a] |-- store_char p a"
  by (simp add: stdlib_char_singleton derivable1_refl)

lemma helper_chararray_point_to_full_single:
  "store_char p a |-- CharArray.full p 1 [a]"
  by (simp add: stdlib_char_singleton derivable1_refl)

lemma helper_chararray_full_snoc:
  assumes "0 \<le> n"
  shows "sepcon (CharArray.full p n l) (store_char (p+n*cnote.sizeof_front_end_type FET_char) a)
    |-- CharArray.full p (n+1) (l@[a])"
  using CharArray.full_merge_to_full[of n "n+1" p l "[a]"] assms
  by (simp add: stdlib_char_singleton StoreCharAsElement_Internal.sizeA_def)

end

lemma helper_c_string_nonzero_lt:
  fixes s :: "int list"
  assumes "0 \<le> j" "j \<le> Zlength s" "Znth j (s@[0]) 0 \<noteq> 0"
  shows "j < Zlength s"
  using c_string_nonzero_index_lt[of j s] assms
  by (simp add: string_length_def c_string_def)

lemma helper_c_string_zero_index:
  assumes "valid_string s" "0 \<le> j \<and> j \<le> string_length s" "Znth j (c_string s) 0 = 0"
  shows "j = string_length s"
  using assms c_string_zero_index_eq_length by blast

definition memmove_content :: "int list \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int list" where
  "memmove_content xs source destination nbytes =
    sublist 0 destination xs @ sublist source (source+nbytes) xs @
      sublist (destination+nbytes) (Zlength xs) xs"

lemma memmove_content_length:
  assumes "0 \<le> source" "0 \<le> destination" "0 \<le> nbytes"
    "source+nbytes \<le> Zlength xs" "destination+nbytes \<le> Zlength xs"
  shows "Zlength (memmove_content xs source destination nbytes) = Zlength xs"
proof -
  have bounds: "destination \<le> Zlength xs" "source \<le> source+nbytes"
    "0 \<le> destination+nbytes" using assms by linarith+
  have prefix: "Zlength (sublist 0 destination xs) = destination"
    by (rule Zlength_sublist0[OF assms(2) bounds(1)])
  have middle: "Zlength (sublist source (source+nbytes) xs) = nbytes"
    using Zlength_sublist[OF assms(1) bounds(2) assms(4)] by simp
  have suffix: "Zlength (sublist (destination+nbytes) (Zlength xs) xs) =
      Zlength xs-(destination+nbytes)"
    by (rule Zlength_sublist[OF bounds(3) assms(5) order_refl])
  show ?thesis
    by (simp only: memmove_content_def Zlength_app prefix middle suffix; linarith)
qed

lemma memmove_content_zero:
  assumes "0 \<le> source \<and> source \<le> Zlength xs" "0 \<le> destination \<and> destination \<le> Zlength xs"
  shows "memmove_content xs source destination 0 = xs"
  using sublist_split[of 0 destination "Zlength xs" xs] assms
  by (simp add: memmove_content_def Zsublist_nil sublist_self)

lemma memmove_content_nth:
  assumes "0 \<le> source" "0 \<le> destination" "0 \<le> nbytes"
    "source+nbytes \<le> Zlength xs" "destination+nbytes \<le> Zlength xs"
    "0 \<le> k" "k < Zlength xs"
  shows "Znth k (memmove_content xs source destination nbytes) 0 =
    (if destination \<le> k \<and> k < destination+nbytes then Znth (source+k-destination) xs 0 else Znth k xs 0)"
proof -
  have bounds: "destination \<le> Zlength xs" "source \<le> source+nbytes"
    "0 \<le> destination+nbytes" using assms by linarith+
  have prefix: "Zlength (sublist 0 destination xs) = destination"
    by (rule Zlength_sublist0[OF assms(2) bounds(1)])
  have middle: "Zlength (sublist source (source+nbytes) xs) = nbytes"
    using Zlength_sublist[OF assms(1) bounds(2) assms(4)] by simp
  note lens = prefix middle
  show ?thesis
  proof (cases "k < destination")
    case True
    have kp: "k < Zlength (sublist 0 destination xs)" using prefix True by simp
    have read: "Znth k (memmove_content xs source destination nbytes) 0 =
        Znth k (sublist 0 destination xs) 0"
      unfolding memmove_content_def by (rule app_Znth1[OF assms(6) kp])
    have cell_value: "Znth k (sublist 0 destination xs) 0 = Znth k xs 0"
      by (rule Znth_sublist0[OF assms(6) True])
    show ?thesis using read cell_value True by simp
  next
    case False
    note not_before = False
    have kd: "0 \<le> k-destination" using False by linarith
    show ?thesis
    proof (cases "k < destination+nbytes")
      case True
      have kt: "k-destination < nbytes" using True by linarith
      have prefix_le: "Zlength (sublist 0 destination xs) \<le> k"
        using prefix not_before by simp
      have copy_lt: "k-destination < Zlength (sublist source (source+nbytes) xs)"
        using middle kt by simp
      have read0: "Znth k (memmove_content xs source destination nbytes) 0 =
          Znth (k-destination) (sublist source (source+nbytes) xs @
            sublist (destination+nbytes) (Zlength xs) xs) 0"
        using app_Znth2[OF prefix_le, where ys=
          "sublist source (source+nbytes) xs @ sublist (destination+nbytes) (Zlength xs) xs" and d=0]
        by (simp only: memmove_content_def prefix)
      have read1: "Znth (k-destination) (sublist source (source+nbytes) xs @
            sublist (destination+nbytes) (Zlength xs) xs) 0 =
          Znth (k-destination) (sublist source (source+nbytes) xs) 0"
        by (rule app_Znth1[OF kd copy_lt])
      have cell_value: "Znth (k-destination) (sublist source (source+nbytes) xs) 0 =
          Znth (k-destination+source) xs 0"
        by (rule Znth_sublist[OF assms(1) kd]) (use kt in \<open>linarith\<close>)
      show ?thesis using read0 read1 cell_value not_before True by (simp add: algebra_simps)
    next
      case False
      have kr: "0 \<le> k-destination-nbytes"
        "k-destination-nbytes < Zlength xs-(destination+nbytes)"
        using assms False by linarith+
      have prefix_le: "Zlength (sublist 0 destination xs) \<le> k"
        using prefix not_before by simp
      have copy_le: "Zlength (sublist source (source+nbytes) xs) \<le> k-destination"
        using middle False by linarith
      have read0: "Znth k (memmove_content xs source destination nbytes) 0 =
          Znth (k-destination) (sublist source (source+nbytes) xs @
            sublist (destination+nbytes) (Zlength xs) xs) 0"
        using app_Znth2[OF prefix_le, where ys=
          "sublist source (source+nbytes) xs @ sublist (destination+nbytes) (Zlength xs) xs" and d=0]
        by (simp only: memmove_content_def prefix)
      have read1: "Znth (k-destination) (sublist source (source+nbytes) xs @
            sublist (destination+nbytes) (Zlength xs) xs) 0 =
          Znth (k-destination-nbytes) (sublist (destination+nbytes) (Zlength xs) xs) 0"
        using app_Znth2[OF copy_le, where ys="sublist (destination+nbytes) (Zlength xs) xs" and d=0]
        by (simp only: middle)
      have cell_value: "Znth (k-destination-nbytes) (sublist (destination+nbytes) (Zlength xs) xs) 0 =
          Znth (k-destination-nbytes+(destination+nbytes)) xs 0"
        by (rule Znth_sublist[OF bounds(3) kr(1,2)])
      show ?thesis using read0 read1 cell_value False by simp
    qed
  qed
qed

lemma memmove_content_outside:
  assumes "0 \<le> source" "0 \<le> destination" "0 \<le> nbytes"
    "source+nbytes \<le> Zlength xs" "destination+nbytes \<le> Zlength xs"
    "0 \<le> k" "k < Zlength xs" "k < destination \<or> destination+nbytes \<le> k"
  shows "Znth k (memmove_content xs source destination nbytes) 0 = Znth k xs 0"
  using memmove_content_nth[OF assms(1-7)] assms(8) by auto

lemma stdlib_update_eq:
  fixes xs ys :: "int list"
  assumes same_length: "Zlength xs = Zlength ys"
    and index: "0 \<le> j" "j < Zlength xs"
    and cell: "Znth j ys 0 = v"
    and unchanged: "\<And>k. 0 \<le> k \<Longrightarrow> k < Zlength xs \<Longrightarrow> k \<noteq> j \<Longrightarrow>
      Znth k xs 0 = Znth k ys 0"
  shows "replace_Znth j v xs = ys"
proof -
  have len: "Zlength (replace_Znth j v xs) = Zlength xs"
    by (simp add: replace_Znth_def replace_nth_def)
  have point: "\<forall>k. 0 \<le> k \<and> k < Zlength xs \<longrightarrow>
      Znth k (replace_Znth j v xs) 0 = Znth k ys 0"
  proof (intro allI impI)
    fix k assume range: "0 \<le> k \<and> k < Zlength xs"
    show "Znth k (replace_Znth j v xs) 0 = Znth k ys 0"
    proof (cases "k=j")
      case True
      show ?thesis using Znth_replace_Znth_Same[OF index, where v=v and d=0] cell True by simp
    next
      case False
      have keep: "Znth k (replace_Znth j v xs) 0 = Znth k xs 0"
        by (rule Znth_replace_Znth_Diff) (use index range False in auto)
      show ?thesis using keep unchanged[of k] range False by simp
    qed
  qed
  show ?thesis
    apply (rule iffD2[OF list_eq_ext[where d=0]])
    apply (simp only: len)
    apply (rule conjI[OF same_length point])
    done
qed

lemma memmove_content_forward_step:
  assumes "0 \<le> destination" "destination < source" "0 \<le> i"
    "source+i < Zlength xs" "destination+i < Zlength xs"
  shows "replace_Znth (destination+i) (Znth (source+i) (memmove_content xs source destination i) 0)
    (memmove_content xs source destination i) = memmove_content xs source destination (i+1)"
proof -
  have src: "0 \<le> source" and old: "source+i \<le> Zlength xs" "destination+i \<le> Zlength xs"
    and new: "source+(i+1) \<le> Zlength xs" "destination+(i+1) \<le> Zlength xs"
    using assms by linarith+
  have read: "Znth (source+i) (memmove_content xs source destination i) 0 = Znth (source+i) xs 0"
    by (rule memmove_content_outside) (use assms src old in \<open>linarith+\<close>)
  have len0: "Zlength (memmove_content xs source destination i) = Zlength xs"
    by (rule memmove_content_length[OF src assms(1,3) old])
  have len1: "Zlength (memmove_content xs source destination (i+1)) = Zlength xs"
    by (rule memmove_content_length) (use assms src new in \<open>linarith+\<close>)
  have nonneg: "0 \<le> destination+i" using assms by linarith
  have test: "destination \<le> destination+i \<and> destination+i < destination+(i+1)"
    using assms by linarith
  have successor: "0 \<le> i+1" using assms by linarith
  have at_new: "Znth (destination+i) (memmove_content xs source destination (i+1)) 0 = Znth (source+i) xs 0"
    using memmove_content_nth[OF src assms(1) successor new nonneg assms(5)] test
    by (simp add: algebra_simps)
  show ?thesis
  proof (rule stdlib_update_eq)
    show "Zlength (memmove_content xs source destination i) =
        Zlength (memmove_content xs source destination (i+1))" using len0 len1 by simp
    show "0 \<le> destination+i" by fact
    show "destination+i < Zlength (memmove_content xs source destination i)"
      using assms(5) len0 by simp
    show "Znth (destination+i) (memmove_content xs source destination (i+1)) 0 =
        Znth (source+i) (memmove_content xs source destination i) 0"
      using at_new read by simp
    fix k assume kr: "0 \<le> k" "k < Zlength (memmove_content xs source destination i)"
      and neq: "k \<noteq> destination+i"
    have kl: "k < Zlength xs" using kr len0 by simp
    have left: "Znth k (memmove_content xs source destination i) 0 =
        (if destination \<le> k \<and> k < destination+i then Znth (source+k-destination) xs 0 else Znth k xs 0)"
      by (rule memmove_content_nth[OF src assms(1,3) old kr(1) kl])
    have right: "Znth k (memmove_content xs source destination (i+1)) 0 =
        (if destination \<le> k \<and> k < destination+(i+1) then Znth (source+k-destination) xs 0 else Znth k xs 0)"
      by (rule memmove_content_nth) (use assms src new kr kl in \<open>linarith+\<close>)
    have tests: "(destination \<le> k \<and> k < destination+i) =
        (destination \<le> k \<and> k < destination+(i+1))" using neq by (auto; linarith)
    show "Znth k (memmove_content xs source destination i) 0 =
        Znth k (memmove_content xs source destination (i+1)) 0"
      using left right tests by simp
  qed
qed

lemma memmove_content_backward_step:
  assumes "0 \<le> source" "source \<le> destination" "0 < i" "i \<le> nbytes"
    "source+nbytes \<le> Zlength xs" "destination+nbytes \<le> Zlength xs"
  shows "replace_Znth (destination+(i-1))
    (Znth (source+(i-1)) (memmove_content xs (source+i) (destination+i) (nbytes-i)) 0)
    (memmove_content xs (source+i) (destination+i) (nbytes-i)) =
    memmove_content xs (source+(i-1)) (destination+(i-1)) (nbytes-(i-1))"
proof -
  have bounds: "0 \<le> destination" "0 \<le> nbytes-i" "0 \<le> source+i" "0 \<le> destination+i"
    "source+i+(nbytes-i) \<le> Zlength xs" "destination+i+(nbytes-i) \<le> Zlength xs"
    "0 \<le> source+(i-1)" "0 \<le> destination+(i-1)" "0 \<le> nbytes-(i-1)"
    "source+(i-1)+(nbytes-(i-1)) \<le> Zlength xs"
    "destination+(i-1)+(nbytes-(i-1)) \<le> Zlength xs"
    using assms by linarith+
  have read: "Znth (source+(i-1)) (memmove_content xs (source+i) (destination+i) (nbytes-i)) 0 =
      Znth (source+(i-1)) xs 0"
    by (rule memmove_content_outside) (use assms bounds in \<open>linarith+\<close>)
  have len0: "Zlength (memmove_content xs (source+i) (destination+i) (nbytes-i)) = Zlength xs"
    by (rule memmove_content_length) (use assms bounds in \<open>linarith+\<close>)
  have len1: "Zlength (memmove_content xs (source+(i-1)) (destination+(i-1)) (nbytes-(i-1))) = Zlength xs"
    by (rule memmove_content_length) (use assms bounds in \<open>linarith+\<close>)
  have j0: "0 \<le> destination+(i-1)" and jl: "destination+(i-1) < Zlength xs"
    and test: "destination+(i-1) < destination+(i-1)+(nbytes-(i-1))"
    using assms bounds by linarith+
  have at_new: "Znth (destination+(i-1))
      (memmove_content xs (source+(i-1)) (destination+(i-1)) (nbytes-(i-1))) 0 =
      Znth (source+(i-1)) xs 0"
    using memmove_content_nth[OF bounds(7,8,9,10,11) j0 jl] test by (simp add: algebra_simps)
  show ?thesis
  proof (rule stdlib_update_eq)
    show "Zlength (memmove_content xs (source+i) (destination+i) (nbytes-i)) =
        Zlength (memmove_content xs (source+(i-1)) (destination+(i-1)) (nbytes-(i-1)))"
      using len0 len1 by simp
    show "0 \<le> destination+(i-1)" by fact
    show "destination+(i-1) < Zlength (memmove_content xs (source+i) (destination+i) (nbytes-i))"
      using jl len0 by simp
    show "Znth (destination+(i-1))
        (memmove_content xs (source+(i-1)) (destination+(i-1)) (nbytes-(i-1))) 0 =
        Znth (source+(i-1)) (memmove_content xs (source+i) (destination+i) (nbytes-i)) 0"
      using at_new read by simp
    fix k assume kr: "0 \<le> k" "k < Zlength (memmove_content xs (source+i) (destination+i) (nbytes-i))"
      and neq: "k \<noteq> destination+(i-1)"
    have kl: "k < Zlength xs" using kr len0 by simp
    have left: "Znth k (memmove_content xs (source+i) (destination+i) (nbytes-i)) 0 =
        (if destination+i \<le> k \<and> k < destination+i+(nbytes-i) then
          Znth (source+i+k-(destination+i)) xs 0 else Znth k xs 0)"
      by (rule memmove_content_nth[OF bounds(3,4,2,5,6) kr(1) kl])
    have right: "Znth k (memmove_content xs (source+(i-1)) (destination+(i-1)) (nbytes-(i-1))) 0 =
        (if destination+(i-1) \<le> k \<and> k < destination+(i-1)+(nbytes-(i-1)) then
          Znth (source+(i-1)+k-(destination+(i-1))) xs 0 else Znth k xs 0)"
      by (rule memmove_content_nth[OF bounds(7,8,9,10,11) kr(1) kl])
    have tests: "(destination+i \<le> k \<and> k < destination+i+(nbytes-i)) =
        (destination+(i-1) \<le> k \<and> k < destination+(i-1)+(nbytes-(i-1)))"
      using neq by (auto; linarith)
    show "Znth k (memmove_content xs (source+i) (destination+i) (nbytes-i)) 0 =
        Znth k (memmove_content xs (source+(i-1)) (destination+(i-1)) (nbytes-(i-1))) 0"
      using left right tests by (simp add: algebra_simps)
  qed
qed

lemma ascii_Znth_cast:
  assumes "all_ascii bytes" "0 \<le> k" "k < Zlength bytes"
  shows "signed_last_nbits (Znth k bytes 0) 8 = Znth k bytes 0"
proof (rule signed_last_nbits_eq)
  show "0 < (8::int)" by simp
  have range: "0 \<le> Znth k bytes 0 \<and> Znth k bytes 0 \<le> 127"
    using assms unfolding all_ascii_def by blast
  show "-pow2 (8-1) \<le> Znth k bytes 0" "Znth k bytes 0 < pow2 (8-1)"
    using range by (simp_all add: pow2_def zpow_def)
qed

context ArrayLibSig_Internal
begin

lemma char_buffer_seg_view:
  "CharArray.seg (base+offset) (-offset) (extent-offset) contents --||-- CharArray.full base extent contents"
  using CharArray.seg_0_shift[of "base+offset" "-offset" "extent-offset" contents]
  by (simp add: StoreCharAsElement_Internal.sizeA_def cnote.sizeof_char CharArray.seg_def CharArray.full_def store_array_def)

end

end
