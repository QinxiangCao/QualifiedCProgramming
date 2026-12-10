theory Presuffix
  imports Length "../Base/ListInductive" "HOL-Library.Sublist"
begin

definition is_prefix :: "'a list \<Rightarrow> 'a list \<Rightarrow> bool" where
  "is_prefix xs ys \<longleftrightarrow> (\<exists>zs. ys = xs @ zs)"

definition is_suffix :: "'a list \<Rightarrow> 'a list \<Rightarrow> bool" where
  "is_suffix xs ys \<longleftrightarrow> (\<exists>zs. ys = zs @ xs)"

definition is_sublist :: "'a list \<Rightarrow> 'a list \<Rightarrow> bool" where
  "is_sublist xs ys \<longleftrightarrow> (\<exists>p q. ys = p @ xs @ q)"

bundle presuffix_syntax
begin
notation is_prefix (infix "is'_a'_prefix'_of" 50)
notation is_suffix (infix "is'_a'_suffix'_of" 50)
notation is_sublist (infix "is'_a'_sublist'_of" 50)
end

unbundle presuffix_syntax

definition presuffix :: "'a list \<Rightarrow> 'a list \<Rightarrow> bool" where
  "presuffix xs ys \<longleftrightarrow> xs is_a_prefix_of ys \<and> xs is_a_suffix_of ys"

definition partial_match_res :: "'a list \<Rightarrow> 'a list \<Rightarrow> 'a list \<Rightarrow> bool" where
  "partial_match_res patn text res \<longleftrightarrow>
    res is_a_suffix_of text \<and> res is_a_prefix_of patn"

definition partial_bound_res :: "'a list \<Rightarrow> 'a list \<Rightarrow> 'a list \<Rightarrow> bool" where
  "partial_bound_res patn text bound \<longleftrightarrow>
    (\<forall>res. partial_match_res patn text res \<longrightarrow> length res \<le> length bound)"

definition proper_presuffix :: "'a list \<Rightarrow> 'a list \<Rightarrow> bool" where
  "proper_presuffix xs ys \<longleftrightarrow> presuffix xs ys \<and> length xs < length ys"

definition presuffix_bound :: "'a list \<Rightarrow> 'a list \<Rightarrow> bool" where
  "presuffix_bound xs ys \<longleftrightarrow>
    (\<forall>zs. proper_presuffix zs ys \<longrightarrow> presuffix zs xs)"

definition max_proper_presuffix :: "'a list \<Rightarrow> 'a list \<Rightarrow> bool" where
  "max_proper_presuffix xs ys \<longleftrightarrow>
    proper_presuffix xs ys \<and> presuffix_bound xs ys"

theorem prefix_ind_iff_positional:
  "xs is_a_prefix_of ys \<longleftrightarrow> (\<exists>hi. xs = take hi ys)"
proof
  assume "xs is_a_prefix_of ys"
  then obtain zs where E: "ys = xs @ zs" unfolding is_prefix_def by blast
  show "\<exists>hi. xs = take hi ys" by (rule exI[where x="length xs"]) (simp add: E)
next
  assume "\<exists>hi. xs = take hi ys"
  then show "xs is_a_prefix_of ys"
    unfolding is_prefix_def by (metis append_take_drop_id)
qed

theorem suffix_ind_iff_positional:
  "xs is_a_suffix_of ys \<longleftrightarrow> (\<exists>lo. xs = drop lo ys)"
proof
  assume "xs is_a_suffix_of ys"
  then obtain zs where E: "ys = zs @ xs" unfolding is_suffix_def by blast
  show "\<exists>lo. xs = drop lo ys" by (rule exI[where x="length zs"]) (simp add: E)
next
  assume "\<exists>lo. xs = drop lo ys"
  then show "xs is_a_suffix_of ys"
    unfolding is_suffix_def by (metis append_take_drop_id)
qed

theorem sublist_ind_iff_positional:
  "xs is_a_sublist_of ys \<longleftrightarrow> (\<exists>lo hi. xs = drop lo (take hi ys))"
proof
  assume "xs is_a_sublist_of ys"
  then obtain p q where E: "ys = p @ xs @ q" unfolding is_sublist_def by blast
  show "\<exists>lo hi. xs = drop lo (take hi ys)"
    by (rule exI[where x="length p"], rule exI[where x="length p + length xs"]) (simp add: E)
next
  assume "\<exists>lo hi. xs = drop lo (take hi ys)"
  then obtain lo hi where E: "xs = drop lo (take hi ys)" by blast
  have "take lo (take hi ys) @ xs @ drop hi ys =
      (take lo (take hi ys) @ drop lo (take hi ys)) @ drop hi ys"
    by (simp only: E append.assoc)
  also have "\<dots> = ys" by (simp only: append_take_drop_id)
  finally have EQ: "ys = take lo (take hi ys) @ xs @ drop hi ys" by (rule sym)
  show "xs is_a_sublist_of ys"
    unfolding is_sublist_def
    by (rule exI[where x="take lo (take hi ys)"], rule exI[where x="drop hi ys"]) (rule EQ)
qed

lemma prefix_snoc:
  "xs is_a_prefix_of (ys @ [a]) \<longleftrightarrow> xs is_a_prefix_of ys \<or> ys @ [a] = xs"
  using Sublist.prefix_snoc[of xs ys a]
  unfolding Sublist.prefix_def is_prefix_def by blast

lemma sublist_snor:
  "xs is_a_sublist_of (ys @ [a]) \<longleftrightarrow>
    xs is_a_sublist_of ys \<or> xs is_a_suffix_of (ys @ [a])"
  using Sublist.sublist_snoc[of xs ys a]
  unfolding Sublist.sublist_def Sublist.suffix_def is_sublist_def is_suffix_def
  by blast

lemma prefix_of_nil_inv: "xs is_a_prefix_of [] \<Longrightarrow> xs = []"
  by (auto simp: is_prefix_def)

lemma sublist_of_nil_inv: "xs is_a_sublist_of [] \<Longrightarrow> xs = []"
  by (auto simp: is_sublist_def)

lemma is_suffix_snoc_snoc_iff:
  "(xs @ [a]) is_a_suffix_of (ys @ [b]) \<longleftrightarrow> xs is_a_suffix_of ys \<and> a = b"
  by (auto simp: is_suffix_def append.assoc)

lemma prefix_length: "xs is_a_prefix_of ys \<Longrightarrow> length xs \<le> length ys"
  by (auto simp: is_prefix_def)

lemma suffix_length: "xs is_a_suffix_of ys \<Longrightarrow> length xs \<le> length ys"
  by (auto simp: is_suffix_def)

lemma presuffix_length: "presuffix xs ys \<Longrightarrow> length xs \<le> length ys"
  using prefix_length unfolding presuffix_def by blast

context
  fixes d :: 'a
begin

lemma prefix_iff:
  "xs is_a_prefix_of ys \<longleftrightarrow>
    length xs \<le> length ys \<and>
    (\<forall>i. 0 \<le> i \<and> i < length xs \<longrightarrow> rocq_nth i xs d = rocq_nth i ys d)"
proof
  assume "xs is_a_prefix_of ys"
  then show "length xs \<le> length ys \<and>
    (\<forall>i. 0 \<le> i \<and> i < length xs \<longrightarrow> rocq_nth i xs d = rocq_nth i ys d)"
    by (auto simp: is_prefix_def nth_append)
next
  assume H: "length xs \<le> length ys \<and>
    (\<forall>i. 0 \<le> i \<and> i < length xs \<longrightarrow> rocq_nth i xs d = rocq_nth i ys d)"
  have "xs = take (length xs) ys"
    using H by (intro nth_equalityI) auto
  then show "xs is_a_prefix_of ys" using prefix_ind_iff_positional by blast
qed

end

lemma prefix_iff':
  "xs is_a_prefix_of ys \<longleftrightarrow>
    length xs \<le> length ys \<and>
    (\<forall>d i. 0 \<le> i \<and> i < length xs \<longrightarrow> rocq_nth i xs d = rocq_nth i ys d)"
proof
  assume P: "xs is_a_prefix_of ys"
  show "length xs \<le> length ys \<and>
    (\<forall>d i. 0 \<le> i \<and> i < length xs \<longrightarrow> rocq_nth i xs d = rocq_nth i ys d)"
    using P prefix_iff[where xs=xs and ys=ys] by blast
next
  assume H: "length xs \<le> length ys \<and>
    (\<forall>d i. 0 \<le> i \<and> i < length xs \<longrightarrow> rocq_nth i xs d = rocq_nth i ys d)"
  show "xs is_a_prefix_of ys"
    using H prefix_iff[where xs=xs and ys=ys and d=undefined] by blast
qed

context
  fixes d :: 'a
begin

lemma suffix_iff:
  "xs is_a_suffix_of ys \<longleftrightarrow>
    length xs \<le> length ys \<and>
    (\<forall>i. 0 \<le> i \<and> i < length xs \<longrightarrow>
      rocq_nth (length xs - 1 - i) xs d = rocq_nth (length ys - 1 - i) ys d)"
proof -
  have R: "xs is_a_suffix_of ys \<longleftrightarrow> rev xs is_a_prefix_of rev ys"
    unfolding is_suffix_def is_prefix_def by (metis rev_append rev_rev_ident)
  have N: "\<And>zs i. i < length zs \<Longrightarrow>
    rocq_nth i (rev zs) d = rocq_nth (length zs - 1 - i) zs d"
  proof -
    fix zs :: "'a list" and i :: nat
    assume I: "i < length zs"
    have "length zs - 1 - i < length zs" using I by arith
    then show "rocq_nth i (rev zs) d = rocq_nth (length zs - 1 - i) zs d"
      using I by (simp add: rev_nth)
  qed
  show ?thesis
  proof
    assume S: "xs is_a_suffix_of ys"
    have P: "rev xs is_a_prefix_of rev ys" using R S by blast
    have L: "length xs \<le> length ys" using suffix_length[OF S] .
    show "length xs \<le> length ys \<and>
      (\<forall>i. 0 \<le> i \<and> i < length xs \<longrightarrow>
        rocq_nth (length xs - 1 - i) xs d = rocq_nth (length ys - 1 - i) ys d)"
    proof (intro conjI allI impI)
      show "length xs \<le> length ys" by fact
      fix i assume I: "0 \<le> i \<and> i < length xs"
      have J: "i < length ys" using I L by arith
      have E: "rocq_nth i (rev xs) d = rocq_nth i (rev ys) d"
        using P I unfolding prefix_iff[where d=d] by simp
      show "rocq_nth (length xs - 1 - i) xs d = rocq_nth (length ys - 1 - i) ys d"
        using E N[OF conjunct2[OF I]] N[OF J] by simp
    qed
  next
    assume H: "length xs \<le> length ys \<and>
      (\<forall>i. 0 \<le> i \<and> i < length xs \<longrightarrow>
        rocq_nth (length xs - 1 - i) xs d = rocq_nth (length ys - 1 - i) ys d)"
    have P: "rev xs is_a_prefix_of rev ys"
      unfolding prefix_iff[where d=d]
    proof (intro conjI allI impI)
      show "length (rev xs) \<le> length (rev ys)" using H by simp
      fix i assume I: "0 \<le> i \<and> i < length (rev xs)"
      have IX: "i < length xs" using I by simp
      have IY: "i < length ys" using H IX by arith
      have E: "rocq_nth (length xs - 1 - i) xs d = rocq_nth (length ys - 1 - i) ys d"
        using H IX by simp
      show "rocq_nth i (rev xs) d = rocq_nth i (rev ys) d"
        using E N[OF IX] N[OF IY] by simp
    qed
    show "xs is_a_suffix_of ys" using R P by blast
  qed
qed

end

lemma suffix_iff':
  "xs is_a_suffix_of ys \<longleftrightarrow>
    length xs \<le> length ys \<and>
    (\<forall>d i. 0 \<le> i \<and> i < length xs \<longrightarrow>
      rocq_nth (length xs - 1 - i) xs d = rocq_nth (length ys - 1 - i) ys d)"
proof
  assume P: "xs is_a_suffix_of ys"
  show "length xs \<le> length ys \<and>
    (\<forall>d i. 0 \<le> i \<and> i < length xs \<longrightarrow>
      rocq_nth (length xs - 1 - i) xs d = rocq_nth (length ys - 1 - i) ys d)"
    using P suffix_iff[where xs=xs and ys=ys] by blast
next
  assume H: "length xs \<le> length ys \<and>
    (\<forall>d i. 0 \<le> i \<and> i < length xs \<longrightarrow>
      rocq_nth (length xs - 1 - i) xs d = rocq_nth (length ys - 1 - i) ys d)"
  show "xs is_a_suffix_of ys"
    using H suffix_iff[where xs=xs and ys=ys and d=undefined] by blast
qed

lemma is_prefix_snoc_iff:
  "(xs @ [a]) is_a_prefix_of ys \<longleftrightarrow>
    length xs < length ys \<and> xs is_a_prefix_of ys \<and> a = rocq_nth (length xs) ys d"
  unfolding prefix_iff[where d=d]
  by (auto simp: nth_append less_Suc_eq; metis less_antisym)

lemma prefix_trans:
  "xs is_a_prefix_of ys \<Longrightarrow> ys is_a_prefix_of zs \<Longrightarrow> xs is_a_prefix_of zs"
  unfolding is_prefix_def by (metis append.assoc)

lemma suffix_trans:
  "xs is_a_suffix_of ys \<Longrightarrow> ys is_a_suffix_of zs \<Longrightarrow> xs is_a_suffix_of zs"
  unfolding is_suffix_def by (metis append.assoc)

lemma presuffix_trans:
  "presuffix xs ys \<Longrightarrow> presuffix ys zs \<Longrightarrow> presuffix xs zs"
  unfolding presuffix_def using prefix_trans suffix_trans by blast

lemma prefix_total_order:
  "xs is_a_prefix_of zs \<Longrightarrow> ys is_a_prefix_of zs \<Longrightarrow>
    length xs \<le> length ys \<Longrightarrow> xs is_a_prefix_of ys"
  using Sublist.prefix_length_prefix unfolding is_prefix_def Sublist.prefix_def by blast

lemma suffix_total_order:
  "xs is_a_suffix_of zs \<Longrightarrow> ys is_a_suffix_of zs \<Longrightarrow>
    length xs \<le> length ys \<Longrightarrow> xs is_a_suffix_of ys"
  using Sublist.suffix_length_suffix unfolding is_suffix_def Sublist.suffix_def by blast

lemma partial_match_total_order:
  "partial_match_res patn text xs \<Longrightarrow> partial_match_res patn text ys \<Longrightarrow>
    length xs \<le> length ys \<Longrightarrow> presuffix xs ys"
  unfolding partial_match_res_def presuffix_def
  using prefix_total_order suffix_total_order by blast

lemma partial_match_iff:
  "partial_match_res patn text res0 \<Longrightarrow> partial_bound_res patn text res0 \<Longrightarrow>
    partial_match_res patn text res \<longleftrightarrow> presuffix res res0"
  unfolding partial_bound_res_def
  using partial_match_total_order prefix_trans suffix_trans
  unfolding partial_match_res_def presuffix_def by blast

lemma partial_match_snoc_iff:
  "partial_match_res patn (text @ [ch]) res \<longleftrightarrow>
    res = [] \<or> (\<exists>res'. res = res' @ [ch] \<and> length res' < length patn \<and>
      rocq_nth (length res') patn d = ch \<and> partial_match_res patn text res')"
proof
  assume P: "partial_match_res patn (text @ [ch]) res"
  show "res = [] \<or> (\<exists>res'. res = res' @ [ch] \<and> length res' < length patn \<and>
    rocq_nth (length res') patn d = ch \<and> partial_match_res patn text res')"
  proof (cases res rule: rev_cases)
    case Nil then show ?thesis by simp
  next
    case (snoc rs a)
    have S: "rs is_a_suffix_of text" and A: "a = ch"
      using P unfolding snoc partial_match_res_def is_suffix_snoc_snoc_iff by auto
    have Q: "length rs < length patn \<and> rs is_a_prefix_of patn \<and>
      a = rocq_nth (length rs) patn d"
      using P unfolding snoc partial_match_res_def is_prefix_snoc_iff[where d=d] by blast
    show ?thesis using snoc S A Q unfolding partial_match_res_def by auto
  qed
next
  assume H: "res = [] \<or> (\<exists>res'. res = res' @ [ch] \<and> length res' < length patn \<and>
    rocq_nth (length res') patn d = ch \<and> partial_match_res patn text res')"
  then consider "res = []" | rs where "res = rs @ [ch]" "length rs < length patn"
    "rocq_nth (length rs) patn d = ch" "partial_match_res patn text rs" by blast
  then show "partial_match_res patn (text @ [ch]) res"
  proof cases
    case 1 then show ?thesis by (simp add: partial_match_res_def is_prefix_def is_suffix_def)
  next
    case 2
    then show ?thesis
      by (auto simp: partial_match_res_def is_prefix_snoc_iff[where d=d] is_suffix_snoc_snoc_iff)
  qed
qed

lemma prefix_iff_sublist:
  "xs is_a_prefix_of ys \<longleftrightarrow> (\<exists>j. j = length xs \<and> xs = Nsublist 0 j ys)"
proof
  assume "xs is_a_prefix_of ys"
  then obtain zs where E: "ys = xs @ zs" unfolding is_prefix_def by blast
  show "\<exists>j. j = length xs \<and> xs = Nsublist 0 j ys"
    by (rule exI[where x="length xs"]) (simp add: E Nsublist_def)
next
  assume "\<exists>j. j = length xs \<and> xs = Nsublist 0 j ys"
  then have "xs = take (length xs) ys" by (simp add: Nsublist_def)
  then show "xs is_a_prefix_of ys" using prefix_ind_iff_positional by blast
qed

lemma suffix_iff_sublist:
  "xs is_a_suffix_of ys \<longleftrightarrow>
    (\<exists>i. i = length ys - length xs \<and> xs = Nsublist i (length ys) ys)"
proof
  assume "xs is_a_suffix_of ys"
  then obtain zs where E: "ys = zs @ xs" unfolding is_suffix_def by blast
  show "\<exists>i. i = length ys - length xs \<and> xs = Nsublist i (length ys) ys"
    by (rule exI[where x="length zs"]) (simp add: E Nsublist_def)
next
  assume "\<exists>i. i = length ys - length xs \<and> xs = Nsublist i (length ys) ys"
  then obtain i where "xs = drop i ys" by (auto simp: Nsublist_def)
  then show "xs is_a_suffix_of ys" using suffix_ind_iff_positional by blast
qed

lemma nil_prefix: "[] is_a_prefix_of xs" by (simp add: is_prefix_def)
lemma nil_suffix: "[] is_a_suffix_of xs" by (simp add: is_suffix_def)
lemma nil_presuffix: "presuffix [] xs" by (simp add: presuffix_def nil_prefix nil_suffix)
lemma presuffix_nil_iff: "presuffix xs [] \<longleftrightarrow> xs = []"
  by (auto simp: presuffix_def is_prefix_def is_suffix_def)
lemma partial_match_nil: "partial_match_res patn text []"
  by (simp add: partial_match_res_def nil_prefix nil_suffix)

lemma presuffix_partial_match:
  "partial_match_res p t xs \<Longrightarrow> presuffix ys xs \<Longrightarrow> partial_match_res p t ys"
  unfolding partial_match_res_def presuffix_def using prefix_trans suffix_trans by blast

lemma prefix_app_iff:
  "xs is_a_prefix_of ys \<longleftrightarrow>
    length xs \<le> length ys \<and> xs is_a_prefix_of (ys @ zs)"
proof
  assume P: "xs is_a_prefix_of ys"
  have L: "length xs \<le> length ys" by (rule prefix_length[OF P])
  have Q: "xs is_a_prefix_of (ys @ zs)"
    using P unfolding is_prefix_def by (metis append.assoc)
  show "length xs \<le> length ys \<and> xs is_a_prefix_of (ys @ zs)" using L Q by blast
next
  assume H: "length xs \<le> length ys \<and> xs is_a_prefix_of (ys @ zs)"
  have P: "ys is_a_prefix_of (ys @ zs)" by (auto simp: is_prefix_def)
  show "xs is_a_prefix_of ys" by (rule prefix_total_order[OF conjunct2[OF H] P conjunct1[OF H]])
qed

lemma suffix_app_iff:
  "xs is_a_suffix_of ys \<longleftrightarrow>
    length xs \<le> length ys \<and> xs is_a_suffix_of (zs @ ys)"
proof
  assume P: "xs is_a_suffix_of ys"
  have L: "length xs \<le> length ys" by (rule suffix_length[OF P])
  have Q: "xs is_a_suffix_of (zs @ ys)"
    using P unfolding is_suffix_def by (metis append.assoc)
  show "length xs \<le> length ys \<and> xs is_a_suffix_of (zs @ ys)" using L Q by blast
next
  assume H: "length xs \<le> length ys \<and> xs is_a_suffix_of (zs @ ys)"
  have P: "ys is_a_suffix_of (zs @ ys)" by (auto simp: is_suffix_def)
  show "xs is_a_suffix_of ys" by (rule suffix_total_order[OF conjunct2[OF H] P conjunct1[OF H]])
qed

lemma prefix_sublist_iff:
  "0 \<le> i \<and> i \<le> length xs \<Longrightarrow>
    ys is_a_prefix_of (Nsublist 0 i xs) \<longleftrightarrow>
    length ys \<le> i \<and> ys is_a_prefix_of xs"
  unfolding Nsublist_def using prefix_app_iff[of ys "take i xs" "drop i xs"] by simp

lemma suffix_sublist_cons_iff:
  assumes I: "1 \<le> i \<and> i \<le> length xs"
  shows "ys is_a_suffix_of (Nsublist 1 i xs) \<longleftrightarrow>
    length ys \<le> i - 1 \<and> ys is_a_suffix_of (Nsublist 0 i xs)"
proof -
  have L: "length (take i xs) = i" using I by simp
  show ?thesis
    using suffix_app_iff[of ys "drop 1 (take i xs)" "take 1 (take i xs)"]
    by (simp only: Nsublist_def drop_0 length_drop L append_take_drop_id)
qed

no_notation is_prefix (infix "is'_a'_prefix'_of" 50)
no_notation is_suffix (infix "is'_a'_suffix'_of" 50)
no_notation is_sublist (infix "is'_a'_sublist'_of" 50)

end
