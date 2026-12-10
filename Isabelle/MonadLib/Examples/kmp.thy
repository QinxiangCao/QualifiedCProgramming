theory kmp
  imports MonadLib.StateRelMonadErr ListLib.Length "HOL-Library.Sublist"
begin

hide_const (open) default

definition inner_body :: "'a \<Rightarrow> 'a list \<Rightarrow> int list \<Rightarrow> 'a \<Rightarrow> int \<Rightarrow> (unit,(int,int) CntOrBrk) program" where
  "inner_body default str vnext ch j = MonadErr.bind (assert (0 \<le> j \<and> j < Zlength str)) (\<lambda>_.
    MonadErr.bind (assert (j < Zlength vnext)) (\<lambda>_.
      choice (MonadErr.bind (testPure (ch = Znth j str default)) (\<lambda>_. break (j+1)))
        (MonadErr.bind (testPure (ch \<noteq> Znth j str default)) (\<lambda>_.
          choice (MonadErr.bind (testPure (j=0)) (\<lambda>_. break 0))
            (MonadErr.bind (testPure (j\<noteq>0)) (\<lambda>_. continue (Znth (j-1) vnext 0)))))))"

definition inner_loop where "inner_loop default str vnext ch = repeat_break (inner_body default str vnext ch)"

definition constr_body :: "'a \<Rightarrow> 'a list \<Rightarrow> int \<Rightarrow> int list \<times> int \<Rightarrow> (unit,int list \<times> int) program" where
  "constr_body default str i = (\<lambda>(vnext,j). MonadErr.bind (assert (i < Zlength str)) (\<lambda>_.
    let ch = Znth i str default in
    MonadErr.bind (inner_loop default str vnext ch j) (\<lambda>j'. MonadErr.ret (vnext@[j'],j'))))"

definition constr_loop :: "'a \<Rightarrow> 'a list \<Rightarrow> (unit,int list) program" where
  "constr_loop default str = MonadErr.bind (range_iter 1 (Zlength str) (constr_body default str) ([0],0))
    (\<lambda>(vnext,j). MonadErr.ret vnext)"

definition match_body :: "'a \<Rightarrow> 'a list \<Rightarrow> 'a list \<Rightarrow> int list \<Rightarrow> int \<Rightarrow> int \<Rightarrow> (unit,(int,int) CntOrBrk) program" where
  "match_body default patn text vnext i j = MonadErr.bind (assert (i < Zlength text)) (\<lambda>_.
    let ch = Znth i text default in
    MonadErr.bind (inner_loop default patn vnext ch j) (\<lambda>j'.
      choice (MonadErr.bind (testPure (j'=Zlength patn)) (\<lambda>_. break (i-Zlength patn+1)))
        (MonadErr.bind (testPure (j'<Zlength patn)) (\<lambda>_. continue j'))))"

definition match_loop :: "'a \<Rightarrow> 'a list \<Rightarrow> 'a list \<Rightarrow> int list \<Rightarrow> (unit,int option) program" where
  "match_loop default patn text vnext = MonadErr.bind
    (range_iter_break 0 (Zlength text) (match_body default patn text vnext) 0)
    (\<lambda>res. case res of by_continue _ \<Rightarrow> MonadErr.ret None | by_break i \<Rightarrow> MonadErr.ret (Some i))"

definition is_prefix :: "'a list \<Rightarrow> 'a list \<Rightarrow> bool" where "is_prefix l1 l2 \<longleftrightarrow> (\<exists>l. l2=l1@l)"
definition is_suffix :: "'a list \<Rightarrow> 'a list \<Rightarrow> bool" where "is_suffix l1 l2 \<longleftrightarrow> (\<exists>l. l2=l@l1)"
definition presuffix where "presuffix l1 l2 \<longleftrightarrow> is_prefix l1 l2 \<and> is_suffix l1 l2"
definition partial_match_result where "partial_match_result patn text res \<longleftrightarrow> is_suffix res text \<and> is_prefix res patn"
definition best_partial_match_result where
  "best_partial_match_result patn text res \<longleftrightarrow> partial_match_result patn text res \<and>
    (\<forall>res'. partial_match_result patn text res' \<longrightarrow> Zlength res' \<le> Zlength res)"
definition proper_presuffix where "proper_presuffix l1 l2 \<longleftrightarrow> presuffix l1 l2 \<and> Zlength l1 < Zlength l2"
definition max_proper_presuffix where "max_proper_presuffix l1 l2 \<longleftrightarrow> proper_presuffix l1 l2 \<and>
  (\<forall>l3. proper_presuffix l3 l2 \<longrightarrow> presuffix l3 l1)"
definition is_prefix_func :: "int list \<Rightarrow> 'a list \<Rightarrow> bool" where
  "is_prefix_func vnext patn \<longleftrightarrow> (\<forall>i0. 0 \<le> i0 \<and> i0 < Zlength vnext \<longrightarrow>
    (0 \<le> Znth i0 vnext 0 \<and> Znth i0 vnext 0 \<le> i0) \<and>
    max_proper_presuffix (Positional.sublist 0 (Znth i0 vnext 0) patn) (Positional.sublist 0 (i0+1) patn))"

lemma prefix_HOL: "is_prefix xs ys \<longleftrightarrow> prefix xs ys"
  by (auto simp: is_prefix_def prefix_def)
lemma suffix_HOL: "is_suffix xs ys \<longleftrightarrow> suffix xs ys"
  by (auto simp: is_suffix_def suffix_def)

lemma is_suffix_snoc_snoc_iff:
  "is_suffix (l1@[a1]) (l2@[a2]) \<longleftrightarrow> is_suffix l1 l2 \<and> a1=a2"
  by (auto simp: suffix_HOL)
lemma prefix_Zlength: "is_prefix l1 l2 \<Longrightarrow> Zlength l1 \<le> Zlength l2"
  using prefix_length_le by (auto simp: prefix_HOL)
lemma suffix_Zlength: "is_suffix l1 l2 \<Longrightarrow> Zlength l1 \<le> Zlength l2"
  using suffix_length_le by (auto simp: suffix_HOL)
lemma presuffix_Zlength: "presuffix l1 l2 \<Longrightarrow> Zlength l1 \<le> Zlength l2"
  unfolding presuffix_def by (blast intro: prefix_Zlength)

lemma prefix_take: "is_prefix xs ys \<longleftrightarrow> xs=take (length xs) ys"
proof
  assume "is_prefix xs ys"
  then obtain zs where "ys=xs@zs" by (auto simp: is_prefix_def)
  then show "xs=take (length xs) ys" by simp
next
  assume eq: "xs=take (length xs) ys"
  have "ys=xs@drop (length xs) ys" using eq append_take_drop_id[of "length xs" ys] by metis
  then show "is_prefix xs ys" by (auto simp: is_prefix_def)
qed

lemma prefix_nth:
  "is_prefix xs ys \<longleftrightarrow> length xs \<le> length ys \<and> (\<forall>n<length xs. xs!n=ys!n)"
proof
  assume "is_prefix xs ys"
  then obtain zs where "ys=xs@zs" unfolding is_prefix_def by blast
  then show "length xs \<le> length ys \<and> (\<forall>n<length xs. xs!n=ys!n)" by (simp add: nth_append)
next
  assume H: "length xs \<le> length ys \<and> (\<forall>n<length xs. xs!n=ys!n)"
  have "xs=take (length xs) ys" by (rule nth_equalityI) (use H in auto)
  then show "is_prefix xs ys" by (simp add: prefix_take)
qed

lemma prefix_iff:
  fixes default l1 l2
  shows "is_prefix l1 l2 \<longleftrightarrow> Zlength l1 \<le> Zlength l2 \<and>
    (\<forall>i. 0 \<le> i \<and> i < Zlength l1 \<longrightarrow> Znth i l1 default=Znth i l2 default)"
proof -
  have indices: "(\<forall>n<length l1. l1!n=l2!n) \<longleftrightarrow>
    (\<forall>i. 0 \<le> i \<and> i < Zlength l1 \<longrightarrow> Znth i l1 default=Znth i l2 default)"
    if bounds: "length l1 \<le> length l2"
  proof
    assume H: "\<forall>n<length l1. l1!n=l2!n"
    show "\<forall>i. 0 \<le> i \<and> i < Zlength l1 \<longrightarrow> Znth i l1 default=Znth i l2 default"
      using H bounds by (auto simp: Znth_def nat_less_iff)
  next
    assume H: "\<forall>i. 0 \<le> i \<and> i < Zlength l1 \<longrightarrow> Znth i l1 default=Znth i l2 default"
    have "l1!n=l2!n" if "n<length l1" for n
      using H[THEN spec, of "int n"] bounds that by (simp add: Znth_def)
    then show "\<forall>n<length l1. l1!n=l2!n" by blast
  qed
  show ?thesis using indices by (auto simp: prefix_nth)
qed

lemma prefix_iff':
  "is_prefix l1 l2 \<longleftrightarrow> Zlength l1 \<le> Zlength l2 \<and>
    (\<forall>default i. 0 \<le> i \<and> i < Zlength l1 \<longrightarrow> Znth i l1 default=Znth i l2 default)"
  using prefix_iff by metis

lemma suffix_reverse: "is_suffix xs ys \<longleftrightarrow> is_prefix (rev xs) (rev ys)"
  by (simp add: suffix_HOL prefix_HOL suffix_to_prefix)

lemma suffix_nth:
  "is_suffix xs ys \<longleftrightarrow> length xs \<le> length ys \<and>
    (\<forall>n<length xs. xs!(length xs-Suc n)=ys!(length ys-Suc n))"
  by (auto simp: suffix_reverse prefix_nth rev_nth)

lemma suffix_iff:
  fixes default l1 l2
  shows "is_suffix l1 l2 \<longleftrightarrow> Zlength l1 \<le> Zlength l2 \<and>
    (\<forall>i. 0 \<le> i \<and> i < Zlength l1 \<longrightarrow>
      Znth (Zlength l1-1-i) l1 default=Znth (Zlength l2-1-i) l2 default)"
proof -
  have index: "Znth (Zlength xs-1-int n) xs default=xs!(length xs-Suc n)"
    if "n<length xs" for xs n
    using that by (auto simp: Znth_def nat_diff_distrib)
  have same: "(\<forall>n<length l1. l1!(length l1-Suc n)=l2!(length l2-Suc n)) \<longleftrightarrow>
    (\<forall>i. 0 \<le> i \<and> i < Zlength l1 \<longrightarrow>
      Znth (Zlength l1-1-i) l1 default=Znth (Zlength l2-1-i) l2 default)"
    if bounds: "length l1 \<le> length l2"
  proof
    assume H: "\<forall>n<length l1. l1!(length l1-Suc n)=l2!(length l2-Suc n)"
    show "\<forall>i. 0 \<le> i \<and> i < Zlength l1 \<longrightarrow>
      Znth (Zlength l1-1-i) l1 default=Znth (Zlength l2-1-i) l2 default"
    proof (intro allI impI)
      fix i assume i: "0 \<le> i \<and> i<Zlength l1"
      have n: "nat i<length l1" "nat i<length l2" using i bounds by auto
      show "Znth (Zlength l1-1-i) l1 default=Znth (Zlength l2-1-i) l2 default"
        using H n index[OF n(1)] index[OF n(2)] i by auto
    qed
  next
    assume H: "\<forall>i. 0 \<le> i \<and> i < Zlength l1 \<longrightarrow>
      Znth (Zlength l1-1-i) l1 default=Znth (Zlength l2-1-i) l2 default"
    have "l1!(length l1-Suc n)=l2!(length l2-Suc n)" if n: "n<length l1" for n
    proof -
      have n2: "n<length l2" using bounds n by linarith
      show ?thesis using H[THEN spec, of "int n"] index[OF n] index[OF n2] n by simp
    qed
    then show "\<forall>n<length l1. l1!(length l1-Suc n)=l2!(length l2-Suc n)" by blast
  qed
  show ?thesis using same by (auto simp: suffix_nth)
qed

lemma suffix_iff':
  "is_suffix l1 l2 \<longleftrightarrow> Zlength l1 \<le> Zlength l2 \<and>
    (\<forall>default i. 0 \<le> i \<and> i < Zlength l1 \<longrightarrow>
      Znth (Zlength l1-1-i) l1 default=Znth (Zlength l2-1-i) l2 default)"
  using suffix_iff by metis

lemma is_prefix_snoc_iff:
  fixes default l1 l2 a
  shows "is_prefix (l1@[a]) l2 \<longleftrightarrow> Zlength l1 < Zlength l2 \<and>
    is_prefix l1 l2 \<and> a=Znth (Zlength l1) l2 default"
proof
  assume H: "is_prefix (l1@[a]) l2"
  then obtain xs where "l2=(l1@[a])@xs" unfolding is_prefix_def by blast
  then show "Zlength l1 < Zlength l2 \<and> is_prefix l1 l2 \<and> a=Znth (Zlength l1) l2 default"
    by (auto simp: is_prefix_def Znth_def nth_append)
next
  assume H: "Zlength l1 < Zlength l2 \<and> is_prefix l1 l2 \<and> a=Znth (Zlength l1) l2 default"
  then obtain xs where xs: "l2=l1@xs" unfolding is_prefix_def by blast
  have "xs\<noteq>[]" using H xs by auto
  then obtain x ys where shape: "xs=x#ys" by (cases xs) auto
  have "a=x" using H xs shape by (simp add: Znth_def nth_append)
  then show "is_prefix (l1@[a]) l2" unfolding is_prefix_def using xs shape by auto
qed

lemma prefix_trans: "is_prefix l1 l2 \<Longrightarrow> is_prefix l2 l3 \<Longrightarrow> is_prefix l1 l3"
  unfolding is_prefix_def by (metis append_assoc)
lemma suffix_trans: "is_suffix l1 l2 \<Longrightarrow> is_suffix l2 l3 \<Longrightarrow> is_suffix l1 l3"
  unfolding is_suffix_def by (metis append_assoc)
lemma presuffix_trans: "presuffix l1 l2 \<Longrightarrow> presuffix l2 l3 \<Longrightarrow> presuffix l1 l3"
  unfolding presuffix_def by (blast intro: prefix_trans suffix_trans)
lemma prefix_total_order:
  "is_prefix l1 l \<Longrightarrow> is_prefix l2 l \<Longrightarrow> Zlength l1 \<le> Zlength l2 \<Longrightarrow> is_prefix l1 l2"
  using prefix_length_prefix by (auto simp: prefix_HOL)
lemma suffix_total_order:
  "is_suffix l1 l \<Longrightarrow> is_suffix l2 l \<Longrightarrow> Zlength l1 \<le> Zlength l2 \<Longrightarrow> is_suffix l1 l2"
  using suffix_length_suffix by (auto simp: suffix_HOL)
lemma partial_match_result_total_order:
  "partial_match_result patn text l1 \<Longrightarrow> partial_match_result patn text l2 \<Longrightarrow>
    Zlength l1 \<le> Zlength l2 \<Longrightarrow> presuffix l1 l2"
  unfolding partial_match_result_def presuffix_def by (blast intro: prefix_total_order suffix_total_order)
lemma partial_match_result_iff:
  assumes best: "best_partial_match_result patn text res0"
  shows "partial_match_result patn text res \<longleftrightarrow> presuffix res res0"
proof
  assume H: "partial_match_result patn text res"
  have base: "partial_match_result patn text res0" using best by (simp add: best_partial_match_result_def)
  have len: "Zlength res\<le>Zlength res0" using H best unfolding best_partial_match_result_def by blast
  show "presuffix res res0" by (rule partial_match_result_total_order[OF H base len])
next
  assume H: "presuffix res res0"
  show "partial_match_result patn text res" using H best
    unfolding best_partial_match_result_def partial_match_result_def presuffix_def
    by (blast intro: prefix_trans suffix_trans)
qed

lemma partial_match_result_snoc_iff:
  fixes default res patn "text" ch
  shows "partial_match_result patn (text@[ch]) res \<longleftrightarrow> res=[] \<or>
    (\<exists>res'. res=res'@[ch] \<and> Zlength res'<Zlength patn \<and>
      Znth (Zlength res') patn default=ch \<and> partial_match_result patn text res')"
proof -
  have empty: "is_prefix [] patn" by (simp add: is_prefix_def)
  show ?thesis using empty
    by (auto simp: partial_match_result_def suffix_HOL is_prefix_snoc_iff[where default=default])
qed

lemma sublist_one_ele:
  fixes i "text" ch default
  shows "0 \<le> i \<and> i<Zlength text \<Longrightarrow> ch=Znth i text default \<Longrightarrow>
    Positional.sublist 0 i text@[ch]=Positional.sublist 0 (i+1) text"
  by (auto simp: Positional.sublist_def Znth_def nat_add_distrib take_Suc_conv_app_nth)
lemma sublist_one_ele':
  "0 \<le> i \<and> i<Zlength text \<Longrightarrow>
    Positional.sublist 0 (i+1) text=Positional.sublist 0 i text@[Znth i text default]"
  by (rule sym; rule sublist_one_ele) auto
lemma sublist_single':
  "0<n \<and> n \<le> int (length l) \<Longrightarrow> Positional.sublist (n-1) n l=[Znth (n-1) l a]"
  by (auto simp: Positional.sublist_def Znth_def nat_diff_distrib drop_take nth_drop take_Suc_conv_app_nth)
lemma prefix_iff_sublist:
  "is_prefix l1 l2 \<longleftrightarrow> (\<exists>j. 0 \<le> j \<and> j \<le> Zlength l2 \<and> l1=Positional.sublist 0 j l2)"
proof
  assume H: "is_prefix l1 l2"
  show "\<exists>j. 0 \<le> j \<and> j \<le> Zlength l2 \<and> l1=Positional.sublist 0 j l2"
    by (rule exI[where x="Zlength l1"]) (use H prefix_Zlength[OF H] in \<open>auto simp: prefix_take Positional.sublist_def\<close>)
next
  assume "\<exists>j. 0 \<le> j \<and> j \<le> Zlength l2 \<and> l1=Positional.sublist 0 j l2"
  then show "is_prefix l1 l2" by (auto simp: Positional.sublist_def prefix_HOL intro: take_is_prefix)
qed
lemma nil_prefix: "is_prefix [] l" by (simp add: prefix_HOL)
lemma nil_suffix: "is_suffix [] l" by (simp add: suffix_HOL)
lemma nil_presuffix: "presuffix [] l" by (simp add: presuffix_def nil_prefix nil_suffix)
lemma presuffix_nil_iff: "presuffix l [] \<longleftrightarrow> l=[]" by (simp add: presuffix_def prefix_HOL suffix_HOL)
lemma partial_match_nil: "partial_match_result patn text []" by (simp add: partial_match_result_def nil_prefix nil_suffix)
lemma Zlength_nonnil: "l\<noteq>[] \<longleftrightarrow> Zlength l>0" by simp

definition jrange :: "int \<Rightarrow> 'a list \<Rightarrow> bool" where "jrange j array \<longleftrightarrow> 0 \<le> j \<and> j<Zlength array"

lemma inner_continue_spec:
  assumes bounds: "0 \<le> j" "j<Zlength patn" "j<Zlength vnext"
    and fallback: "ch\<noteq>Znth j patn default \<Longrightarrow> j\<noteq>0 \<Longrightarrow> R (Znth (j-1) vnext 0)"
  shows "Hoare (\<lambda>_. True) (MonadErr.bind (inner_body default patn vnext ch j) continue_case) (\<lambda>j' _. R j')"
  using bounds fallback
  by (auto simp: Hoare_def inner_body_def MonadErr.bind_def MonadErr.nrm_nrm_def MonadErr.nrm_err_def
      assert_def testPure_def choice_def break_def continue_def continue_case_def
      ProgramPO.bot_def MonadErr.ret_def split: CntOrBrk.splits; metis CntOrBrk.exhaust)

lemma inner_break_spec:
  assumes bounds: "0 \<le> j" "j<Zlength patn" "j<Zlength vnext"
    and matched: "ch=Znth j patn default \<Longrightarrow> R (j+1)"
    and zero: "ch\<noteq>Znth j patn default \<Longrightarrow> j=0 \<Longrightarrow> R 0"
  shows "Hoare (\<lambda>_. True) (MonadErr.bind (inner_body default patn vnext ch j) break_case) (\<lambda>j' _. R j')"
  using bounds matched zero
  by (auto simp: Hoare_def inner_body_def MonadErr.bind_def MonadErr.nrm_nrm_def MonadErr.nrm_err_def
      assert_def testPure_def choice_def break_def continue_def break_case_def
      ProgramPO.bot_def MonadErr.ret_def split: CntOrBrk.splits; metis CntOrBrk.exhaust)

lemma inner_jrange_inv:
  fixes default patn "text" vnext i j
  assumes len: "Zlength vnext \<le> Zlength patn"
    and table: "\<And>i0. 0 \<le> i0 \<and> i0<Zlength vnext \<Longrightarrow> 0 \<le> Znth i0 vnext 0 \<and> Znth i0 vnext 0<Zlength vnext"
    and range: "jrange j vnext"
  shows "Hoare (\<lambda>_. True) (MonadErr.bind (inner_body default patn vnext (Znth i text default) j) continue_case)
    (\<lambda>j' _. jrange j' vnext)"
proof (rule inner_continue_spec)
  show "0\<le>j" using range by (simp add: jrange_def)
  show "j<Zlength patn" using range len unfolding jrange_def by linarith
  show "j<Zlength vnext" using range by (simp add: jrange_def)
next
  assume "Znth i text default\<noteq>Znth j patn default" and nz: "j\<noteq>0"
  have bounds: "0\<le>j-1 \<and> j-1<Zlength vnext" using range nz unfolding jrange_def by linarith
  show "jrange (Znth (j-1) vnext 0) vnext" using table[OF bounds] by (simp add: jrange_def)
qed

lemma inner_pre_derive_jrange:
  "is_prefix_func vnext patn \<Longrightarrow> 0 \<le> i0 \<and> i0<Zlength vnext \<Longrightarrow>
    0 \<le> Znth i0 vnext 0 \<and> Znth i0 vnext 0<Zlength vnext"
  unfolding is_prefix_func_def by (metis order_le_less_trans)
lemma inner_jrange_brk1: "jrange j vnext \<Longrightarrow> 0 \<le> j+1 \<and> j+1 \<le> Zlength vnext"
  by (auto simp: jrange_def)
lemma inner_jrange_brk2: "0 \<le> (0::int) \<and> 0 \<le> Zlength vnext" by simp
lemma constr_pre_jrange: "jrange 0 [0::int]" by (simp add: jrange_def)
lemma constr_inner_post_jrange:
  "0 \<le> j \<and> j \<le> Zlength vnext \<Longrightarrow> jrange j (vnext@[j])"
  by (simp add: jrange_def)
lemma match_pre_jrange:
  "patn\<noteq>[] \<Longrightarrow> Zlength vnext=Zlength patn \<Longrightarrow> jrange 0 vnext"
  by (simp add: jrange_def)
lemma match_inner_post_jrange:
  "Zlength vnext=Zlength patn \<Longrightarrow> 0 \<le> j \<and> j \<le> Zlength vnext \<Longrightarrow>
    j<Zlength patn \<Longrightarrow> jrange j vnext"
  by (simp add: jrange_def)

lemma slice_length:
  assumes lower: "0 \<le> n" and upper: "n \<le> Zlength xs"
  shows "Zlength (Positional.sublist 0 n xs)=n"
proof -
  have bound: "nat n\<le>length xs" using upper by (simp add: nat_le_iff)
  show ?thesis using lower bound by (simp add: Positional.sublist_def)
qed
lemmas slice_length_native = slice_length[unfolded Zlength_def]
lemma slice_prefix: "is_prefix (Positional.sublist 0 n xs) xs"
  by (simp add: Positional.sublist_def prefix_HOL take_is_prefix)
lemma prefix_as_slice: "is_prefix xs ys \<Longrightarrow> xs=Positional.sublist 0 (Zlength xs) ys"
  by (simp add: prefix_take Positional.sublist_def)
lemma partial_trans:
  "presuffix xs ys \<Longrightarrow> partial_match_result patn text ys \<Longrightarrow> partial_match_result patn text xs"
  unfolding presuffix_def partial_match_result_def by (blast intro: prefix_trans suffix_trans)
lemma prefix_table_link:
  "is_prefix_func vnext patn \<Longrightarrow> 0<j \<Longrightarrow> j\<le>Zlength vnext \<Longrightarrow>
    max_proper_presuffix (Positional.sublist 0 (Znth (j-1) vnext 0) patn) (Positional.sublist 0 j patn)"
  unfolding is_prefix_func_def by (drule spec[where x="j-1"]) auto

definition partial_match_inv where
  "partial_match_inv patn text i j \<longleftrightarrow> partial_match_result patn (Positional.sublist 0 i text) (Positional.sublist 0 j patn)"
lemma inner_pre_partial_match_inv:
  "best_partial_match_result patn (Positional.sublist 0 i text) (Positional.sublist 0 j patn) \<Longrightarrow> partial_match_inv patn text i j"
  by (simp add: best_partial_match_result_def partial_match_inv_def)

lemma inner_partial_match_inv:
  assumes len: "Zlength vnext \<le> Zlength patn" and table: "is_prefix_func vnext patn"
    and best: "best_partial_match_result patn (Positional.sublist 0 i text) (Positional.sublist 0 j_pre patn)"
    and range: "jrange j vnext" and inv: "partial_match_inv patn text i j"
  shows "Hoare (\<lambda>_. True) (MonadErr.bind (inner_body default patn vnext (Znth i text default) j) continue_case)
    (\<lambda>j' _. partial_match_inv patn text i j')"
proof (rule inner_continue_spec)
  show "0\<le>j" "j<Zlength patn" "j<Zlength vnext" using range len unfolding jrange_def by auto
next
  assume "Znth i text default \<noteq> Znth j patn default" and nz: "j\<noteq>0"
  have link: "presuffix (Positional.sublist 0 (Znth (j-1) vnext 0) patn) (Positional.sublist 0 j patn)"
    using prefix_table_link[OF table, of j] range nz by (auto simp: jrange_def max_proper_presuffix_def proper_presuffix_def)
  show "partial_match_inv patn text i (Znth (j-1) vnext 0)"
    using partial_trans[OF link] inv by (simp add: partial_match_inv_def)
qed

definition presuffix_inv where
  "presuffix_inv default patn text i j \<longleftrightarrow> (\<forall>j0. 0<j0 \<and> j0\<le>Zlength patn \<longrightarrow>
    (partial_match_result patn (Positional.sublist 0 (i+1) text) (Positional.sublist 0 j0 patn) \<longleftrightarrow>
      Znth (j0-1) patn default=Znth i text default \<and>
      presuffix (Positional.sublist 0 (j0-1) patn) (Positional.sublist 0 j patn)))"

lemma partial_slice_snoc:
  assumes bounds: "0<n" "n\<le>Zlength patn"
  shows "partial_match_result patn (text@[ch]) (Positional.sublist 0 n patn) \<longleftrightarrow>
    Znth (n-1) patn default=ch \<and> partial_match_result patn text (Positional.sublist 0 (n-1) patn)"
proof -
  have prefix: "is_prefix (Positional.sublist 0 n patn) patn" by (rule slice_prefix)
  have step: "Positional.sublist 0 n patn=Positional.sublist 0 (n-1) patn@[Znth (n-1) patn default]"
    using sublist_one_ele'[of "n-1" patn default] bounds by auto
  show ?thesis using prefix slice_prefix[of "n-1" patn]
    by (auto simp: partial_match_result_def step is_suffix_snoc_snoc_iff)
qed

lemma inner_pre_presuffix_inv:
  assumes len: "Zlength vnext \<le> Zlength patn" and index: "0\<le>i \<and> i<Zlength text"
    and best: "best_partial_match_result patn (Positional.sublist 0 i text) (Positional.sublist 0 j patn)"
  shows "presuffix_inv default patn text i j"
  unfolding presuffix_inv_def
  using partial_slice_snoc[of _ patn "Positional.sublist 0 i text" "Znth i text default" default]
    partial_match_result_iff[OF best] sublist_one_ele'[OF index, of default]
  by auto

lemma fallback_presuffix:
  assumes table: "is_prefix_func vnext patn" and range: "0<j" "j<Zlength vnext"
    and len: "Zlength vnext\<le>Zlength patn"
    and n: "0<n" "n\<le>Zlength patn"
    and mismatch: "Znth j patn default\<noteq>ch"
  shows "(Znth (n-1) patn default=ch \<and> presuffix (Positional.sublist 0 (n-1) patn) (Positional.sublist 0 j patn)) \<longleftrightarrow>
    (Znth (n-1) patn default=ch \<and> presuffix (Positional.sublist 0 (n-1) patn) (Positional.sublist 0 (Znth (j-1) vnext 0) patn))"
proof -
  have max: "max_proper_presuffix (Positional.sublist 0 (Znth (j-1) vnext 0) patn) (Positional.sublist 0 j patn)"
    by (rule prefix_table_link[OF table range(1)]) (use range in auto)
  have lengths: "Zlength (Positional.sublist 0 (n-1) patn)=n-1" "Zlength (Positional.sublist 0 j patn)=j"
    using n range len by (auto intro!: slice_length_native)
  show ?thesis
  proof
    assume H: "Znth (n-1) patn default=ch \<and> presuffix (Positional.sublist 0 (n-1) patn) (Positional.sublist 0 j patn)"
    have le: "n-1\<le>j" using presuffix_Zlength[OF H[THEN conjunct2]] lengths by simp
    have ne: "n-1\<noteq>j" using mismatch H by auto
    have proper: "proper_presuffix (Positional.sublist 0 (n-1) patn) (Positional.sublist 0 j patn)"
      using H le ne lengths by (auto simp: proper_presuffix_def)
    show "Znth (n-1) patn default=ch \<and> presuffix (Positional.sublist 0 (n-1) patn) (Positional.sublist 0 (Znth (j-1) vnext 0) patn)"
      using H max proper by (auto simp: max_proper_presuffix_def)
  next
    assume H: "Znth (n-1) patn default=ch \<and> presuffix (Positional.sublist 0 (n-1) patn) (Positional.sublist 0 (Znth (j-1) vnext 0) patn)"
    show "Znth (n-1) patn default=ch \<and> presuffix (Positional.sublist 0 (n-1) patn) (Positional.sublist 0 j patn)"
      using H max unfolding max_proper_presuffix_def proper_presuffix_def by (blast intro: presuffix_trans)
  qed
qed

lemma inner_presuffix_inv:
  assumes len: "Zlength vnext\<le>Zlength patn" and table: "is_prefix_func vnext patn"
    and range: "jrange j vnext" and inv: "presuffix_inv default patn text i j"
  shows "Hoare (\<lambda>_. True) (MonadErr.bind (inner_body default patn vnext (Znth i text default) j) continue_case)
    (\<lambda>j' _. presuffix_inv default patn text i j')"
proof (rule inner_continue_spec)
  show "0\<le>j" "j<Zlength patn" "j<Zlength vnext" using range len by (auto simp: jrange_def)
next
  assume neq: "Znth i text default\<noteq>Znth j patn default" and nz: "j\<noteq>0"
  have pos: "0<j" and lt: "j<Zlength vnext" using range nz unfolding jrange_def by linarith+
  have fb: "(Znth (n-1) patn default=Znth i text default \<and>
      presuffix (Positional.sublist 0 (n-1) patn) (Positional.sublist 0 j patn)) \<longleftrightarrow>
    (Znth (n-1) patn default=Znth i text default \<and>
      presuffix (Positional.sublist 0 (n-1) patn) (Positional.sublist 0 (Znth (j-1) vnext 0) patn))"
    if nb: "0<n \<and> n\<le>Zlength patn" for n
    by (rule fallback_presuffix[OF table pos lt len]) (use nb neq in auto)
  show "presuffix_inv default patn text i (Znth (j-1) vnext 0)"
    using inv fb unfolding presuffix_inv_def by blast
qed

definition inner_inv where "inner_inv default patn text vnext i j \<longleftrightarrow>
  jrange j vnext \<and> partial_match_inv patn text i j \<and> presuffix_inv default patn text i j"

lemma inner_body_prop_brk1:
  assumes inv: "inner_inv default patn text vnext i j" and len: "Zlength vnext\<le>Zlength patn"
    and index: "0\<le>i \<and> i<Zlength text" and same: "Znth i text default=Znth j patn default"
  shows "(0\<le>j+1 \<and> j+1\<le>Zlength vnext) \<and>
    best_partial_match_result patn (Positional.sublist 0 (i+1) text) (Positional.sublist 0 (j+1) patn)"
proof -
  have range: "0\<le>j" "j<Zlength vnext" "j<Zlength patn" using inv len by (auto simp: inner_inv_def jrange_def)
  have after: "Positional.sublist 0 (i+1) text=Positional.sublist 0 i text@[Znth i text default]"
    by (rule sublist_one_ele'[OF index])
  have matched: "partial_match_result patn (Positional.sublist 0 (i+1) text) (Positional.sublist 0 (j+1) patn)"
    using partial_slice_snoc[of "j+1" patn "Positional.sublist 0 i text" "Znth i text default" default]
      range inv same by (auto simp: after inner_inv_def partial_match_inv_def)
  have maximum: "Zlength res \<le> Zlength (Positional.sublist 0 (j+1) patn)"
    if candidate: "partial_match_result patn (Positional.sublist 0 (i+1) text) res" for res
  proof (cases "res=[]")
    case True then show ?thesis by simp
  next
    case False
    have n: "0<Zlength res" "Zlength res\<le>Zlength patn"
      using candidate False prefix_Zlength by (auto simp: partial_match_result_def)
    have shape: "res=Positional.sublist 0 (Zlength res) patn"
      using candidate by (auto simp: partial_match_result_def intro: prefix_as_slice[unfolded Zlength_def])
    have candidate_slice: "partial_match_result patn (Positional.sublist 0 (i+1) text) (Positional.sublist 0 (Zlength res) patn)"
      using candidate shape by metis
    have pi: "presuffix_inv default patn text i j" using inv by (simp add: inner_inv_def)
    have ps: "presuffix (Positional.sublist 0 (Zlength res-1) patn) (Positional.sublist 0 j patn)"
      using pi[unfolded presuffix_inv_def, THEN spec, of "Zlength res"] candidate_slice n by blast
    have le: "Zlength res-1\<le>j"
      using presuffix_Zlength[OF ps] slice_length[of "Zlength res-1" patn] slice_length[of j patn] n range by auto
    show ?thesis using le range by (simp add: slice_length_native)
  qed
  show ?thesis using matched maximum range by (auto simp: best_partial_match_result_def)
qed

lemma inner_body_prop_brk2:
  assumes inv: "inner_inv default patn text vnext i j"
    and mismatch: "Znth i text default\<noteq>Znth j patn default" and zero: "j=0"
  shows "(0\<le>(0::int) \<and> 0\<le>Zlength vnext) \<and>
    best_partial_match_result patn (Positional.sublist 0 (i+1) text) (Positional.sublist 0 0 patn)"
proof -
  have only_empty: "res=[]" if candidate: "partial_match_result patn (Positional.sublist 0 (i+1) text) res" for res
  proof (rule ccontr)
    assume ne: "res\<noteq>[]"
    have n: "0<Zlength res" "Zlength res\<le>Zlength patn"
      using candidate ne prefix_Zlength by (auto simp: partial_match_result_def)
    have shape: "res=Positional.sublist 0 (Zlength res) patn"
      using candidate by (auto simp: partial_match_result_def intro: prefix_as_slice[unfolded Zlength_def])
    have candidate_slice: "partial_match_result patn (Positional.sublist 0 (i+1) text) (Positional.sublist 0 (Zlength res) patn)"
      using candidate shape by metis
    have pi: "presuffix_inv default patn text i j" using inv by (simp add: inner_inv_def)
    have raw_facts: "Znth (Zlength res-1) patn default=Znth i text default \<and>
      presuffix (Positional.sublist 0 (Zlength res-1) patn) (Positional.sublist 0 j patn)"
      using pi[unfolded presuffix_inv_def, THEN spec, of "Zlength res"] candidate_slice n by blast
    have facts: "Znth (Zlength res-1) patn default=Znth i text default"
      "presuffix (Positional.sublist 0 (Zlength res-1) patn) []"
      using raw_facts zero by (auto simp: Positional.sublist_def)
    have "Zlength res=1" using facts(2) n slice_length[of "Zlength res-1" patn]
      by (auto simp: presuffix_nil_iff; linarith)
    then show False using facts(1) mismatch zero by simp
  qed
  show ?thesis using only_empty partial_match_nil
    by (auto simp: Positional.sublist_def best_partial_match_result_def)
qed

definition inner_pre where "inner_pre patn text vnext i j_pre \<longleftrightarrow>
  Zlength vnext\<le>Zlength patn \<and> is_prefix_func vnext patn \<and> (0\<le>i \<and> i<Zlength text) \<and>
  (0\<le>j_pre \<and> j_pre<Zlength vnext) \<and> best_partial_match_result patn (Positional.sublist 0 i text) (Positional.sublist 0 j_pre patn)"
definition inner_post where "inner_post patn text vnext i j \<longleftrightarrow>
  (0\<le>j \<and> j\<le>Zlength vnext) \<and> best_partial_match_result patn (Positional.sublist 0 (i+1) text) (Positional.sublist 0 j patn)"

lemma inner_body_prop_inv:
  assumes pre: "inner_pre patn text vnext i j_pre" and inv: "inner_inv default patn text vnext i j"
  shows "Hoare (\<lambda>_. True) (MonadErr.bind (inner_body default patn vnext (Znth i text default) j) continue_case)
    (\<lambda>j' _. inner_inv default patn text vnext i j')"
proof -
  have len: "Zlength vnext\<le>Zlength patn" and table: "is_prefix_func vnext patn"
    and best: "best_partial_match_result patn (Positional.sublist 0 i text) (Positional.sublist 0 j_pre patn)"
    using pre by (auto simp: inner_pre_def)
  have jr: "jrange j vnext" and pm: "partial_match_inv patn text i j"
    and ps: "presuffix_inv default patn text i j" using inv by (auto simp: inner_inv_def)
  have rr: "Hoare (\<lambda>_. True) (MonadErr.bind (inner_body default patn vnext (Znth i text default) j) continue_case)
    (\<lambda>j' _. jrange j' vnext)"
    by (rule inner_jrange_inv[OF len _ jr]; rule inner_pre_derive_jrange[OF table]; assumption)
  have pp: "Hoare (\<lambda>_. True) (MonadErr.bind (inner_body default patn vnext (Znth i text default) j) continue_case)
    (\<lambda>j' _. partial_match_inv patn text i j')"
    by (rule inner_partial_match_inv[OF len table best jr pm])
  have ss: "Hoare (\<lambda>_. True) (MonadErr.bind (inner_body default patn vnext (Znth i text default) j) continue_case)
    (\<lambda>j' _. presuffix_inv default patn text i j')"
    by (rule inner_presuffix_inv[OF len table jr ps])
  show ?thesis unfolding inner_inv_def by (rule Hoare_conj[OF rr Hoare_conj[OF pp ss]])
qed

lemma inner_body_prop_brk:
  assumes len: "Zlength vnext\<le>Zlength patn" and index: "0\<le>i \<and> i<Zlength text"
    and inv: "inner_inv default patn text vnext i j"
  shows "Hoare (\<lambda>_. True) (MonadErr.bind (inner_body default patn vnext (Znth i text default) j) break_case)
    (\<lambda>j' _. inner_post patn text vnext i j')"
  apply (rule inner_break_spec)
      using inv len apply (auto simp: inner_inv_def jrange_def)[3]
   using inner_body_prop_brk1[OF inv len index] apply (simp add: inner_post_def)
  using inner_body_prop_brk2[OF inv] by (simp add: inner_post_def)

lemma inner_loop_prop:
  assumes pre: "inner_pre patn text vnext i j"
  shows "Hoare (\<lambda>_. True) (inner_loop default patn vnext (Znth i text default) j)
    (\<lambda>j' _. inner_post patn text vnext i j')"
proof -
  let ?Inv = "inner_inv default patn text vnext i"
  let ?Body = "inner_body default patn vnext (Znth i text default)"
  have len: "Zlength vnext\<le>Zlength patn" and index: "0\<le>i \<and> i<Zlength text"
    and best: "best_partial_match_result patn (Positional.sublist 0 i text) (Positional.sublist 0 j patn)"
    using pre by (auto simp: inner_pre_def)
  have pm: "partial_match_inv patn text i j" by (rule inner_pre_partial_match_inv[OF best])
  have ps: "presuffix_inv default patn text i j" by (rule inner_pre_presuffix_inv[OF len index best])
  have start: "?Inv j" using pre pm ps by (auto simp: inner_pre_def inner_inv_def jrange_def)
  have cnt: "Hoare (\<lambda>_. ?Inv a) (MonadErr.bind (?Body a) continue_case) (\<lambda>a _. ?Inv a)" for a
    by (rule Hoare_stateless; rule inner_body_prop_inv[OF pre]; assumption)
  have brk: "Hoare (\<lambda>_. ?Inv a) (MonadErr.bind (?Body a) break_case) (\<lambda>a _. inner_post patn text vnext i a)" for a
    by (rule Hoare_stateless; rule inner_body_prop_brk[OF len index]; assumption)
  have loop: "Hoare (\<lambda>_. ?Inv j) (repeat_break ?Body j) (\<lambda>a _. inner_post patn text vnext i a)"
    by (rule Hoare_repeat_break'[OF cnt brk])
  show ?thesis using loop start by (simp add: inner_loop_def)
qed

lemma prefix_app_iff:
  "is_prefix l1 l2 \<longleftrightarrow> Zlength l1\<le>Zlength l2 \<and> is_prefix l1 (l2@l3)"
proof -
  have base: "is_prefix l2 (l2@l3)" by (auto simp: is_prefix_def)
  show ?thesis using base prefix_Zlength prefix_total_order prefix_trans by metis
qed
lemma suffix_app_iff:
  "is_suffix l1 l2 \<longleftrightarrow> Zlength l1\<le>Zlength l2 \<and> is_suffix l1 (l3@l2)"
proof -
  have base: "is_suffix l2 (l3@l2)" by (auto simp: is_suffix_def)
  show ?thesis using base suffix_Zlength suffix_total_order suffix_trans by metis
qed

lemma prefix_sublist_iff:
  assumes bounds: "0\<le>i \<and> i\<le>Zlength l"
  shows "is_prefix l0 (Positional.sublist 0 i l) \<longleftrightarrow> Zlength l0\<le>i \<and> is_prefix l0 l"
proof -
  have len: "Zlength (Positional.sublist 0 i l)=i" by (rule slice_length) (use bounds in auto)
  have base: "is_prefix (Positional.sublist 0 i l) l" by (rule slice_prefix)
  show ?thesis using len base prefix_Zlength prefix_total_order prefix_trans by metis
qed

lemma suffix_sublist_cons_iff:
  assumes bounds: "1\<le>i \<and> i\<le>Zlength l"
  shows "is_suffix l0 (Positional.sublist 1 i l) \<longleftrightarrow>
    Zlength l0\<le>i-1 \<and> is_suffix l0 (Positional.sublist 0 i l)"
proof -
  have tail: "is_suffix (Positional.sublist 1 i l) (Positional.sublist 0 i l)"
    by (simp add: suffix_HOL Positional.sublist_def suffix_drop)
  have len: "Zlength (Positional.sublist 1 i l)=i-1"
  proof -
    have upper: "nat i\<le>length l" using bounds by (simp add: nat_le_iff)
    have lower: "1\<le>nat i" using bounds by linarith
    show ?thesis using bounds upper lower
      by (simp add: Positional.sublist_def min_absorb2 of_nat_diff)
  qed
  show ?thesis using tail len suffix_Zlength suffix_total_order suffix_trans by metis
qed

lemma proper_slice_partial:
  assumes bounds: "1\<le>i \<and> i\<le>Zlength l"
  shows "proper_presuffix res (Positional.sublist 0 i l) \<longleftrightarrow>
    partial_match_result l (Positional.sublist 1 i l) res"
  using prefix_sublist_iff[of i l res] suffix_sublist_cons_iff[OF bounds, of res]
    slice_length[of i l] bounds
  by (auto simp: proper_presuffix_def presuffix_def partial_match_result_def; linarith)

lemma max_proper_best_partial:
  assumes bounds: "1\<le>i \<and> i\<le>Zlength l"
  shows "max_proper_presuffix (Positional.sublist 0 j l) (Positional.sublist 0 i l) \<longleftrightarrow>
    best_partial_match_result l (Positional.sublist 1 i l) (Positional.sublist 0 j l)"
  unfolding max_proper_presuffix_def best_partial_match_result_def
  using proper_slice_partial[OF bounds] presuffix_Zlength partial_match_result_total_order
  by blast

lemma sublist_sublist01:
  assumes "0\<le>i \<and> i<j"
  shows "Positional.sublist 0 i (Positional.sublist 1 j l)=Positional.sublist 1 (i+1) l"
  using assms by (auto simp: Positional.sublist_def take_drop take_take nat_add_distrib min_def)

definition constr_inv where "constr_inv patn vnext i j \<longleftrightarrow>
  jrange j vnext \<and> Zlength vnext=i \<and> is_prefix_func vnext patn \<and> j=Znth (i-1) vnext 0"

lemma constr_pre_derive_inv:
  assumes ne: "Zlength patn>0"
  shows "constr_inv patn [0] 1 0"
proof -
  have len: "Zlength (Positional.sublist 0 1 patn)=1" by (rule slice_length) (use ne in \<open>auto simp: Suc_le_eq\<close>)
  have max: "max_proper_presuffix [] (Positional.sublist 0 1 patn)"
  proof -
    have empty: "res=[]" if "proper_presuffix res (Positional.sublist 0 1 patn)" for res
    proof -
      have "Zlength res<1" using that len unfolding proper_presuffix_def by auto
      then show ?thesis by simp
    qed
    show ?thesis using len empty nil_presuffix
      unfolding max_proper_presuffix_def proper_presuffix_def by auto
  qed
  have table: "is_prefix_func [0] patn"
    unfolding is_prefix_func_def
  proof (intro allI impI)
    fix i assume "0\<le>i \<and> i<Zlength [0::int]"
    then have "i=0" by simp
    with max show "(0\<le>Znth i [0::int] 0 \<and> Znth i [0::int] 0\<le>i) \<and>
      max_proper_presuffix (Positional.sublist 0 (Znth i [0::int] 0) patn) (Positional.sublist 0 (i+1) patn)"
      by (simp add: Znth_def Positional.sublist_def)
  qed
  show ?thesis using table by (simp add: constr_inv_def constr_pre_jrange Znth_def)
qed

lemma constr_inner_spec_pre:
  assumes index: "1\<le>i \<and> i<Zlength patn" and inv: "constr_inv patn vnext i j"
  shows "inner_pre patn (Positional.sublist 1 (Zlength patn) patn) vnext (i-1) j"
proof -
  have table: "is_prefix_func vnext patn" and vl: "Zlength vnext=i" and jr: "jrange j vnext"
    and j: "j=Znth (i-1) vnext 0" using inv by (auto simp: constr_inv_def)
  have max: "max_proper_presuffix (Positional.sublist 0 j patn) (Positional.sublist 0 i patn)"
    using prefix_table_link[OF table, of i] index vl j by auto
  have best: "best_partial_match_result patn (Positional.sublist 1 i patn) (Positional.sublist 0 j patn)"
    using max max_proper_best_partial[of i patn j] index by auto
  have sl: "Zlength (Positional.sublist 1 (Zlength patn) patn)=Zlength patn-1"
    using index by (simp add: Positional.sublist_def)
  have slice: "Positional.sublist 0 (i-1) (Positional.sublist 1 (Zlength patn) patn)=Positional.sublist 1 i patn"
    using sublist_sublist01[of "i-1" "Zlength patn" patn] index by auto
  show ?thesis unfolding inner_pre_def jrange_def slice
    using table vl jr best index sl by (auto simp: jrange_def)
qed

lemma prefix_func_extend:
  assumes old: "is_prefix_func vn patn" and bounds: "0\<le>j \<and> j\<le>Zlength vn"
    and extension: "max_proper_presuffix (Positional.sublist 0 j patn) (Positional.sublist 0 (Zlength vn+1) patn)"
  shows "is_prefix_func (vn@[j]) patn"
  unfolding is_prefix_func_def
proof (intro allI impI)
  fix k assume k: "0\<le>k \<and> k<Zlength (vn@[j])"
  show "(0\<le>Znth k (vn@[j]) 0 \<and> Znth k (vn@[j]) 0\<le>k) \<and>
    max_proper_presuffix (Positional.sublist 0 (Znth k (vn@[j]) 0) patn) (Positional.sublist 0 (k+1) patn)"
  proof (cases "k<Zlength vn")
    case True
    have eq: "Znth k (vn@[j]) 0=Znth k vn 0" using k True by (simp add: Znth_def nth_append nat_less_iff)
    show ?thesis using old k True unfolding is_prefix_func_def by (simp add: eq)
  next
    case False
    have at: "k=Zlength vn" using k False by simp
    show ?thesis using bounds extension by (simp add: at Znth_def nth_append)
  qed
qed

lemma constr_inner_spec_post:
  assumes index: "1\<le>i \<and> i<Zlength patn" and inv: "constr_inv patn vnext i j"
    and post: "inner_post patn (Positional.sublist 1 (Zlength patn) patn) vnext (i-1) j'"
  shows "jrange j' (vnext@[j']) \<and> is_prefix_func (vnext@[j']) patn"
proof -
  have len: "Zlength vnext=i" and old: "is_prefix_func vnext patn" using inv by (auto simp: constr_inv_def)
  have bounds: "0\<le>j' \<and> j'\<le>Zlength vnext" using post by (simp add: inner_post_def)
  have slice: "Positional.sublist 0 i (Positional.sublist 1 (Zlength patn) patn)=Positional.sublist 1 (i+1) patn"
    by (rule sublist_sublist01) (use index in auto)
  have best: "best_partial_match_result patn (Positional.sublist 1 (i+1) patn) (Positional.sublist 0 j' patn)"
    using post[unfolded inner_post_def] by (simp only: diff_add_cancel slice; blast)
  have max: "max_proper_presuffix (Positional.sublist 0 j' patn) (Positional.sublist 0 (Zlength vnext+1) patn)"
    using max_proper_best_partial[of "i+1" patn j'] best index len by auto
  show ?thesis using constr_inner_post_jrange[OF bounds] prefix_func_extend[OF old bounds max] by blast
qed

lemma shift_nth:
  "1\<le>i \<and> i<Zlength patn \<Longrightarrow>
    Znth (i-1) (Positional.sublist 1 (Zlength patn) patn) default=Znth i patn default"
  by (auto simp: Positional.sublist_def Znth_def nth_drop nat_diff_distrib)

lemma inner_loop_prop_vnext:
  assumes index: "1\<le>i \<and> i<Zlength patn" and inv: "constr_inv patn vnext i j"
  shows "Hoare (\<lambda>_. True) (inner_loop default patn vnext (Znth i patn default) j)
    (\<lambda>j' _. jrange j' (vnext@[j']) \<and> is_prefix_func (vnext@[j']) patn)"
proof -
  have pre: "inner_pre patn (Positional.sublist 1 (Zlength patn) patn) vnext (i-1) j"
    by (rule constr_inner_spec_pre[OF index inv])
  have inner: "Hoare (\<lambda>_. True) (inner_loop default patn vnext (Znth i patn default) j)
    (\<lambda>j' _. inner_post patn (Positional.sublist 1 (Zlength patn) patn) vnext (i-1) j')"
    using inner_loop_prop[OF pre, of default] by (simp only: shift_nth[OF index])
  show ?thesis by (rule Hoare_cons_post[OF _ inner]; rule constr_inner_spec_post[OF index inv]; assumption)
qed

lemma constr_body_prop:
  assumes index: "1\<le>i \<and> i<Zlength patn" and inv: "constr_inv patn vnext i j"
  shows "Hoare (\<lambda>_. True) (constr_body default patn i (vnext,j))
    (\<lambda>(vn,j') _. constr_inv patn vn (i+1) j')"
  unfolding constr_body_def split_conv Let_def
  apply (rule Hoare_assert_bind)
   using index apply auto[1]
  apply (rule Hoare_bind[OF inner_loop_prop_vnext[OF index inv]])
  apply (rule Hoare_ret)
  using inv by (auto simp: constr_inv_def Znth_def nth_append)

theorem constr_loop_sound:
  assumes ne: "patn\<noteq>[]"
  shows "Hoare (\<lambda>_. True) (constr_loop default patn)
    (\<lambda>vnext _. is_prefix_func vnext patn \<and> Zlength vnext=Zlength patn)"
proof -
  have init: "constr_inv patn [0] 1 0" by (rule constr_pre_derive_inv) (use ne in auto)
  have step: "Hoare (case p of (vn,j) \<Rightarrow> (\<lambda>_. constr_inv patn vn i j))
    (constr_body default patn i p) (\<lambda>(vn,j) _. constr_inv patn vn (i+1) j)"
    if "1\<le>i \<and> i<Zlength patn" for i p
    apply (cases p; simp only: split_conv)
    apply (rule Hoare_stateless; rule constr_body_prop[OF that]; assumption)
    done
  have loop: "Hoare (\<lambda>_. True) (range_iter 1 (Zlength patn) (constr_body default patn) ([0],0))
    (\<lambda>(vn,j) _. constr_inv patn vn (Zlength patn) j)"
    using Hoare_range_iter'[where f="constr_body default patn" and P="\<lambda>i (vn,j) _. constr_inv patn vn i j" and lo=1 and hi="Zlength patn", OF _ step, of "([0],0)"] ne init
    by (simp add: Suc_le_eq)
  show ?thesis unfolding constr_loop_def
    apply (rule Hoare_bind[OF loop])
    subgoal for p by (cases p) (auto simp: Hoare_def MonadErr.ret_def constr_inv_def)
    done
qed

lemma suffix_Zlength_inv:
  "Zlength l1=Zlength l2 \<Longrightarrow> is_suffix l1 l2 \<Longrightarrow> l1=l2"
  by (auto simp: is_suffix_def)

lemma best_partial_match_inv:
  assumes one: "best_partial_match_result patn text l1" and two: "best_partial_match_result patn text l2"
  shows "l1=l2"
proof -
  have eq: "Zlength l1=Zlength l2" using one two unfolding best_partial_match_result_def by (meson antisym)
  have first: "partial_match_result patn text l1" and second: "partial_match_result patn text l2"
    using one two by (auto simp: best_partial_match_result_def)
  have order: "Zlength l1\<le>Zlength l2" using eq by simp
  have suffix: "is_suffix l1 l2" using partial_match_result_total_order[OF first second order]
    by (simp add: presuffix_def)
  show ?thesis by (rule suffix_Zlength_inv[OF eq suffix])
qed

lemma best_full_iff:
  "best_partial_match_result patn text patn \<longleftrightarrow> is_suffix patn text"
  using prefix_Zlength unfolding best_partial_match_result_def partial_match_result_def
  by (auto simp: is_prefix_def)

lemma suffix_drop_iff:
  "is_suffix xs ys \<longleftrightarrow> length xs\<le>length ys \<and> xs=drop (length ys-length xs) ys"
proof
  assume "is_suffix xs ys"
  then obtain zs where "ys=zs@xs" by (auto simp: is_suffix_def)
  then show "length xs\<le>length ys \<and> xs=drop (length ys-length xs) ys" by simp
next
  assume H: "length xs\<le>length ys \<and> xs=drop (length ys-length xs) ys"
  have "ys=take (length ys-length xs) ys@xs" using H append_take_drop_id by metis
  then show "is_suffix xs ys" by (auto simp: is_suffix_def)
qed

lemma best_partial_match_iff:
  assumes bounds: "0\<le>r \<and> r\<le>Zlength text-Zlength patn"
  shows "best_partial_match_result patn (Positional.sublist 0 (r+Zlength patn) text) patn \<longleftrightarrow>
    Positional.sublist r (r+Zlength patn) text=patn"
proof -
  have integer_bound: "r+Zlength patn\<le>Zlength text" using bounds by linarith
  have natural_bound: "nat (r+Zlength patn)\<le>nat (Zlength text)"
    by (rule nat_mono[OF integer_bound])
  have len: "nat r+length patn\<le>length text"
    using natural_bound bounds by (simp add: nat_add_distrib)
  have endpoint: "nat (r+Zlength patn)=nat r+length patn"
    using bounds by (simp add: nat_add_distrib)
  have prefix: "Positional.sublist 0 (r+Zlength patn) text=take (nat r+length patn) text"
    by (simp only: Positional.sublist_def endpoint nat_0 drop_0)
  have window: "Positional.sublist r (r+Zlength patn) text=drop (nat r) (take (nat r+length patn) text)"
    by (simp only: Positional.sublist_def endpoint)
  have plen: "length (take (nat r+length patn) text)=nat r+length patn"
    using len by simp
  have suffix: "is_suffix patn (take (nat r+length patn) text) \<longleftrightarrow>
    drop (nat r) (take (nat r+length patn) text)=patn"
    by (simp only: suffix_drop_iff plen le_add2 diff_add_inverse2; auto)
  show ?thesis by (simp only: best_full_iff prefix window suffix)


qed

definition no_occurance where
  "no_occurance patn text \<longleftrightarrow> (\<forall>i. 0\<le>i \<and> i\<le>Zlength text-Zlength patn \<longrightarrow>
    Positional.sublist i (i+Zlength patn) text\<noteq>patn)"
definition first_occur where
  "first_occur patn text z \<longleftrightarrow> Positional.sublist z (z+Zlength patn) text=patn \<and>
    no_occurance patn (Positional.sublist 0 (z+Zlength patn-1) text)"
definition match_pre where
  "match_pre patn vnext \<longleftrightarrow> Zlength vnext=Zlength patn \<and> is_prefix_func vnext patn \<and> patn\<noteq>[]"
definition match_inv where
  "match_inv patn text vnext i j \<longleftrightarrow> (0\<le>j \<and> j<Zlength vnext) \<and>
    best_partial_match_result patn (Positional.sublist 0 i text) (Positional.sublist 0 j patn) \<and>
    no_occurance patn (Positional.sublist 0 i text)"

lemma match_pre_derive_inv:
  "match_pre patn vnext \<Longrightarrow> match_inv patn text vnext 0 0"
  using suffix_Zlength
  by (auto simp: match_pre_def match_inv_def no_occurance_def best_partial_match_result_def
      partial_match_result_def Positional.sublist_def is_suffix_def nil_prefix)

lemma window_in_prefix:
  "b\<le>i \<Longrightarrow> Positional.sublist a b (Positional.sublist 0 i text)=Positional.sublist a b text"
  using nat_mono by (auto simp: Positional.sublist_def take_take min_def)

lemma match_inv_no_occur:
  assumes index: "0\<le>i \<and> i<Zlength text"
    and old: "no_occurance patn (Positional.sublist 0 i text)"
    and bound: "0\<le>a \<and> a<Zlength patn"
    and best: "best_partial_match_result patn (Positional.sublist 0 (i+1) text) (Positional.sublist 0 a patn)"
  shows "no_occurance patn (Positional.sublist 0 (i+1) text)"
proof -
  have lengths: "Zlength (Positional.sublist 0 i text)=i" "Zlength (Positional.sublist 0 (i+1) text)=i+1"
    using index by (auto intro: slice_length_native)
  show ?thesis unfolding no_occurance_def
  proof (intro allI impI notI)
    fix r
    assume rb: "0\<le>r \<and> r\<le>Zlength (Positional.sublist 0 (i+1) text)-Zlength patn"
      and occurrence: "Positional.sublist r (r+Zlength patn) (Positional.sublist 0 (i+1) text)=patn"
    have rbound: "0\<le>r" "r+Zlength patn\<le>i+1" using rb lengths by auto
    have real: "Positional.sublist r (r+Zlength patn) text=patn"
      using occurrence window_in_prefix[OF rbound(2), of r "text"] by simp
    show False
    proof (cases "r+Zlength patn\<le>i")
      case True
      have "Positional.sublist r (r+Zlength patn) (Positional.sublist 0 i text)=patn"
        using real window_in_prefix[OF True, of r "text"] by simp
      with old rbound True lengths show False by (auto simp: no_occurance_def)
    next
      case False
      have end_at: "r+Zlength patn=i+1" using False rbound by linarith
      have admissible: "0\<le>r \<and> r\<le>Zlength text-Zlength patn" using index rbound by linarith
      have full: "best_partial_match_result patn (Positional.sublist 0 (i+1) text) patn"
        using best_partial_match_iff[OF admissible] real by (simp only: end_at; blast)
      have eq: "patn=Positional.sublist 0 a patn" by (rule best_partial_match_inv[OF full best])
      have "Zlength patn=a" using arg_cong[OF eq, of Zlength] slice_length[of a patn] bound by simp
      then show False using bound by simp
    qed
  qed
qed

lemma full_match_first:
  assumes index: "0\<le>i \<and> i<Zlength text"
    and old: "no_occurance patn (Positional.sublist 0 i text)"
    and best: "best_partial_match_result patn (Positional.sublist 0 (i+1) text) patn"
  shows "first_occur patn text (i-Zlength patn+1)"
proof -
  have suffix: "is_suffix patn (Positional.sublist 0 (i+1) text)"
    using best by (simp add: best_partial_match_result_def partial_match_result_def)
  have plen: "Zlength (Positional.sublist 0 (i+1) text)=i+1"
    by (rule slice_length) (use index in auto)
  have le: "Zlength patn\<le>i+1" using suffix_Zlength[OF suffix] plen by simp
  have range: "0\<le>i-Zlength patn+1 \<and> i-Zlength patn+1\<le>Zlength text-Zlength patn"
    using le index by linarith
  have same: "i-Zlength patn+1+Zlength patn=i+1" by simp
  have occurrence: "Positional.sublist (i-Zlength patn+1) (i+1) text=patn"
    using best_partial_match_iff[OF range] best by (simp only: same; blast)
  show ?thesis using occurrence old by (simp add: first_occur_def algebra_simps)
qed

lemma match_body_rule:
  assumes index: "0\<le>i \<and> i<Zlength text" and pre: "match_pre patn vnext"
    and inv: "match_inv patn text vnext i j"
  shows "Hoare (\<lambda>_. True) (match_body default patn text vnext i j)
    (\<lambda>res _. case res of by_break z \<Rightarrow> first_occur patn text z
      | by_continue z \<Rightarrow> match_inv patn text vnext (i+1) z)"
proof -
  have ip: "inner_pre patn text vnext i j" using index pre inv
    by (auto simp: inner_pre_def match_pre_def match_inv_def)
  have inner: "Hoare (\<lambda>_. True) (inner_loop default patn vnext (Znth i text default) j)
    (\<lambda>z _. inner_post patn text vnext i z)" by (rule inner_loop_prop[OF ip])
  have len: "Zlength vnext=Zlength patn" using pre by (simp add: match_pre_def)
  have old: "no_occurance patn (Positional.sublist 0 i text)" using inv by (simp add: match_inv_def)
  show ?thesis unfolding match_body_def Let_def
    apply (rule Hoare_assert_bind)
     using index apply auto[1]
    apply (rule Hoare_bind[OF inner])
    subgoal for z
      apply (rule Hoare_stateless)
      apply (rule Hoare_choice)
       apply (rule Hoare_assume_bind)
       apply (simp add: break_def)
       apply (rule Hoare_ret)
       using full_match_first[OF index old] apply (auto simp: inner_post_def Positional.sublist_def)[1]
      apply (rule Hoare_assume_bind)
      apply (simp add: continue_def)
      apply (rule Hoare_ret)
      using match_inv_no_occur[OF index old, of z] len
      by (auto simp: inner_post_def match_inv_def)
    done
qed

lemma match_body_cnt_prop:
  assumes index: "0\<le>i \<and> i<Zlength text" and pre: "match_pre patn vnext"
    and inv: "match_inv patn text vnext i j"
  shows "Hoare (\<lambda>_. True) (MonadErr.bind (match_body default patn text vnext i j) continue_case)
    (\<lambda>z _. match_inv patn text vnext (i+1) z)"
  apply (rule Hoare_bind[OF match_body_rule[OF index pre inv]])
  subgoal for res by (cases res) (auto simp: continue_case_def intro: Hoare_ret Hoare_bot)
  done

lemma match_body_brk_prop:
  assumes index: "0\<le>i \<and> i<Zlength text" and pre: "match_pre patn vnext"
    and inv: "match_inv patn text vnext i j"
  shows "Hoare (\<lambda>_. True) (MonadErr.bind (match_body default patn text vnext i j) break_case)
    (\<lambda>z _. first_occur patn text z)"
  apply (rule Hoare_bind[OF match_body_rule[OF index pre inv]])
  subgoal for res by (cases res) (auto simp: break_case_def intro: Hoare_ret Hoare_bot)
  done

lemma match_body_prop:
  assumes index: "0\<le>i \<and> i<Zlength text" and pre: "match_pre patn vnext"
    and inv: "match_inv patn text vnext i j"
  shows "Hoare (\<lambda>_. True) (match_body default patn text vnext i j)
    (\<lambda>res _. case res of by_break z \<Rightarrow> first_occur patn text z
      | by_continue z \<Rightarrow> match_inv patn text vnext (i+1) z)"
  by (rule match_body_rule[OF index pre inv])

theorem match_loop_sound:
  assumes ne: "patn\<noteq>[]" and len: "Zlength vnext=Zlength patn" and table: "is_prefix_func vnext patn"
  shows "Hoare (\<lambda>_. True) (match_loop default patn text vnext)
    (\<lambda>res _. case res of Some r \<Rightarrow> first_occur patn text r | None \<Rightarrow> no_occurance patn text)"
proof -
  have pre: "match_pre patn vnext" using assms by (simp add: match_pre_def)
  have start: "match_inv patn text vnext 0 0" by (rule match_pre_derive_inv[OF pre])
  have step: "Hoare (\<lambda>_. match_inv patn text vnext i j) (match_body default patn text vnext i j)
    (\<lambda>res _. case res of by_continue z \<Rightarrow> match_inv patn text vnext (i+1) z
      | by_break z \<Rightarrow> first_occur patn text z)"
    if "0\<le>i \<and> i<Zlength text" for i j
    by (rule Hoare_stateless; rule match_body_prop[OF that pre]; assumption)
  have loop: "Hoare (\<lambda>_. True) (range_iter_break 0 (Zlength text) (match_body default patn text vnext) 0)
    (\<lambda>res _. case res of by_continue z \<Rightarrow> match_inv patn text vnext (Zlength text) z
      | by_break z \<Rightarrow> first_occur patn text z)"
    using Hoare_range_iter_break'[where f="match_body default patn text vnext"
      and P="\<lambda>i j _. match_inv patn text vnext i j" and Q="\<lambda>z _. first_occur patn text z"
      and lo=0 and hi="Zlength text", OF _ step, of 0] start by simp
  show ?thesis unfolding match_loop_def
    apply (rule Hoare_bind[OF loop])
    subgoal for res by (cases res) (auto simp: Hoare_def MonadErr.ret_def match_inv_def Positional.sublist_def)
    done
qed

bundle kmp_notation
begin
notation is_prefix (infix "is'_a'_prefix'_of" 50)
  and is_suffix (infix "is'_a'_suffix'_of" 50)
  and is_prefix_func (infix "is'_prefix'_func'_of" 50)
end

text \<open>The source hoare_conj Ltac is local to Section inner. Its proof work
  is performed by the native Hoare conjunction rules above.\<close>

end
