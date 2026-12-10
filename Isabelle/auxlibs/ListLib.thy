theory ListLib
  imports ListLib.Length ListLib.Forall SimpleC_Common.Notations SetsClass.SetsClass
    "./int_auto" "./Axioms" "./Feq" "./Idents" "./VMap" "./EqDec"
    "HOL-Library.Multiset"
begin

context EqDec_Operations
begin

definition remove_eqdec :: "'a \<Rightarrow> 'a list \<Rightarrow> 'a list" where
  "remove_eqdec x xs = filter (\<lambda>y. \<not> eq_dec D x y) xs"

lemma remove_eqdec_Nil [simp]: "remove_eqdec x [] = []"
  by (simp add: remove_eqdec_def)

lemma remove_eqdec_Cons [simp]:
  "remove_eqdec x (y # ys) =
    (if eq_dec D x y then remove_eqdec x ys else y # remove_eqdec x ys)"
  by (simp add: remove_eqdec_def)

fun inb :: "'a \<Rightarrow> 'a list \<Rightarrow> bool" where
  "inb x [] = False"
| "inb x (y # ys) = (eq_dec D x y \<or> inb x ys)"

end


context EqDec
begin

lemma inb_true_iff [simp]:
  "inb x xs \<longleftrightarrow> x \<in> set xs"
  by (induction xs; simp add: eq_dec_correct)

lemma inb_false_iff [simp]:
  "(\<not> inb x xs) \<longleftrightarrow> x \<notin> set xs"
  by (simp add: inb_true_iff)

end


context EqDec_Operations
begin

definition In_dec :: "'a \<Rightarrow> 'a list \<Rightarrow> bool" where
  "In_dec x xs = inb x xs"

definition incl_dec :: "'a list \<Rightarrow> 'a list \<Rightarrow> bool" where
  "incl_dec xs ys = list_all (\<lambda>x. inb x ys) xs"

fun NoDup_dec :: "'a list \<Rightarrow> bool" where
  "NoDup_dec [] = True"
| "NoDup_dec (x # xs) = (NoDup_dec xs \<and> \<not> In_dec x xs)"

end


context EqDec
begin

lemma In_dec_correct:
  "In_dec x xs \<longleftrightarrow> x \<in> set xs"
  by (simp add: In_dec_def)

lemma incl_dec_correct:
  "incl_dec xs ys \<longleftrightarrow> set xs \<subseteq> set ys"
  by (induction xs; auto simp: incl_dec_def eq_dec_correct)

lemma NoDup_dec_correct:
  "NoDup_dec xs \<longleftrightarrow> distinct xs"
proof (induction xs)
  case Nil
  then show ?case by simp
next
  case (Cons x xs)
  have member: "In_dec x xs \<longleftrightarrow> x \<in> set xs"
    by (rule In_dec_correct)
  show ?case using Cons.IH member by (simp add: conj_commute)
qed

end

lemma Forall2_split_app1:
  assumes "list_all2 P (xs1 @ xs2) ys"
  obtains ys1 ys2 where "ys = ys1 @ ys2" "list_all2 P xs1 ys1"
    "list_all2 P xs2 ys2"
  using assms by (metis list_all2_append1)

lemma Forall2_split_app2:
  assumes "list_all2 P xs (ys1 @ ys2)"
  obtains xs1 xs2 where "xs = xs1 @ xs2" "list_all2 P xs1 ys1"
    "list_all2 P xs2 ys2"
  using assms by (metis list_all2_append2)

lemma Forall2_merge:
  "list_all2 P xs1 ys1 \<Longrightarrow> list_all2 P xs2 ys2 \<Longrightarrow>
   list_all2 P (xs1 @ xs2) (ys1 @ ys2)"
  by (rule list_all2_appendI)

lemma list_split_nth:
  assumes "n < length xs"
  shows "xs = take n xs @ xs ! n # drop (Suc n) xs"
  using assms by (metis id_take_nth_drop)

lemma cons_length [simp]: "length (x # xs) = Suc (length xs)"
  by simp

lemma combine_app:
  assumes "length xs = length ys"
  shows "zip (xs @ xs') (ys @ ys') = zip xs ys @ zip xs' ys'"
  using assms by (simp add: zip_append)

lemma forall_in_cons:
  "(\<forall>x \<in> set (a # xs). P x) \<longleftrightarrow>
   (P a \<and> (\<forall>x \<in> set xs. P x))"
  by auto

lemma forall_in_app:
  "(\<forall>x \<in> set (xs @ ys). P x) \<longleftrightarrow>
   ((\<forall>x \<in> set xs. P x) \<and> (\<forall>x \<in> set ys. P x))"
  by auto

definition prod_eq_dec :: "'a eq_decision \<Rightarrow> 'b eq_decision \<Rightarrow> ('a \<times> 'b) \<Rightarrow> ('a \<times> 'b) \<Rightarrow> bool" where
  "prod_eq_dec DA DB x y =
    (eq_dec DA (fst x) (fst y) \<and> eq_dec DB (snd x) (snd y))"

fun list_eq_dec :: "'a eq_decision \<Rightarrow> 'a list \<Rightarrow> 'a list \<Rightarrow> bool" where
  "list_eq_dec D [] [] = True"
| "list_eq_dec D (x # xs) (y # ys) =
    (eq_dec D x y \<and> list_eq_dec D xs ys)"
| "list_eq_dec D _ _ = False"

lemma prod_eq_dec_correct:
  "eq_decision_valid DA \<Longrightarrow> eq_decision_valid DB \<Longrightarrow>
    (prod_eq_dec DA DB x y \<longleftrightarrow> x = y)"
  by (cases x; cases y; simp add: prod_eq_dec_def eq_decision_valid_def)

lemma list_eq_dec_correct:
  "eq_decision_valid D \<Longrightarrow> (list_eq_dec D xs ys \<longleftrightarrow> xs = ys)"
  by (induction xs ys rule: list_induct2'; simp add: eq_decision_valid_def)

definition list_eqb :: "('a \<Rightarrow> 'b \<Rightarrow> bool) \<Rightarrow> 'a list \<Rightarrow> 'b list \<Rightarrow> bool" where
  "list_eqb eqb xs ys \<longleftrightarrow> list_all2 eqb xs ys"

lemma list_eqb_Nil [simp]: "list_eqb eqb [] []"
  by (simp add: list_eqb_def)

lemma list_eqb_Cons [simp]:
  "list_eqb eqb (x # xs) (y # ys) \<longleftrightarrow>
   (eqb x y \<and> list_eqb eqb xs ys)"
  by (simp add: list_eqb_def)

lemma list_eqb_Nil_Cons [simp]: "\<not> list_eqb eqb [] (y # ys)"
  by (simp add: list_eqb_def)

lemma list_eqb_Cons_Nil [simp]: "\<not> list_eqb eqb (x # xs) []"
  by (simp add: list_eqb_def)

lemma list_eqb_eq_nil [simp]: "list_eqb eqb xs [] \<longleftrightarrow> xs = []"
  by (cases xs; simp)

lemma list_eqb_eq_cons:
  "list_eqb eqb xs (y # ys) \<longleftrightarrow>
   (\<exists>x zs. xs = x # zs \<and> eqb x y \<and> list_eqb eqb zs ys)"
  by (cases xs; auto)

lemma list_eqb_eq:
  assumes "\<And>x y. eqb x y \<longleftrightarrow> x = y"
  shows "list_eqb eqb xs ys \<longleftrightarrow> xs = ys"
  using assms by (induction xs ys rule: list_induct2'; auto)

lemma list_eqb_refl:
  assumes "\<And>x. eqb x x"
  shows "list_eqb eqb xs xs"
  using assms by (induction xs; simp)

lemma list_eqb_true:
  assumes "\<And>x y. eqb x y \<Longrightarrow> P x y"
    and "list_eqb eqb xs ys"
  shows "list_all2 P xs ys"
  using assms by (induction xs ys rule: list_induct2'; auto)

definition option_eqb :: "('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> 'a option \<Rightarrow> 'a option \<Rightarrow> bool" where
  "option_eqb eqb x y \<longleftrightarrow> rel_option eqb x y"

lemma option_eqb_None [simp]: "option_eqb eqb None None"
  by (simp add: option_eqb_def)

lemma option_eqb_Some [simp]:
  "option_eqb eqb (Some x) (Some y) \<longleftrightarrow> eqb x y"
  by (simp add: option_eqb_def)

lemma option_eqb_None_Some [simp]: "\<not> option_eqb eqb None (Some y)"
  by (simp add: option_eqb_def)

lemma option_eqb_Some_None [simp]: "\<not> option_eqb eqb (Some x) None"
  by (simp add: option_eqb_def)

lemma option_eqb_eq:
  assumes "\<And>x y. eqb x y \<longleftrightarrow> x = y"
  shows "option_eqb eqb x y \<longleftrightarrow> x = y"
  using assms by (cases x; cases y; simp)

definition lift_option :: "'a option list \<Rightarrow> 'a list option" where
  "lift_option xs = those xs"

lemma lift_option_Nil [simp]: "lift_option [] = Some []"
  by (simp add: lift_option_def)

lemma lift_option_None [simp]: "lift_option (None # xs) = None"
  by (simp add: lift_option_def)

lemma lift_option_Some [simp]:
  "lift_option (Some x # xs) = map_option ((#) x) (lift_option xs)"
  by (simp add: lift_option_def)

lemma lift_option_map_some [simp]: "lift_option (map Some xs) = Some xs"
  by (induction xs; simp)

lemma lift_option_cons:
  "lift_option (x # xs) =
   (case x of None \<Rightarrow> None | Some y \<Rightarrow> map_option ((#) y) (lift_option xs))"
  by (cases x; simp)

lemma lift_option_app:
  "lift_option (xs @ ys) =
   (case lift_option xs of None \<Rightarrow> None
    | Some as \<Rightarrow> map_option ((@) as) (lift_option ys))"
proof (induction xs)
  case Nil
  then show ?case by (cases "lift_option ys"; simp)
next
  case (Cons x xs)
  then show ?case
  proof (cases x)
    case None
    then show ?thesis by simp
  next
    case (Some a)
    then show ?thesis
      using Cons.IH
      by (cases "lift_option xs"; cases "lift_option ys"; simp)
  qed
qed

definition list_prod_split :: "('a \<times> 'b) list \<Rightarrow> 'a list \<times> 'b list" where
  "list_prod_split xs = (map fst xs, map snd xs)"

definition list_prod_merge ::
    "'a list \<Rightarrow> 'b list \<Rightarrow> ('a \<times> 'b) list option" where
  "list_prod_merge xs ys =
    (if length xs = length ys then Some (zip xs ys) else None)"

lemma list_prod_merge_Cons [simp]:
  "list_prod_merge (x # xs) (y # ys) =
    map_option ((#) (x, y)) (list_prod_merge xs ys)"
  by (auto simp: list_prod_merge_def)

lemma list_prod_merge_Nil [simp]: "list_prod_merge [] [] = Some []"
  by (simp add: list_prod_merge_def)

lemma list_prod_merge_Nil_Cons [simp]: "list_prod_merge [] (y # ys) = None"
  by (simp add: list_prod_merge_def)

lemma list_prod_merge_Cons_Nil [simp]: "list_prod_merge (x # xs) [] = None"
  by (simp add: list_prod_merge_def)

lemma incl_cons_iff:
  "set (x # xs) \<subseteq> set ys \<longleftrightarrow> x \<in> set ys \<and> set xs \<subseteq> set ys"
  by auto

definition nperm :: "nat list \<Rightarrow> bool" where
  "nperm s \<longleftrightarrow> mset s = mset [0..<length s]"

definition do_nperm :: "nat list \<Rightarrow> 'a list \<Rightarrow> 'a \<Rightarrow> 'a list" where
  "do_nperm s xs d = map (\<lambda>i. if i < length xs then xs ! i else d) s"

definition trivial_nperm :: "nat \<Rightarrow> nat list" where
  "trivial_nperm n = [0..<n]"

lemma trivial_nperm_nperm [simp]: "nperm (trivial_nperm n)"
  by (simp add: nperm_def trivial_nperm_def)

lemma trivial_nperm_refl [simp]: "do_nperm (trivial_nperm (length xs)) xs d = xs"
proof -
  have "map (\<lambda>i. if i < length xs then xs ! i else d) [0..<length xs] =
      map (\<lambda>i. xs ! i) [0..<length xs]"
    by (rule map_cong; auto)
  then show ?thesis
    by (simp add: do_nperm_def trivial_nperm_def map_nth)
qed

fun find_index :: "nat list \<Rightarrow> nat \<Rightarrow> nat" where
  "find_index [] x = 0"
| "find_index (y # ys) x = (if x = y then 0 else Suc (find_index ys x))"

lemma find_index_nth:
  assumes "distinct xs" "n < length xs"
  shows "find_index xs (xs ! n) = n"
  using assms
proof (induction n arbitrary: xs)
  case 0
  then show ?case by (cases xs; simp)
next
  case (Suc n)
  then obtain x ys where xs: "xs = x # ys" by (cases xs; auto)
  with Suc have tail: "distinct ys" "n < length ys" and notin: "x \<notin> set ys"
    by auto
  have "x \<noteq> ys ! n" using notin nth_mem tail(2) by blast
  with Suc.IH[OF tail] xs show ?case by simp
qed

lemma nth_find_index:
  assumes "n \<in> set xs"
  shows "xs ! find_index xs n = n"
  using assms
proof (induction xs)
  case Nil
  then show ?case by simp
next
  case (Cons x xs)
  then show ?case by (cases "x = n"; auto)
qed

lemma map_nth_len:
  assumes "n < length xs"
  shows "map f xs ! n = f (xs ! n)"
  using assms by simp

lemma map_find_index_same:
  assumes "distinct xs"
  shows "map (find_index xs) xs = [0..<length xs]"
proof (rule nth_equalityI)
  show "length (map (find_index xs) xs) = length [0..<length xs]" by simp
  fix i
  assume "i < length (map (find_index xs) xs)"
  then show "map (find_index xs) xs ! i = [0..<length xs] ! i"
    using find_index_nth[OF assms, of i] by simp
qed

lemma do_nperm_length [simp]: "length (do_nperm s xs d) = length s"
  by (simp add: do_nperm_def)

lemma nperm_range:
  assumes "nperm s" "n < length s"
  shows "s ! n < length s"
proof -
  have "s ! n \<in> set s" using assms(2) nth_mem by blast
  moreover have "set s = set [0..<length s]"
    using assms(1) by (metis mset_eq_setD nperm_def)
  ultimately show ?thesis by simp
qed

lemma nperm_NoDup:
  assumes "nperm s"
  shows "distinct s"
  using assms mset_eq_imp_distinct_iff[of s "[0..<length s]"]
  by (simp add: nperm_def)

lemma nperm_map:
  "do_nperm s (map f xs) (f d) = map f (do_nperm s xs d)"
  by (simp add: do_nperm_def map_map)

lemma find_index_range:
  assumes "n \<in> set xs"
  shows "find_index xs n < length xs"
  using assms
proof (induction xs)
  case Nil
  then show ?case by simp
next
  case (Cons x xs)
  then show ?case by (cases "x = n"; auto)
qed

definition inverse_nperm :: "nat list \<Rightarrow> nat list" where
  "inverse_nperm s = map (find_index s) [0..<length s]"

lemma inverse_nperm_nperm:
  assumes perm: "nperm s"
  shows "nperm (inverse_nperm s)"
proof -
  have source: "mset s = mset [0..<length s]"
    using perm by (simp add: nperm_def)
  have distinct: "distinct s" by (rule nperm_NoDup[OF perm])
  have mapped: "map (find_index s) s = [0..<length s]"
    by (rule map_find_index_same[OF distinct])
  have mapped_msets: "mset (map (find_index s) s) =
      mset (map (find_index s) [0..<length s])"
    using source by (simp only: mset_map)
  have result: "mset (map (find_index s) [0..<length s]) =
      mset [0..<length s]"
    using mapped_msets mapped by simp
  show ?thesis
    using result by (simp add: nperm_def inverse_nperm_def)
qed

definition inverse_nperm_compose_refl1 ::
  "nat list \<Rightarrow> 'a list \<Rightarrow> 'a \<Rightarrow> bool" where
  "inverse_nperm_compose_refl1 s xs d \<longleftrightarrow>
    (nperm s \<longrightarrow> length xs = length s \<longrightarrow>
     do_nperm s (do_nperm (inverse_nperm s) xs d) d = xs)"

definition inverse_nperm_compose_refl2 ::
  "nat list \<Rightarrow> 'a list \<Rightarrow> 'a \<Rightarrow> bool" where
  "inverse_nperm_compose_refl2 s xs d \<longleftrightarrow>
    (nperm s \<longrightarrow> length xs = length s \<longrightarrow>
     do_nperm (inverse_nperm s) (do_nperm s xs d) d = xs)"

lemma do_nperm_permutation:
  assumes perm: "nperm s" and len: "length xs = length s"
  shows "mset xs = mset (do_nperm s xs d)"
proof -
  have source: "mset s = mset [0..<length s]"
    using perm by (simp add: nperm_def)
  have source_set: "set s = set [0..<length s]"
    by (rule mset_eq_setD[OF source])
  have in_range: "\<And>i. i \<in> set s \<Longrightarrow> i < length xs"
  proof -
    fix i
    assume member: "i \<in> set s"
    then have "i \<in> set [0..<length s]" using source_set by simp
    with len show "i < length xs" by simp
  qed
  have unfold: "do_nperm s xs d = map (\<lambda>i. xs ! i) s"
    unfolding do_nperm_def by (rule map_cong; auto intro: in_range)
  have "mset (map (\<lambda>i. xs ! i) s) =
      mset (map (\<lambda>i. xs ! i) [0..<length s])"
    using source by (simp only: mset_map)
  also have "map (\<lambda>i. xs ! i) [0..<length s] = xs"
    using len by (simp only: len[symmetric] map_nth)
  finally show ?thesis unfolding unfold by simp
qed

lemma nth_do_nperm:
  assumes "i < length s"
  shows "do_nperm s xs d ! i =
    (if s ! i < length xs then xs ! (s ! i) else d)"
  using assms by (simp add: do_nperm_def)

lemma Forall2_nperm_congr0:
  assumes perm: "nperm s" and len: "length xs = length s"
    and related: "list_all2 P xs ys"
  shows "list_all2 P (do_nperm s xs dx) (do_nperm s ys dy)"
  unfolding list_all2_conv_all_nth
proof (intro conjI)
  show "length (do_nperm s xs dx) = length (do_nperm s ys dy)" by simp
next
  show "\<forall>i<length (do_nperm s xs dx).
    P (do_nperm s xs dx ! i) (do_nperm s ys dy ! i)"
  proof (intro allI impI)
    fix i
    assume ilen0: "i < length (do_nperm s xs dx)"
    then have ilen: "i < length s" by simp
    have index: "s ! i < length s" by (rule nperm_range[OF perm ilen])
    have ylen: "length ys = length s"
      using related len by (simp add: list_all2_conv_all_nth)
    have source: "P (xs ! (s ! i)) (ys ! (s ! i))"
      using related index len by (simp add: list_all2_conv_all_nth)
    show "P (do_nperm s xs dx ! i) (do_nperm s ys dy ! i)"
      using source nth_do_nperm[OF ilen, of xs dx]
        nth_do_nperm[OF ilen, of ys dy] index len ylen by simp
  qed
qed

lemma Forall2_nperm_congr:
  assumes perm: "nperm s" and xlen: "length xs = length s"
    and ylen: "length ys = length s"
  shows "list_all2 P xs ys \<longleftrightarrow>
    list_all2 P (do_nperm s xs dx) (do_nperm s ys dy)"
proof
  assume "list_all2 P xs ys"
  then show "list_all2 P (do_nperm s xs dx) (do_nperm s ys dy)"
    by (rule Forall2_nperm_congr0[OF perm xlen])
next
  assume related: "list_all2 P (do_nperm s xs dx) (do_nperm s ys dy)"
  show "list_all2 P xs ys"
    unfolding list_all2_conv_all_nth
  proof (intro conjI allI impI)
    show "length xs = length ys" using xlen ylen by simp
  next
    fix k
    assume klen: "k < length xs"
    have source_mset: "mset s = mset [0..<length s]"
      using perm by (simp add: nperm_def)
    have source_set: "set s = set [0..<length s]"
      by (rule mset_eq_setD[OF source_mset])
    have range_member: "k \<in> set [0..<length s]" using klen xlen by simp
    have member: "k \<in> set s"
      using range_member source_set by simp
    let ?j = "find_index s k"
    have jlen: "?j < length s" by (rule find_index_range[OF member])
    have sj: "s ! ?j = k" by (rule nth_find_index[OF member])
    have at_j: "P (do_nperm s xs dx ! ?j) (do_nperm s ys dy ! ?j)"
      using related jlen by (simp add: list_all2_conv_all_nth)
    show "P (xs ! k) (ys ! k)"
      using at_j nth_do_nperm[OF jlen, of xs dx]
        nth_do_nperm[OF jlen, of ys dy] sj klen xlen ylen by simp
  qed
qed

definition swap_nperm :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list" where
  "swap_nperm n1 n2 n3 =
    [0..<n1] @ [Suc (n1 + n2)] @ [Suc n1..<Suc n1 + n2] @ [n1] @
    [Suc (Suc (n1 + n2))..<Suc (Suc (n1 + n2)) + n3]"

definition swap_nperm_nperm :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "swap_nperm_nperm n1 n2 n3 \<longleftrightarrow> nperm (swap_nperm n1 n2 n3)"

lemma map_nth_upt_prefix:
  "map (\<lambda>i. (xs @ ys) ! i) [0..<length xs] = xs"
  by (rule nth_equalityI; simp add: nth_append nth_upt)

lemma map_nth_upt_suffix:
  "map (\<lambda>i. (xs @ ys) ! i) [length xs..<length xs + length ys] = ys"
  by (rule nth_equalityI; simp add: nth_append nth_upt)

lemma map_nth_upt_middle:
  "map (\<lambda>i. (pre @ mid @ post) ! i)
      [length pre..<length pre + length mid] = mid"
  by (rule nth_equalityI; simp add: nth_append nth_upt)

lemma swap_nperm_do_nperm:
  "do_nperm (swap_nperm (length l1) (length l2) (length l3))
      (l1 @ i # l2 @ j # l3) d = l1 @ j # l2 @ i # l3"
proof -
  let ?xs = "l1 @ i # l2 @ j # l3"
  let ?s = "swap_nperm (length l1) (length l2) (length l3)"
  have bounded: "\<And>k. k \<in> set ?s \<Longrightarrow> k < length ?xs"
    by (auto simp: swap_nperm_def)
  have unfold: "do_nperm ?s ?xs d = map ((!) ?xs) ?s"
    unfolding do_nperm_def
  proof (rule map_cong)
    show "?s = ?s" by simp
  next
    fix k
    assume member: "k \<in> set ?s"
    have bound: "k < length ?xs" by (rule bounded[OF member])
    show "(if k < length ?xs then ?xs ! k else d) = ?xs ! k"
      by (simp only: if_P[OF bound])
  qed
  have prefix: "map ((!) ?xs) [0..<length l1] = l1"
    using map_nth_upt_prefix[of l1 "i # l2 @ j # l3"] by simp
  have middle:
    "map ((!) ?xs) [Suc (length l1)..<Suc (length l1) + length l2] = l2"
    using map_nth_upt_middle[of "l1 @ [i]" l2 "j # l3"] by simp
  have suffix:
    "map ((!) ?xs)
      [Suc (Suc (length l1 + length l2))..<
        Suc (Suc (length l1 + length l2)) + length l3] = l3"
    using map_nth_upt_middle[of "l1 @ [i] @ l2 @ [j]" l3 "[]"]
    by (simp add: algebra_simps)
  have ji: "?xs ! Suc (length l1 + length l2) = j"
  proof -
    have ge: "length l1 \<le> Suc (length l1 + length l2)" by simp
    show ?thesis
      by (subst nth_append_right[OF ge]; simp)
  qed
  have ii: "?xs ! length l1 = i" by (simp add: nth_append)
  have mapped: "map ((!) ?xs) ?s = l1 @ [j] @ l2 @ [i] @ l3"
    unfolding swap_nperm_def
    by (simp only: map_append list.map(1) list.map(2) prefix middle suffix ji ii)
  from unfold mapped show ?thesis by simp
qed

definition list_swap_nperm :: "nat \<Rightarrow> nat \<Rightarrow> nat list" where
  "list_swap_nperm n1 n2 = [n1..<n1+n2] @ [0..<n1]"

definition list_swap_nperm_nperm :: "nat \<Rightarrow> nat \<Rightarrow> bool" where
  "list_swap_nperm_nperm n1 n2 \<longleftrightarrow> nperm (list_swap_nperm n1 n2)"

lemma list_swap_nperm_do_nperm:
  "do_nperm (list_swap_nperm (length xs) (length ys)) (xs @ ys) d = ys @ xs"
proof -
  have all_indices:
    "\<And>i. i \<in> set (list_swap_nperm (length xs) (length ys)) \<Longrightarrow>
      i < length (xs @ ys)"
    by (auto simp: list_swap_nperm_def)
  have unfold:
    "do_nperm (list_swap_nperm (length xs) (length ys)) (xs @ ys) d =
      map (\<lambda>i. (xs @ ys) ! i)
        (list_swap_nperm (length xs) (length ys))"
    unfolding do_nperm_def
  proof (rule map_cong)
    show "list_swap_nperm (length xs) (length ys) =
      list_swap_nperm (length xs) (length ys)" by simp
  next
    fix i
    assume member: "i \<in> set (list_swap_nperm (length xs) (length ys))"
    have bound: "i < length (xs @ ys)" by (rule all_indices[OF member])
    have bound': "i < length xs + length ys" using bound by simp
    show "(if i < length (xs @ ys) then (xs @ ys) ! i else d) = (xs @ ys) ! i"
      by (simp add: bound')
  qed
  show ?thesis
    using unfold
    by (simp add: list_swap_nperm_def map_append
        map_nth_upt_prefix map_nth_upt_suffix)
qed

lemma NoDup_map_fst:
  assumes "distinct (map fst xs)" "(x, y) \<in> set xs" "(x, y') \<in> set xs"
  shows "y = y'"
proof -
  have inj: "inj_on fst (set xs)"
    using assms(1) by (simp add: distinct_map)
  have "(x, y) = (x, y')"
    by (rule inj_onD[OF inj _ assms(2) assms(3)]; simp)
  then show ?thesis by simp
qed

fun Zseq :: "int \<Rightarrow> nat \<Rightarrow> int list" where
  "Zseq lo 0 = []"
| "Zseq lo (Suc n) = lo # Zseq (lo + 1) n"

lemma Zseq_length [simp]: "length (Zseq s n) = n"
  by (induction n arbitrary: s; simp)

lemma Zseq_app:
  "Zseq start (len1 + len2) = Zseq start len1 @ Zseq (start + int len1) len2"
proof (induction len1 arbitrary: start)
  case 0
  then show ?case by simp
next
  case (Suc n)
  then show ?case by (simp add: algebra_simps)
qed

fun nat_list_insert :: "nat \<Rightarrow> nat list \<Rightarrow> nat list" where
  "nat_list_insert x [] = [x]"
| "nat_list_insert x (y # ys) =
    (if x \<le> y then x # y # ys else y # nat_list_insert x ys)"

fun nat_sort :: "nat list \<Rightarrow> nat list" where
  "nat_sort [] = []"
| "nat_sort (x # xs) = nat_list_insert x (nat_sort xs)"

lemma nat_list_insert_perm:
  "mset (x # xs) = mset (nat_list_insert x xs)"
  by (induction xs; auto split: if_splits)

lemma nat_sort_perm: "mset xs = mset (nat_sort xs)"
proof (induction xs)
  case Nil
  then show ?case by simp
next
  case (Cons a xs)
  have "mset (a # xs) = mset (a # nat_sort xs)"
    using Cons.IH by simp
  also have "... = mset (nat_list_insert a (nat_sort xs))"
    by (rule nat_list_insert_perm)
  finally show ?case by simp
qed

lemma nat_sort_nperm:
  assumes "nat_sort s = [0..<length s]"
  shows "nperm s"
  using assms nat_sort_perm[of s] by (simp add: nperm_def)

definition list_update_nth :: "'a list \<Rightarrow> nat \<Rightarrow> 'a \<Rightarrow> 'a list" where
  "list_update_nth xs n v = take n xs @ v # drop (Suc n) xs"

lemma list_eq_nth:
  assumes "length xs = length ys"
    and "\<And>n. n < length xs \<Longrightarrow> xs ! n = ys ! n"
  shows "xs = ys"
  using assms by (rule nth_equalityI)

lemma Zseq_nth:
  assumes "n < len"
  shows "Zseq start len ! n = start + int n"
  using assms
proof (induction n arbitrary: start len)
  case 0
  then show ?case by (cases len; simp)
next
  case (Suc n)
  then show ?case by (cases len; simp add: algebra_simps)
qed

lemma combine_skipn:
  "drop n (zip xs ys) = zip (drop n xs) (drop n ys)"
proof (induction n arbitrary: xs ys)
  case 0
  then show ?case by simp
next
  case (Suc n)
  then show ?case by (cases xs; cases ys; simp)
qed

lemma Zseq_firstn:
  assumes "n \<le> len"
  shows "take n (Zseq start len) = Zseq start n"
  using assms
proof (induction n arbitrary: start len)
  case 0
  then show ?case by simp
next
  case (Suc n)
  then show ?case by (cases len; simp)
qed

lemma Zseq_skipn:
  "drop n (Zseq start len) = Zseq (start + int n) (len - n)"
proof (induction n arbitrary: start len)
  case 0
  then show ?case by simp
next
  case (Suc n)
  then show ?case by (cases len; simp add: algebra_simps)
qed

definition factorial :: "int \<Rightarrow> int" where
  "factorial n = int (fact (nat (max 0 n)))"

lemma factorial_inc:
  assumes "0 \<le> n"
  shows "factorial (n + 1) = factorial n * (n + 1)"
  using assms by (simp add: factorial_def nat_add_distrib algebra_simps)

definition zeros :: "int \<Rightarrow> int list" where
  "zeros n = replicate (nat (max 0 n)) 0"

definition sum :: "int list \<Rightarrow> int" where
  "sum xs = sum_list xs"

lemma sum_app [simp]: "sum (xs @ ys) = sum xs + sum ys"
  by (simp add: sum_def)

lemma sum_bound:
  assumes bounds: "\<And>i. 0 \<le> i \<Longrightarrow> 0 \<le> Znth i xs 0 \<and> Znth i xs 0 \<le> b"
  shows "0 \<le> sum xs \<and> sum xs \<le> int (length xs) * b"
  using bounds
proof (induction xs)
  case Nil
  then show ?case by (simp add: sum_def)
next
  case (Cons a xs)
  have head: "0 \<le> a \<and> a \<le> b"
    using Cons.prems[of 0] by (simp add: Znth_def)
  have tail_bounds: "\<And>i. 0 \<le> i \<Longrightarrow>
      0 \<le> Znth i xs 0 \<and> Znth i xs 0 \<le> b"
  proof -
    fix i :: int
    assume nonnegative: "0 \<le> i"
    note step = Cons.prems[of "i + 1"]
    from step nonnegative show
      "0 \<le> Znth i xs 0 \<and> Znth i xs 0 \<le> b"
      by (simp add: Znth_cons)
  qed
  from Cons.IH[OF tail_bounds] head show ?case
    by (simp add: sum_def algebra_simps; linarith)
qed

lemma sum_bound_lt:
  assumes nonempty: "xs \<noteq> []"
    and bounds: "\<And>i. 0 \<le> i \<Longrightarrow> i < int (length xs) \<Longrightarrow>
      0 \<le> Znth i xs 0 \<and> Znth i xs 0 < b"
  shows "0 \<le> sum xs \<and> sum xs < int (length xs) * b"
proof -
  obtain a ys where xs: "xs = a # ys" using nonempty by (cases xs; auto)
  have head: "0 \<le> a \<and> a < b"
    using bounds[of 0] unfolding xs by (simp add: Znth_def)
  have b_nonnegative: "0 \<le> b" using head by linarith
  have weak: "\<And>i. 0 \<le> i \<Longrightarrow>
      0 \<le> Znth i ys 0 \<and> Znth i ys 0 \<le> b"
  proof -
    fix i :: int
    assume nonnegative: "0 \<le> i"
    show "0 \<le> Znth i ys 0 \<and> Znth i ys 0 \<le> b"
    proof (cases "i < int (length ys)")
      case True
      note step = bounds[of "i + 1"]
      from step nonnegative True show ?thesis
        unfolding xs by (simp add: Znth_cons; linarith)
    next
      case False
      have not_index: "\<not> nat i < length ys"
        using False nonnegative by simp
      with nonnegative b_nonnegative show ?thesis by (simp add: Znth_def)
    qed
  qed
  note tail = sum_bound[OF weak]
  show ?thesis using head tail unfolding xs
    by (simp add: sum_def algebra_simps; linarith)
qed

inductive interval_list :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int list \<Rightarrow> bool" where
  interval_list_nil: "interval_list pace lo hi []"
| interval_list_cons:
    "interval_list pace lo hi xs \<Longrightarrow> lo \<le> x \<Longrightarrow> x + pace \<le> hi \<Longrightarrow>
     list_all (\<lambda>y. x + pace < y \<or> y + pace < x) xs \<Longrightarrow>
     interval_list pace lo hi (x # xs)"

lemma interval_list_valid1:
  assumes "interval_list pace lo hi xs" "0 < pace"
  shows "list_all (\<lambda>x. lo \<le> x \<and> x < hi) xs"
  using assms by (induction rule: interval_list.induct; auto)

lemma interval_list_valid2:
  assumes "interval_list pace lo hi xs" "0 < pace"
  shows "distinct xs"
  using assms
proof (induction rule: interval_list.induct)
  case interval_list_nil
  then show ?case by simp
next
  case (interval_list_cons xs x)
  then show ?case
    by (auto simp: list_all_iff)
qed

lemma interval_list_valid3:
  assumes "interval_list pace lo hi xs"
  shows "list_all (\<lambda>x. lo \<le> x \<and> x + pace \<le> hi) xs"
  using assms by (induction rule: interval_list.induct; auto)

lemma interval_list_ConsD:
  assumes "interval_list pace lo hi (x # xs)"
  shows "interval_list pace lo hi xs \<and> lo \<le> x \<and> x + pace \<le> hi \<and>
    list_all (\<lambda>z. x + pace < z \<or> z + pace < x) xs"
  using assms by (cases rule: interval_list.cases; auto)

lemma interval_list_swap_head:
  assumes source: "interval_list pace lo hi (x # y # xs)"
  shows "interval_list pace lo hi (y # x # xs)"
proof -
  note head = interval_list_ConsD[OF source]
  have tail_y: "interval_list pace lo hi (y # xs)" using head by blast
  have xlo: "lo \<le> x" using head by blast
  have xhi: "x + pace \<le> hi" using head by blast
  have xsep: "list_all (\<lambda>z. x + pace < z \<or> z + pace < x) (y # xs)"
    using head by blast
  note second = interval_list_ConsD[OF tail_y]
  have tail: "interval_list pace lo hi xs" using second by blast
  have ylo: "lo \<le> y" using second by blast
  have yhi: "y + pace \<le> hi" using second by blast
  have ysep: "list_all (\<lambda>z. y + pace < z \<or> z + pace < y) xs"
    using second by blast
  from xsep have xy: "x + pace < y \<or> y + pace < x" and xrest:
    "list_all (\<lambda>z. x + pace < z \<or> z + pace < x) xs" by auto
  have yx: "y + pace < x \<or> x + pace < y" using xy by blast
  have xtail: "interval_list pace lo hi (x # xs)"
    by (rule ListLib.interval_list_cons[OF tail xlo xhi xrest])
  show ?thesis
    by (rule ListLib.interval_list_cons[OF xtail ylo yhi]; simp add: yx ysep)
qed

lemma interval_list_move_front:
  assumes source: "interval_list pace lo hi (prefix @ y # suffix)"
  shows "interval_list pace lo hi (y # prefix @ suffix)"
  using source
proof (induction prefix)
  case Nil
  then show ?case by simp
next
  case (Cons x prefix)
  have normalized: "interval_list pace lo hi (x # (prefix @ y # suffix))"
    using Cons.prems by simp
  note head = interval_list_ConsD[OF normalized]
  have tail_source: "interval_list pace lo hi (prefix @ y # suffix)" using head by blast
  have xlo: "lo \<le> x" using head by blast
  have xhi: "x + pace \<le> hi" using head by blast
  have xsep: "list_all (\<lambda>z. x + pace < z \<or> z + pace < x)
      (prefix @ y # suffix)" using head by blast
  have moved_tail: "interval_list pace lo hi (y # prefix @ suffix)"
    by (rule Cons.IH[OF tail_source])
  have same_set: "set (prefix @ y # suffix) = set (y # prefix @ suffix)" by auto
  have moved_sep: "list_all (\<lambda>z. x + pace < z \<or> z + pace < x)
      (y # prefix @ suffix)"
    using xsep same_set by (simp add: list_all_iff)
  have with_x: "interval_list pace lo hi (x # y # prefix @ suffix)"
    by (rule ListLib.interval_list_cons[OF moved_tail xlo xhi moved_sep])
  show ?case using interval_list_swap_head[OF with_x] by simp
qed

definition Zlist_max :: "int list \<Rightarrow> int \<Rightarrow> int" where
  "Zlist_max xs lo = foldr max xs lo"

lemma interval_perm_keep:
  assumes source: "interval_list pace lo hi xs" and permutation: "mset xs = mset ys"
  shows "interval_list pace lo hi ys"
  using source permutation
proof (induction ys arbitrary: xs)
  case Nil
  then have "xs = []" by simp
  with Nil show ?case by simp
next
  case (Cons y ys)
  have seteq: "set xs = set (y # ys)" by (rule mset_eq_setD[OF Cons.prems(2)])
  have member: "y \<in> set xs"
    using seteq by simp
  then obtain prefix suffix where split: "xs = prefix @ y # suffix"
    by (meson split_list)
  have moved: "interval_list pace lo hi (y # prefix @ suffix)"
    using Cons.prems(1) unfolding split by (rule interval_list_move_front)
  note head = interval_list_ConsD[OF moved]
  have tail_source: "interval_list pace lo hi (prefix @ suffix)" using head by blast
  have ylo: "lo \<le> y" using head by blast
  have yhi: "y + pace \<le> hi" using head by blast
  have ysep: "list_all (\<lambda>z. y + pace < z \<or> z + pace < y) (prefix @ suffix)"
    using head by blast
  have tail_mset: "mset (prefix @ suffix) = mset ys"
    using Cons.prems(2) split by simp
  have tail_target: "interval_list pace lo hi ys"
    by (rule Cons.IH[OF tail_source tail_mset])
  have same_set: "set (prefix @ suffix) = set ys"
    using tail_mset by (rule mset_eq_setD)
  have target_sep: "list_all (\<lambda>z. y + pace < z \<or> z + pace < y) ys"
    using ysep same_set by (simp add: list_all_iff)
  show ?case by (rule ListLib.interval_list_cons[OF tail_target ylo yhi target_sep])
qed

fun increasing_aux :: "int list \<Rightarrow> int \<Rightarrow> bool" where
  "increasing_aux [] x = True"
| "increasing_aux (y # ys) x = (x \<le> y \<and> increasing_aux ys y)"

fun increasing :: "int list \<Rightarrow> bool" where
  "increasing [] = True"
| "increasing (x # xs) = increasing_aux xs x"

lemma increasing_aux_tail_increasing:
  "increasing_aux xs x \<Longrightarrow> increasing xs"
  by (cases xs; auto)

lemma increasing_aux_head_le_all_In:
  "increasing_aux xs x \<Longrightarrow> y \<in> set xs \<Longrightarrow> x \<le> y"
proof (induction xs arbitrary: x)
  case Nil
  then show ?case by simp
next
  case (Cons a xs)
  then have xa: "x \<le> a" and tail: "increasing_aux xs a" by auto
  have "y = a \<or> y \<in> set xs" using Cons.prems(2) by simp
  then show ?case
  proof
    assume "y = a"
    with xa show ?thesis by simp
  next
    assume yin: "y \<in> set xs"
    have ay: "a \<le> y" by (rule Cons.IH[OF tail yin])
    from xa ay show ?thesis by (rule order_trans)
  qed
qed

fun decreasing_aux :: "int list \<Rightarrow> int \<Rightarrow> bool" where
  "decreasing_aux [] x = True"
| "decreasing_aux (y # ys) x = (y \<le> x \<and> decreasing_aux ys y)"

fun decreasing :: "int list \<Rightarrow> bool" where
  "decreasing [] = True"
| "decreasing (x # xs) = decreasing_aux xs x"

lemma decreasing_aux_tail_decreasing:
  "decreasing_aux xs x \<Longrightarrow> decreasing xs"
  by (cases xs; auto)

lemma decreasing_aux_head_ge_all_In:
  "decreasing_aux xs x \<Longrightarrow> y \<in> set xs \<Longrightarrow> y \<le> x"
proof (induction xs arbitrary: x)
  case Nil
  then show ?case by simp
next
  case (Cons a xs)
  then have ax: "a \<le> x" and tail: "decreasing_aux xs a" by auto
  have "y = a \<or> y \<in> set xs" using Cons.prems(2) by simp
  then show ?case
  proof
    assume "y = a"
    with ax show ?thesis by simp
  next
    assume "y \<in> set xs"
    from Cons.IH[OF tail this] ax show ?thesis by (rule order_trans)
  qed
qed

fun strict_decreasing_aux :: "int list \<Rightarrow> int \<Rightarrow> bool" where
  "strict_decreasing_aux [] x = True"
| "strict_decreasing_aux (y # ys) x = (y < x \<and> strict_decreasing_aux ys y)"

fun strict_decreasing :: "int list \<Rightarrow> bool" where
  "strict_decreasing [] = True"
| "strict_decreasing (x # xs) = strict_decreasing_aux xs x"

lemma strict_decreasing_aux_tail_strict_decreasing:
  "strict_decreasing_aux xs x \<Longrightarrow> strict_decreasing xs"
  by (cases xs; auto)

lemma strict_decreasing_aux_head_gt_all_In:
  "strict_decreasing_aux xs x \<Longrightarrow> y \<in> set xs \<Longrightarrow> y < x"
proof (induction xs arbitrary: x)
  case Nil
  then show ?case by simp
next
  case (Cons a xs)
  then have ax: "a < x" and tail: "strict_decreasing_aux xs a" by auto
  have "y = a \<or> y \<in> set xs" using Cons.prems(2) by simp
  then show ?case
  proof
    assume "y = a"
    with ax show ?thesis by simp
  next
    assume "y \<in> set xs"
    from Cons.IH[OF tail this] ax show ?thesis by (rule less_trans)
  qed
qed

fun upperbound :: "int \<Rightarrow> int list \<Rightarrow> bool" where
  "upperbound x [] = True"
| "upperbound x (y # ys) = (y \<le> x \<and> upperbound x ys)"

definition upper_bound :: "int \<Rightarrow> int list \<Rightarrow> bool" where
  "upper_bound = upperbound"

fun strict_upperbound :: "int \<Rightarrow> int list \<Rightarrow> bool" where
  "strict_upperbound x [] = True"
| "strict_upperbound x (y # ys) = (y < x \<and> strict_upperbound x ys)"

fun lowerbound :: "int \<Rightarrow> int list \<Rightarrow> bool" where
  "lowerbound x [] = True"
| "lowerbound x (y # ys) = (x \<le> y \<and> lowerbound x ys)"

definition lower_bound :: "int \<Rightarrow> int list \<Rightarrow> bool" where
  "lower_bound = lowerbound"

fun strict_lowerbound :: "int \<Rightarrow> int list \<Rightarrow> bool" where
  "strict_lowerbound x [] = True"
| "strict_lowerbound x (y # ys) = (x < y \<and> strict_lowerbound x ys)"

lemma upperbound_set_iff:
  "upperbound x xs \<longleftrightarrow> (\<forall>y \<in> set xs. y \<le> x)"
  by (induction xs; auto)

lemma lowerbound_set_iff:
  "lowerbound x xs \<longleftrightarrow> (\<forall>y \<in> set xs. x \<le> y)"
  by (induction xs; auto)

lemma upperbound_Znth:
  assumes "upperbound x xs" "0 \<le> i" "i < Zlength xs"
  shows "Znth i xs 0 \<le> x"
proof -
  have index: "nat i < length xs" using assms(2,3)
    by (simp add: Zlength_def)
  have "xs ! nat i \<in> set xs" using nth_mem index by blast
  with assms(1) have "xs ! nat i \<le> x" by (simp add: upperbound_set_iff)
  with assms index show ?thesis by (simp add: Znth_def)
qed

lemma lowerbound_Znth:
  assumes "lowerbound x xs" "0 \<le> i" "i < Zlength xs"
  shows "x \<le> Znth i xs 0"
proof -
  have index: "nat i < length xs" using assms(2,3)
    by (simp add: Zlength_def)
  have "xs ! nat i \<in> set xs" using nth_mem index by blast
  with assms(1) have "x \<le> xs ! nat i" by (simp add: lowerbound_set_iff)
  with assms index show ?thesis by (simp add: Znth_def)
qed

lemma upperbound_intro_Znth:
  assumes "\<And>i. 0 \<le> i \<Longrightarrow> i < Zlength xs \<Longrightarrow> Znth i xs 0 \<le> x"
  shows "upperbound x xs"
  unfolding upperbound_set_iff
proof
  fix y
  show "y \<in> set xs \<Longrightarrow> y \<le> x"
  proof -
    assume yin: "y \<in> set xs"
    from yin obtain n where n: "n < length xs" "xs ! n = y"
      by (meson in_set_conv_nth)
    have "Znth (int n) xs 0 \<le> x"
      by (rule assms; simp add: Zlength_def n)
    with n show "y \<le> x" by (simp add: Znth_def)
  qed
qed

lemma lowerbound_intro_Znth:
  assumes "\<And>i. 0 \<le> i \<Longrightarrow> i < Zlength xs \<Longrightarrow> x \<le> Znth i xs 0"
  shows "lowerbound x xs"
  unfolding lowerbound_set_iff
proof
  fix y
  show "y \<in> set xs \<Longrightarrow> x \<le> y"
  proof -
    assume yin: "y \<in> set xs"
    from yin obtain n where n: "n < length xs" "xs ! n = y"
      by (meson in_set_conv_nth)
    have "x \<le> Znth (int n) xs 0"
      by (rule assms; simp add: Zlength_def n)
    with n show "x \<le> y" by (simp add: Znth_def)
  qed
qed

lemma strict_upperbound_app:
  "strict_upperbound x xs \<Longrightarrow> v < x \<Longrightarrow>
   strict_upperbound x (xs @ [v])"
  by (induction xs; auto)

lemma upperbound_app:
  "strict_upperbound x xs \<Longrightarrow> v < x \<Longrightarrow>
   strict_upperbound x (xs @ [v])"
  by (rule strict_upperbound_app)

lemma strict_lowerbound_cons:
  "strict_lowerbound x xs \<Longrightarrow> x < v \<Longrightarrow>
   strict_lowerbound x (v # xs)"
  by simp

lemma lowerbound_app_cons:
  "lowerbound x xs \<Longrightarrow> x \<le> y \<Longrightarrow>
   lowerbound x (xs @ [y])"
  by (induction xs; auto)

lemma lowerbound_trans:
  "x \<le> y \<Longrightarrow> lowerbound y xs \<Longrightarrow> lowerbound x xs"
  by (auto simp: lowerbound_set_iff intro: order_trans)

lemma lowerbound_perm:
  "mset xs = mset ys \<Longrightarrow> lowerbound x xs \<Longrightarrow> lowerbound x ys"
  by (auto simp: lowerbound_set_iff dest: mset_eq_setD)

lemma upperbound_sublist_elim:
  assumes range: "0 \<le> lo" "lo \<le> hi" "hi \<le> Zlength xs"
    and bound: "upperbound x (sublist lo hi xs)"
    and index: "lo \<le> i" "i < hi"
  shows "Znth i xs 0 \<le> x"
proof -
  let ?j = "i - lo"
  have sub_length: "Zlength (sublist lo hi xs) = hi - lo"
    by (rule Zlength_sublist[OF range])
  have j_nonnegative: "0 \<le> ?j" using index by linarith
  have j_length: "?j < Zlength (sublist lo hi xs)"
    using sub_length index by linarith
  have "Znth ?j (sublist lo hi xs) 0 \<le> x"
    by (rule upperbound_Znth[OF bound j_nonnegative j_length])
  moreover have "Znth ?j (sublist lo hi xs) 0 = Znth i xs 0"
    using range index
    by (subst Znth_sublist; simp add: Zlength_def; linarith)
  ultimately show ?thesis by simp
qed

lemma upperbound_sublist_intro:
  assumes range: "0 \<le> lo" "lo \<le> hi" "hi \<le> Zlength xs"
    and points: "\<And>i. lo \<le> i \<Longrightarrow> i < hi \<Longrightarrow> Znth i xs 0 \<le> x"
  shows "upperbound x (sublist lo hi xs)"
proof (rule upperbound_intro_Znth)
  fix j :: int
  assume j0: "0 \<le> j" and jl: "j < Zlength (sublist lo hi xs)"
  have sub_length: "Zlength (sublist lo hi xs) = hi - lo"
    by (rule Zlength_sublist[OF range])
  have j_bound: "j < hi - lo" using jl sub_length by simp
  have lower_at: "lo \<le> lo + j" using j0 by simp
  have upper_at: "lo + j < lo + (hi - lo)"
    by (rule add_strict_left_mono[OF j_bound])
  have cancel: "lo + (hi - lo) = hi" by simp
  have upper_final: "lo + j < hi" using upper_at by (simp only: cancel)
  have at: "lo \<le> lo + j" "lo + j < hi"
    using lower_at upper_final by simp_all
  have "Znth (lo + j) xs 0 \<le> x" by (rule points[OF at])
  then show "Znth j (sublist lo hi xs) 0 \<le> x"
    using range j0 at by (subst Znth_sublist; simp add: Zlength_def add.commute)
qed

lemma lowerbound_sublist_elim:
  assumes range: "0 \<le> lo" "lo \<le> hi" "hi \<le> Zlength xs"
    and bound: "lowerbound x (sublist lo hi xs)"
    and index: "lo \<le> i" "i < hi"
  shows "x \<le> Znth i xs 0"
proof -
  let ?j = "i - lo"
  have sub_length: "Zlength (sublist lo hi xs) = hi - lo"
    by (rule Zlength_sublist[OF range])
  have j_nonnegative: "0 \<le> ?j" using index by linarith
  have j_length: "?j < Zlength (sublist lo hi xs)"
    using sub_length index by linarith
  have "x \<le> Znth ?j (sublist lo hi xs) 0"
    by (rule lowerbound_Znth[OF bound j_nonnegative j_length])
  moreover have "Znth ?j (sublist lo hi xs) 0 = Znth i xs 0"
    using range index
    by (subst Znth_sublist; simp add: Zlength_def; linarith)
  ultimately show ?thesis by simp
qed

lemma lowerbound_sublist_intro:
  assumes range: "0 \<le> lo" "lo \<le> hi" "hi \<le> Zlength xs"
    and points: "\<And>i. lo \<le> i \<Longrightarrow> i < hi \<Longrightarrow> x \<le> Znth i xs 0"
  shows "lowerbound x (sublist lo hi xs)"
proof (rule lowerbound_intro_Znth)
  fix j :: int
  assume j0: "0 \<le> j" and jl: "j < Zlength (sublist lo hi xs)"
  have sub_length: "Zlength (sublist lo hi xs) = hi - lo"
    by (rule Zlength_sublist[OF range])
  have j_bound: "j < hi - lo" using jl sub_length by simp
  have lower_at: "lo \<le> lo + j" using j0 by simp
  have upper_at: "lo + j < lo + (hi - lo)"
    by (rule add_strict_left_mono[OF j_bound])
  have cancel: "lo + (hi - lo) = hi" by simp
  have upper_final: "lo + j < hi" using upper_at by (simp only: cancel)
  have at: "lo \<le> lo + j" "lo + j < hi"
    using lower_at upper_final by simp_all
  have "x \<le> Znth (lo + j) xs 0" by (rule points[OF at])
  then show "x \<le> Znth j (sublist lo hi xs) 0"
    using range j0 at by (subst Znth_sublist; simp add: Zlength_def add.commute)
qed

fun list_insert :: "int \<Rightarrow> int list \<Rightarrow> int list" where
  "list_insert x [] = [x]"
| "list_insert x (y # ys) =
    (if x \<le> y then x # y # ys else y # list_insert x ys)"

fun sort :: "int list \<Rightarrow> int list" where
  "sort [] = []"
| "sort (x # xs) = list_insert x (sort xs)"

lemma list_insert_In [simp]:
  "x \<in> set (list_insert a xs) \<longleftrightarrow> x \<in> set xs \<or> x = a"
  by (induction xs; auto split: if_splits)

lemma increasing_aux_list_insert:
  "increasing_aux xs x \<Longrightarrow> x \<le> a \<Longrightarrow>
   increasing_aux (list_insert a xs) x"
  by (induction xs arbitrary: x; auto split: if_splits)

lemma increasing_list_insert:
  "increasing xs \<Longrightarrow> increasing (list_insert a xs)"
  by (cases xs; auto simp: increasing_aux_list_insert split: if_splits)

lemma sort_list_increasing: "increasing (sort xs)"
  by (induction xs; simp add: increasing_list_insert)

lemma list_insert_perm: "mset (x # xs) = mset (list_insert x xs)"
  by (induction xs; auto split: if_splits)

lemma sort_list_perm: "mset xs = mset (sort xs)"
proof (induction xs)
  case Nil
  then show ?case by simp
next
  case (Cons a xs)
  have "mset (a # xs) = mset (a # sort xs)" using Cons.IH by simp
  also have "... = mset (list_insert a (sort xs))" by (rule list_insert_perm)
  finally show ?case by simp
qed

lemma interval_list_compress:
  assumes "interval_list pace lo1 hi1 xs" "lo1 \<le> lo2" "hi2 \<le> hi1"
    "list_all (\<lambda>x. lo2 \<le> x \<and> x + pace \<le> hi2) xs"
  shows "interval_list pace lo2 hi2 xs"
  using assms
proof (induction arbitrary: lo2 hi2 rule: interval_list.induct)
  case interval_list_nil
  show ?case by (rule ListLib.interval_list_nil)
next
  case (interval_list_cons pace0 lo0 hi0 xs x)
  from interval_list_cons.prems(3) have xlo: "lo2 \<le> x" by simp
  from interval_list_cons.prems(3) have xhi: "x + pace0 \<le> hi2" by simp
  from interval_list_cons.prems(3) have tail_bounds:
    "list_all (\<lambda>x. lo2 \<le> x \<and> x + pace0 \<le> hi2) xs" by simp
  have tail: "interval_list pace0 lo2 hi2 xs"
    using interval_list_cons.IH interval_list_cons.prems(1,2) tail_bounds by blast
  show ?case
    by (rule ListLib.interval_list_cons[OF tail xlo xhi interval_list_cons.hyps(4)])
qed

lemma increasing_interval_list_range:
  assumes pace: "0 \<le> pace" and lohi: "lo \<le> hi"
    and interval: "interval_list pace lo hi xs" and sorted: "increasing xs"
  shows "lo + Zlength xs * (pace + 1) \<le> hi + pace + 1"
  using interval sorted lohi
proof (induction xs arbitrary: lo rule: list.induct)
  case Nil
  then show ?case using pace by (simp add: Zlength_def; linarith)
next
  case (Cons a xs)
  note head = interval_list_ConsD[OF Cons.prems(1)]
  have tail: "interval_list pace lo hi xs" using head by blast
  have alo: "lo \<le> a" using head by blast
  have xsep: "list_all (\<lambda>z. a + pace < z \<or> z + pace < a) xs"
    using head by blast
  have inc_aux: "increasing_aux xs a" using Cons.prems(2) by simp
  show ?case
  proof (cases xs)
    case Nil
    then show ?thesis using Cons.prems(3) pace by (simp add: Zlength_def; linarith)
  next
    case (Cons b bs)
    have tail_sorted: "increasing xs"
      by (rule increasing_aux_tail_increasing[OF inc_aux])
    have all_lower: "\<And>y. y \<in> set xs \<Longrightarrow> a + pace + 1 \<le> y"
    proof -
      fix y
      assume member: "y \<in> set xs"
      have ay: "a \<le> y" by (rule increasing_aux_head_le_all_In[OF inc_aux member])
      have separation: "a + pace < y \<or> y + pace < a"
        using xsep member by (simp add: list_all_iff)
      show "a + pace + 1 \<le> y" using ay separation pace by linarith
    qed
    have valid_tail: "list_all (\<lambda>y. lo \<le> y \<and> y + pace \<le> hi) xs"
      by (rule interval_list_valid3[OF tail])
    have narrowed_bounds:
      "list_all (\<lambda>y. a + pace + 1 \<le> y \<and> y + pace \<le> hi) xs"
      using valid_tail all_lower by (auto simp: list_all_iff)
    have narrowed: "interval_list pace (a + pace + 1) hi xs"
      by (rule interval_list_compress[OF tail _ order_refl narrowed_bounds];
          use alo pace in linarith)
    have bmember: "b \<in> set xs" using Cons by simp
    have new_lo_hi: "a + pace + 1 \<le> hi"
      using all_lower[OF bmember] valid_tail bmember pace
      by (auto simp: list_all_iff; linarith)
    have ih: "a + pace + 1 + Zlength xs * (pace + 1) \<le> hi + pace + 1"
      by (rule Cons.IH[OF narrowed tail_sorted new_lo_hi])
    show ?thesis using ih alo
      by (simp add: Zlength_def algebra_simps; linarith)
  qed
qed

lemma interval_list_range:
  assumes pace: "0 \<le> pace" and lohi: "lo \<le> hi"
    and interval: "interval_list pace lo hi xs"
  shows "lo + Zlength xs * (pace + 1) \<le> hi + pace + 1"
proof -
  have sorted_interval: "interval_list pace lo hi (sort xs)"
    by (rule interval_perm_keep[OF interval sort_list_perm])
  have length_eq: "length xs = length (sort xs)"
    by (rule mset_eq_length[OF sort_list_perm])
  have same_length: "Zlength (sort xs) = Zlength xs"
    using length_eq by (simp add: Zlength_def)
  have "lo + Zlength (sort xs) * (pace + 1) \<le> hi + pace + 1"
    by (rule increasing_interval_list_range[OF pace lohi sorted_interval sort_list_increasing])
  then show ?thesis by (simp only: same_length)
qed

lemma Zlength_replace_Znth:
  "Zlength (replace_Znth n v xs) = Zlength xs"
  by (simp add: replace_Znth_def replace_nth_def Zlength_def)

end
