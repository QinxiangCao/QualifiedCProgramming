theory P015_435A_queue_on_bus_stop_lib
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" SpecHelpers
begin

definition ValidBusLoading :: "int list \<Rightarrow> int \<Rightarrow> int list \<Rightarrow> bool" where
  "ValidBusLoading groups capacity cuts \<longleftrightarrow>
    2 \<le> Zlength cuts \<and> Znth 0 cuts 0 = 0 \<and>
    Znth (Zlength cuts - 1) cuts 0 = Zlength groups \<and> mono_inc cuts \<and>
    (\<forall>k. 0 \<le> k \<and> k < Zlength cuts - 1 \<longrightarrow>
      foldr (+) (sublist (Znth k cuts 0) (Znth (k+1) cuts 0) groups) 0 \<le> capacity)"

definition Pre :: "int \<Rightarrow> int list \<Rightarrow> bool" where
  "Pre capacity groups \<longleftrightarrow> 1 \<le> Zlength groups \<and> Zlength groups \<le> 100 \<and>
    1 \<le> capacity \<and> capacity \<le> 100 \<and> list_all (\<lambda>size. 1 \<le> size \<and> size \<le> capacity) groups"

definition Spec :: "int \<Rightarrow> int list \<Rightarrow> int \<Rightarrow> bool" where
  "Spec capacity groups out \<longleftrightarrow> MaxMin.min_value_of_subset (\<le>)
    (ValidBusLoading groups capacity) (\<lambda>cuts. Zlength cuts - 1) out"

definition GreedyBusLoading :: "int list \<Rightarrow> int \<Rightarrow> int list \<Rightarrow> bool" where
  "GreedyBusLoading groups capacity cuts \<longleftrightarrow> ValidBusLoading groups capacity cuts \<and>
    (\<forall>k. 0 \<le> k \<and> k < Zlength cuts - 2 \<longrightarrow> capacity <
      foldr (+) (sublist (Znth k cuts 0) (Znth (k+1) cuts 0 + 1) groups) 0)"

definition GreedyPrefixState :: "int list \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "GreedyPrefixState groups capacity buses used \<longleftrightarrow>
    (groups = [] \<and> buses = 1 \<and> used = 0) \<or>
    (\<exists>cuts. GreedyBusLoading groups capacity cuts \<and> Zlength cuts = buses + 1 \<and>
      used = foldr (+) (sublist (Znth (Zlength cuts - 2) cuts 0) (Zlength groups) groups) 0)"

lemma Zlength_replace_Znth__greedy_transitions:
  "Zlength (replace_Znth n v (l::'a list)) = Zlength l"
  by (rule Zlength_replace_Znth)

lemma Znth_app_left__greedy_transitions:
  "0 \<le> i \<and> i < Zlength l1 \<Longrightarrow> Znth i (l1 @ l2) d = Znth i l1 d"
  by (simp add: app_Znth1)

lemma Znth_app_last__greedy_transitions:
  "Znth (Zlength l) (l @ [x]) d = x"
  by (simp add: Znth_def)

lemma sublist_app_left__greedy_transitions:
  "0 \<le> lo \<and> lo \<le> hi \<Longrightarrow> hi \<le> Zlength l \<Longrightarrow>
    sublist lo hi (l @ [x]) = sublist lo hi l"
  by (rule sublist_split_app_l) auto

lemma sublist_snoc__greedy_transitions:
  "0 \<le> i \<and> i < Zlength l \<Longrightarrow>
    sublist 0 (i+1) l = sublist 0 i l @ [Znth i l d]"
  by (subst sublist_split[where mid=i]) (auto simp: sublist_single)

lemma sublist_snoc_end__greedy_transitions:
  "0 \<le> lo \<and> lo \<le> Zlength l \<Longrightarrow>
    sublist lo (Zlength l + 1) (l @ [x]) = sublist lo (Zlength l) l @ [x]"
  by (subst sublist_split[where mid="Zlength l"])
    (auto simp: sublist_app_left__greedy_transitions sublist_def take_append)

lemma sublist_same__greedy_transitions:
  "sublist i i (l::'a list) = []"
  by (simp add: sublist_def Nsublist_def)

lemma fold_right_add_snoc__greedy_transitions:
  "foldr (+) (l @ [x]) (0::int) = foldr (+) l 0 + x"
  by (induction l) (simp_all add: add.assoc)

lemma foldr_add_accumulator_case:
  "foldr (+) (l::int list) x = foldr (+) l 0 + x"
  by (induction l) (simp_all add: add.assoc)

lemma mono_inc_snoc__greedy_transitions:
  fixes last :: int
  assumes "1 \<le> Zlength cuts" "mono_inc cuts" "Znth (Zlength cuts - 1) cuts 0 < last"
  shows "mono_inc (cuts @ [last])"
proof (unfold mono_inc_def, intro allI impI)
  fix a b
  assume ab: "0 \<le> a" "a < b" "b < Zlength (cuts @ [last])"
  show "Znth a (cuts @ [last]) 0 < Znth b (cuts @ [last]) 0"
  proof (cases "b < Zlength cuts")
    case True
    then show ?thesis using ab assms(2) unfolding mono_inc_def
      by (simp add: app_Znth1)
  next
    case False
    then have b: "b = Zlength cuts" using ab by auto
    have a: "0 \<le> a \<and> a < Zlength cuts" using ab b by auto
    have "Znth a cuts 0 \<le> Znth (Zlength cuts - 1) cuts 0"
      using assms(2) a unfolding mono_inc_def by (smt (verit))
    then have lt: "Znth a cuts 0 < last" using assms(3) by linarith
    have ra: "Znth a (cuts@[last]) 0 = Znth a cuts 0"
      by (rule Znth_app_left__greedy_transitions[OF a])
    have rb: "Znth (Zlength cuts) (cuts@[last]) 0 = last"
      by (rule Znth_app_last__greedy_transitions)
    show ?thesis using lt ra rb b by metis
  qed
qed

lemma mono_inc_replace_last__greedy_transitions:
  fixes last :: int
  assumes "2 \<le> Zlength cuts" "mono_inc cuts" "Znth (Zlength cuts - 1) cuts 0 < last"
  shows "mono_inc (replace_Znth (Zlength cuts - 1) last cuts)"
proof (unfold mono_inc_def, intro allI impI)
  fix a b
  assume ab: "0 \<le> a" "a < b" "b < Zlength (replace_Znth (Zlength cuts - 1) last cuts)"
  have ranges: "0 \<le> b" "b < Zlength cuts" "a < Zlength cuts" "a \<noteq> Zlength cuts - 1"
    using ab by (auto simp: replace_Znth_def replace_nth_def)
  have left: "Znth a (replace_Znth (Zlength cuts - 1) last cuts) 0 = Znth a cuts 0"
    by (rule Znth_replace_Znth_Diff) (use assms ab ranges in auto)
  show "Znth a (replace_Znth (Zlength cuts - 1) last cuts) 0 < Znth b (replace_Znth (Zlength cuts - 1) last cuts) 0"
  proof (cases "b = Zlength cuts - 1")
    case True
    have "Znth a cuts 0 < Znth (Zlength cuts - 1) cuts 0"
      using assms(2) ab ranges True unfolding mono_inc_def by blast
    then have lt: "Znth a cuts 0 < last" using assms(3) by linarith
    have rb: "Znth b (replace_Znth (Zlength cuts-1) last cuts) 0 = last"
      unfolding True by (rule Znth_replace_Znth_Same) (use assms(1) in auto)
    show ?thesis using left rb lt by simp
  next
    case False
    have rb: "Znth b (replace_Znth (Zlength cuts-1) last cuts) 0 = Znth b cuts 0"
      by (rule Znth_replace_Znth_Diff) (use assms(1) ab ranges False in auto)
    note h = assms(2)[unfolded mono_inc_def]
    have old: "Znth a cuts 0 < Znth b cuts 0"
      by (rule h[rule_format, OF ab(1,2) ranges(2)])
    show ?thesis using left rb old by simp
  qed
qed

lemma valid_cut_bounds__greedy_transitions:
  assumes "ValidBusLoading groups capacity cuts" "0 \<le> j \<and> j < Zlength cuts"
  shows "(0 \<le> Znth j cuts 0 \<and> Znth j cuts 0 \<le> Zlength groups) \<and>
    (j < Zlength cuts - 1 \<longrightarrow> Znth j cuts 0 < Zlength groups)"
proof -
  have h: "2 \<le> Zlength cuts" "Znth 0 cuts 0 = 0"
    "Znth (Zlength cuts - 1) cuts 0 = Zlength groups" "mono_inc cuts"
    using assms(1) unfolding ValidBusLoading_def by auto
  have low: "0 \<le> Znth j cuts 0"
    using h assms(2) unfolding mono_inc_def by (smt (verit))
  have high: "Znth j cuts 0 \<le> Zlength groups"
    using h assms(2) unfolding mono_inc_def by (smt (verit))
  have strict: "j < Zlength cuts - 1 \<Longrightarrow> Znth j cuts 0 < Zlength groups"
    using h assms(2) unfolding mono_inc_def by (smt (verit))
  show ?thesis using low high strict by blast
qed

lemma greedy_prefix_state_singleton__greedy_transitions:
  "1 \<le> x \<and> x \<le> capacity \<Longrightarrow> GreedyPrefixState [x] capacity 1 x"
  unfolding GreedyPrefixState_def GreedyBusLoading_def ValidBusLoading_def
  apply (rule disjI2, rule exI[where x="[0,1]"])
  by (auto simp: mono_inc_def Znth_def sublist_def; presburger)

lemma greedy_prefix_state_overflow_snoc__greedy_transitions:
  assumes x: "1 \<le> x \<and> x \<le> capacity" and over: "capacity < used + x"
    and state: "GreedyPrefixState groups capacity buses used"
  shows "GreedyPrefixState (groups @ [x]) capacity (buses+1) x"
proof -
  obtain cuts where g: "GreedyBusLoading groups capacity cuts" and count: "Zlength cuts = buses+1"
    and used: "used = foldr (+) (sublist (Znth (Zlength cuts-2) cuts 0) (Zlength groups) groups) 0"
    using state x over unfolding GreedyPrefixState_def by auto
  have valid: "ValidBusLoading groups capacity cuts" and maximal:
    "\<And>k. 0 \<le> k \<and> k < Zlength cuts-2 \<Longrightarrow> capacity < foldr (+) (sublist (Znth k cuts 0) (Znth (k+1) cuts 0+1) groups) 0"
    using g unfolding GreedyBusLoading_def by auto
  have len: "2 \<le> Zlength cuts" and first: "Znth 0 cuts 0 = 0"
    and last: "Znth (Zlength cuts-1) cuts 0 = Zlength groups" and mono: "mono_inc cuts"
    and cap: "\<And>k. 0 \<le> k \<and> k < Zlength cuts-1 \<Longrightarrow> foldr (+) (sublist (Znth k cuts 0) (Znth (k+1) cuts 0) groups) 0 \<le> capacity"
    using valid unfolding ValidBusLoading_def by auto
  let ?new = "cuts @ [Zlength groups+1]"
  have read: "\<And>j. 0 \<le> j \<and> j < Zlength cuts \<Longrightarrow> Znth j ?new 0 = Znth j cuts 0"
    by (rule Znth_app_left__greedy_transitions)
  have newlast: "Znth (Zlength cuts) ?new 0 = Zlength groups+1"
    by (rule Znth_app_last__greedy_transitions)
  have zerorange: "0 \<le> (0::int) \<and> 0 < Zlength cuts" using len by linarith
  have firstnew: "Znth 0 ?new 0 = 0" using read[OF zerorange] first by simp
  have lastrange: "0 \<le> Zlength cuts-1 \<and> Zlength cuts-1 < Zlength cuts" using len by linarith
  have lastread: "Znth (Zlength cuts-1) ?new 0 = Zlength groups"
    using read[OF lastrange] last by simp
  have bounds: "\<And>j. 0 \<le> j \<and> j < Zlength cuts \<Longrightarrow> 0 \<le> Znth j cuts 0 \<and> Znth j cuts 0 \<le> Zlength groups"
    using valid_cut_bounds__greedy_transitions[OF valid] by blast
  have order: "\<And>k. 0 \<le> k \<and> k+1 < Zlength cuts \<Longrightarrow> Znth k cuts 0 < Znth (k+1) cuts 0"
    using mono unfolding mono_inc_def by auto
  have segments: "\<And>k. 0 \<le> k \<and> k < Zlength ?new-1 \<Longrightarrow>
    foldr (+) (sublist (Znth k ?new 0) (Znth (k+1) ?new 0) (groups@[x])) 0 \<le> capacity"
  proof -
    fix k assume k: "0 \<le> k \<and> k < Zlength ?new-1"
    show "foldr (+) (sublist (Znth k ?new 0) (Znth (k+1) ?new 0) (groups@[x])) 0 \<le> capacity"
    proof (cases "k = Zlength cuts-1")
      case True
      have krange: "0 \<le> k \<and> k < Zlength cuts" using len True by linarith
      have rk: "Znth k ?new 0 = Znth k cuts 0" by (rule read[OF krange])
      have r: "Znth k ?new 0 = Zlength groups" "Znth (k+1) ?new 0 = Zlength groups+1"
        using True rk newlast last by auto
      show ?thesis using x unfolding r by (simp add: sublist_def take_append)
    next
      case False
      have kr: "0 \<le> k \<and> k < Zlength cuts-1" using k False by auto
      have rr: "0 \<le> k+1 \<and> k+1 < Zlength cuts" using kr by auto
      have rk: "Znth k ?new 0 = Znth k cuts 0" by (rule read) (use kr in auto)
      have slice: "sublist (Znth k cuts 0) (Znth (k+1) cuts 0) (groups@[x]) = sublist (Znth k cuts 0) (Znth (k+1) cuts 0) groups"
        by (rule sublist_app_left__greedy_transitions) (use bounds[of k] bounds[OF rr] order[of k] kr in auto)
      show ?thesis using cap[OF kr] rk read[OF rr] slice by simp
    qed
  qed
  have vnew: "ValidBusLoading (groups@[x]) capacity ?new"
    unfolding ValidBusLoading_def
    using len first last segments mono_inc_snoc__greedy_transitions[OF _ mono, of "Zlength groups+1"]
      firstnew newlast by auto
  have mnew: "\<And>k. 0 \<le> k \<and> k < Zlength ?new-2 \<Longrightarrow> capacity <
    foldr (+) (sublist (Znth k ?new 0) (Znth (k+1) ?new 0+1) (groups@[x])) 0"
  proof -
    fix k assume k: "0 \<le> k \<and> k < Zlength ?new-2"
    have kr: "0 \<le> k \<and> k < Zlength cuts-1" and rr: "0 \<le> k+1 \<and> k+1 < Zlength cuts" using k by auto
    have rk: "Znth k ?new 0 = Znth k cuts 0" by (rule read) (use kr in auto)
    show "capacity < foldr (+) (sublist (Znth k ?new 0) (Znth (k+1) ?new 0+1) (groups@[x])) 0"
    proof (cases "k < Zlength cuts-2")
      case True
      have bound: "Znth (k+1) cuts 0 < Zlength groups"
        using valid_cut_bounds__greedy_transitions[OF valid rr] True by auto
      have slice: "sublist (Znth k cuts 0) (Znth (k+1) cuts 0+1) (groups@[x]) = sublist (Znth k cuts 0) (Znth (k+1) cuts 0+1) groups"
        by (rule sublist_app_left__greedy_transitions) (use bounds[of k] kr order[of k] rr bound in auto)
      show ?thesis using maximal[of k] True kr rk read[OF rr] slice by simp
    next
      case False
      have keq: "k = Zlength cuts-2" using kr False by auto
      have endread: "Znth (k+1) cuts 0 = Zlength groups" using keq last by simp
      have slice: "sublist (Znth k cuts 0) (Zlength groups+1) (groups@[x]) = sublist (Znth k cuts 0) (Zlength groups) groups @ [x]"
        by (rule sublist_snoc_end__greedy_transitions) (use bounds[of k] kr in auto)
      show ?thesis using over used rk read[OF rr] endread slice keq
        foldr_add_accumulator_case[of "sublist (Znth k cuts 0) (Zlength groups) groups" x]
        by (simp add: fold_right_add_snoc__greedy_transitions)
    qed
  qed
  have tail: "foldr (+) (sublist (Znth (Zlength ?new-2) ?new 0) (Zlength (groups@[x])) (groups@[x])) 0 = x"
    using len lastread by (simp add: sublist_def take_append)
  show ?thesis unfolding GreedyPrefixState_def
    apply (rule disjI2, rule exI[where x="?new"])
    using vnew mnew count tail by (simp add: GreedyBusLoading_def)
qed

lemma greedy_prefix_state_fit_snoc__greedy_transitions:
  assumes x: "1 \<le> x \<and> x \<le> capacity" and fit: "used+x \<le> capacity"
    and state: "GreedyPrefixState groups capacity buses used"
  shows "GreedyPrefixState (groups@[x]) capacity buses (used+x)"
proof (cases "groups = [] \<and> buses = 1 \<and> used = 0")
  case True
  then show ?thesis using greedy_prefix_state_singleton__greedy_transitions[OF x] by simp
next
  case False
  obtain cuts where g: "GreedyBusLoading groups capacity cuts" and count: "Zlength cuts = buses+1"
    and used: "used = foldr (+) (sublist (Znth (Zlength cuts-2) cuts 0) (Zlength groups) groups) 0"
    using state False unfolding GreedyPrefixState_def by blast
  have valid: "ValidBusLoading groups capacity cuts" and maximal:
    "\<And>k. 0 \<le> k \<and> k < Zlength cuts-2 \<Longrightarrow> capacity < foldr (+) (sublist (Znth k cuts 0) (Znth (k+1) cuts 0+1) groups) 0"
    using g unfolding GreedyBusLoading_def by auto
  have len: "2 \<le> Zlength cuts" and first: "Znth 0 cuts 0 = 0"
    and last: "Znth (Zlength cuts-1) cuts 0 = Zlength groups" and mono: "mono_inc cuts"
    and cap: "\<And>k. 0 \<le> k \<and> k < Zlength cuts-1 \<Longrightarrow> foldr (+) (sublist (Znth k cuts 0) (Znth (k+1) cuts 0) groups) 0 \<le> capacity"
    using valid unfolding ValidBusLoading_def by auto
  let ?new = "replace_Znth (Zlength cuts-1) (Zlength groups+1) cuts"
  have length: "Zlength ?new = Zlength cuts" by (rule Zlength_replace_Znth)
  have read: "\<And>j. 0 \<le> j \<and> j < Zlength cuts-1 \<Longrightarrow> Znth j ?new 0 = Znth j cuts 0"
    by (rule Znth_replace_Znth_Diff) (use len in auto)
  have readlast: "Znth (Zlength cuts-1) ?new 0 = Zlength groups+1"
    by (rule Znth_replace_Znth_Same) (use len in auto)
  have zerorange: "0 \<le> (0::int) \<and> 0 < Zlength cuts-1" using len by linarith
  have firstnew: "Znth 0 ?new 0 = 0" using read[OF zerorange] first by simp
  have tailrange: "0 \<le> Zlength cuts-2 \<and> Zlength cuts-2 < Zlength cuts-1" using len by linarith
  have readtail: "Znth (Zlength cuts-2) ?new 0 = Znth (Zlength cuts-2) cuts 0"
    by (rule read[OF tailrange])
  have bounds: "\<And>j. 0 \<le> j \<and> j < Zlength cuts \<Longrightarrow> 0 \<le> Znth j cuts 0 \<and> Znth j cuts 0 \<le> Zlength groups"
    using valid_cut_bounds__greedy_transitions[OF valid] by blast
  have order: "\<And>k. 0 \<le> k \<and> k+1 < Zlength cuts \<Longrightarrow> Znth k cuts 0 < Znth (k+1) cuts 0"
    using mono unfolding mono_inc_def by auto
  have segments: "\<And>k. 0 \<le> k \<and> k < Zlength ?new-1 \<Longrightarrow>
    foldr (+) (sublist (Znth k ?new 0) (Znth (k+1) ?new 0) (groups@[x])) 0 \<le> capacity"
  proof -
    fix k assume k: "0 \<le> k \<and> k < Zlength ?new-1"
    have kr: "0 \<le> k \<and> k < Zlength cuts-1" using k length by auto
    show "foldr (+) (sublist (Znth k ?new 0) (Znth (k+1) ?new 0) (groups@[x])) 0 \<le> capacity"
    proof (cases "k < Zlength cuts-2")
      case True
      have rr: "0 \<le> k+1 \<and> k+1 < Zlength cuts-1" using kr True by auto
      have slice: "sublist (Znth k cuts 0) (Znth (k+1) cuts 0) (groups@[x]) = sublist (Znth k cuts 0) (Znth (k+1) cuts 0) groups"
        by (rule sublist_app_left__greedy_transitions) (use bounds[of k] kr bounds[of "k+1"] rr order[of k] in auto)
      show ?thesis using read[OF kr] read[OF rr] slice cap[OF kr] by simp
    next
      case False
      have keq: "k = Zlength cuts-2" using False kr by auto
      have rr: "k+1 = Zlength cuts-1" using keq by simp
      have slice: "sublist (Znth k cuts 0) (Zlength groups+1) (groups@[x]) = sublist (Znth k cuts 0) (Zlength groups) groups @ [x]"
        by (rule sublist_snoc_end__greedy_transitions) (use bounds[of k] kr in auto)
      show ?thesis using fit used keq read[OF kr] readlast slice unfolding rr
        using foldr_add_accumulator_case[of "sublist (Znth k cuts 0) (Zlength groups) groups" x]
        by (simp add: fold_right_add_snoc__greedy_transitions)
    qed
  qed
  have vnew: "ValidBusLoading (groups@[x]) capacity ?new"
    unfolding ValidBusLoading_def
    using len first last length firstnew readlast segments
      mono_inc_replace_last__greedy_transitions[OF len mono, of "Zlength groups+1"] by auto
  have mnew: "\<And>k. 0 \<le> k \<and> k < Zlength ?new-2 \<Longrightarrow> capacity <
    foldr (+) (sublist (Znth k ?new 0) (Znth (k+1) ?new 0+1) (groups@[x])) 0"
  proof -
    fix k assume k: "0 \<le> k \<and> k < Zlength ?new-2"
    have kr: "0 \<le> k \<and> k < Zlength cuts-2" and rr: "0 \<le> k+1 \<and> k+1 < Zlength cuts-1"
      using k length by auto
    have bound: "Znth (k+1) cuts 0 < Zlength groups"
      using valid_cut_bounds__greedy_transitions[OF valid, of "k+1"] rr by auto
    have slice: "sublist (Znth k cuts 0) (Znth (k+1) cuts 0+1) (groups@[x]) = sublist (Znth k cuts 0) (Znth (k+1) cuts 0+1) groups"
      by (rule sublist_app_left__greedy_transitions) (use bounds[of k] kr rr order[of k] bound in auto)
    show "capacity < foldr (+) (sublist (Znth k ?new 0) (Znth (k+1) ?new 0+1) (groups@[x])) 0"
      using maximal[OF kr] read[of k] read[OF rr] kr slice by simp
  qed
  have tailbounds: "0 \<le> Znth (Zlength cuts-2) cuts 0 \<and> Znth (Zlength cuts-2) cuts 0 \<le> Zlength groups"
    by (rule bounds) (use len in linarith)
  have tail: "foldr (+) (sublist (Znth (Zlength ?new-2) ?new 0) (Zlength (groups@[x])) (groups@[x])) 0 = used+x"
    using sublist_snoc_end__greedy_transitions[OF tailbounds, of x]
      readtail len used length
      foldr_add_accumulator_case[of "sublist (Znth (Zlength cuts-2) cuts 0) (Zlength groups) groups" x]
    by (simp add: fold_right_add_snoc__greedy_transitions add.commute)
  show ?thesis unfolding GreedyPrefixState_def
    apply (rule disjI2, rule exI[where x="?new"])
    using vnew mnew count tail length by (simp add: GreedyBusLoading_def)
qed

lemma greedy_prefix_state_overflow_step__greedy_transitions:
  assumes "0 \<le> i \<and> i < Zlength groups" "1 \<le> Znth i groups 0 \<and> Znth i groups 0 \<le> capacity"
    "capacity < used + Znth i groups 0" "GreedyPrefixState (sublist 0 i groups) capacity buses used"
  shows "GreedyPrefixState (sublist 0 (i+1) groups) capacity (buses+1) (Znth i groups 0)"
  unfolding sublist_snoc__greedy_transitions[OF assms(1), where d=0]
  by (rule greedy_prefix_state_overflow_snoc__greedy_transitions[OF assms(2-4)])

lemma greedy_prefix_state_fit_step__greedy_transitions:
  assumes "0 \<le> i \<and> i < Zlength groups" "1 \<le> Znth i groups 0 \<and> Znth i groups 0 \<le> capacity"
    "used + Znth i groups 0 \<le> capacity" "GreedyPrefixState (sublist 0 i groups) capacity buses used"
  shows "GreedyPrefixState (sublist 0 (i+1) groups) capacity buses (used + Znth i groups 0)"
  unfolding sublist_snoc__greedy_transitions[OF assms(1), where d=0]
  by (rule greedy_prefix_state_fit_snoc__greedy_transitions[OF assms(2-4)])

lemma sum_nonnegative_pointwise__final_result:
  fixes xs :: "int list"
  assumes "\<forall>k. 0 \<le> k \<and> k < Zlength xs \<longrightarrow> 0 \<le> Znth k xs 0"
  shows "0 \<le> foldr (+) xs 0"
proof -
  have "list_all (\<lambda>x. 0 \<le> x) xs" using assms Forall_Znth[of "\<lambda>x::int. 0 \<le> x" xs 0] by blast
  then show ?thesis by (induction xs) auto
qed

lemma sum_sublist_nonnegative__final_result:
  fixes groups :: "int list"
  assumes "\<forall>k. 0 \<le> k \<and> k < Zlength groups \<longrightarrow> 0 \<le> Znth k groups 0"
    "0 \<le> lo \<and> lo \<le> hi" "hi \<le> Zlength groups"
  shows "0 \<le> foldr (+) (sublist lo hi groups) 0"
proof (rule sum_nonnegative_pointwise__final_result, intro allI impI)
  fix k
  assume k: "0 \<le> k \<and> k < Zlength (sublist lo hi groups)"
  have len: "Zlength (sublist lo hi groups) = hi-lo"
    by (rule Zlength_sublist) (use assms in auto)
  have krange: "0 \<le> k" "k < hi-lo" using k len by linarith+
  have read: "Znth k (sublist lo hi groups) 0 = Znth (k+lo) groups 0"
    by (rule Znth_sublist) (use assms krange in auto)
  have original: "0 \<le> k+lo \<and> k+lo < Zlength groups" using krange assms(2,3) by linarith
  have "0 \<le> Znth (k+lo) groups 0" using assms(1) original by blast
  then show "0 \<le> Znth k (sublist lo hi groups) 0" using read by simp
qed

lemma sum_sublist_inclusion__final_result:
  fixes groups :: "int list"
  assumes pos: "\<forall>k. 0 \<le> k \<and> k < Zlength groups \<longrightarrow> 0 \<le> Znth k groups 0"
    and left: "0 \<le> outer_lo \<and> outer_lo \<le> inner_lo"
    and right: "inner_lo \<le> inner_hi \<and> inner_hi \<le> outer_hi"
    and bound: "outer_hi \<le> Zlength groups"
  shows "foldr (+) (sublist inner_lo inner_hi groups) 0 \<le> foldr (+) (sublist outer_lo outer_hi groups) 0"
proof -
  have split1: "sublist outer_lo outer_hi groups = sublist outer_lo inner_lo groups @ sublist inner_lo outer_hi groups"
    by (rule sublist_split) (use left right bound in auto)
  have split2: "sublist inner_lo outer_hi groups = sublist inner_lo inner_hi groups @ sublist inner_hi outer_hi groups"
    by (rule sublist_split) (use left right bound in auto)
  have nonneg1: "0 \<le> foldr (+) (sublist outer_lo inner_lo groups) 0"
    by (rule sum_sublist_nonnegative__final_result[OF pos left]) (use right bound in auto)
  have nonneg2: "0 \<le> foldr (+) (sublist inner_hi outer_hi groups) 0"
    by (rule sum_sublist_nonnegative__final_result[OF pos]) (use left right bound in auto)
  have add: "\<And>xs ys::int list. foldr (+) (xs@ys) 0 = foldr (+) xs 0 + foldr (+) ys 0"
  proof -
    fix xs ys :: "int list"
    show "foldr (+) (xs@ys) 0 = foldr (+) xs 0 + foldr (+) ys 0"
      by (induction xs) (simp_all add: add.assoc)
  qed
  show ?thesis using nonneg1 nonneg2 unfolding split1 split2 add by linarith
qed

lemma valid_bus_loading_cut_bounds__final_result:
  "ValidBusLoading groups capacity cuts \<Longrightarrow> 0 \<le> k \<and> k < Zlength cuts \<Longrightarrow>
    0 \<le> Znth k cuts 0 \<and> Znth k cuts 0 \<le> Zlength groups"
  using valid_cut_bounds__greedy_transitions by blast

lemma greedy_bus_loading_optimal_positive__final_result:
  assumes positive: "\<forall>k. 0 \<le> k \<and> k < Zlength groups \<longrightarrow> 1 \<le> Znth k groups 0 \<and> Znth k groups 0 \<le> capacity"
    and greedy: "GreedyBusLoading groups capacity cuts"
  shows "MaxMin.min_value_of_subset (\<le>) (ValidBusLoading groups capacity) (\<lambda>candidate. Zlength candidate-1) (Zlength cuts-1)"
proof -
  have valid: "ValidBusLoading groups capacity cuts" and maximal:
    "\<And>k. 0 \<le> k \<and> k < Zlength cuts-2 \<Longrightarrow> capacity < foldr (+) (sublist (Znth k cuts 0) (Znth (k+1) cuts 0+1) groups) 0"
    using greedy unfolding GreedyBusLoading_def by auto
  have clen: "2 \<le> Zlength cuts" and cfirst: "Znth 0 cuts 0 = 0"
    and clast: "Znth (Zlength cuts-1) cuts 0 = Zlength groups" and cmono: "mono_inc cuts"
    using valid unfolding ValidBusLoading_def by auto
  have nonneg: "\<forall>k. 0 \<le> k \<and> k < Zlength groups \<longrightarrow> 0 \<le> Znth k groups 0" using positive by auto
  have optimal: "\<And>candidate. ValidBusLoading groups capacity candidate \<Longrightarrow> Zlength cuts-1 \<le> Zlength candidate-1"
  proof -
    fix candidate assume candidate: "ValidBusLoading groups capacity candidate"
    have dlen: "2 \<le> Zlength candidate" and dfirst: "Znth 0 candidate 0 = 0"
      and dlast: "Znth (Zlength candidate-1) candidate 0 = Zlength groups" and dmono: "mono_inc candidate"
      and dcap: "\<And>k. 0 \<le> k \<and> k < Zlength candidate-1 \<Longrightarrow> foldr (+) (sublist (Znth k candidate 0) (Znth (k+1) candidate 0) groups) 0 \<le> capacity"
      using candidate unfolding ValidBusLoading_def by auto
    have domination: "\<And>n::nat. int n < Zlength cuts \<Longrightarrow> int n < Zlength candidate \<Longrightarrow> Znth (int n) candidate 0 \<le> Znth (int n) cuts 0"
    proof -
      fix n::nat
      show "int n < Zlength cuts \<Longrightarrow> int n < Zlength candidate \<Longrightarrow> Znth (int n) candidate 0 \<le> Znth (int n) cuts 0"
      proof (induction n)
        case 0 then show ?case by (simp add: cfirst dfirst)
      next
        case (Suc n)
        have prev: "Znth (int n) candidate 0 \<le> Znth (int n) cuts 0" using Suc by auto
        show ?case
        proof (cases "int n = Zlength cuts-2")
          case True
          have idx: "int (Suc n) = Zlength cuts-1" using True by simp
          have cb: "0 \<le> Znth (int (Suc n)) candidate 0 \<and> Znth (int (Suc n)) candidate 0 \<le> Zlength groups"
            by (rule valid_bus_loading_cut_bounds__final_result[OF candidate]) (use Suc.prems in auto)
          have endread: "Znth (int (Suc n)) cuts 0 = Zlength groups" by (simp only: idx clast)
          show ?thesis using cb endread by simp
        next
          case False
          have kr: "0 \<le> int n \<and> int n < Zlength cuts-2" using Suc.prems False by auto
          have cb0: "0 \<le> Znth (int n) cuts 0 \<and> Znth (int n) cuts 0 \<le> Zlength groups"
            using valid_bus_loading_cut_bounds__final_result[OF valid, of "int n"] Suc.prems by auto
          have cb1: "0 \<le> Znth (int (Suc n)) cuts 0 \<and> Znth (int (Suc n)) cuts 0 \<le> Zlength groups"
            using valid_bus_loading_cut_bounds__final_result[OF valid, of "int (Suc n)"] Suc.prems by auto
          have db0: "0 \<le> Znth (int n) candidate 0 \<and> Znth (int n) candidate 0 \<le> Zlength groups"
            using valid_bus_loading_cut_bounds__final_result[OF candidate, of "int n"] Suc.prems by auto
          have db1: "0 \<le> Znth (int (Suc n)) candidate 0 \<and> Znth (int (Suc n)) candidate 0 \<le> Zlength groups"
            using valid_bus_loading_cut_bounds__final_result[OF candidate, of "int (Suc n)"] Suc.prems by auto
          have cstep: "Znth (int n) cuts 0 < Znth (int (Suc n)) cuts 0"
            using cmono Suc.prems unfolding mono_inc_def by auto
          show ?thesis
          proof (rule ccontr)
            assume "\<not> Znth (int (Suc n)) candidate 0 \<le> Znth (int (Suc n)) cuts 0"
            then have endorder: "Znth (int (Suc n)) cuts 0 + 1 \<le> Znth (int (Suc n)) candidate 0" by auto
            have inclusion: "foldr (+) (sublist (Znth (int n) cuts 0) (Znth (int (Suc n)) cuts 0+1) groups) 0 \<le>
              foldr (+) (sublist (Znth (int n) candidate 0) (Znth (int (Suc n)) candidate 0) groups) 0"
              by (rule sum_sublist_inclusion__final_result[OF nonneg]) (use prev cb0 cb1 db0 db1 cstep endorder in auto)
            have exceed: "capacity < foldr (+) (sublist (Znth (int n) cuts 0) (Znth (int (Suc n)) cuts 0+1) groups) 0"
              using maximal[OF kr] by (simp add: add.commute)
            have fits: "foldr (+) (sublist (Znth (int n) candidate 0) (Znth (int (Suc n)) candidate 0) groups) 0 \<le> capacity"
              using dcap[of "int n"] Suc.prems by (auto simp: add.commute)
            show False using inclusion exceed fits by linarith
          qed
        qed
      qed
    qed
    show "Zlength cuts-1 \<le> Zlength candidate-1"
    proof (rule ccontr)
      assume neg: "\<not> Zlength cuts-1 \<le> Zlength candidate-1"
      have index_nonneg: "0 \<le> Zlength candidate-1" using dlen by linarith
      have idx: "int (nat (Zlength candidate-1)) = Zlength candidate-1" using index_nonneg by simp
      have dom: "Znth (Zlength candidate-1) candidate 0 \<le> Znth (Zlength candidate-1) cuts 0"
        using domination[of "nat (Zlength candidate-1)"] idx neg dlen by auto
      have strict: "Znth (Zlength candidate-1) cuts 0 < Znth (Zlength cuts-1) cuts 0"
        using cmono dlen neg unfolding mono_inc_def by (smt (verit))
      show False using dom strict dlast clast by linarith
    qed
  qed
  show ?thesis unfolding MaxMin.min_value_of_subset_def MaxMin.min_object_of_subset_def
    using valid optimal by (auto intro!: exI[where x=cuts])
qed

end
