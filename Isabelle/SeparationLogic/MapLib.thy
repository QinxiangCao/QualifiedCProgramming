theory MapLib
  imports "./StoreAux"
begin

text \<open>Rocq mirror: SeparationLogic/MapLib.v.\<close>

locale MapLib_Operations_Internal = StoreLib_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  for arch_ptr_size :: nat and arch_ptr_align :: int and arch_addr_max_unsigned :: int
    and join :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"
    and is_unit :: "'m \<Rightarrow> bool"
    and mstore :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"
    and mstore_noninit :: "addr \<Rightarrow> 'm Model_L"
    and endian_bytes_eqm :: "nat \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> bool"
    and endian_n_bytes_to_Z :: "nat \<Rightarrow> int list \<Rightarrow> int"
    and endian_Z_to_n_bytes :: "int \<Rightarrow> nat \<Rightarrow> int list"
    and endian_merge_n_bytes :: "nat \<Rightarrow> int list \<Rightarrow> int \<Rightarrow> bool"
    and endian_merge_short :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool"
    and endian_merge_int :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool"
    and endian_merge_int64 :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow>
      int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool"



locale MapLib_Operations = StoreLib_Operations arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_n_bytes_to_Z endian_Z_to_n_bytes
  for arch_ptr_size :: nat
    and arch_ptr_align :: int
    and arch_addr_max_unsigned :: int
    and join :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"
    and is_unit :: "'m \<Rightarrow> bool"
    and mstore :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"
    and mstore_noninit :: "addr \<Rightarrow> 'm Model_L"
    and endian_n_bytes_to_Z :: "nat \<Rightarrow> int list \<Rightarrow> int"
    and endian_Z_to_n_bytes :: "int \<Rightarrow> nat \<Rightarrow> int list"
begin

sublocale retained?: MapLib_Operations_Internal
  arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit byte_vector_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes "(CEndian_Operations.merge_n_bytes endian_n_bytes_to_Z)" "(CEndian_Operations.merge_short endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int64 endian_n_bytes_to_Z)"
  by unfold_locales

end

locale MapLibSig_Internal = StoreLibSig_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv +
  MapLib_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  for arch_ptr_size :: nat and arch_ptr_align :: int and arch_addr_max_unsigned :: int
    and join :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"
    and is_unit :: "'m \<Rightarrow> bool"
    and mstore :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"
    and mstore_noninit :: "addr \<Rightarrow> 'm Model_L"
    and endian_bytes_eqm :: "nat \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> bool"
    and endian_n_bytes_to_Z :: "nat \<Rightarrow> int list \<Rightarrow> int"
    and endian_Z_to_n_bytes :: "int \<Rightarrow> nat \<Rightarrow> int list"
    and endian_merge_n_bytes :: "nat \<Rightarrow> int list \<Rightarrow> int \<Rightarrow> bool"
    and endian_merge_short :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool"
    and endian_merge_int :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool"
    and endian_merge_int64 :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow>
      int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool"
    and sizeof_struct_type :: "string \<Rightarrow> int"
    and sizeof_union_type :: "string \<Rightarrow> int"
    and sizeof_enum_type :: "string \<Rightarrow> int"
    and sizeof_alias_type :: "string \<Rightarrow> int"
    and eval_addr_expr :: "rvalue_expr \<Rightarrow> addr"
    and rvalue_expr_equiv :: "rvalue_expr \<Rightarrow> rvalue_expr \<Rightarrow> bool"
    and lvalue_expr_equiv :: "lvalue_expr \<Rightarrow> lvalue_expr \<Rightarrow> bool"



locale MapLibSig = StoreLibSig arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_n_bytes_to_Z endian_Z_to_n_bytes +
  MapLib_Operations arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_n_bytes_to_Z endian_Z_to_n_bytes
  for arch_ptr_size :: nat
    and arch_ptr_align :: int
    and arch_addr_max_unsigned :: int
    and join :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"
    and is_unit :: "'m \<Rightarrow> bool"
    and mstore :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"
    and mstore_noninit :: "addr \<Rightarrow> 'm Model_L"
    and endian_n_bytes_to_Z :: "nat \<Rightarrow> int list \<Rightarrow> int"
    and endian_Z_to_n_bytes :: "int \<Rightarrow> nat \<Rightarrow> int list"
begin

sublocale retained?: MapLibSig_Internal
  arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit byte_vector_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes "(CEndian_Operations.merge_n_bytes endian_n_bytes_to_Z)" "(CEndian_Operations.merge_short endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int64 endian_n_bytes_to_Z)" CNotation.sizeof_struct_type CNotation.sizeof_union_type CNotation.sizeof_enum_type CNotation.sizeof_alias_type CNotation.eval_addr_expr CNotation.rvalue_expr_equiv CNotation.lvalue_expr_equiv
  by unfold_locales

end

context MapLib_Operations_Internal
begin

definition store_map ::
    "('a \<Rightarrow> 'b \<Rightarrow> 'm Model_L) \<Rightarrow>
      ('a \<Rightarrow> 'b option) \<Rightarrow> 'm Model_L" where
  "store_map P m =
    exp (\<lambda>l::'a list.
      ((\<lceil>(\<forall>a. a \<in> set l \<longleftrightarrow> (\<exists>b. m a = Some b))\<rceil>\<^sub>p) && ((\<lceil>(distinct l)\<rceil>\<^sub>p) && (iter_sepcon
            (map (\<lambda>a. case m a of Some b \<Rightarrow> P a b | None \<Rightarrow> emp) l)))))"

definition store_map_missing_i ::
    "('a \<Rightarrow> 'b \<Rightarrow> 'm Model_L) \<Rightarrow>
      ('a \<Rightarrow> 'b option) \<Rightarrow> 'a \<Rightarrow> 'm Model_L" where
  "store_map_missing_i P m i =
    exp (\<lambda>l::'a list.
      ((\<lceil>(\<forall>a. a \<in> set l \<longleftrightarrow>
            ((\<exists>b. m a = Some b) \<and> a \<noteq> i))\<rceil>\<^sub>p) && ((\<lceil>(distinct l)\<rceil>\<^sub>p) && (iter_sepcon
            (map (\<lambda>a. case m a of Some b \<Rightarrow> P a b | None \<Rightarrow> emp) l)))))"

end

context MapLibSig_Internal
begin

lemma iter_sepcon_extract_middle:
  "(iter_sepcon (xs @ x # ys)) |-- ((iter_sepcon (xs @ ys)) \<star>\<^sub>p x)"
proof -
  let ?A = "iter_sepcon xs"
  let ?B = "iter_sepcon [x]"
  let ?C = "iter_sepcon ys"
  have split_outer:
      "(iter_sepcon (xs @ x # ys)) |-- (?A \<star>\<^sub>p (iter_sepcon (x # ys)))"
    using derivable1_sepcon_iter_sepcon2[of xs "x#ys"] by simp
  have split_tail:
      "(iter_sepcon (x # ys)) |-- (?B \<star>\<^sub>p ?C)"
    using derivable1_sepcon_iter_sepcon2[of "[x]" ys] by simp
  have expose_tail:
      "(?A \<star>\<^sub>p (iter_sepcon (x # ys))) |-- (?A \<star>\<^sub>p (?B \<star>\<^sub>p ?C))"
    by (rule derivable1_sepcon_mono[OF derivable1_refl split_tail])
  have associate:
      "(?A \<star>\<^sub>p (?B \<star>\<^sub>p ?C)) |-- ((?A \<star>\<^sub>p ?B) \<star>\<^sub>p ?C)"
    by (rule derivable1_sepcon_assoc1)
  have commute_outer:
      "((?A \<star>\<^sub>p ?B) \<star>\<^sub>p ?C) |-- (?C \<star>\<^sub>p (?A \<star>\<^sub>p ?B))"
    by (rule derivable1_sepcon_comm)
  have associate_again:
      "(?C \<star>\<^sub>p (?A \<star>\<^sub>p ?B)) |-- ((?C \<star>\<^sub>p ?A) \<star>\<^sub>p ?B)"
    by (rule derivable1_sepcon_assoc1)
  have reorder_rest:
      "((?C \<star>\<^sub>p ?A) \<star>\<^sub>p ?B) |-- ((?A \<star>\<^sub>p ?C) \<star>\<^sub>p ?B)"
    by (rule derivable1_sepcon_mono[OF
          derivable1_sepcon_comm derivable1_refl])
  have join_rest:
      "(?A \<star>\<^sub>p ?C) |-- (iter_sepcon (xs@ys))"
    by (rule derivable1_sepcon_iter_sepcon1)
  have singleton_fold:
      "?B |-- (emp \<star>\<^sub>p x)"
    using derivable1_iter_sepcon_l[of "[x]"] by simp
  have singleton_commute:
      "(emp \<star>\<^sub>p x) |-- (x \<star>\<^sub>p emp)"
    by (rule derivable1_sepcon_comm)
  have singleton: "?B |-- x"
    by (rule derivable1_trans[OF singleton_fold],
        rule derivable1_trans[OF singleton_commute derivable1_sepcon_emp_l])
  have finish:
      "((?A \<star>\<^sub>p ?C) \<star>\<^sub>p ?B) |-- ((iter_sepcon (xs@ys)) \<star>\<^sub>p x)"
    by (rule derivable1_sepcon_mono[OF join_rest singleton])
  show ?thesis
    by (rule derivable1_trans[OF split_outer],
        rule derivable1_trans[OF expose_tail],
        rule derivable1_trans[OF associate],
        rule derivable1_trans[OF commute_outer],
        rule derivable1_trans[OF associate_again],
        rule derivable1_trans[OF reorder_rest finish])
qed

lemma store_map_split:
  assumes at_key: "m a = Some b"
  shows "(store_map P m) |-- ((store_map_missing_i P m a) \<star>\<^sub>p (P a b))"
proof (unfold derivable1_def, intro allI impI)
  fix w
  assume source: "w \<in> store_map P m"
  let ?item = "\<lambda>x. case m x of Some v \<Rightarrow> P x v | None \<Rightarrow> emp"
  obtain l where body:
      "w \<in> ((\<lceil>(\<forall>x. x \<in> set l \<longleftrightarrow> (\<exists>v. m x = Some v))\<rceil>\<^sub>p) && ((\<lceil>(distinct l)\<rceil>\<^sub>p) && (iter_sepcon (map ?item l))))"
    using source unfolding store_map_def exp_def by auto
  have support_guard:
      "w \<in> (\<lceil>(\<forall>x. x \<in> set l \<longleftrightarrow> (\<exists>v. m x = Some v))\<rceil>\<^sub>p)"
    using body unfolding andp_def by auto
  have support:
      "\<forall>x. x \<in> set l \<longleftrightarrow> (\<exists>v. m x = Some v)"
  proof -
    have raw:
        "w \<in> {w. \<forall>x. x \<in> set l \<longleftrightarrow>
          (\<exists>v. m x = Some v)}"
      using support_guard unfolding coq_prop_def .
    show ?thesis by (rule CollectD[OF raw])
  qed
  have tail_body:
      "w \<in> ((\<lceil>(distinct l)\<rceil>\<^sub>p) && (iter_sepcon (map ?item l)))"
    using body unfolding andp_def by auto
  have unique_guard: "w \<in> (\<lceil>(distinct l)\<rceil>\<^sub>p)"
    using tail_body unfolding andp_def by auto
  have unique: "distinct l"
  proof -
    have raw: "w \<in> {w. distinct l}"
      using unique_guard unfolding coq_prop_def .
    show ?thesis by (rule CollectD[OF raw])
  qed
  have world_in: "w \<in> iter_sepcon (map ?item l)"
    using tail_body unfolding andp_def by auto
  have a_member: "a \<in> set l" using support at_key by auto
  obtain left right where list_form: "l = left @ a # right"
    using split_list[OF a_member] by blast
  let ?rest = "left@right"
  have rest_unique: "distinct ?rest" using unique list_form by simp
  have rest_support:
      "\<forall>x. x \<in> set ?rest \<longleftrightarrow>
        ((\<exists>v. m x = Some v) \<and> x \<noteq> a)"
    using support unique list_form by auto
  have extraction:
      "(iter_sepcon (map ?item l)) |-- ((iter_sepcon (map ?item ?rest)) \<star>\<^sub>p (P a b))"
    using iter_sepcon_extract_middle
      [of "map ?item left" "?item a" "map ?item right"]
      list_form at_key by simp
  have world_split:
      "w \<in> ((iter_sepcon (map ?item ?rest)) \<star>\<^sub>p (P a b))"
    using extraction world_in unfolding derivable1_def by blast
  obtain w1 w2 where joined: "join w1 w2 w"
    and rest_world: "w1 \<in> iter_sepcon (map ?item ?rest)"
    and key_world: "w2 \<in> P a b"
    using world_split unfolding sepcon_def by auto
  have support_member:
      "w1 \<in> (\<lceil>(\<forall>x. x \<in> set ?rest \<longleftrightarrow>
          ((\<exists>v. m x = Some v) \<and> x \<noteq> a))\<rceil>\<^sub>p)"
    unfolding coq_prop_def by (rule CollectI, rule rest_support)
  have unique_member: "w1 \<in> (\<lceil>(distinct ?rest)\<rceil>\<^sub>p)"
    unfolding coq_prop_def by (rule CollectI, rule rest_unique)
  have tail_member:
      "w1 \<in> ((\<lceil>(distinct ?rest)\<rceil>\<^sub>p) && (iter_sepcon (map ?item ?rest)))"
    unfolding andp_def
    by (rule CollectI, rule conjI, rule unique_member, rule rest_world)
  have body_member:
      "w1 \<in> ((\<lceil>(\<forall>x. x \<in> set ?rest \<longleftrightarrow>
            ((\<exists>v. m x = Some v) \<and> x \<noteq> a))\<rceil>\<^sub>p) && ((\<lceil>(distinct ?rest)\<rceil>\<^sub>p) && (iter_sepcon (map ?item ?rest))))"
    unfolding andp_def
    by (rule CollectI, rule conjI, rule support_member,
        rule CollectI, rule conjI, rule unique_member, rule rest_world)
  have missing_world: "w1 \<in> store_map_missing_i P m a"
    unfolding store_map_missing_i_def exp_def
    by (rule CollectI, rule exI[of _ ?rest], rule body_member)
  show "w \<in> ((store_map_missing_i P m a) \<star>\<^sub>p (P a b))"
    unfolding sepcon_def using joined missing_world key_world by auto
qed

lemma iter_sepcon_insert_front:
  "((iter_sepcon xs) \<star>\<^sub>p x) |-- (iter_sepcon (x#xs))"
proof -
  have commute:
      "((iter_sepcon xs) \<star>\<^sub>p x) |-- (x \<star>\<^sub>p (iter_sepcon xs))"
    by (rule derivable1_sepcon_comm)
  have singleton_emp: "x |-- (x \<star>\<^sub>p emp)"
    by (rule derivable1_sepcon_emp_r)
  have singleton_commute: "(x \<star>\<^sub>p emp) |-- (emp \<star>\<^sub>p x)"
    by (rule derivable1_sepcon_comm)
  have singleton_fold: "(emp \<star>\<^sub>p x) |-- (iter_sepcon [x])"
    using derivable1_iter_sepcon_r[of "[x]"] by simp
  have singleton: "x |-- (iter_sepcon [x])"
    by (rule derivable1_trans[OF singleton_emp],
        rule derivable1_trans[OF singleton_commute singleton_fold])
  have lift:
      "(x \<star>\<^sub>p (iter_sepcon xs)) |-- ((iter_sepcon [x]) \<star>\<^sub>p (iter_sepcon xs))"
    by (rule derivable1_sepcon_mono[OF singleton derivable1_refl])
  have append:
      "((iter_sepcon [x]) \<star>\<^sub>p (iter_sepcon xs)) |-- (iter_sepcon ([x]@xs))"
    by (rule derivable1_sepcon_iter_sepcon1)
  have append_front:
      "((iter_sepcon [x]) \<star>\<^sub>p (iter_sepcon xs)) |-- (iter_sepcon (x#xs))"
    using append by simp
  show ?thesis
    by (rule derivable1_trans[OF commute],
        rule derivable1_trans[OF lift append_front])
qed

lemma iter_sepcon_singleton_equiv:
  "(iter_sepcon [x]) --||-- x"
proof -
  have to_x: "(iter_sepcon [x]) |-- x"
  proof -
    have to_fold: "(iter_sepcon [x]) |-- (emp \<star>\<^sub>p x)"
      using derivable1_iter_sepcon_l[of "[x]"] by simp
    have commute: "(emp \<star>\<^sub>p x) |-- (x \<star>\<^sub>p emp)"
      by (rule derivable1_sepcon_comm)
    show ?thesis
      by (rule derivable1_trans[OF to_fold],
          rule derivable1_trans[OF commute derivable1_sepcon_emp_l])
  qed
  have from_x: "x |-- (iter_sepcon [x])"
  proof -
    have add_emp: "x |-- (x \<star>\<^sub>p emp)"
      by (rule derivable1_sepcon_emp_r)
    have commute: "(x \<star>\<^sub>p emp) |-- (emp \<star>\<^sub>p x)"
      by (rule derivable1_sepcon_comm)
    have from_fold: "(emp \<star>\<^sub>p x) |-- (iter_sepcon [x])"
      using derivable1_iter_sepcon_r[of "[x]"] by simp
    show ?thesis
      by (rule derivable1_trans[OF add_emp],
          rule derivable1_trans[OF commute from_fold])
  qed
  show ?thesis unfolding logic_equiv_def using to_x from_x by blast
qed

lemma iter_sepcon_cons_equiv:
  "(iter_sepcon (x#xs)) --||-- ((iter_sepcon [x]) \<star>\<^sub>p (iter_sepcon xs))"
  unfolding logic_equiv_def
  using derivable1_sepcon_iter_sepcon1[of "[x]" xs]
    derivable1_sepcon_iter_sepcon2[of "[x]" xs]
  by simp

lemma sepcon_logic_equiv_congr:
  assumes "a --||-- a'" "b --||-- b'"
  shows "(a \<star>\<^sub>p b) --||-- (a' \<star>\<^sub>p b')"
  using logic_equiv_sepcon_proper assms
  unfolding Proper_def respectful_def by blast

lemma iter_sepcon_all_emp:
  assumes all_emp: "\<And>x. x \<in> set xs \<Longrightarrow> (x --||-- emp)"
  shows "(iter_sepcon xs) --||-- emp"
  using all_emp
proof (induction xs)
  case Nil
  show ?case by (simp add: iter_sepcon_def logic_equiv_refl)
next
  case (Cons x xs)
  have head: "x --||-- emp" by (rule Cons.prems) simp
  have tail_condition: "\<And>y. y \<in> set xs \<Longrightarrow> (y --||-- emp)"
    by (rule Cons.prems) simp
  have tail: "(iter_sepcon xs) --||-- emp"
    by (rule Cons.IH[OF tail_condition])
  have singleton_to_emp: "(iter_sepcon [x]) --||-- emp"
    by (rule logic_equiv_trans[OF iter_sepcon_singleton_equiv head])
  have combined:
      "((iter_sepcon [x]) \<star>\<^sub>p (iter_sepcon xs)) --||-- (emp \<star>\<^sub>p emp)"
    by (rule sepcon_logic_equiv_congr[OF singleton_to_emp tail])
  have emp_pair: "(emp \<star>\<^sub>p emp) --||-- emp"
    by (rule logic_equiv_sepcon_emp)
  show ?case
    by (rule logic_equiv_trans[OF iter_sepcon_cons_equiv],
        rule logic_equiv_trans[OF combined emp_pair])
qed

lemma store_map_merge:
  assumes at_key: "m a = Some b"
  shows "((store_map_missing_i P m a) \<star>\<^sub>p (P a b)) |-- (store_map P m)"
proof (unfold derivable1_def, intro allI impI)
  fix w
  assume source:
      "w \<in> ((store_map_missing_i P m a) \<star>\<^sub>p (P a b))"
  obtain w1 w2 where joined: "join w1 w2 w"
    and missing_world: "w1 \<in> store_map_missing_i P m a"
    and key_world: "w2 \<in> P a b"
    using source unfolding sepcon_def by auto
  let ?item = "\<lambda>x. case m x of Some v \<Rightarrow> P x v | None \<Rightarrow> emp"
  obtain l where body:
      "w1 \<in> ((\<lceil>(\<forall>x. x \<in> set l \<longleftrightarrow>
            ((\<exists>v. m x = Some v) \<and> x \<noteq> a))\<rceil>\<^sub>p) && ((\<lceil>(distinct l)\<rceil>\<^sub>p) && (iter_sepcon (map ?item l))))"
    using missing_world unfolding store_map_missing_i_def exp_def by auto
  have support_guard:
      "w1 \<in> (\<lceil>(\<forall>x. x \<in> set l \<longleftrightarrow>
          ((\<exists>v. m x = Some v) \<and> x \<noteq> a))\<rceil>\<^sub>p)"
    using body unfolding andp_def by auto
  have support:
      "\<forall>x. x \<in> set l \<longleftrightarrow>
        ((\<exists>v. m x = Some v) \<and> x \<noteq> a)"
  proof -
    have raw:
        "w1 \<in> {w. \<forall>x. x \<in> set l \<longleftrightarrow>
          ((\<exists>v. m x = Some v) \<and> x \<noteq> a)}"
      using support_guard unfolding coq_prop_def .
    show ?thesis by (rule CollectD[OF raw])
  qed
  have tail_body:
      "w1 \<in> ((\<lceil>(distinct l)\<rceil>\<^sub>p) && (iter_sepcon (map ?item l)))"
    using body unfolding andp_def by auto
  have unique_guard: "w1 \<in> (\<lceil>(distinct l)\<rceil>\<^sub>p)"
    using tail_body unfolding andp_def by auto
  have unique: "distinct l"
  proof -
    have raw: "w1 \<in> {w. distinct l}"
      using unique_guard unfolding coq_prop_def .
    show ?thesis by (rule CollectD[OF raw])
  qed
  have rest_world: "w1 \<in> iter_sepcon (map ?item l)"
    using tail_body unfolding andp_def by auto
  have a_not_member: "a \<notin> set l"
    using support by auto
  have full_unique: "distinct (a#l)" using unique a_not_member by simp
  have full_support:
      "\<forall>x. x \<in> set (a#l) \<longleftrightarrow> (\<exists>v. m x = Some v)"
    using support at_key by auto
  have source_iter: "w \<in> ((iter_sepcon (map ?item l)) \<star>\<^sub>p (P a b))"
    unfolding sepcon_def using joined rest_world key_world by auto
  have insert:
      "((iter_sepcon (map ?item l)) \<star>\<^sub>p (P a b)) |-- (iter_sepcon (map ?item (a#l)))"
    using iter_sepcon_insert_front[of "map ?item l" "P a b"] at_key by simp
  have full_world: "w \<in> iter_sepcon (map ?item (a#l))"
    using insert source_iter unfolding derivable1_def by blast
  have support_member:
      "w \<in> (\<lceil>(\<forall>x. x \<in> set (a#l) \<longleftrightarrow> (\<exists>v. m x = Some v))\<rceil>\<^sub>p)"
    unfolding coq_prop_def by (rule CollectI, rule full_support)
  have unique_member: "w \<in> (\<lceil>(distinct (a#l))\<rceil>\<^sub>p)"
    unfolding coq_prop_def by (rule CollectI, rule full_unique)
  have result_body:
      "w \<in> ((\<lceil>(\<forall>x. x \<in> set (a#l) \<longleftrightarrow> (\<exists>v. m x = Some v))\<rceil>\<^sub>p) && ((\<lceil>(distinct (a#l))\<rceil>\<^sub>p) && (iter_sepcon (map ?item (a#l)))))"
    unfolding andp_def
    by (rule CollectI, rule conjI, rule support_member,
        rule CollectI, rule conjI, rule unique_member, rule full_world)
  show "w \<in> store_map P m"
    unfolding store_map_def exp_def
    by (rule CollectI, rule exI[of _ "a#l"], rule result_body)
qed

lemma store_map_missing_eq_store_map:
  assumes missing: "m i = None"
  shows "store_map_missing_i P m i = store_map P m"
  unfolding store_map_missing_i_def store_map_def
proof (rule arg_cong[where f=exp], rule ext)
  fix l
  have support_equal:
      "(\<forall>a. a \<in> set l \<longleftrightarrow>
          ((\<exists>b. m a = Some b) \<and> a \<noteq> i)) =
       (\<forall>a. a \<in> set l \<longleftrightarrow> (\<exists>b. m a = Some b))"
  proof (rule iffI; intro allI)
    fix a
    assume left:
      "\<forall>a. a \<in> set l \<longleftrightarrow>
        ((\<exists>b. m a = Some b) \<and> a \<noteq> i)"
    show "a \<in> set l \<longleftrightarrow> (\<exists>b. m a = Some b)"
    proof
      assume "a \<in> set l"
      then show "\<exists>b. m a = Some b" using left by blast
    next
      assume present: "\<exists>b. m a = Some b"
      have "a \<noteq> i"
      proof
        assume "a=i"
        then show False using present missing by auto
      qed
      then show "a \<in> set l" using left present by blast
    qed
  next
    fix a
    assume right:
      "\<forall>a. a \<in> set l \<longleftrightarrow> (\<exists>b. m a = Some b)"
    show "a \<in> set l \<longleftrightarrow>
        ((\<exists>b. m a = Some b) \<and> a \<noteq> i)"
    proof
      assume member: "a \<in> set l"
      have present: "\<exists>b. m a = Some b" using right member by blast
      have "a \<noteq> i"
      proof
        assume "a=i"
        then show False using present missing by auto
      qed
      then show "(\<exists>b. m a = Some b) \<and> a \<noteq> i"
        using present by blast
    next
      assume "(\<exists>b. m a = Some b) \<and> a \<noteq> i"
      then show "a \<in> set l" using right by blast
    qed
  qed
  show "((\<lceil>(\<forall>a. a \<in> set l \<longleftrightarrow>
          ((\<exists>b. m a = Some b) \<and> a \<noteq> i))\<rceil>\<^sub>p) && ((\<lceil>(distinct l)\<rceil>\<^sub>p) && (iter_sepcon
          (map (\<lambda>a. case m a of Some b \<Rightarrow> P a b | None \<Rightarrow> emp) l)))) =
    ((\<lceil>(\<forall>a. a \<in> set l \<longleftrightarrow> (\<exists>b. m a = Some b))\<rceil>\<^sub>p) && ((\<lceil>(distinct l)\<rceil>\<^sub>p) && (iter_sepcon
          (map (\<lambda>a. case m a of Some b \<Rightarrow> P a b | None \<Rightarrow> emp) l))))"
    using support_equal by simp
qed

lemma store_map_missing_equiv_store_map:
  assumes missing: "m i = None"
  shows "(store_map_missing_i P m i) |-- (store_map P m)"
proof -
  have equal: "store_map_missing_i P m i = store_map P m"
    by (rule store_map_missing_eq_store_map[where m=m and i=i and P=P],
        rule missing)
  show ?thesis using equal derivable1_refl by simp
qed

lemma store_map_equiv_store_map_missing:
  assumes missing: "m i = None"
  shows "(store_map P m) |-- (store_map_missing_i P m i)"
proof -
  have equal: "store_map_missing_i P m i = store_map P m"
    by (rule store_map_missing_eq_store_map[where m=m and i=i and P=P],
        rule missing)
  show ?thesis using equal derivable1_refl by simp
qed

lemma store_map_equiv:
  assumes same: "\<And>a. m a = m' a"
  shows "(store_map P m) --||-- (store_map P m')"
proof -
  have functions_equal: "m=m'" by (rule ext; rule same)
  have stores_equal: "store_map P m = store_map P m'"
    using functions_equal by simp
  show ?thesis using stores_equal logic_equiv_refl by simp
qed

lemma store_map_missing_i_eq:
  assumes same: "\<And>a. a \<noteq> i \<Longrightarrow> m a = m' a"
  shows "store_map_missing_i P m i = store_map_missing_i P m' i"
  unfolding store_map_missing_i_def
proof (rule arg_cong[where f=exp], rule ext)
  fix l
  let ?support =
    "\<lambda>f. \<forall>a. a \<in> set l \<longleftrightarrow>
      ((\<exists>b. f a = Some b) \<and> a \<noteq> i)"
  have support_equal: "?support m = ?support m'"
  proof (rule iffI; intro allI)
    fix a
    assume left: "?support m"
    show "a \<in> set l \<longleftrightarrow>
        ((\<exists>b. m' a = Some b) \<and> a \<noteq> i)"
    proof
      assume member: "a \<in> set l"
      from left member have present: "\<exists>b. m a = Some b"
        and off: "a \<noteq> i" by auto
      have value_equal: "m a=m' a" by (rule same[OF off])
      show "(\<exists>b. m' a = Some b) \<and> a \<noteq> i"
        using present off value_equal by auto
    next
      assume right: "(\<exists>b. m' a = Some b) \<and> a \<noteq> i"
      from right have present_right: "\<exists>b. m' a=Some b"
        and off: "a \<noteq> i" by auto
      have value_equal: "m a=m' a" by (rule same[OF off])
      have present: "\<exists>b. m a=Some b"
        using present_right value_equal by auto
      show "a \<in> set l" using left present off by auto
    qed
  next
    fix a
    assume right: "?support m'"
    show "a \<in> set l \<longleftrightarrow>
        ((\<exists>b. m a = Some b) \<and> a \<noteq> i)"
    proof
      assume member: "a \<in> set l"
      from right member have present: "\<exists>b. m' a = Some b"
        and off: "a \<noteq> i" by auto
      have value_equal: "m a=m' a" by (rule same[OF off])
      show "(\<exists>b. m a = Some b) \<and> a \<noteq> i"
        using present off value_equal by auto
    next
      assume left: "(\<exists>b. m a = Some b) \<and> a \<noteq> i"
      from left have present_left: "\<exists>b. m a=Some b"
        and off: "a \<noteq> i" by auto
      have value_equal: "m a=m' a" by (rule same[OF off])
      have present: "\<exists>b. m' a=Some b"
        using present_left value_equal by auto
      show "a \<in> set l" using right present off by auto
    qed
  qed
  show "((\<lceil>(?support m)\<rceil>\<^sub>p) && ((\<lceil>(distinct l)\<rceil>\<^sub>p) && (iter_sepcon
          (map (\<lambda>a. case m a of Some b \<Rightarrow> P a b | None \<Rightarrow> emp) l)))) =
    ((\<lceil>(?support m')\<rceil>\<^sub>p) && ((\<lceil>(distinct l)\<rceil>\<^sub>p) && (iter_sepcon
          (map (\<lambda>a. case m' a of Some b \<Rightarrow> P a b | None \<Rightarrow> emp) l))))"
  proof (cases "?support m")
    case True
    have support_right: "?support m'" using support_equal True by simp
    have off_index: "\<And>a. a \<in> set l \<Longrightarrow> a \<noteq> i"
      using True by blast
    have mapped_equal:
        "map (\<lambda>a. case m a of Some b \<Rightarrow> P a b | None \<Rightarrow> emp) l =
         map (\<lambda>a. case m' a of Some b \<Rightarrow> P a b | None \<Rightarrow> emp) l"
    proof (rule map_cong[OF refl])
      fix a
      assume member: "a \<in> set l"
      have off: "a \<noteq> i" by (rule off_index[OF member])
      have value_equal: "m a=m' a" by (rule same[OF off])
      show "(case m a of Some b \<Rightarrow> P a b | None \<Rightarrow> emp) =
          (case m' a of Some b \<Rightarrow> P a b | None \<Rightarrow> emp)"
        using value_equal by simp
    qed
    have support_term_equal:
        "(\<lceil>(?support m)\<rceil>\<^sub>p) = (\<lceil>(?support m')\<rceil>\<^sub>p)"
      using support_equal by simp
    have iter_equal:
        "iter_sepcon
          (map (\<lambda>a. case m a of Some b \<Rightarrow> P a b | None \<Rightarrow> emp) l) =
         iter_sepcon
          (map (\<lambda>a. case m' a of Some b \<Rightarrow> P a b | None \<Rightarrow> emp) l)"
      by (rule arg_cong[OF mapped_equal])
    show ?thesis by (simp only: support_term_equal iter_equal)
  next
    case False
    have support_right: "\<not> ?support m'" using support_equal False by simp
    have left_guard_empty: "(\<lceil>(?support m)\<rceil>\<^sub>p) = {}"
      using False by (auto simp: coq_prop_def)
    have right_guard_empty: "(\<lceil>(?support m')\<rceil>\<^sub>p) = {}"
      using support_right by (auto simp: coq_prop_def)
    have left_empty:
        "((\<lceil>(?support m)\<rceil>\<^sub>p) && ((\<lceil>(distinct l)\<rceil>\<^sub>p) && (iter_sepcon
              (map (\<lambda>a. case m a of Some b \<Rightarrow> P a b | None \<Rightarrow> emp) l)))) = {}"
      using left_guard_empty by (simp add: andp_def)
    have right_empty:
        "((\<lceil>(?support m')\<rceil>\<^sub>p) && ((\<lceil>(distinct l)\<rceil>\<^sub>p) && (iter_sepcon
              (map (\<lambda>a. case m' a of Some b \<Rightarrow> P a b | None \<Rightarrow> emp) l)))) = {}"
      using right_guard_empty by (simp add: andp_def)
    show ?thesis using left_empty right_empty by simp
  qed
qed

lemma store_map_missing_i_equiv:
  assumes same: "\<And>a. a \<noteq> i \<Longrightarrow> m a = m' a"
  shows "(store_map_missing_i P m i) --||-- (store_map_missing_i P m' i)"
proof -
  have equal: "store_map_missing_i P m i = store_map_missing_i P m' i"
    by (rule store_map_missing_i_eq[where m=m and m'=m' and i=i and P=P],
        rule same)
  show ?thesis using equal logic_equiv_refl by simp
qed

lemma store_map_empty:
  assumes finite_support:
      "\<exists>l. (\<forall>a. a \<in> set l \<longleftrightarrow>
        (\<exists>b. m a = Some b)) \<and> distinct l"
    and values_empty:
      "\<And>a. m a = None \<or>
        (\<forall>b. m a = Some b \<longrightarrow> ((P a b) --||-- emp))"
  shows "(store_map P m) --||-- emp"
  unfolding logic_equiv_def
proof (intro conjI)
  show "(store_map P m) |-- emp"
  proof (unfold derivable1_def, intro allI impI)
    fix w
    assume source: "w \<in> store_map P m"
    let ?item = "\<lambda>x. case m x of Some v \<Rightarrow> P x v | None \<Rightarrow> emp"
    obtain l where body:
        "w \<in> ((\<lceil>(\<forall>x. x \<in> set l \<longleftrightarrow>
            (\<exists>v. m x = Some v))\<rceil>\<^sub>p) && ((\<lceil>(distinct l)\<rceil>\<^sub>p) && (iter_sepcon (map ?item l))))"
      using source unfolding store_map_def exp_def by auto
    have support_guard:
        "w \<in> (\<lceil>(\<forall>x. x \<in> set l \<longleftrightarrow>
            (\<exists>v. m x = Some v))\<rceil>\<^sub>p)"
      using body unfolding andp_def by auto
    have support:
        "\<forall>x. x \<in> set l \<longleftrightarrow> (\<exists>v. m x = Some v)"
    proof -
      have raw:
          "w \<in> {w. \<forall>x. x \<in> set l \<longleftrightarrow>
            (\<exists>v. m x = Some v)}"
        using support_guard unfolding coq_prop_def .
      show ?thesis by (rule CollectD[OF raw])
    qed
    have tail_body:
        "w \<in> ((\<lceil>(distinct l)\<rceil>\<^sub>p) && (iter_sepcon (map ?item l)))"
      using body unfolding andp_def by auto
    have world_in: "w \<in> iter_sepcon (map ?item l)"
      using tail_body unfolding andp_def by auto
    have each_emp:
        "\<And>Q. Q \<in> set (map ?item l) \<Longrightarrow> (Q --||-- emp)"
    proof -
      fix Q
      assume "Q \<in> set (map ?item l)"
      then obtain a where member: "a \<in> set l" and Q_def: "Q=?item a"
        by auto
      from support member obtain b where at_key: "m a=Some b" by auto
      from values_empty[of a] have property:
          "\<forall>b. m a=Some b \<longrightarrow> ((P a b) --||-- emp)"
        using at_key by auto
      have "(P a b) --||-- emp" using property at_key by auto
      then show "Q --||-- emp" using Q_def at_key by simp
    qed
    have iter_equiv: "(iter_sepcon (map ?item l)) --||-- emp"
      by (rule iter_sepcon_all_emp[OF each_emp])
    have to_emp: "(iter_sepcon (map ?item l)) |-- emp"
      using iter_equiv unfolding logic_equiv_def by blast
    show "w \<in> emp" using to_emp world_in unfolding derivable1_def by blast
  qed
next
  show "emp |-- (store_map P m)"
  proof (unfold derivable1_def, intro allI impI)
    fix w
    assume world_emp: "w \<in> emp"
    obtain l where support:
        "\<forall>a. a \<in> set l \<longleftrightarrow> (\<exists>b. m a = Some b)"
      and unique: "distinct l"
      using finite_support by auto
    let ?item = "\<lambda>x. case m x of Some v \<Rightarrow> P x v | None \<Rightarrow> emp"
    have each_emp:
        "\<And>Q. Q \<in> set (map ?item l) \<Longrightarrow> (Q --||-- emp)"
    proof -
      fix Q
      assume "Q \<in> set (map ?item l)"
      then obtain a where member: "a \<in> set l" and Q_def: "Q=?item a"
        by auto
      from support member obtain b where at_key: "m a=Some b" by auto
      from values_empty[of a] have property:
          "\<forall>b. m a=Some b \<longrightarrow> ((P a b) --||-- emp)"
        using at_key by auto
      have "(P a b) --||-- emp" using property at_key by auto
      then show "Q --||-- emp" using Q_def at_key by simp
    qed
    have iter_equiv: "(iter_sepcon (map ?item l)) --||-- emp"
      by (rule iter_sepcon_all_emp[OF each_emp])
    have from_emp: "emp |-- (iter_sepcon (map ?item l))"
      using iter_equiv unfolding logic_equiv_def by blast
    have iter_world: "w \<in> iter_sepcon (map ?item l)"
      using from_emp world_emp unfolding derivable1_def by blast
    have support_member:
        "w \<in> (\<lceil>(\<forall>a. a \<in> set l \<longleftrightarrow> (\<exists>b. m a = Some b))\<rceil>\<^sub>p)"
      unfolding coq_prop_def by (rule CollectI, rule support)
    have unique_member: "w \<in> (\<lceil>(distinct l)\<rceil>\<^sub>p)"
      unfolding coq_prop_def by (rule CollectI, rule unique)
    have result_body:
        "w \<in> ((\<lceil>(\<forall>a. a \<in> set l \<longleftrightarrow> (\<exists>b. m a = Some b))\<rceil>\<^sub>p) && ((\<lceil>(distinct l)\<rceil>\<^sub>p) && (iter_sepcon (map ?item l))))"
      unfolding andp_def
      by (rule CollectI, rule conjI, rule support_member,
          rule CollectI, rule conjI, rule unique_member, rule iter_world)
    show "w \<in> store_map P m"
      unfolding store_map_def exp_def
      by (rule CollectI, rule exI[of _ l], rule result_body)
  qed
qed

end


end
