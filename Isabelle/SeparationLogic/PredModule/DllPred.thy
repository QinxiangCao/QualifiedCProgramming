theory DllPred
  imports SllPred
begin

text \<open>GenericDllPredSig: payload, next and previous stores are independent
  parameters. Queue fields are also supplied by the caller.\<close>

context demo932
begin

fun generic_dlistrep :: "(addr \<Rightarrow> 'a \<Rightarrow> 'm Model_L) \<Rightarrow>
    (addr \<Rightarrow> addr \<Rightarrow> 'm Model_L) \<Rightarrow>
    (addr \<Rightarrow> addr \<Rightarrow> 'm Model_L) \<Rightarrow>
    addr \<Rightarrow> addr \<Rightarrow> 'a list \<Rightarrow> 'm Model_L" where
  "generic_dlistrep data next prev x px [] = \<lceil>x = 0\<rceil>\<^sub>p && emp"
| "generic_dlistrep data next prev x px (a # xs) = \<lceil>x \<noteq> 0\<rceil>\<^sub>p &&
    exp (\<lambda>y. ((data x a \<star>\<^sub>p next x y) \<star>\<^sub>p prev x px) \<star>\<^sub>p
      generic_dlistrep data next prev y x xs)"

fun generic_dllseg :: "(addr \<Rightarrow> 'a \<Rightarrow> 'm Model_L) \<Rightarrow>
    (addr \<Rightarrow> addr \<Rightarrow> 'm Model_L) \<Rightarrow>
    (addr \<Rightarrow> addr \<Rightarrow> 'm Model_L) \<Rightarrow>
    addr \<Rightarrow> addr \<Rightarrow> addr \<Rightarrow> addr \<Rightarrow> 'a list \<Rightarrow> 'm Model_L" where
  "generic_dllseg data next prev x y px py [] =
    \<lceil>x = y\<rceil>\<^sub>p && (\<lceil>px = py\<rceil>\<^sub>p && emp)"
| "generic_dllseg data next prev x y px py (a # xs) = \<lceil>x \<noteq> 0\<rceil>\<^sub>p &&
    exp (\<lambda>z. ((data x a \<star>\<^sub>p next x z) \<star>\<^sub>p prev x px) \<star>\<^sub>p
      generic_dllseg data next prev z y x py xs)"

definition generic_store_queue where
  "generic_store_queue data next prev qhead qtail x xs = exp (\<lambda>h. exp (\<lambda>t.
    (qhead x h \<star>\<^sub>p qtail x t) \<star>\<^sub>p generic_dllseg data next prev h 0 0 t xs))"

lemma generic_dllseg_len1:
  "x \<noteq> 0 \<Longrightarrow> (data x a \<star>\<^sub>p next x nx) \<star>\<^sub>p prev x px |--
    generic_dllseg data next prev x nx px x [a]"
  using unit_join by (auto simp: derivable1_def andp_def coq_prop_def exp_def sepcon_def emp_def; blast)

lemma generic_dllseg_dllseg:
  "generic_dllseg data next prev x y px py xs \<star>\<^sub>p generic_dllseg data next prev y z py pz ys |--
    generic_dllseg data next prev x z px pz (xs @ ys)"
proof (induction xs arbitrary: x px)
  case Nil
  then show ?case using unit_spec join_comm
    by (auto simp: derivable1_def andp_def coq_prop_def sepcon_def emp_def; blast)
next
  case (Cons a xs)
  show ?case by (simp only: generic_dllseg.simps append_Cons;
    rule generic_pred_frame_step; rule Cons.IH)
qed

lemma generic_dllseg_head_zero:
  "x = 0 \<Longrightarrow> generic_dllseg data next prev x y px py xs |--
    \<lceil>y = 0\<rceil>\<^sub>p && (\<lceil>px = py\<rceil>\<^sub>p && (\<lceil>xs = []\<rceil>\<^sub>p && emp))"
  by (cases xs; auto simp: derivable1_def andp_def coq_prop_def)

lemma generic_dllseg_head_neq:
  "x \<noteq> y \<Longrightarrow> generic_dllseg data next prev x y px py xs |--
    exp (\<lambda>z. exp (\<lambda>a. exp (\<lambda>rest. \<lceil>xs = a # rest\<rceil>\<^sub>p &&
      (((data x a \<star>\<^sub>p next x z) \<star>\<^sub>p prev x px) \<star>\<^sub>p
        generic_dllseg data next prev z y x py rest))))"
  by (cases xs; auto simp: derivable1_def andp_def coq_prop_def exp_def)

lemma generic_dll_zero:
  "x = 0 \<Longrightarrow> generic_dlistrep data next prev x px xs |-- \<lceil>xs = []\<rceil>\<^sub>p && emp"
  by (cases xs; auto simp: derivable1_def andp_def coq_prop_def)

lemma generic_dll_not_zero:
  "x \<noteq> 0 \<Longrightarrow> generic_dlistrep data next prev x px xs |--
    exp (\<lambda>y. exp (\<lambda>a. exp (\<lambda>rest. \<lceil>xs = a # rest\<rceil>\<^sub>p &&
      (((data x a \<star>\<^sub>p next x y) \<star>\<^sub>p prev x px) \<star>\<^sub>p
        generic_dlistrep data next prev y x rest))))"
  by (cases xs; auto simp: derivable1_def andp_def coq_prop_def exp_def)

lemma generic_dllseg_dlistrep:
  "generic_dllseg data next prev x y px py xs \<star>\<^sub>p generic_dlistrep data next prev y py ys |--
    generic_dlistrep data next prev x px (xs @ ys)"
proof (induction xs arbitrary: x px)
  case Nil
  then show ?case using unit_spec join_comm
    by (auto simp: derivable1_def andp_def coq_prop_def sepcon_def emp_def; blast)
next
  case (Cons a xs)
  show ?case by (simp only: generic_dllseg.simps generic_dlistrep.simps append_Cons;
    rule generic_pred_frame_step; rule Cons.IH)
qed

lemma generic_dll_frame_three:
  fixes H X D N P Q :: "'m Model_L"
  assumes fold: "H \<star>\<^sub>p X |-- Q"
  shows "H \<star>\<^sub>p (((X \<star>\<^sub>p D) \<star>\<^sub>p N) \<star>\<^sub>p P) |--
    ((Q \<star>\<^sub>p D) \<star>\<^sub>p N) \<star>\<^sub>p P"
  by (rule derivable1_trans[OF isabelle_sepcon_assoc_right_to_left];
    rule derivable1_sepcon_mono[OF _ derivable1_refl];
    rule derivable1_trans[OF isabelle_sepcon_assoc_right_to_left];
    rule derivable1_sepcon_mono[OF _ derivable1_refl];
    rule derivable1_trans[OF isabelle_sepcon_assoc_right_to_left];
    rule derivable1_sepcon_mono[OF fold derivable1_refl])

abbreviation generic_dll_last where
  "generic_dll_last data next prev x y px py xs \<equiv>
    exp (\<lambda>z. exp (\<lambda>rest. exp (\<lambda>a.
      \<lceil>py \<noteq> 0\<rceil>\<^sub>p && (\<lceil>xs = rest @ [a]\<rceil>\<^sub>p &&
        (((generic_dllseg data next prev x py px z rest \<star>\<^sub>p data py a) \<star>\<^sub>p
          next py y) \<star>\<^sub>p prev py z)))))"

lemma generic_dllseg_head_neq_destruct_tail_aux:
  "generic_dllseg data next prev x y px py xs |--
    (\<lceil>x = y\<rceil>\<^sub>p && (\<lceil>px = py\<rceil>\<^sub>p && (\<lceil>xs = []\<rceil>\<^sub>p && emp))) ||
      generic_dll_last data next prev x y px py xs"
proof (induction xs arbitrary: x px)
  case Nil
  then show ?case by (auto simp: derivable1_def orp_def andp_def coq_prop_def)
next
  case (Cons a xs)
  show ?case
  proof (unfold derivable1_def, intro allI impI)
    fix m
    assume input: "m \<in> generic_dllseg data next prev x y px py (a # xs)"
    then obtain u h t where facts: "x \<noteq> 0" "join h t m"
      "h \<in> (data x a \<star>\<^sub>p next x u) \<star>\<^sub>p prev x px"
      "t \<in> generic_dllseg data next prev u y x py xs"
      by (auto simp: andp_def coq_prop_def exp_def sepcon_def split: if_splits; blast)
    have tail: "t \<in> (\<lceil>u = y\<rceil>\<^sub>p && (\<lceil>x = py\<rceil>\<^sub>p && (\<lceil>xs = []\<rceil>\<^sub>p && emp))) ||
      generic_dll_last data next prev u y x py xs"
      using Cons.IH facts(4) unfolding derivable1_def by blast
    from tail consider
      (empty) "u = y" "x = py" "xs = []" "is_unit t"
    | (last) z rest last where "py \<noteq> 0" "xs = rest @ [last]"
      "t \<in> ((generic_dllseg data next prev u py x z rest \<star>\<^sub>p data py last) \<star>\<^sub>p next py y) \<star>\<^sub>p prev py z"
      by (auto simp: orp_def andp_def coq_prop_def exp_def emp_def split: if_splits)
    then show "m \<in> (\<lceil>x = y\<rceil>\<^sub>p && (\<lceil>px = py\<rceil>\<^sub>p && (\<lceil>a # xs = []\<rceil>\<^sub>p && emp))) ||
      generic_dll_last data next prev x y px py (a # xs)"
    proof cases
      case empty
      have hm: "h = m" by (rule unit_spec[OF empty(4) facts(2)])
      have prefix: "data x a |-- generic_dllseg data next prev x x px px [] \<star>\<^sub>p data x a"
        using derivable1_trans[OF derivable1_sepcon_emp_r derivable1_sepcon_comm, of "data x a"]
        by (simp add: andp_def coq_prop_def)
      have framed: "(data x a \<star>\<^sub>p next x y) \<star>\<^sub>p prev x px |--
        ((generic_dllseg data next prev x x px px [] \<star>\<^sub>p data x a) \<star>\<^sub>p next x y) \<star>\<^sub>p prev x px"
        by (rule derivable1_sepcon_mono[OF _ derivable1_refl];
          rule derivable1_sepcon_mono[OF prefix derivable1_refl])
      have body: "m \<in> ((generic_dllseg data next prev x x px px [] \<star>\<^sub>p data x a) \<star>\<^sub>p next x y) \<star>\<^sub>p prev x px"
        using framed facts(3) hm empty(1) unfolding derivable1_def by blast
      show ?thesis using body empty facts(1)
        by (auto simp: orp_def exp_def andp_def coq_prop_def)
    next
      case (last z rest last)
      have prefix: "((data x a \<star>\<^sub>p next x u) \<star>\<^sub>p prev x px) \<star>\<^sub>p
        generic_dllseg data next prev u py x z rest |-- generic_dllseg data next prev x py px z (a # rest)"
        using facts(1) by (auto simp: derivable1_def exp_def andp_def coq_prop_def)
      have framed: "((data x a \<star>\<^sub>p next x u) \<star>\<^sub>p prev x px) \<star>\<^sub>p
        (((generic_dllseg data next prev u py x z rest \<star>\<^sub>p data py last) \<star>\<^sub>p next py y) \<star>\<^sub>p prev py z) |--
        ((generic_dllseg data next prev x py px z (a # rest) \<star>\<^sub>p data py last) \<star>\<^sub>p next py y) \<star>\<^sub>p prev py z"
        by (rule generic_dll_frame_three[OF prefix])
      have body: "m \<in> ((generic_dllseg data next prev x py px z (a # rest) \<star>\<^sub>p data py last) \<star>\<^sub>p next py y) \<star>\<^sub>p prev py z"
        using framed facts(2,3) last(3) unfolding derivable1_def sepcon_def by blast
      show ?thesis using body last(1,2)
        by (auto simp: orp_def exp_def andp_def coq_prop_def)
    qed
  qed
qed

lemma generic_dllseg_head_neq_destruct_tail:
  "x \<noteq> y \<Longrightarrow> generic_dllseg data next prev x y px py xs |--
    generic_dll_last data next prev x y px py xs"
  using generic_dllseg_head_neq_destruct_tail_aux[of data "next" prev x y px py xs]
  by (auto simp: derivable1_def orp_def andp_def coq_prop_def)

lemma generic_dllseg_head_neq_destruct_tail':
  "px \<noteq> py \<Longrightarrow> generic_dllseg data next prev x y px py xs |--
    generic_dll_last data next prev x y px py xs"
  using generic_dllseg_head_neq_destruct_tail_aux[of data "next" prev x y px py xs]
  by (auto simp: derivable1_def orp_def andp_def coq_prop_def)

end

end
