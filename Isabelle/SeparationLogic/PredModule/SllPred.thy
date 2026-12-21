theory SllPred
  imports "../Mem" Unifysl.Facade
begin

text \<open>GenericSllPredSig from Rocq PredModule/SllPred.v. The payload,
  node-link store and pointer-slot store are independently selectable. No C
  field name, scalar payload type, architecture or program environment is fixed.
  Only the separation-logic structure actually used by these proofs is needed.
\<close>

context demo932
begin

lemma generic_pred_frame_step:
  fixes H P R :: "'a \<Rightarrow> 'm Model_L" and Q :: "'m Model_L"
  assumes tail: "\<And>z. P z \<star>\<^sub>p Q |-- R z"
  shows "(\<lceil>b\<rceil>\<^sub>p && exp (\<lambda>z. H z \<star>\<^sub>p P z)) \<star>\<^sub>p Q |--
    \<lceil>b\<rceil>\<^sub>p && exp (\<lambda>z. H z \<star>\<^sub>p R z)"
proof (unfold derivable1_def, intro allI impI)
  fix m
  assume "m \<in> (\<lceil>b\<rceil>\<^sub>p && exp (\<lambda>z. H z \<star>\<^sub>p P z)) \<star>\<^sub>p Q"
  then obtain h p q hp z where facts:
    "b" "join h p hp" "join hp q m" "h \<in> H z" "p \<in> P z" "q \<in> Q"
    by (auto simp: andp_def coq_prop_def exp_def sepcon_def split: if_splits)
  from join_assoc[OF facts(2,3)] obtain pq where J: "join p q pq" "join h pq m" by blast
  have "pq \<in> R z" using tail[of z] J facts
    by (auto simp: derivable1_def sepcon_def)
  then show "m \<in> \<lceil>b\<rceil>\<^sub>p && exp (\<lambda>z. H z \<star>\<^sub>p R z)"
    using J facts by (auto simp: andp_def coq_prop_def exp_def sepcon_def)
qed

lemma generic_pred_exp_frame_step:
  fixes H P R :: "'a \<Rightarrow> 'm Model_L" and Q :: "'m Model_L"
  assumes tail: "\<And>z. P z \<star>\<^sub>p Q |-- R z"
  shows "exp (\<lambda>z. \<lceil>b z\<rceil>\<^sub>p && (H z \<star>\<^sub>p P z)) \<star>\<^sub>p Q |--
    exp (\<lambda>z. \<lceil>b z\<rceil>\<^sub>p && (H z \<star>\<^sub>p R z))"
proof (unfold derivable1_def, intro allI impI)
  fix m
  assume "m \<in> exp (\<lambda>z. \<lceil>b z\<rceil>\<^sub>p && (H z \<star>\<^sub>p P z)) \<star>\<^sub>p Q"
  then obtain h p q hp z where facts:
    "b z" "join h p hp" "join hp q m" "h \<in> H z" "p \<in> P z" "q \<in> Q"
    by (auto simp: andp_def coq_prop_def exp_def sepcon_def split: if_splits)
  from join_assoc[OF facts(2,3)] obtain pq where J: "join p q pq" "join h pq m" by blast
  have "pq \<in> R z" using tail[of z] J facts
    by (auto simp: derivable1_def sepcon_def)
  then show "m \<in> exp (\<lambda>z. \<lceil>b z\<rceil>\<^sub>p && (H z \<star>\<^sub>p R z))"
    using J facts by (auto simp: andp_def coq_prop_def exp_def sepcon_def)
qed

fun generic_sll :: "(addr \<Rightarrow> 'a \<Rightarrow> 'm Model_L) \<Rightarrow>
    (addr \<Rightarrow> addr \<Rightarrow> 'm Model_L) \<Rightarrow> addr \<Rightarrow> 'a list \<Rightarrow> 'm Model_L" where
  "generic_sll data link x [] = \<lceil>x = 0\<rceil>\<^sub>p && emp"
| "generic_sll data link x (a # xs) = \<lceil>x \<noteq> 0\<rceil>\<^sub>p &&
    exp (\<lambda>y. (data x a \<star>\<^sub>p link x y) \<star>\<^sub>p generic_sll data link y xs)"

fun generic_sllseg :: "(addr \<Rightarrow> 'a \<Rightarrow> 'm Model_L) \<Rightarrow>
    (addr \<Rightarrow> addr \<Rightarrow> 'm Model_L) \<Rightarrow> addr \<Rightarrow> addr \<Rightarrow> 'a list \<Rightarrow> 'm Model_L" where
  "generic_sllseg data link x y [] = \<lceil>x = y\<rceil>\<^sub>p && emp"
| "generic_sllseg data link x y (a # xs) = \<lceil>x \<noteq> 0\<rceil>\<^sub>p &&
    exp (\<lambda>z. (data x a \<star>\<^sub>p link x z) \<star>\<^sub>p generic_sllseg data link z y xs)"

fun generic_sllbseg :: "(addr \<Rightarrow> 'a \<Rightarrow> 'm Model_L) \<Rightarrow>
    (addr \<Rightarrow> addr \<Rightarrow> 'm Model_L) \<Rightarrow> (addr \<Rightarrow> addr) \<Rightarrow>
    addr \<Rightarrow> addr \<Rightarrow> 'a list \<Rightarrow> 'm Model_L" where
  "generic_sllbseg data slot field x y [] = \<lceil>x = y\<rceil>\<^sub>p && emp"
| "generic_sllbseg data slot field x y (a # xs) = exp (\<lambda>z.
    \<lceil>z \<noteq> 0\<rceil>\<^sub>p && ((slot x z \<star>\<^sub>p data z a) \<star>\<^sub>p
      generic_sllbseg data slot field (field z) y xs))"

lemma generic_sll_zero:
  "x = 0 \<Longrightarrow> generic_sll data link x xs |-- \<lceil>xs = []\<rceil>\<^sub>p && emp"
  by (cases xs; auto simp: derivable1_def andp_def coq_prop_def)

lemma generic_sll_not_zero:
  "x \<noteq> 0 \<Longrightarrow> generic_sll data link x xs |--
    exp (\<lambda>y. exp (\<lambda>a. exp (\<lambda>rest. \<lceil>xs = a # rest\<rceil>\<^sub>p &&
      ((data x a \<star>\<^sub>p link x y) \<star>\<^sub>p generic_sll data link y rest))))"
  by (cases xs; auto simp: derivable1_def andp_def coq_prop_def exp_def)

lemma generic_sll_not_zero':
  "x \<noteq> 0 \<Longrightarrow> generic_sll data link x xs |-- \<lceil>xs \<noteq> []\<rceil>\<^sub>p"
  by (cases xs; auto simp: derivable1_def andp_def coq_prop_def)

lemma generic_sllseg_len1:
  "x \<noteq> 0 \<Longrightarrow> data x a \<star>\<^sub>p link x y |-- generic_sllseg data link x y [a]"
  using unit_join by (auto simp: derivable1_def andp_def coq_prop_def exp_def sepcon_def emp_def; blast)

lemma generic_sllseg_sllseg:
  "generic_sllseg data link x y xs \<star>\<^sub>p generic_sllseg data link y z ys |--
    generic_sllseg data link x z (xs @ ys)"
proof (induction xs arbitrary: x)
  case Nil
  then show ?case using unit_spec join_comm
    by (auto simp: derivable1_def andp_def coq_prop_def sepcon_def emp_def; blast)
next
  case (Cons a xs)
  show ?case by (simp only: generic_sllseg.simps append_Cons;
    rule generic_pred_frame_step; rule Cons.IH)
qed

lemma generic_sllseg_sll:
  "generic_sllseg data link x y xs \<star>\<^sub>p generic_sll data link y ys |--
    generic_sll data link x (xs @ ys)"
proof (induction xs arbitrary: x)
  case Nil
  then show ?case using unit_spec join_comm
    by (auto simp: derivable1_def andp_def coq_prop_def sepcon_def emp_def; blast)
next
  case (Cons a xs)
  show ?case by (simp only: generic_sllseg.simps generic_sll.simps append_Cons;
    rule generic_pred_frame_step; rule Cons.IH)
qed

lemma generic_sllbseg_len1:
  assumes nz: "y \<noteq> 0"
  shows "slot x y \<star>\<^sub>p data y a |--
    generic_sllbseg data slot field x (field y) [a]"
proof (unfold derivable1_def, intro allI impI)
  fix m
  assume node: "m \<in> slot x y \<star>\<^sub>p data y a"
  have "m \<in> (slot x y \<star>\<^sub>p data y a) \<star>\<^sub>p emp"
    using derivable1_sepcon_emp_r node unfolding derivable1_def by blast
  then show "m \<in> generic_sllbseg data slot field x (field y) [a]"
    using nz by (auto simp: andp_def coq_prop_def exp_def)
qed

lemma generic_sllbseg_sllbseg:
  "generic_sllbseg data slot field x y xs \<star>\<^sub>p generic_sllbseg data slot field y z ys |--
    generic_sllbseg data slot field x z (xs @ ys)"
proof (induction xs arbitrary: x)
  case Nil
  then show ?case using unit_spec join_comm
    by (auto simp: derivable1_def andp_def coq_prop_def sepcon_def emp_def; blast)
next
  case (Cons a xs)
  show ?case by (simp only: generic_sllbseg.simps append_Cons;
    rule generic_pred_exp_frame_step; rule Cons.IH)
qed

lemma generic_sllseg_0_sll:
  "generic_sllseg data link x 0 xs |-- generic_sll data link x xs"
  by (induction xs arbitrary: x;
      auto simp: derivable1_def andp_def coq_prop_def exp_def sepcon_def; blast)

lemma generic_pred_pair_middle:
  fixes A B C D :: "'m Model_L"
  shows "(A \<star>\<^sub>p B) \<star>\<^sub>p (C \<star>\<^sub>p D) |--
    A \<star>\<^sub>p ((B \<star>\<^sub>p C) \<star>\<^sub>p D)"
  by (rule derivable1_trans[OF isabelle_sepcon_assoc_left_to_right];
      rule derivable1_sepcon_mono[OF derivable1_refl isabelle_sepcon_assoc_right_to_left])

lemma generic_sllbseg_2_sllseg:
  assumes slot_link: "\<And>x y. slot (field x) y |-- link x y"
  shows "generic_sllbseg data slot field x y xs \<star>\<^sub>p slot y z |--
    exp (\<lambda>first. slot x first \<star>\<^sub>p generic_sllseg data link first z xs)"
proof (induction xs arbitrary: x)
  case Nil
  have base: "generic_sllbseg data slot field x y [] \<star>\<^sub>p slot y z |-- slot x z"
    using unit_spec join_comm
    by (auto simp: derivable1_def andp_def coq_prop_def sepcon_def emp_def; blast)
  have add_emp: "slot x z |-- slot x z \<star>\<^sub>p emp" by (rule derivable1_sepcon_emp_r)
  show ?case using derivable1_trans[OF base add_emp]
    by (auto simp: derivable1_def exp_def andp_def coq_prop_def)
next
  case (Cons a xs)
  have step: "generic_sllbseg data slot field x y (a # xs) \<star>\<^sub>p slot y z |--
    exp (\<lambda>k. \<lceil>k \<noteq> 0\<rceil>\<^sub>p &&
      ((slot x k \<star>\<^sub>p data k a) \<star>\<^sub>p
        exp (\<lambda>j. slot (field k) j \<star>\<^sub>p generic_sllseg data link j z xs)))"
    by (simp only: generic_sllbseg.simps; rule generic_pred_exp_frame_step; rule Cons.IH)
  show ?case
  proof (unfold derivable1_def, intro allI impI)
    fix m
    assume input: "m \<in> generic_sllbseg data slot field x y (a # xs) \<star>\<^sub>p slot y z"
    have folded: "m \<in> exp (\<lambda>k. \<lceil>k \<noteq> 0\<rceil>\<^sub>p &&
      ((slot x k \<star>\<^sub>p data k a) \<star>\<^sub>p
        exp (\<lambda>j. slot (field k) j \<star>\<^sub>p generic_sllseg data link j z xs)))"
      using step input unfolding derivable1_def by blast
    from folded obtain k j where nz: "k \<noteq> 0" and body:
      "m \<in> (slot x k \<star>\<^sub>p data k a) \<star>\<^sub>p
        (slot (field k) j \<star>\<^sub>p generic_sllseg data link j z xs)"
      by (auto simp: andp_def coq_prop_def exp_def sepcon_def split: if_splits; blast)
    have middle: "m \<in> slot x k \<star>\<^sub>p
      ((data k a \<star>\<^sub>p slot (field k) j) \<star>\<^sub>p generic_sllseg data link j z xs)"
      using generic_pred_pair_middle body unfolding derivable1_def by blast
    have replace_link:
      "slot x k \<star>\<^sub>p ((data k a \<star>\<^sub>p slot (field k) j) \<star>\<^sub>p generic_sllseg data link j z xs) |--
       slot x k \<star>\<^sub>p ((data k a \<star>\<^sub>p link k j) \<star>\<^sub>p generic_sllseg data link j z xs)"
      by (rule derivable1_sepcon_mono[OF derivable1_refl];
        rule derivable1_sepcon_mono[OF _ derivable1_refl];
        rule derivable1_sepcon_mono[OF derivable1_refl slot_link])
    have linked: "m \<in> slot x k \<star>\<^sub>p
      ((data k a \<star>\<^sub>p link k j) \<star>\<^sub>p generic_sllseg data link j z xs)"
      using replace_link middle unfolding derivable1_def by blast
    have node: "(data k a \<star>\<^sub>p link k j) \<star>\<^sub>p generic_sllseg data link j z xs |--
      generic_sllseg data link k z (a # xs)"
      using nz by (auto simp: derivable1_def exp_def andp_def coq_prop_def)
    have frame: "slot x k \<star>\<^sub>p ((data k a \<star>\<^sub>p link k j) \<star>\<^sub>p generic_sllseg data link j z xs) |--
      slot x k \<star>\<^sub>p generic_sllseg data link k z (a # xs)"
      by (rule derivable1_sepcon_mono[OF derivable1_refl node])
    have whole: "m \<in> slot x k \<star>\<^sub>p generic_sllseg data link k z (a # xs)"
      using frame linked unfolding derivable1_def by blast
    show "m \<in> exp (\<lambda>first. slot x first \<star>\<^sub>p generic_sllseg data link first z (a # xs))"
      using whole unfolding exp_def by blast
  qed
qed

end

end
