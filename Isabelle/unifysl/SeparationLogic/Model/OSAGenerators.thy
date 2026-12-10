theory OSAGenerators
  imports "./OrderedSA"
begin

text \<open>
  Rocq: Rocq/unifysl/SeparationLogic/Model/OSAGenerators.v
  Rocq SHA-256: B6EF3EAE1C4A5979669F22924E968D7F3A0E0A0ADF3E861D414E4F1E2684991A
  Lean: Lean/unifysl/Unifysl/SeparationLogic/Model/OSAGenerators.lean
  Lean SHA-256: 97357834089F3F9F6D563A49C5FAA8C366A2DBA50A593DB9871823D84E5BF022

  This theory follows the declaration order of the Rocq generator module.
  Each source instance is represented by a theorem establishing the
  corresponding locale, so no globally selected algebra instance is imposed.
\<close>

section \<open>trivialSA\<close>

definition trivial_Join :: "'w \<Rightarrow> 'w \<Rightarrow> 'w \<Rightarrow> bool" where
  "trivial_Join _ _ _ \<longleftrightarrow> False"

lemma trivial_SA: "SeparationAlgebra (trivial_Join :: 'w \<Rightarrow> 'w \<Rightarrow> 'w \<Rightarrow> bool)"
  by standard (simp_all add: trivial_Join_def)

lemma trivial_uSA:
  "UpwardsClosedSeparationAlgebra R
    (trivial_Join :: 'w \<Rightarrow> 'w \<Rightarrow> 'w \<Rightarrow> bool)"
  by standard (simp add: trivial_Join_def)

lemma trivial_incrSA:
  "IncreasingSeparationAlgebra (=)
    (trivial_Join :: 'w \<Rightarrow> 'w \<Rightarrow> 'w \<Rightarrow> bool)"
proof -
  interpret trivial: OrderedSA_Operations "(=)" "trivial_Join :: 'w \<Rightarrow> 'w \<Rightarrow> 'w \<Rightarrow> bool" .
  show ?thesis by standard (simp add: OrderedSA_Operations.increasing_def trivial_Join_def)
qed

section \<open>unitSA\<close>

definition unit_Join :: "unit \<Rightarrow> unit \<Rightarrow> unit \<Rightarrow> bool" where
  "unit_Join _ _ _ \<longleftrightarrow> True"

lemma unit_SA: "SeparationAlgebra unit_Join"
  by standard (simp_all add: unit_Join_def)

lemma unit_uSA: "UpwardsClosedSeparationAlgebra (=) unit_Join"
  by standard (simp add: unit_Join_def)

lemma unit_dSA: "DownwardsClosedSeparationAlgebra (=) unit_Join"
  by standard (simp add: unit_Join_def)

lemma unit_incrSA: "IncreasingSeparationAlgebra (=) unit_Join"
proof -
  interpret unit: OrderedSA_Operations "(=)" unit_Join .
  show ?thesis by standard (simp add: OrderedSA_Operations.increasing_def unit_Join_def)
qed


interpretation unit_incrSA: IncreasingSeparationAlgebra "(=)" "unit_Join"
  by (rule unit_incrSA)





lemma unit_residual: "ResidualSeparationAlgebra (=) unit_Join"
proof -
  interpret unit: OrderedSA_Operations "(=)" unit_Join .
  show ?thesis by standard (simp add: OrderedSA_Operations.residue_def unit_Join_def)
qed


interpretation unit_residual: ResidualSeparationAlgebra "(=)" "unit_Join"
  by (rule unit_residual)





lemma unit_unital: "UnitalSeparationAlgebra (=) unit_Join"
  using unit_incrSA unit_residual incr_unital_iff_residual by blast

section \<open>equivSA\<close>

definition equiv_Join :: "'w \<Rightarrow> 'w \<Rightarrow> 'w \<Rightarrow> bool" where
  "equiv_Join a b c \<longleftrightarrow> a = c \<and> b = c"

lemma equiv_SA:
  "SeparationAlgebra (equiv_Join :: 'w \<Rightarrow> 'w \<Rightarrow> 'w \<Rightarrow> bool)"
  by standard (auto simp: equiv_Join_def)

lemma identity_uSA:
  "UpwardsClosedSeparationAlgebra R
    (equiv_Join :: 'w \<Rightarrow> 'w \<Rightarrow> 'w \<Rightarrow> bool)"
  by standard (auto simp: equiv_Join_def)

lemma equiv_incrSA:
  "IncreasingSeparationAlgebra (=)
    (equiv_Join :: 'w \<Rightarrow> 'w \<Rightarrow> 'w \<Rightarrow> bool)"
proof -
  interpret equiv: OrderedSA_Operations "(=)" "equiv_Join :: 'w \<Rightarrow> 'w \<Rightarrow> 'w \<Rightarrow> bool" .
  show ?thesis by standard (auto simp: OrderedSA_Operations.increasing_def equiv_Join_def)
qed

lemma ikiM_uSA:
  assumes refl: "reflp R" and I: "IdentityKripkeIntuitionisticModel R"
  shows "UpwardsClosedSeparationAlgebra R join"
proof -
  interpret I: IdentityKripkeIntuitionisticModel R by fact
  show ?thesis
  proof
    fix m n m1 m2
    assume j: "join m1 m2 m" and mn: "R m n"
    have "m = n" by (rule I.Korder_identity[OF mn])
    with j show "\<exists>n1 n2. join n1 n2 n \<and> R m1 n1 \<and> R m2 n2"
      using refl unfolding reflp_def
      by (intro exI[where x=m1] exI[where x=m2]) simp
  qed
qed

lemma ikiM_dSA:
  assumes refl: "reflp R" and I: "IdentityKripkeIntuitionisticModel R"
  shows "DownwardsClosedSeparationAlgebra R join"
proof -
  interpret I: IdentityKripkeIntuitionisticModel R by fact
  show ?thesis
  proof
    fix m1 m2 m n1 n2
    assume j: "join m1 m2 m" and n1: "R n1 m1" and n2: "R n2 m2"
    have e1: "n1 = m1" by (rule I.Korder_identity[OF n1])
    have e2: "n2 = m2" by (rule I.Korder_identity[OF n2])
    show "\<exists>n. join n1 n2 n \<and> R n m"
      using j e1 e2 refl unfolding reflp_def
      by (intro exI[where x=m]) simp
  qed
qed

definition equiv_Unit :: "'w \<Rightarrow> bool" where
  "equiv_Unit _ \<longleftrightarrow> True"

lemma equiv_UJR:
  "UnitJoinRelation (equiv_Unit :: 'w \<Rightarrow> bool)
    (equiv_Join :: 'w \<Rightarrow> 'w \<Rightarrow> 'w \<Rightarrow> bool)"
proof
  fix n :: 'w
  show "\<exists>u. equiv_Unit u \<and> equiv_Join n u n"
    by (intro exI[where x=n]) (simp add: equiv_Unit_def equiv_Join_def)
next
  fix n m u :: 'w
  assume "equiv_Unit u" and "equiv_Join n u m"
  then show "n = m" by (simp add: equiv_Join_def)
qed

section \<open>optionSA\<close>

context Join
begin

inductive option_join :: "'w option \<Rightarrow> 'w option \<Rightarrow> 'w option \<Rightarrow> bool" where
  None_None_join: "option_join None None None"
| None_Some_join: "option_join None (Some a) (Some a)"
| Some_None_join: "option_join (Some a) None (Some a)"
| Some_Some_join: "join a b c \<Longrightarrow> option_join (Some a) (Some b) (Some c)"

end

declare Join.option_join.cases
  [case_names None_None_join None_Some_join Some_None_join Some_Some_join,
   cases pred: Join.option_join]
declare Join.option_join.induct
  [case_names None_None_join None_Some_join Some_None_join Some_Some_join,
   induct pred: Join.option_join]

context Join
begin

definition option_Join where "option_Join = option_join"

end

lemma option_Join_unfold: "Join.option_Join join = Join.option_join join"
  by (simp add: Join.option_Join_def)

lemma option_join_None_left: "Join.option_join join None x x"
  by (cases x) (auto intro: Join.option_join.intros)

lemma option_join_None_right: "Join.option_join join x None x"
  by (cases x) (auto intro: Join.option_join.intros)

lemma option_join_Some_iff [simp]:
  "Join.option_join join (Some a) (Some b) (Some c) \<longleftrightarrow> join a b c"
proof
  assume h: "Join.option_join join (Some a) (Some b) (Some c)"
  from h show "join a b c" by cases auto
next
  assume "join a b c"
  then show "Join.option_join join (Some a) (Some b) (Some c)"
    by (rule Join.option_join.Some_Some_join)
qed

lemma option_join_Some_None_iff [simp]:
  "Join.option_join join (Some a) None z \<longleftrightarrow> z = Some a"
proof
  assume h: "Join.option_join join (Some a) None z"
  from h show "z = Some a" by cases auto
next
  assume "z = Some a"
  then show "Join.option_join join (Some a) None z"
    by (simp add: Join.option_join.Some_None_join)
qed

lemma option_join_None_Some_iff [simp]:
  "Join.option_join join None (Some a) z \<longleftrightarrow> z = Some a"
proof
  assume h: "Join.option_join join None (Some a) z"
  from h show "z = Some a" by cases auto
next
  assume "z = Some a"
  then show "Join.option_join join None (Some a) z"
    by (simp add: Join.option_join.None_Some_join)
qed

lemma option_join_None_None_iff [simp]:
  "Join.option_join join None None z \<longleftrightarrow> z = None"
proof
  assume h: "Join.option_join join None None z"
  from h show "z = None" by cases auto
next
  assume "z = None"
  then show "Join.option_join join None None z"
    by (simp add: Join.option_join.None_None_join)
qed

context
  fixes join
  assumes S: "SeparationAlgebra join"
begin
interpretation S: SeparationAlgebra join by fact

lemma option_SA:
  shows "SeparationAlgebra (Join.option_Join join)"
proof -
  have assoc_Some: "\<exists>bc. Join.option_join join (Some b) (Some c) bc \<and>
      Join.option_join join (Some a) bc (Some abc)"
    if ab: "join a b ab" and abc: "join ab c abc" for a b c ab abc
  proof -
    obtain bc where bc: "join b c bc" and a_bc: "join a bc abc"
      using S.join_assoc[OF ab abc] by blast
    show ?thesis using bc a_bc by (intro exI[where x="Some bc"]) simp
  qed
  show ?thesis unfolding Join.option_Join_def
  proof
    fix m1 m2 m
    assume h: "Join.option_join join m1 m2 m"
    from h show "Join.option_join join m2 m1 m"
      by cases (auto intro: Join.option_join.intros S.join_comm)
  next
    fix mx my mz mxy mxyz
    assume h1: "Join.option_join join mx my mxy"
      and h2: "Join.option_join join mxy mz mxyz"
    from h1 h2 show "\<exists>myz. Join.option_join join my mz myz \<and>
      Join.option_join join mx myz mxyz"
      by (cases mx; cases my; cases mz; cases mxy; cases mxyz;
          auto elim: Join.option_join.cases intro: Join.option_join.intros
            assoc_Some)
  qed
qed

end

context
  fixes R join
  assumes U: "UpwardsClosedSeparationAlgebra R join"
begin
interpretation U: UpwardsClosedSeparationAlgebra R join by fact

lemma option01_uSA_Some:
  assumes j: "join a b c" and cd: "R c d"
  shows "\<exists>n1 n2. Join.option_join join n1 n2 (Some d) \<and>
    option01_relation R (Some a) n1 \<and> option01_relation R (Some b) n2"
proof -
  obtain n1 n2 where jn: "join n1 n2 d" and an1: "R a n1" and bn2: "R b n2"
    using U.join_Korder_up[OF j cd] by blast
  show ?thesis
    using jn an1 bn2
    by (intro exI[where x="Some n1"] exI[where x="Some n2"])
      (auto intro: Join.option_join.intros option01_relation.intros)
qed

lemma option00_uSA_Some:
  assumes j: "join a b c" and cd: "R c d"
  shows "\<exists>n1 n2. Join.option_join join n1 n2 (Some d) \<and>
    option00_relation R (Some a) n1 \<and> option00_relation R (Some b) n2"
proof -
  obtain n1 n2 where jn: "join n1 n2 d" and an1: "R a n1" and bn2: "R b n2"
    using U.join_Korder_up[OF j cd] by blast
  show ?thesis
    using jn an1 bn2
    by (intro exI[where x="Some n1"] exI[where x="Some n2"])
      (auto intro: Join.option_join.intros option00_relation.intros)
qed

lemma isabelle_option_ord_uSA_step:
  assumes j: "Join.option_join join m1 m2 m"
    and mn: "option01_relation R m n"
  shows "\<exists>n1 n2. Join.option_join join n1 n2 n \<and>
    option01_relation R m1 n1 \<and> option01_relation R m2 n2"
proof -
  from j show ?thesis
  proof cases
      case None_None_join
      have rel: "option01_relation R None n" using mn None_None_join by simp
      from rel show ?thesis
      proof cases
        case None_None_option01
        show ?thesis using None_None_join None_None_option01
          by (intro exI[where x=None] exI[where x=None])
            (auto intro: Join.option_join.intros option01_relation.intros)
      next
        case (None_Some_option01 a)
        show ?thesis using None_None_join None_Some_option01
          by (intro exI[where x=None] exI[where x="Some a"])
            (auto intro: Join.option_join.intros option01_relation.intros)
      qed
    next
      case (None_Some_join a)
      have rel: "option01_relation R (Some a) n" using mn None_Some_join by simp
      from rel show ?thesis
      proof cases
        case (Some_Some_option01 b)
        show ?thesis using None_Some_join Some_Some_option01
          by (intro exI[where x=None] exI[where x="Some b"])
            (auto intro: Join.option_join.intros option01_relation.intros)
      qed
    next
      case (Some_None_join a)
      have rel: "option01_relation R (Some a) n" using mn Some_None_join by simp
      from rel show ?thesis
      proof cases
        case (Some_Some_option01 b)
        show ?thesis using Some_None_join Some_Some_option01
          by (intro exI[where x="Some b"] exI[where x=None])
            (auto intro: Join.option_join.intros option01_relation.intros)
      qed
    next
      case (Some_Some_join a b c)
      have rel: "option01_relation R (Some c) n" using mn Some_Some_join by simp
      obtain d where n_def: "n = Some d" and rcd: "R c d"
        using rel by cases auto
      have jabc: "join a b c" using Some_Some_join by simp
      obtain n1 n2 where jn: "join n1 n2 d"
        and an1: "R a n1" and bn2: "R b n2"
        using U.join_Korder_up[OF jabc rcd] by blast
      show ?thesis
        using jn an1 bn2 Some_Some_join n_def
        by (intro exI[where x="Some n1"] exI[where x="Some n2"])
          (auto intro: Join.option_join.intros option01_relation.intros)
  qed
qed

lemma option_ord_uSA:
  shows "UpwardsClosedSeparationAlgebra (option01_relation R) (Join.option_Join join)"
  unfolding Join.option_Join_def
  by standard (rule isabelle_option_ord_uSA_step)

end

lemma option01_dSA_Some_Some:
  assumes D: "DownwardsClosedSeparationAlgebra R join"
    and j: "join a b c" and a'a: "R a' a" and b'b: "R b' b"
  shows "\<exists>n. Join.option_join join (Some a') (Some b') n \<and>
    option01_relation R n (Some c)"
proof -
  interpret D: DownwardsClosedSeparationAlgebra R join by fact
  obtain d where jd: "join a' b' d" and dc: "R d c"
    using D.join_Korder_down[OF j a'a b'b] by blast
  show ?thesis using jd dc
    by (intro exI[where x="Some d"])
      (auto intro: Join.option_join.intros option01_relation.intros)
qed

lemma option01_dSA_None_Some:
  assumes trans: "transp R" and I: "IncreasingSeparationAlgebra R join"
    and j: "join a b c" and b'b: "R b' b"
  shows "\<exists>n. Join.option_join join None (Some b') n \<and>
    option01_relation R n (Some c)"
proof -
  interpret I: IncreasingSeparationAlgebra R join by fact
  have bc: "R b c" using I.all_increasing[of a] j unfolding OrderedSA_Operations.increasing_def by blast
  have b'c: "R b' c" using trans b'b bc unfolding transp_def by blast
  show ?thesis using b'c
    by (intro exI[where x="Some b'"])
      (auto intro: Join.option_join.intros option01_relation.intros)
qed

lemma option01_dSA_None_Some_relation:
  assumes trans: "transp R" and I: "IncreasingSeparationAlgebra R join"
    and j: "join a b c" and b'b: "R b' b"
  shows "R b' c"
proof -
  interpret I: IncreasingSeparationAlgebra R join by fact
  have "R b c" using I.all_increasing[of a] j unfolding OrderedSA_Operations.increasing_def by blast
  then show ?thesis using trans b'b unfolding transp_def by blast
qed

lemma option01_dSA_Some_None:
  assumes trans: "transp R" and S: "SeparationAlgebra join"
    and I: "IncreasingSeparationAlgebra R join"
    and j: "join a b c" and a'a: "R a' a"
  shows "\<exists>n. Join.option_join join (Some a') None n \<and>
    option01_relation R n (Some c)"
proof -
  interpret S: SeparationAlgebra join by fact
  interpret I: IncreasingSeparationAlgebra R join by fact
  have ac: "R a c"
    using I.all_increasing[of b] S.join_comm[OF j] unfolding OrderedSA_Operations.increasing_def by blast
  have a'c: "R a' c" using trans a'a ac unfolding transp_def by blast
  show ?thesis using a'c
    by (intro exI[where x="Some a'"])
      (auto intro: Join.option_join.intros option01_relation.intros)
qed

lemma option01_dSA_Some_None_relation:
  assumes trans: "transp R" and S: "SeparationAlgebra join"
    and I: "IncreasingSeparationAlgebra R join"
    and j: "join a b c" and a'a: "R a' a"
  shows "R a' c"
proof -
  interpret S: SeparationAlgebra join by fact
  interpret I: IncreasingSeparationAlgebra R join by fact
  have "R a c"
    using I.all_increasing[of b] S.join_comm[OF j] unfolding OrderedSA_Operations.increasing_def by blast
  then show ?thesis using trans a'a unfolding transp_def by blast
qed

lemma option_ord_dSA:
  assumes trans: "transp R" and S: "SeparationAlgebra join"
    and D: "DownwardsClosedSeparationAlgebra R join"
    and I: "IncreasingSeparationAlgebra R join"
  shows "DownwardsClosedSeparationAlgebra (option01_relation R) (Join.option_Join join)"
proof -
  show ?thesis unfolding Join.option_Join_def
  proof
    fix m1 m2 m n1 n2
    assume j: "Join.option_join join m1 m2 m"
      and r1: "option01_relation R n1 m1"
      and r2: "option01_relation R n2 m2"
    from j r1 r2 show "\<exists>n. Join.option_join join n1 n2 n \<and> option01_relation R n m"
      by (cases m1; cases m2; cases m; cases n1; cases n2;
          auto elim: Join.option_join.cases option01_relation.cases
            intro: Join.option_join.intros option01_relation.intros
              option01_dSA_Some_Some[OF D]
              option01_dSA_None_Some[OF trans I]
              option01_dSA_Some_None[OF trans S I]
              option01_dSA_None_Some_relation[OF trans I]
              option01_dSA_Some_None_relation[OF trans S I])
  qed
qed

lemma option_ord_incr_None:
  assumes refl: "reflp R"
  shows
  "OrderedSA_Operations.increasing (option01_relation R) (Join.option_Join join) None"
proof -
  interpret option01: OrderedSA_Operations "option01_relation R" "Join.option_Join join" .
  show ?thesis
  unfolding OrderedSA_Operations.increasing_def Join.option_Join_def
proof (intro allI impI)
  fix n n'
  assume j: "Join.option_join join None n n'"
  from j show "option01_relation R n n'"
    using refl by cases (auto simp: reflp_def intro: option01_relation.intros)
qed
qed

lemma option_ord_res_None:
  assumes refl: "reflp R"
  shows "OrderedSA_Operations.residue (option01_relation R) (Join.option_Join join) n None"
proof -
  interpret option01: OrderedSA_Operations "option01_relation R" "Join.option_Join join" .
  have nn: "option01_relation R n n"
    using refl option01_reflexive unfolding Reflexive_def reflp_def by blast
  show ?thesis
    unfolding OrderedSA_Operations.residue_def Join.option_Join_def
    by (intro exI[where x=n] conjI)
      (auto intro: option_join_None_left nn)
qed

lemma option_ord_USA:
  assumes refl: "reflp R"
  shows "UnitalSeparationAlgebra (option01_relation R) (Join.option_Join join)"
proof
  fix n
  show "\<exists>m. OrderedSA_Operations.residue (option01_relation R) (Join.option_Join join) n m \<and>
    OrderedSA_Operations.increasing (option01_relation R) (Join.option_Join join) m"
    using option_ord_res_None[OF refl, of join n] option_ord_incr_None[OF refl, of join]
    by (intro exI[where x=None]) simp
qed

lemma option_disj_uSA:
  assumes U: "UpwardsClosedSeparationAlgebra R join"
  shows "UpwardsClosedSeparationAlgebra (option00_relation R) (Join.option_Join join)"
proof -
  show ?thesis unfolding Join.option_Join_def
  proof
    fix m n m1 m2
    assume j: "Join.option_join join m1 m2 m" and mn: "option00_relation R m n"
    from j mn show "\<exists>n1 n2. Join.option_join join n1 n2 n \<and>
      option00_relation R m1 n1 \<and> option00_relation R m2 n2"
      by (cases m; cases n; cases m1; cases m2;
          auto elim: Join.option_join.cases option00_relation.cases
            intro: Join.option_join.intros option00_relation.intros option00_uSA_Some[OF U])
  qed
qed

context
  fixes R join
  assumes D: "DownwardsClosedSeparationAlgebra R join"
begin
interpretation D: DownwardsClosedSeparationAlgebra R join by fact

lemma option00_dSA_Some:
  assumes j: "join a b c" and a'a: "R a' a" and b'b: "R b' b"
  shows "\<exists>n. Join.option_join join (Some a') (Some b') n \<and>
    option00_relation R n (Some c)"
proof -
  obtain d where jd: "join a' b' d" and dc: "R d c"
    using D.join_Korder_down[OF j a'a b'b] by blast
  show ?thesis
    using jd dc by (intro exI[where x="Some d"])
      (auto intro: Join.option_join.intros option00_relation.intros)
qed

lemma option_disj_dSA:
  shows "DownwardsClosedSeparationAlgebra (option00_relation R) (Join.option_Join join)"
proof -
  show ?thesis unfolding Join.option_Join_def
  proof
    fix m1 m2 m n1 n2
    assume j: "Join.option_join join m1 m2 m"
      and r1: "option00_relation R n1 m1"
      and r2: "option00_relation R n2 m2"
    from j r1 r2 show "\<exists>n. Join.option_join join n1 n2 n \<and> option00_relation R n m"
      by (cases m1; cases m2; cases m; cases n1; cases n2;
          auto elim: Join.option_join.cases option00_relation.cases
            intro: Join.option_join.intros option00_relation.intros option00_dSA_Some)
  qed
qed

end

lemma option_disj_incr_None:
  assumes refl: "reflp R"
  shows
  "OrderedSA_Operations.increasing (option00_relation R) (Join.option_Join join) None"
proof -
  interpret option00: OrderedSA_Operations "option00_relation R" "Join.option_Join join" .
  show ?thesis
  unfolding OrderedSA_Operations.increasing_def Join.option_Join_def
proof (intro allI impI)
  fix n n'
  assume j: "Join.option_join join None n n'"
  from j show "option00_relation R n n'"
    using refl by cases (auto simp: reflp_def intro: option00_relation.intros)
qed
qed

lemma option_disj_res_None:
  assumes refl: "reflp R"
  shows "OrderedSA_Operations.residue (option00_relation R) (Join.option_Join join) n None"
proof -
  interpret option00: OrderedSA_Operations "option00_relation R" "Join.option_Join join" .
  have nn: "option00_relation R n n"
    using refl option00_reflexive unfolding Reflexive_def reflp_def by blast
  show ?thesis
    unfolding OrderedSA_Operations.residue_def Join.option_Join_def
    by (intro exI[where x=n] conjI)
      (auto intro: option_join_None_left nn)
qed

lemma option_disj_USA:
  assumes refl: "reflp R"
  shows "UnitalSeparationAlgebra (option00_relation R) (Join.option_Join join)"
proof
  fix n
  show "\<exists>m. OrderedSA_Operations.residue (option00_relation R) (Join.option_Join join) n m \<and>
    OrderedSA_Operations.increasing (option00_relation R) (Join.option_Join join) m"
    using option_disj_res_None[OF refl, of join n] option_disj_incr_None[OF refl, of join]
    by (intro exI[where x=None]) simp
qed

lemma option_disj_USA':
  assumes refl: "reflp R"
  shows "UnitalSeparationAlgebra' (option00_relation R) (Join.option_Join join)"
proof
  fix n
  have inc': "OrderedSA_Operations.increasing' (option00_relation R) (Join.option_Join join) None"
    unfolding OrderedSA_Operations.increasing'_def
  proof (intro allI impI)
    fix m
    assume "option00_relation R None m"
    then have "m = None" by cases auto
    then show "OrderedSA_Operations.increasing (option00_relation R) (Join.option_Join join) m"
      by (simp add: option_disj_incr_None[OF refl])
  qed
  show "\<exists>m. OrderedSA_Operations.residue (option00_relation R) (Join.option_Join join) n m \<and>
    OrderedSA_Operations.increasing' (option00_relation R) (Join.option_Join join) m"
    using option_disj_res_None[OF refl, of join n] inc'
    by (intro exI[where x=None]) simp
qed

definition option_Unit :: "'w option \<Rightarrow> bool" where
  "option_Unit m \<longleftrightarrow> m = None"

lemma option_UJR:
  "UnitJoinRelation (option_Unit :: 'w option \<Rightarrow> bool) (Join.option_Join join)"
  unfolding Join.option_Join_def
proof
  fix n :: "'w option"
  show "\<exists>u. option_Unit u \<and> Join.option_join join n u n"
    by (cases n; intro exI[where x=None])
      (auto simp: option_Unit_def intro: Join.option_join.intros)
next
  fix n m u :: "'w option"
  assume uu: "option_Unit u" and j: "Join.option_join join n u m"
  from uu have "u = None" by (simp add: option_Unit_def)
  then have j': "Join.option_join join n None m" using j by simp
  from j' show "n = m" by cases auto
qed

section \<open>exponentialSA\<close>

context Join
begin

definition fun_Join where
  "fun_Join f g h \<longleftrightarrow> (\<forall>x. join (f x) (g x) (h x))"

end

lemma fun_SA:
  assumes S: "SeparationAlgebra join"
  shows "SeparationAlgebra (Join.fun_Join join ::
    ('a \<Rightarrow> 'b) \<Rightarrow> ('a \<Rightarrow> 'b) \<Rightarrow> ('a \<Rightarrow> 'b) \<Rightarrow> bool)"
proof -
  interpret S: SeparationAlgebra join by fact
  show ?thesis
  proof
    fix f g h
    assume fg: "Join.fun_Join join f g h"
    show "Join.fun_Join join g f h"
      using fg S.join_comm unfolding Join.fun_Join_def by blast
  next
    fix mx my mz mxy mxyz
    assume h1: "Join.fun_Join join mx my mxy" and h2: "Join.fun_Join join mxy mz mxyz"
    have per: "\<forall>x. \<exists>yz. join (my x) (mz x) yz \<and> join (mx x) yz (mxyz x)"
      using h1 h2 S.join_assoc unfolding Join.fun_Join_def by blast
    then obtain myz where myz:
      "\<forall>x. join (my x) (mz x) (myz x) \<and> join (mx x) (myz x) (mxyz x)"
      by metis
    show "\<exists>myz. Join.fun_Join join my mz myz \<and> Join.fun_Join join mx myz mxyz"
      using myz unfolding Join.fun_Join_def by blast
  qed
qed

lemma fun_uSA:
  assumes U: "UpwardsClosedSeparationAlgebra R join"
  shows "UpwardsClosedSeparationAlgebra (pointwise_relation R)
    (Join.fun_Join join :: ('a \<Rightarrow> 'b) \<Rightarrow> ('a \<Rightarrow> 'b) \<Rightarrow>
      ('a \<Rightarrow> 'b) \<Rightarrow> bool)"
proof -
  interpret U: UpwardsClosedSeparationAlgebra R join by fact
  show ?thesis
  proof
    fix m n m1 m2
    assume j: "Join.fun_Join join m1 m2 m" and mn: "pointwise_relation R m n"
    have per: "\<forall>x. \<exists>p. join (fst p) (snd p) (n x) \<and>
      R (m1 x) (fst p) \<and> R (m2 x) (snd p)"
    proof
      fix x
      have jx: "join (m1 x) (m2 x) (m x)"
        using j unfolding Join.fun_Join_def by blast
      have rx: "R (m x) (n x)"
        using mn unfolding pointwise_relation_def by blast
      obtain n1 n2 where jn: "join n1 n2 (n x)"
        and r1: "R (m1 x) n1" and r2: "R (m2 x) n2"
        using U.join_Korder_up[OF jx rx] by blast
      show "\<exists>p. join (fst p) (snd p) (n x) \<and>
        R (m1 x) (fst p) \<and> R (m2 x) (snd p)"
        using jn r1 r2 by (intro exI[where x="(n1, n2)"]) simp
    qed
    then obtain p where p: "\<forall>x. join (fst (p x)) (snd (p x)) (n x) \<and>
      R (m1 x) (fst (p x)) \<and> R (m2 x) (snd (p x))"
      by metis
    show "\<exists>n1 n2. Join.fun_Join join n1 n2 n \<and>
      pointwise_relation R m1 n1 \<and> pointwise_relation R m2 n2"
      using p unfolding Join.fun_Join_def pointwise_relation_def
      by (intro exI[where x="\<lambda>x. fst (p x)"] exI[where x="\<lambda>x. snd (p x)"])
        simp
  qed
qed

lemma fun_dSA:
  assumes D: "DownwardsClosedSeparationAlgebra R join"
  shows "DownwardsClosedSeparationAlgebra (pointwise_relation R)
    (Join.fun_Join join :: ('a \<Rightarrow> 'b) \<Rightarrow> ('a \<Rightarrow> 'b) \<Rightarrow>
      ('a \<Rightarrow> 'b) \<Rightarrow> bool)"
proof -
  interpret D: DownwardsClosedSeparationAlgebra R join by fact
  show ?thesis
  proof
    fix m1 m2 m n1 n2
    assume j: "Join.fun_Join join m1 m2 m"
      and r1: "pointwise_relation R n1 m1" and r2: "pointwise_relation R n2 m2"
    have per: "\<forall>x. \<exists>n. join (n1 x) (n2 x) n \<and> R n (m x)"
    proof
      fix x
      have jx: "join (m1 x) (m2 x) (m x)"
        using j unfolding Join.fun_Join_def by blast
      have r1x: "R (n1 x) (m1 x)"
        using r1 unfolding pointwise_relation_def by blast
      have r2x: "R (n2 x) (m2 x)"
        using r2 unfolding pointwise_relation_def by blast
      show "\<exists>n. join (n1 x) (n2 x) n \<and> R n (m x)"
        by (rule D.join_Korder_down[OF jx r1x r2x])
    qed
    then obtain n where n: "\<forall>x. join (n1 x) (n2 x) (n x) \<and> R (n x) (m x)"
      by metis
    show "\<exists>n. Join.fun_Join join n1 n2 n \<and> pointwise_relation R n m"
      using n unfolding Join.fun_Join_def pointwise_relation_def
      by (intro exI[where x=n]) simp
  qed
qed

lemma fun_incrSA:
  assumes I: "IncreasingSeparationAlgebra R join"
  shows "IncreasingSeparationAlgebra (pointwise_relation R)
    (Join.fun_Join join :: ('a \<Rightarrow> 'b) \<Rightarrow> ('a \<Rightarrow> 'b) \<Rightarrow>
      ('a \<Rightarrow> 'b) \<Rightarrow> bool)"
proof -
  interpret I: IncreasingSeparationAlgebra R join by fact
  interpret target: OrderedSA_Operations "pointwise_relation R"
    "Join.fun_Join join :: ('a \<Rightarrow> 'b) \<Rightarrow> ('a \<Rightarrow> 'b) \<Rightarrow>
      ('a \<Rightarrow> 'b) \<Rightarrow> bool" .
  show ?thesis
  proof
    fix f
    show "OrderedSA_Operations.increasing (pointwise_relation R) (Join.fun_Join join) f"
      using I.all_increasing
      unfolding OrderedSA_Operations.increasing_def Join.fun_Join_def pointwise_relation_def by blast
  qed
qed

lemma fun_unitSA:
  assumes U: "UnitalSeparationAlgebra R join"
  shows "UnitalSeparationAlgebra (pointwise_relation R)
    (Join.fun_Join join :: ('a \<Rightarrow> 'b) \<Rightarrow> ('a \<Rightarrow> 'b) \<Rightarrow>
      ('a \<Rightarrow> 'b) \<Rightarrow> bool)"
proof -
  interpret U: UnitalSeparationAlgebra R join by fact
  interpret target: OrderedSA_Operations "pointwise_relation R"
    "Join.fun_Join join :: ('a \<Rightarrow> 'b) \<Rightarrow> ('a \<Rightarrow> 'b) \<Rightarrow>
      ('a \<Rightarrow> 'b) \<Rightarrow> bool" .
  show ?thesis
  proof
    fix n
    have per: "\<forall>x. \<exists>mx. U.residue (n x) mx \<and> U.increasing mx"
      using U.incr_exists by blast
    then obtain M where M: "\<forall>x. U.residue (n x) (M x) \<and> U.increasing (M x)"
      by metis
    have qper: "\<forall>x. \<exists>q. join (M x) q (n x) \<and> R (n x) q"
      using M unfolding OrderedSA_Operations.residue_def by blast
    then obtain Q where Q: "\<forall>x. join (M x) (Q x) (n x) \<and> R (n x) (Q x)"
      by metis
    have res: "OrderedSA_Operations.residue (pointwise_relation R) (Join.fun_Join join) n M"
      using Q unfolding OrderedSA_Operations.residue_def Join.fun_Join_def pointwise_relation_def
      by (intro exI[where x=Q]) simp
    have inc: "OrderedSA_Operations.increasing (pointwise_relation R) (Join.fun_Join join) M"
      using M unfolding OrderedSA_Operations.increasing_def Join.fun_Join_def pointwise_relation_def by blast
    show "\<exists>m. OrderedSA_Operations.residue (pointwise_relation R) (Join.fun_Join join) n m \<and>
      OrderedSA_Operations.increasing (pointwise_relation R) (Join.fun_Join join) m"
      using res inc by blast
  qed
qed

lemma fun_unitSA':
  assumes U: "UnitalSeparationAlgebra' R join"
  shows "UnitalSeparationAlgebra' (pointwise_relation R)
    (Join.fun_Join join :: ('a \<Rightarrow> 'b) \<Rightarrow> ('a \<Rightarrow> 'b) \<Rightarrow>
      ('a \<Rightarrow> 'b) \<Rightarrow> bool)"
proof -
  interpret U: UnitalSeparationAlgebra' R join by fact
  interpret target: OrderedSA_Operations "pointwise_relation R"
    "Join.fun_Join join :: ('a \<Rightarrow> 'b) \<Rightarrow> ('a \<Rightarrow> 'b) \<Rightarrow>
      ('a \<Rightarrow> 'b) \<Rightarrow> bool" .
  show ?thesis
  proof
    fix n
    have per: "\<forall>x. \<exists>mx. U.residue (n x) mx \<and> U.increasing' mx"
      using U.incr'_exists by blast
    then obtain M where M: "\<forall>x. U.residue (n x) (M x) \<and> U.increasing' (M x)"
      by metis
    have qper: "\<forall>x. \<exists>q. join (M x) q (n x) \<and> R (n x) q"
      using M unfolding OrderedSA_Operations.residue_def by blast
    then obtain Q where Q: "\<forall>x. join (M x) (Q x) (n x) \<and> R (n x) (Q x)"
      by metis
    have res: "OrderedSA_Operations.residue (pointwise_relation R) (Join.fun_Join join) n M"
      using Q unfolding OrderedSA_Operations.residue_def Join.fun_Join_def pointwise_relation_def
      by (intro exI[where x=Q]) simp
    have inc: "OrderedSA_Operations.increasing' (pointwise_relation R) (Join.fun_Join join) M"
      using M unfolding OrderedSA_Operations.increasing'_def OrderedSA_Operations.increasing_def Join.fun_Join_def pointwise_relation_def
      by blast
    show "\<exists>m. OrderedSA_Operations.residue (pointwise_relation R) (Join.fun_Join join) n m \<and>
      OrderedSA_Operations.increasing' (pointwise_relation R) (Join.fun_Join join) m"
      using res inc by blast
  qed
qed

context Unit
begin

definition fun_Unit where
  "fun_Unit f \<longleftrightarrow> (\<forall>x. is_unit (f x))"

end

lemma fun_UJR:
  fixes is_unit :: "'b \<Rightarrow> bool"
    and join :: "'b \<Rightarrow> 'b \<Rightarrow> 'b \<Rightarrow> bool"
  assumes U: "UnitJoinRelation is_unit join"
  shows "UnitJoinRelation (Unit.fun_Unit is_unit)
    (Join.fun_Join join :: ('a \<Rightarrow> 'b) \<Rightarrow> ('a \<Rightarrow> 'b) \<Rightarrow>
      ('a \<Rightarrow> 'b) \<Rightarrow> bool)"
proof -
  interpret U: UnitJoinRelation is_unit join by fact
  show ?thesis
  proof
    fix n
    have per: "\<forall>x. \<exists>u. is_unit u \<and> join (n x) u (n x)"
      using U.unit_join by blast
    then obtain u where u: "\<forall>x. is_unit (u x) \<and> join (n x) (u x) (n x)"
      by metis
    show "\<exists>u. Unit.fun_Unit is_unit u \<and> Join.fun_Join join n u n"
      using u unfolding Unit.fun_Unit_def Join.fun_Join_def
      by (intro exI[where x=u]) simp
  next
    fix n m u
    assume uu: "Unit.fun_Unit is_unit u" and j: "Join.fun_Join join n u m"
    have eq: "\<forall>x. n x = m x"
      using uu j U.unit_spec unfolding Unit.fun_Unit_def Join.fun_Join_def by blast
    show "n = m"
    proof (rule ext)
      fix x
      show "n x = m x" using eq by blast
    qed
  qed
qed

section \<open>sumSA\<close>

locale Pair_Join_Operations = A: Join joinA + B: Join joinB
  for joinA :: "'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool"
    and joinB :: "'b \<Rightarrow> 'b \<Rightarrow> 'b \<Rightarrow> bool"

context Pair_Join_Operations
begin

inductive sum_join :: "('a + 'b) \<Rightarrow> ('a + 'b) \<Rightarrow> ('a + 'b) \<Rightarrow> bool" where
  left_join: "joinA a b c \<Longrightarrow> sum_join (Inl a) (Inl b) (Inl c)"
| right_join: "joinB a b c \<Longrightarrow> sum_join (Inr a) (Inr b) (Inr c)"

end

declare Pair_Join_Operations.sum_join.cases
  [case_names left_join right_join, cases pred: Pair_Join_Operations.sum_join]
declare Pair_Join_Operations.sum_join.induct
  [case_names left_join right_join, induct pred: Pair_Join_Operations.sum_join]

context Pair_Join_Operations
begin

definition sum_Join where "sum_Join = sum_join"

end

lemma sum_Join_unfold: "Pair_Join_Operations.sum_Join joinA joinB = Pair_Join_Operations.sum_join joinA joinB"
  by (simp add: Pair_Join_Operations.sum_Join_def)

lemma sum_SA:
  assumes A: "SeparationAlgebra joinA" and B: "SeparationAlgebra joinB"
  shows "SeparationAlgebra (Pair_Join_Operations.sum_Join joinA joinB)"
proof -
  interpret A: SeparationAlgebra joinA by fact
  interpret B: SeparationAlgebra joinB by fact
  show ?thesis unfolding Pair_Join_Operations.sum_Join_def
  proof
    fix x y z
    assume j: "Pair_Join_Operations.sum_join joinA joinB x y z"
    from j show "Pair_Join_Operations.sum_join joinA joinB y x z"
      by cases (auto intro: Pair_Join_Operations.sum_join.intros A.join_comm B.join_comm)
  next
    fix mx my mz mxy mxyz
    assume j1: "Pair_Join_Operations.sum_join joinA joinB mx my mxy"
      and j2: "Pair_Join_Operations.sum_join joinA joinB mxy mz mxyz"
    from j1 show "\<exists>myz. Pair_Join_Operations.sum_join joinA joinB my mz myz \<and>
      Pair_Join_Operations.sum_join joinA joinB mx myz mxyz"
    proof cases
      case (left_join a b c)
      have j2': "Pair_Join_Operations.sum_join joinA joinB (Inl c) mz mxyz"
        using left_join j2 by simp
      have ab: "joinA a b c" using left_join by simp
      from j2' obtain d e where de: "joinA c d e"
        and vals: "mz = Inl d" "mxyz = Inl e" by cases auto
      obtain bd where bd: "joinA b d bd" and ae: "joinA a bd e"
        using A.join_assoc[OF ab de] by blast
      show ?thesis using left_join vals bd ae
        by (intro exI[where x="Inl bd"])
          (auto intro: Pair_Join_Operations.sum_join.intros)
    next
      case (right_join a b c)
      have j2': "Pair_Join_Operations.sum_join joinA joinB (Inr c) mz mxyz"
        using right_join j2 by simp
      have ab: "joinB a b c" using right_join by simp
      from j2' obtain d e where de: "joinB c d e"
        and vals: "mz = Inr d" "mxyz = Inr e" by cases auto
      obtain bd where bd: "joinB b d bd" and ae: "joinB a bd e"
        using B.join_assoc[OF ab de] by blast
      show ?thesis using right_join vals bd ae
        by (intro exI[where x="Inr bd"])
          (auto intro: Pair_Join_Operations.sum_join.intros)
    qed
  qed
qed

section \<open>productSA\<close>

context Pair_Join_Operations
begin

definition prod_Join where
  "prod_Join x y z \<longleftrightarrow>
    joinA (fst x) (fst y) (fst z) \<and> joinB (snd x) (snd y) (snd z)"

end

lemma prod_SA:
  assumes A: "SeparationAlgebra joinA" and B: "SeparationAlgebra joinB"
  shows "SeparationAlgebra (Pair_Join_Operations.prod_Join joinA joinB)"
proof -
  interpret A: SeparationAlgebra joinA by fact
  interpret B: SeparationAlgebra joinB by fact
  show ?thesis
  proof
    fix x y z
    assume j: "Pair_Join_Operations.prod_Join joinA joinB x y z"
    show "Pair_Join_Operations.prod_Join joinA joinB y x z"
      using j A.join_comm B.join_comm unfolding Pair_Join_Operations.prod_Join_def by blast
  next
    fix mx my mz mxy mxyz
    assume j1: "Pair_Join_Operations.prod_Join joinA joinB mx my mxy"
      and j2: "Pair_Join_Operations.prod_Join joinA joinB mxy mz mxyz"
    obtain ayz where ayz: "joinA (fst my) (fst mz) ayz"
      and ax: "joinA (fst mx) ayz (fst mxyz)"
      using j1 j2 A.join_assoc unfolding Pair_Join_Operations.prod_Join_def by blast
    obtain byz where byz: "joinB (snd my) (snd mz) byz"
      and bx: "joinB (snd mx) byz (snd mxyz)"
      using j1 j2 B.join_assoc unfolding Pair_Join_Operations.prod_Join_def by blast
    show "\<exists>myz. Pair_Join_Operations.prod_Join joinA joinB my mz myz \<and>
      Pair_Join_Operations.prod_Join joinA joinB mx myz mxyz"
      using ayz ax byz bx unfolding Pair_Join_Operations.prod_Join_def
      by (intro exI[where x="(ayz, byz)"]) simp
  qed
qed

lemma prod_uSA:
  assumes A: "UpwardsClosedSeparationAlgebra RA joinA"
    and B: "UpwardsClosedSeparationAlgebra RB joinB"
  shows "UpwardsClosedSeparationAlgebra (RelProd RA RB) (Pair_Join_Operations.prod_Join joinA joinB)"
proof -
  interpret A: UpwardsClosedSeparationAlgebra RA joinA by fact
  interpret B: UpwardsClosedSeparationAlgebra RB joinB by fact
  show ?thesis
  proof
    fix m n m1 m2
    assume j: "Pair_Join_Operations.prod_Join joinA joinB m1 m2 m" and mn: "RelProd RA RB m n"
    obtain a1 a2 where aj: "joinA a1 a2 (fst n)"
      and ar1: "RA (fst m1) a1" and ar2: "RA (fst m2) a2"
      using j mn A.join_Korder_up unfolding Pair_Join_Operations.prod_Join_def RelProd_def by blast
    obtain b1 b2 where bj: "joinB b1 b2 (snd n)"
      and br1: "RB (snd m1) b1" and br2: "RB (snd m2) b2"
      using j mn B.join_Korder_up unfolding Pair_Join_Operations.prod_Join_def RelProd_def by blast
    show "\<exists>n1 n2. Pair_Join_Operations.prod_Join joinA joinB n1 n2 n \<and>
      RelProd RA RB m1 n1 \<and> RelProd RA RB m2 n2"
      using aj ar1 ar2 bj br1 br2 unfolding Pair_Join_Operations.prod_Join_def RelProd_def
      by (intro exI[where x="(a1,b1)"] exI[where x="(a2,b2)"]) simp
  qed
qed

lemma prod_dSA:
  assumes A: "DownwardsClosedSeparationAlgebra RA joinA"
    and B: "DownwardsClosedSeparationAlgebra RB joinB"
  shows "DownwardsClosedSeparationAlgebra (RelProd RA RB) (Pair_Join_Operations.prod_Join joinA joinB)"
proof -
  interpret A: DownwardsClosedSeparationAlgebra RA joinA by fact
  interpret B: DownwardsClosedSeparationAlgebra RB joinB by fact
  show ?thesis
  proof
    fix m1 m2 m n1 n2
    assume j: "Pair_Join_Operations.prod_Join joinA joinB m1 m2 m"
      and r1: "RelProd RA RB n1 m1" and r2: "RelProd RA RB n2 m2"
    obtain a where aj: "joinA (fst n1) (fst n2) a" and ar: "RA a (fst m)"
      using j r1 r2 A.join_Korder_down unfolding Pair_Join_Operations.prod_Join_def RelProd_def by blast
    obtain b where bj: "joinB (snd n1) (snd n2) b" and br: "RB b (snd m)"
      using j r1 r2 B.join_Korder_down unfolding Pair_Join_Operations.prod_Join_def RelProd_def by blast
    show "\<exists>n. Pair_Join_Operations.prod_Join joinA joinB n1 n2 n \<and> RelProd RA RB n m"
      using aj ar bj br unfolding Pair_Join_Operations.prod_Join_def RelProd_def
      by (intro exI[where x="(a,b)"]) simp
  qed
qed

lemma prod_incr:
  assumes a: "OrderedSA_Operations.increasing RA joinA x" and b: "OrderedSA_Operations.increasing RB joinB y"
  shows "OrderedSA_Operations.increasing (RelProd RA RB) (Pair_Join_Operations.prod_Join joinA joinB) (x,y)"
proof -
  interpret A: OrderedSA_Operations RA joinA .
  interpret B: OrderedSA_Operations RB joinB .
  interpret target: OrderedSA_Operations "RelProd RA RB" "Pair_Join_Operations.prod_Join joinA joinB" .
  from a b show ?thesis
  unfolding OrderedSA_Operations.increasing_def
proof (intro allI impI)
  fix n n'
  assume j: "Pair_Join_Operations.prod_Join joinA joinB (x,y) n n'"
  have ja: "joinA x (fst n) (fst n')"
    using j unfolding Pair_Join_Operations.prod_Join_def by simp
  have jb: "joinB y (snd n) (snd n')"
    using j unfolding Pair_Join_Operations.prod_Join_def by simp
  have ar: "RA (fst n) (fst n')"
    using a ja unfolding OrderedSA_Operations.increasing_def by blast
  have br: "RB (snd n) (snd n')"
    using b jb unfolding OrderedSA_Operations.increasing_def by blast
  show "RelProd RA RB n n'" using ar br unfolding RelProd_def by simp
qed
qed

lemma prod_incrSA:
  assumes A: "IncreasingSeparationAlgebra RA joinA"
    and B: "IncreasingSeparationAlgebra RB joinB"
  shows "IncreasingSeparationAlgebra (RelProd RA RB) (Pair_Join_Operations.prod_Join joinA joinB)"
proof -
  interpret A: IncreasingSeparationAlgebra RA joinA by fact
  interpret B: IncreasingSeparationAlgebra RB joinB by fact
  show ?thesis
    by standard (case_tac x; simp add: prod_incr A.all_increasing B.all_increasing)
qed

lemma prod_residualSA:
  assumes A: "ResidualSeparationAlgebra RA joinA"
    and B: "ResidualSeparationAlgebra RB joinB"
  shows "ResidualSeparationAlgebra (RelProd RA RB) (Pair_Join_Operations.prod_Join joinA joinB)"
proof -
  interpret A: ResidualSeparationAlgebra RA joinA by fact
  interpret B: ResidualSeparationAlgebra RB joinB by fact
  interpret target: OrderedSA_Operations "RelProd RA RB" "Pair_Join_Operations.prod_Join joinA joinB" .
  show ?thesis
  proof
    fix n :: "'a \<times> 'b"
    obtain ma where ar: "A.residue (fst n) ma" using A.residue_exists by blast
    obtain mb where br: "B.residue (snd n) mb" using B.residue_exists by blast
    obtain qa where aj: "joinA ma qa (fst n)" and aq: "RA (fst n) qa"
      using ar unfolding OrderedSA_Operations.residue_def by blast
    obtain qb where bj: "joinB mb qb (snd n)" and bq: "RB (snd n) qb"
      using br unfolding OrderedSA_Operations.residue_def by blast
    show "\<exists>m. OrderedSA_Operations.residue (RelProd RA RB) (Pair_Join_Operations.prod_Join joinA joinB) n m"
      unfolding OrderedSA_Operations.residue_def Pair_Join_Operations.prod_Join_def RelProd_def
      using aj aq bj bq by (intro exI[where x="(ma,mb)"] exI[where x="(qa,qb)"]) simp
  qed
qed

lemma prod_unitalSA:
  assumes A: "UnitalSeparationAlgebra RA joinA"
    and B: "UnitalSeparationAlgebra RB joinB"
  shows "UnitalSeparationAlgebra (RelProd RA RB) (Pair_Join_Operations.prod_Join joinA joinB)"
proof -
  interpret A: UnitalSeparationAlgebra RA joinA by fact
  interpret B: UnitalSeparationAlgebra RB joinB by fact
  interpret target: OrderedSA_Operations "RelProd RA RB" "Pair_Join_Operations.prod_Join joinA joinB" .
  show ?thesis
  proof
    fix n :: "'a \<times> 'b"
    obtain ma where ar: "A.residue (fst n) ma"
      and ai: "A.increasing ma" using A.incr_exists by blast
    obtain mb where br: "B.residue (snd n) mb"
      and bi: "B.increasing mb" using B.incr_exists by blast
    obtain qa where aj: "joinA ma qa (fst n)" and aq: "RA (fst n) qa"
      using ar unfolding OrderedSA_Operations.residue_def by blast
    obtain qb where bj: "joinB mb qb (snd n)" and bq: "RB (snd n) qb"
      using br unfolding OrderedSA_Operations.residue_def by blast
    have res: "OrderedSA_Operations.residue (RelProd RA RB) (Pair_Join_Operations.prod_Join joinA joinB) n (ma,mb)"
      unfolding OrderedSA_Operations.residue_def Pair_Join_Operations.prod_Join_def RelProd_def
      using aj aq bj bq by (intro exI[where x="(qa,qb)"]) simp
    have inc: "OrderedSA_Operations.increasing (RelProd RA RB) (Pair_Join_Operations.prod_Join joinA joinB) (ma,mb)"
      by (rule prod_incr[OF ai bi])
    show "\<exists>m. OrderedSA_Operations.residue (RelProd RA RB) (Pair_Join_Operations.prod_Join joinA joinB) n m \<and>
      OrderedSA_Operations.increasing (RelProd RA RB) (Pair_Join_Operations.prod_Join joinA joinB) m"
      using res inc by blast
  qed
qed

locale Pair_Unit_Operations = A: Unit UA + B: Unit UB
  for UA :: "'a \<Rightarrow> bool" and UB :: "'b \<Rightarrow> bool"

context Pair_Unit_Operations
begin

definition prod_Unit where
  "prod_Unit x \<longleftrightarrow> UA (fst x) \<and> UB (snd x)"

end

lemma prod_UJR:
  assumes A: "UnitJoinRelation UA joinA" and B: "UnitJoinRelation UB joinB"
  shows "UnitJoinRelation (Pair_Unit_Operations.prod_Unit UA UB) (Pair_Join_Operations.prod_Join joinA joinB)"
proof -
  interpret A: UnitJoinRelation UA joinA by fact
  interpret B: UnitJoinRelation UB joinB by fact
  show ?thesis
  proof
    fix n :: "'a \<times> 'b"
    obtain ua where uA: "UA ua" and jA: "joinA (fst n) ua (fst n)"
      using A.unit_join by blast
    obtain ub where uB: "UB ub" and jB: "joinB (snd n) ub (snd n)"
      using B.unit_join by blast
    show "\<exists>u. Pair_Unit_Operations.prod_Unit UA UB u \<and> Pair_Join_Operations.prod_Join joinA joinB n u n"
      using uA jA uB jB unfolding Pair_Unit_Operations.prod_Unit_def Pair_Join_Operations.prod_Join_def
      by (intro exI[where x="(ua,ub)"]) simp
  next
    fix n m u
    assume uu: "Pair_Unit_Operations.prod_Unit UA UB u" and j: "Pair_Join_Operations.prod_Join joinA joinB n u m"
    have a: "fst n = fst m"
      using uu j A.unit_spec unfolding Pair_Unit_Operations.prod_Unit_def Pair_Join_Operations.prod_Join_def by blast
    have b: "snd n = snd m"
      using uu j B.unit_spec unfolding Pair_Unit_Operations.prod_Unit_def Pair_Join_Operations.prod_Join_def by blast
    show "n = m" using a b by (cases n; cases m) simp
  qed
qed

locale SeparationAlgebra_unit =
  Join join
  for unit :: 'w
    and join :: "'w \<Rightarrow> 'w \<Rightarrow> 'w \<Rightarrow> bool" +
  assumes unit_join: "\<And>n. join n unit n"
    and unit_spec: "\<And>n m. join n unit m \<Longrightarrow> n = m"

end
