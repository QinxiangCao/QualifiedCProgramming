theory OrderedSA
  imports
    "../../GeneralLogic/KripkeModel"
    "./SeparationAlgebra"
begin

text \<open>
  Rocq: Rocq/unifysl/SeparationLogic/Model/OrderedSA.v
  Rocq SHA-256: 28A59F294927E190A750362D9F261E19BFF03801A21B28E9AB7BBC4AB0C09520
  Lean: Lean/unifysl/Unifysl/SeparationLogic/Model/OrderedSA.lean
  Lean SHA-256: 1B8712BE33CE0851213563D5F7F59B15B2C67660F8A8E3207ACE19D4A872A11E
\<close>

locale OrderedSA_Operations = Relation R + Join join
  for R :: "'w Relation"
    and join :: "'w \<Rightarrow> 'w \<Rightarrow> 'w \<Rightarrow> bool"
begin

definition increasing :: "'w \<Rightarrow> bool" where
  "increasing m \<longleftrightarrow> (\<forall>n n'. join m n n' \<longrightarrow> R n n')"

definition increasing' :: "'w \<Rightarrow> bool" where
  "increasing' m \<longleftrightarrow> (\<forall>n. R m n \<longrightarrow> increasing n)"

lemma incr_incr':
  assumes refl: "reflp R"
    and inc: "increasing' m"
  shows "increasing m"
  using inc refl unfolding increasing'_def reflp_def by blast

lemma disc_incr_unit:
  assumes refl: "reflp R" and I: "IdentityKripkeIntuitionisticModel R"
  shows "increasing e \<longleftrightarrow> unit_element e"
proof -
  interpret I: IdentityKripkeIntuitionisticModel R by fact
  show ?thesis
  proof
    assume inc: "increasing e"
    show "unit_element e"
      unfolding unit_element_def
    proof (intro allI impI)
      fix n n'
      assume j: "join e n n'"
      have "R n n'" using inc j unfolding increasing_def by blast
      then show "n = n'" by (rule I.Korder_identity)
    qed
  next
    assume unit: "unit_element e"
    show "increasing e"
      unfolding increasing_def
    proof (intro allI impI)
      fix n n'
      assume j: "join e n n'"
      have "n = n'" using unit j unfolding unit_element_def by blast
      then show "R n n'" using refl unfolding reflp_def by simp
    qed
  qed
qed

end

locale IncreasingSeparationAlgebra =
  OrderedSA_Operations R join
  for R :: "'w Relation" and join :: "'w \<Rightarrow> 'w \<Rightarrow> 'w \<Rightarrow> bool" +
  assumes all_increasing: "\<And>x. increasing x"

locale IncreasingSeparationAlgebra_on =
  IncreasingSeparationAlgebra "rel_on W R" "join_on W join"
  for W :: "'w soft_type"
    and R :: "'w Relation"
    and join :: "'w \<Rightarrow> 'w \<Rightarrow> 'w \<Rightarrow> bool"

context OrderedSA_Operations
begin

definition residue :: "'w \<Rightarrow> 'w \<Rightarrow> bool" where
  "residue m n \<longleftrightarrow> (\<exists>n'. join n n' m \<and> R m n')"

end

locale ResidualSeparationAlgebra =
  OrderedSA_Operations R join
  for R :: "'w Relation" and join :: "'w \<Rightarrow> 'w \<Rightarrow> 'w \<Rightarrow> bool" +
  assumes residue_exists: "\<And>n. \<exists>m. residue n m"

locale UnitalSeparationAlgebra =
  OrderedSA_Operations R join
  for R :: "'w Relation" and join :: "'w \<Rightarrow> 'w \<Rightarrow> 'w \<Rightarrow> bool" +
  assumes incr_exists:
    "\<And>n. \<exists>m. residue n m \<and> increasing m"

locale UnitalSeparationAlgebra' =
  OrderedSA_Operations R join
  for R :: "'w Relation" and join :: "'w \<Rightarrow> 'w \<Rightarrow> 'w \<Rightarrow> bool" +
  assumes incr'_exists:
    "\<And>n. \<exists>m. residue n m \<and> increasing' m"

lemma unital_is_residual:
  assumes U: "UnitalSeparationAlgebra R join"
  shows "ResidualSeparationAlgebra R join"
proof -
  interpret U: UnitalSeparationAlgebra R join by fact
  show ?thesis
  proof
    fix n
    obtain m where "OrderedSA_Operations.residue R join n m" and "OrderedSA_Operations.increasing R join m"
      using U.incr_exists[of n] by blast
    then show "\<exists>m. OrderedSA_Operations.residue R join n m" by blast
  qed
qed

lemma incr_unital_iff_residual:
  assumes I: "IncreasingSeparationAlgebra R join"
  shows "UnitalSeparationAlgebra R join \<longleftrightarrow> ResidualSeparationAlgebra R join"
proof
  assume U: "UnitalSeparationAlgebra R join"
  show "ResidualSeparationAlgebra R join" by (rule unital_is_residual[OF U])
next
  assume S: "ResidualSeparationAlgebra R join"
  interpret I: IncreasingSeparationAlgebra R join by fact
  interpret S: ResidualSeparationAlgebra R join by fact
  show "UnitalSeparationAlgebra R join"
  proof
    fix n
    obtain m where r: "OrderedSA_Operations.residue R join n m" using S.residue_exists[of n] by blast
    show "\<exists>m. OrderedSA_Operations.residue R join n m \<and> OrderedSA_Operations.increasing R join m"
      using r I.all_increasing[of m] by blast
  qed
qed

locale IncreasingJoinSelfSeparationAlgebra =
  Unit is_unit + Join join
  for is_unit :: "'w \<Rightarrow> bool"
    and join :: "'w \<Rightarrow> 'w \<Rightarrow> 'w \<Rightarrow> bool" +
  assumes incr_join_self: "\<And>m. is_unit m \<Longrightarrow> join m m m"

locale IncreasingJoinSelfSeparationAlgebra_on =
  IncreasingJoinSelfSeparationAlgebra "unit_on W is_unit" "join_on W join"
  for W :: "'w soft_type"
    and is_unit :: "'w \<Rightarrow> bool"
    and join :: "'w \<Rightarrow> 'w \<Rightarrow> 'w \<Rightarrow> bool"

locale IncreasingSplitSmallerSeparationAlgebra =
  OrderedSA_Operations R join + Unit is_unit
  for R :: "'w Relation" and is_unit :: "'w \<Rightarrow> bool"
    and join :: "'w \<Rightarrow> 'w \<Rightarrow> 'w \<Rightarrow> bool" +
  assumes incr_split_smaller:
    "\<And>m1 m2 m. is_unit m \<Longrightarrow> join m1 m2 m \<Longrightarrow> R m1 m"

locale IncreasingSplitSmallerSeparationAlgebra_on =
  IncreasingSplitSmallerSeparationAlgebra
    "rel_on W R" "unit_on W is_unit" "join_on W join"
  for W :: "'w soft_type"
    and R :: "'w Relation"
    and is_unit :: "'w \<Rightarrow> bool"
    and join :: "'w \<Rightarrow> 'w \<Rightarrow> 'w \<Rightarrow> bool"

locale UpwardsClosedSeparationAlgebra =
  OrderedSA_Operations R join
  for R :: "'w Relation" and join :: "'w \<Rightarrow> 'w \<Rightarrow> 'w \<Rightarrow> bool" +
  assumes join_Korder_up:
    "\<And>m n m1 m2. join m1 m2 m \<Longrightarrow> R m n \<Longrightarrow>
      \<exists>n1 n2. join n1 n2 n \<and> R m1 n1 \<and> R m2 n2"

locale UpwardsClosedSeparationAlgebra_on =
  UpwardsClosedSeparationAlgebra "rel_on W R" "join_on W join"
  for W :: "'w soft_type"
    and R :: "'w Relation"
    and join :: "'w \<Rightarrow> 'w \<Rightarrow> 'w \<Rightarrow> bool"

locale DownwardsClosedSeparationAlgebra =
  OrderedSA_Operations R join
  for R :: "'w Relation" and join :: "'w \<Rightarrow> 'w \<Rightarrow> 'w \<Rightarrow> bool" +
  assumes join_Korder_down:
    "\<And>m1 m2 m n1 n2. join m1 m2 m \<Longrightarrow> R n1 m1 \<Longrightarrow> R n2 m2 \<Longrightarrow>
      \<exists>n. join n1 n2 n \<and> R n m"

locale DownwardsClosedSeparationAlgebra_on =
  DownwardsClosedSeparationAlgebra "rel_on W R" "join_on W join"
  for W :: "'w soft_type"
    and R :: "'w Relation"
    and join :: "'w \<Rightarrow> 'w \<Rightarrow> 'w \<Rightarrow> bool"

locale UnitJoinOrderRelation =
  OrderedSA_Operations R join + Unit is_unit
  for R :: "'w Relation" and is_unit :: "'w \<Rightarrow> bool"
    and join :: "'w \<Rightarrow> 'w \<Rightarrow> 'w \<Rightarrow> bool" +
  assumes unit_join_order_min_1:
      "\<And>n. \<exists>m1 m2. join m1 m2 n \<and> R n m1 \<and> is_unit m2"
    and unit_join_order_min_2:
      "\<And>m1 m2 u. is_unit m1 \<Longrightarrow> join m2 m1 u \<Longrightarrow> R m2 u"
    and mono_unit:
      "\<And>m1 m2. is_unit m1 \<Longrightarrow> R m1 m2 \<Longrightarrow> is_unit m2"

locale UnitJoinOrderRelation_on =
  fixes W :: "'w soft_type"
    and R :: "'w Relation"
    and is_unit :: "'w \<Rightarrow> bool"
    and join :: "'w \<Rightarrow> 'w \<Rightarrow> 'w \<Rightarrow> bool"
  assumes unit_join_order_min_1:
      "\<And>n. n \<in> W \<Longrightarrow> \<exists>m1 m2. join_on W join m1 m2 n \<and>
        rel_on W R n m1 \<and> unit_on W is_unit m2"
    and unit_join_order_min_2:
      "\<And>m1 m2 u. unit_on W is_unit m1 \<Longrightarrow>
        join_on W join m2 m1 u \<Longrightarrow> rel_on W R m2 u"
    and mono_unit:
      "\<And>m1 m2. unit_on W is_unit m1 \<Longrightarrow>
        rel_on W R m1 m2 \<Longrightarrow> unit_on W is_unit m2"

lemma incr_mono:
  assumes trans: "transp R" and refl: "reflp R"
    and D: "DownwardsClosedSeparationAlgebra R join"
    and inc: "OrderedSA_Operations.increasing R join m" and mn: "R m n"
  shows "OrderedSA_Operations.increasing R join n"
proof -
  interpret D: DownwardsClosedSeparationAlgebra R join by fact
  show ?thesis
  unfolding OrderedSA_Operations.increasing_def
  proof (intro allI impI)
    fix x y
    assume nxy: "join n x y"
    obtain z where mz: "join m x z" and zy: "R z y"
      using D.join_Korder_down[OF nxy mn, of x] refl unfolding reflp_def by blast
    have xz: "R x z" using inc mz unfolding OrderedSA_Operations.increasing_def by blast
    show "R x y" using trans xz zy unfolding transp_def by blast
  qed
qed

lemma split_unit_ref:
  assumes refl: "reflp R"
    and SA: "SeparationAlgebra join"
    and U: "UnitJoinOrderRelation R is_unit join"
  shows "\<exists>m n'. is_unit m \<and> join m n' n \<and> R n n' \<and> R n' n"
proof -
  interpret S: SeparationAlgebra join by fact
  interpret U: UnitJoinOrderRelation R is_unit join by fact
  obtain m1 m2 where j: "join m1 m2 n" and nm1: "R n m1" and u2: "is_unit m2"
    using U.unit_join_order_min_1[of n] by blast
  have j': "join m2 m1 n" by (rule S.join_comm[OF j])
  have inc2: "OrderedSA_Operations.increasing R join m2"
    unfolding OrderedSA_Operations.increasing_def using U.unit_join_order_min_2 u2 S.join_comm by blast
  have m1n: "R m1 n" using inc2 j' unfolding OrderedSA_Operations.increasing_def by blast
  show ?thesis using u2 j' nm1 m1n by blast
qed

lemma is_unit_iff_increasing:
  assumes refl: "reflp R" and trans: "transp R"
    and SA: "SeparationAlgebra join"
    and D: "DownwardsClosedSeparationAlgebra R join"
    and U: "UnitJoinOrderRelation R is_unit join"
  shows "is_unit n \<longleftrightarrow> OrderedSA_Operations.increasing R join n"
proof
  interpret S: SeparationAlgebra join by fact
  interpret U: UnitJoinOrderRelation R is_unit join by fact
  assume un: "is_unit n"
  show "OrderedSA_Operations.increasing R join n"
    unfolding OrderedSA_Operations.increasing_def using U.unit_join_order_min_2 un S.join_comm by blast
next
  interpret S: SeparationAlgebra join by fact
  interpret U: UnitJoinOrderRelation R is_unit join by fact
  assume inc: "OrderedSA_Operations.increasing R join n"
  obtain m n' where um: "is_unit m" and j: "join m n' n"
    and nn': "R n n'" and n'n: "R n' n"
    using split_unit_ref[OF refl SA U, of n] by blast
  have incn': "OrderedSA_Operations.increasing R join n'"
    by (rule incr_mono[OF trans refl D inc nn'])
  have j': "join n' m n" by (rule S.join_comm[OF j])
  have mn: "R m n" using incn' j' unfolding OrderedSA_Operations.increasing_def by blast
  show "is_unit n" by (rule U.mono_unit[OF um mn])
qed

lemma residue_extensible:
  assumes refl: "reflp R" and D: "DownwardsClosedSeparationAlgebra R join"
    and res: "OrderedSA_Operations.residue R join u e"
  shows "\<exists>v. join e u v"
proof -
  interpret D: DownwardsClosedSeparationAlgebra R join by fact
  obtain u' where j: "join e u' u" and uu': "R u u'"
    using res unfolding OrderedSA_Operations.residue_def by blast
  have ee: "R e e" using refl unfolding reflp_def by blast
  obtain v where "join e u v"
    using D.join_Korder_down[OF j ee uu'] by blast
  then show ?thesis by blast
qed

lemma residual_extensible:
  assumes refl: "reflp R" and D: "DownwardsClosedSeparationAlgebra R join"
    and SA: "SeparationAlgebra join" and RS: "ResidualSeparationAlgebra R join"
  shows "\<exists>e v. join u e v"
proof -
  interpret S: SeparationAlgebra join by fact
  interpret RS: ResidualSeparationAlgebra R join by fact
  obtain e where re: "OrderedSA_Operations.residue R join u e" using RS.residue_exists[of u] by blast
  have ex: "\<exists>v. join e u v"
    by (rule residue_extensible[where R=R and join=join and u=u and e=e,
          OF refl D re])
  then obtain v where ev: "join e u v" by blast
  have "join u e v" by (rule S.join_comm[OF ev])
  then show ?thesis by blast
qed

locale sem_corable =
  OrderedSA_Operations R join
  for R :: "'w Relation" and join :: "'w \<Rightarrow> 'w \<Rightarrow> 'w \<Rightarrow> bool" +
  fixes X :: "'w \<Rightarrow> bool"
  assumes local2global:
      "\<And>w1 w2 w3. join w1 w2 w3 \<Longrightarrow> X w1 \<Longrightarrow> X w3"
    and global2local:
      "\<And>w1 w2 w3. join w1 w2 w3 \<Longrightarrow> X w3 \<Longrightarrow>
        \<exists>w1' w2'. join w1' w2' w3 \<and> R w1 w1' \<and> R w2 w2' \<and> X w1"

end
