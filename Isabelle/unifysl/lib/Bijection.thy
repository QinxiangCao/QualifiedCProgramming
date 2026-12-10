theory Bijection
  imports
    "./Unifysl_Coqlib"
    "./SoftType"
    "HOL-Library.Nat_Bijection"
begin

text \<open>
  Primary Rocq source: Rocq/unifysl/lib/Bijection.v
  Rocq SHA-256: 0DF4C31AA9A034DB78DD2A8F9B4090E18588FBC7D90ADDFCFF6336506A3088B9
  Lean reference: Lean/unifysl/Unifysl/Lib/Bijection.lean
  Lean SHA-256: 15A84AB6A45AD5ED589A7675B506AF23E14C23E4B5E987E8966815D20E509A47
  HOL cannot form an optionally empty dependent record type for every pair of
  carrier types.  We therefore keep the relation as the data and expose the
  four record fields through validity predicates and locales.  Constructors
  below are accompanied by validity theorems and never assume an injection
  exists between arbitrary HOL types.  The Rocq dependent sum used by
  sigT_injection is represented by SoftType.soft_Sigma; its additional
  carrier arguments are explicit typing receipts, not extra logical laws.
\<close>

definition image_defined :: "('a \<Rightarrow> 'b \<Rightarrow> bool) \<Rightarrow> bool" where
  "image_defined R \<longleftrightarrow> (\<forall>a. \<exists>b. R a b)"

definition partial_functional :: "('a \<Rightarrow> 'b \<Rightarrow> bool) \<Rightarrow> bool" where
  "partial_functional R \<longleftrightarrow>
    (\<forall>a b1 b2. R a b1 \<longrightarrow> R a b2 \<longrightarrow> b1 = b2)"

definition injective :: "('a \<Rightarrow> 'b \<Rightarrow> bool) \<Rightarrow> bool" where
  "injective R \<longleftrightarrow>
    (\<forall>a1 a2 b. R a1 b \<longrightarrow> R a2 b \<longrightarrow> a1 = a2)"

definition surjective :: "('a \<Rightarrow> 'b \<Rightarrow> bool) \<Rightarrow> bool" where
  "surjective R \<longleftrightarrow> (\<forall>b. \<exists>a. R a b)"

definition function_injective :: "('a \<Rightarrow> 'b) \<Rightarrow> bool" where
  "function_injective f \<longleftrightarrow> inj f"

definition function_surjective :: "('a \<Rightarrow> 'b) \<Rightarrow> bool" where
  "function_surjective f \<longleftrightarrow> surj f"

type_synonym ('a,'b) injection = "'a \<Rightarrow> 'b \<Rightarrow> bool"
type_synonym ('a,'b) surjection = "'a \<Rightarrow> 'b \<Rightarrow> bool"
type_synonym ('a,'b) bijection = "'a \<Rightarrow> 'b \<Rightarrow> bool"

definition valid_injection :: "('a,'b) injection \<Rightarrow> bool" where
  "valid_injection R \<longleftrightarrow> image_defined R \<and> partial_functional R \<and> injective R"

definition valid_surjection :: "('a,'b) surjection \<Rightarrow> bool" where
  "valid_surjection R \<longleftrightarrow> image_defined R \<and> partial_functional R \<and> surjective R"

definition valid_bijection :: "('a,'b) bijection \<Rightarrow> bool" where
  "valid_bijection R \<longleftrightarrow>
    image_defined R \<and> partial_functional R \<and> injective R \<and> surjective R"

lemma valid_injection_on_UNIV_iff [simp]:
  "valid_injection_on UNIV UNIV R \<longleftrightarrow> valid_injection R"
  unfolding valid_injection_on_def valid_injection_def image_defined_def
    partial_functional_def injective_def by auto

lemma valid_injection_valid_on_UNIV:
  "valid_injection R \<Longrightarrow> valid_injection_on UNIV UNIV R"
  by simp

lemma valid_injection_on_UNIV_valid:
  "valid_injection_on UNIV UNIV R \<Longrightarrow> valid_injection R"
  by simp

locale injection =
  fixes inj_R :: "'a \<Rightarrow> 'b \<Rightarrow> bool"
  assumes im_inj: "image_defined inj_R"
    and pf_inj: "partial_functional inj_R"
    and in_inj: "injective inj_R"

locale surjection =
  fixes sur_R :: "'a \<Rightarrow> 'b \<Rightarrow> bool"
  assumes im_surj: "image_defined sur_R"
    and pf_surj: "partial_functional sur_R"
    and su_surj: "surjective sur_R"

locale bijection =
  fixes bij_R :: "'a \<Rightarrow> 'b \<Rightarrow> bool"
  assumes im_bij: "image_defined bij_R"
    and pf_bij: "partial_functional bij_R"
    and in_bij: "injective bij_R"
    and su_bij: "surjective bij_R"

definition FBuild_injection :: "('a \<Rightarrow> 'b) \<Rightarrow> ('a,'b) injection" where
  "FBuild_injection f a b \<longleftrightarrow> f a = b"

lemma FBuild_injection_valid:
  "function_injective f \<Longrightarrow> valid_injection (FBuild_injection f)"
  unfolding function_injective_def valid_injection_def image_defined_def
    partial_functional_def injective_def FBuild_injection_def inj_def by auto

definition FBuild_surjection :: "('a \<Rightarrow> 'b) \<Rightarrow> ('a,'b) surjection" where
  "FBuild_surjection f a b \<longleftrightarrow> f a = b"

lemma FBuild_surjection_valid:
  "function_surjective f \<Longrightarrow> valid_surjection (FBuild_surjection f)"
  unfolding function_surjective_def valid_surjection_def image_defined_def
    partial_functional_def surjective_def FBuild_surjection_def surj_def
  by (auto; metis)

definition FBuild_bijection :: "('a \<Rightarrow> 'b) \<Rightarrow> ('a,'b) bijection" where
  "FBuild_bijection f a b \<longleftrightarrow> f a = b"

lemma FBuild_bijection_valid:
  "function_injective f \<Longrightarrow> function_surjective f \<Longrightarrow>
    valid_bijection (FBuild_bijection f)"
  unfolding function_injective_def function_surjective_def valid_bijection_def
    image_defined_def partial_functional_def injective_def surjective_def
    FBuild_bijection_def inj_def surj_def
  by (auto; metis)

definition injection_trans ::
  "('a,'b) injection \<Rightarrow> ('b,'c) injection \<Rightarrow> ('a,'c) injection" where
  "injection_trans R1 R2 a c \<longleftrightarrow> (\<exists>b. R1 a b \<and> R2 b c)"

lemma injection_trans_valid:
  "valid_injection R1 \<Longrightarrow> valid_injection R2 \<Longrightarrow>
    valid_injection (injection_trans R1 R2)"
proof -
  assume v1: "valid_injection R1" and v2: "valid_injection R2"
  have im1: "image_defined R1" and pf1: "partial_functional R1" and inj1: "injective R1"
    using v1 unfolding valid_injection_def by auto
  have im2: "image_defined R2" and pf2: "partial_functional R2" and inj2: "injective R2"
    using v2 unfolding valid_injection_def by auto
  show "valid_injection (injection_trans R1 R2)"
    unfolding valid_injection_def
  proof (intro conjI)
    show "image_defined (injection_trans R1 R2)"
      unfolding image_defined_def injection_trans_def
    proof
      fix a
      from im1 obtain b where ab: "R1 a b" unfolding image_defined_def by auto
      from im2 obtain c where bc: "R2 b c" unfolding image_defined_def by auto
      show "\<exists>c. \<exists>b. R1 a b \<and> R2 b c" using ab bc by auto
    qed
    show "partial_functional (injection_trans R1 R2)"
      unfolding partial_functional_def injection_trans_def
    proof (intro allI impI)
      fix a c1 c2
      assume "\<exists>b. R1 a b \<and> R2 b c1" "\<exists>b. R1 a b \<and> R2 b c2"
      then obtain b1 b2 where h1: "R1 a b1" "R2 b1 c1" and h2: "R1 a b2" "R2 b2 c2" by auto
      have "b1 = b2" using pf1 h1(1) h2(1) unfolding partial_functional_def by auto
      then show "c1 = c2" using pf2 h1(2) h2(2) unfolding partial_functional_def by auto
    qed
    show "injective (injection_trans R1 R2)"
      unfolding injective_def injection_trans_def
    proof (intro allI impI)
      fix a1 a2 c
      assume "\<exists>b. R1 a1 b \<and> R2 b c" "\<exists>b. R1 a2 b \<and> R2 b c"
      then obtain b1 b2 where h1: "R1 a1 b1" "R2 b1 c" and h2: "R1 a2 b2" "R2 b2 c" by auto
      have "b1 = b2" using inj2 h1(2) h2(2) unfolding injective_def by auto
      then show "a1 = a2" using inj1 h1(1) h2(1) unfolding injective_def by auto
    qed
  qed
qed

lemma injection_trans_valid_on:
  assumes v1: "valid_injection_on A B R1"
    and v2: "valid_injection_on B C R2"
  shows "valid_injection_on A C (injection_trans R1 R2)"
proof (rule valid_injection_onI)
  fix a c
  assume "injection_trans R1 R2 a c"
  then obtain b where ab: "R1 a b" and bc: "R2 b c"
    unfolding injection_trans_def by blast
  from valid_injection_on_relationD[OF v1 ab]
    valid_injection_on_relationD[OF v2 bc]
  show "a \<in> A \<and> c \<in> C" by blast
next
  fix a
  assume a: "a \<in> A"
  from valid_injection_on_imageD[OF v1 a] obtain b where
    b: "b \<in> B" and ab: "R1 a b" by blast
  from valid_injection_on_imageD[OF v2 b] obtain c where
    c: "c \<in> C" and bc: "R2 b c" by blast
  show "\<exists>c \<in> C. injection_trans R1 R2 a c"
    using ab bc c unfolding injection_trans_def by blast
next
  fix a c1 c2
  assume a: "a \<in> A" and c1: "c1 \<in> C" and c2: "c2 \<in> C"
    and ac1: "injection_trans R1 R2 a c1"
    and ac2: "injection_trans R1 R2 a c2"
  from ac1 obtain b1 where ab1: "R1 a b1" and b1c1: "R2 b1 c1"
    unfolding injection_trans_def by blast
  from ac2 obtain b2 where ab2: "R1 a b2" and b2c2: "R2 b2 c2"
    unfolding injection_trans_def by blast
  from valid_injection_on_relationD[OF v1 ab1]
    valid_injection_on_relationD[OF v1 ab2]
  have b1: "b1 \<in> B" and b2: "b2 \<in> B" by blast+
  have "b1 = b2"
    by (rule valid_injection_on_functionalD[OF v1 a b1 b2 ab1 ab2])
  with valid_injection_on_functionalD[OF v2 b1 c1 c2 b1c1]
  show "c1 = c2" using b2c2 by simp
next
  fix a1 a2 c
  assume a1: "a1 \<in> A" and a2: "a2 \<in> A" and c: "c \<in> C"
    and a1c: "injection_trans R1 R2 a1 c"
    and a2c: "injection_trans R1 R2 a2 c"
  from a1c obtain b1 where a1b1: "R1 a1 b1" and b1c: "R2 b1 c"
    unfolding injection_trans_def by blast
  from a2c obtain b2 where a2b2: "R1 a2 b2" and b2c: "R2 b2 c"
    unfolding injection_trans_def by blast
  from valid_injection_on_relationD[OF v1 a1b1]
    valid_injection_on_relationD[OF v1 a2b2]
  have b1: "b1 \<in> B" and b2: "b2 \<in> B" by blast+
  have "b1 = b2"
    by (rule valid_injection_on_injectiveD[OF v2 b1 b2 c b1c b2c])
  with valid_injection_on_injectiveD[OF v1 a1 a2 b1 a1b1]
  show "a1 = a2" using a2b2 by simp
qed

definition bijection_sym :: "('a,'b) bijection \<Rightarrow> ('b,'a) bijection" where
  "bijection_sym R b a \<longleftrightarrow> R a b"

lemma bijection_sym_valid:
  "valid_bijection R \<Longrightarrow> valid_bijection (bijection_sym R)"
  unfolding valid_bijection_def image_defined_def partial_functional_def
    injective_def surjective_def bijection_sym_def by auto

definition bijection_refl :: "('a,'a) bijection" where
  "bijection_refl = (=)"

lemma bijection_refl_valid: "valid_bijection (bijection_refl :: ('a,'a) bijection)"
  unfolding valid_bijection_def image_defined_def partial_functional_def
    injective_def surjective_def bijection_refl_def by auto

definition sum_injection ::
  "('a,'b) injection \<Rightarrow> ('c,'d) injection \<Rightarrow> ('a+'c,'b+'d) injection" where
  "sum_injection R1 R2 x y \<longleftrightarrow>
    (case (x,y) of (Inl a, Inl b) \<Rightarrow> R1 a b
      | (Inr c, Inr d) \<Rightarrow> R2 c d | _ \<Rightarrow> False)"

lemma sum_injection_valid:
  "valid_injection R1 \<Longrightarrow> valid_injection R2 \<Longrightarrow>
    valid_injection (sum_injection R1 R2)"
proof -
  assume v1: "valid_injection R1" and v2: "valid_injection R2"
  have im1: "image_defined R1" and pf1: "partial_functional R1" and inj1: "injective R1"
    using v1 unfolding valid_injection_def by auto
  have im2: "image_defined R2" and pf2: "partial_functional R2" and inj2: "injective R2"
    using v2 unfolding valid_injection_def by auto
  show "valid_injection (sum_injection R1 R2)"
    unfolding valid_injection_def
  proof (intro conjI)
    show "image_defined (sum_injection R1 R2)"
      unfolding image_defined_def
    proof
      fix a
      show "\<exists>b. sum_injection R1 R2 a b"
      proof (cases a)
        case (Inl x)
        from im1 obtain y where "R1 x y" unfolding image_defined_def by auto
        show ?thesis
          apply (rule exI[where x="Inl y"])
          using \<open>R1 x y\<close>
          unfolding Inl sum_injection_def by simp
      next
        case (Inr x)
        from im2 obtain y where "R2 x y" unfolding image_defined_def by auto
        show ?thesis
          apply (rule exI[where x="Inr y"])
          using \<open>R2 x y\<close>
          unfolding Inr sum_injection_def by simp
      qed
    qed
    show "partial_functional (sum_injection R1 R2)"
      unfolding partial_functional_def
    proof (intro allI impI)
      fix a b1 b2
      assume h1: "sum_injection R1 R2 a b1" and h2: "sum_injection R1 R2 a b2"
      from h1 h2 pf1 pf2 show "b1 = b2"
        unfolding sum_injection_def partial_functional_def
        by (cases a; cases b1; cases b2; auto split: prod.splits)
    qed
    show "injective (sum_injection R1 R2)"
      unfolding injective_def
    proof (intro allI impI)
      fix a1 a2 b
      assume h1: "sum_injection R1 R2 a1 b" and h2: "sum_injection R1 R2 a2 b"
      from h1 h2 inj1 inj2 show "a1 = a2"
        unfolding sum_injection_def injective_def
        by (cases a1; cases a2; cases b; auto split: prod.splits)
    qed
  qed
qed

definition prod_injection ::
  "('a,'b) injection \<Rightarrow> ('c,'d) injection \<Rightarrow> ('a\<times>'c,'b\<times>'d) injection" where
  "prod_injection R1 R2 x y \<longleftrightarrow> R1 (fst x) (fst y) \<and> R2 (snd x) (snd y)"

lemma prod_injection_valid:
  "valid_injection R1 \<Longrightarrow> valid_injection R2 \<Longrightarrow>
    valid_injection (prod_injection R1 R2)"
proof -
  assume v1: "valid_injection R1" and v2: "valid_injection R2"
  have im1: "image_defined R1" and pf1: "partial_functional R1" and inj1: "injective R1"
    using v1 unfolding valid_injection_def by auto
  have im2: "image_defined R2" and pf2: "partial_functional R2" and inj2: "injective R2"
    using v2 unfolding valid_injection_def by auto
  show "valid_injection (prod_injection R1 R2)"
    unfolding valid_injection_def
  proof (intro conjI)
    show "image_defined (prod_injection R1 R2)"
      unfolding image_defined_def
    proof
      fix a :: "'a \<times> 'c"
      from im1 obtain b where hb: "R1 (fst a) b" unfolding image_defined_def by auto
      from im2 obtain d where hd: "R2 (snd a) d" unfolding image_defined_def by auto
      show "\<exists>y. prod_injection R1 R2 a y"
        apply (rule exI[where x="(b,d)"])
        using hb hd unfolding prod_injection_def by simp
    qed
    show "partial_functional (prod_injection R1 R2)"
      unfolding partial_functional_def
    proof (intro allI impI)
      fix a :: "'a \<times> 'c" and b1 b2 :: "'b \<times> 'd"
      assume h1: "prod_injection R1 R2 a b1" and h2: "prod_injection R1 R2 a b2"
      have e1: "fst b1 = fst b2"
        using pf1 h1 h2 unfolding partial_functional_def prod_injection_def by auto
      have e2: "snd b1 = snd b2"
        using pf2 h1 h2 unfolding partial_functional_def prod_injection_def by auto
      show "b1 = b2" using e1 e2 by (cases b1; cases b2) auto
    qed
    show "injective (prod_injection R1 R2)"
      unfolding injective_def
    proof (intro allI impI)
      fix a1 a2 :: "'a \<times> 'c" and b :: "'b \<times> 'd"
      assume h1: "prod_injection R1 R2 a1 b" and h2: "prod_injection R1 R2 a2 b"
      have e1: "fst a1 = fst a2"
        using inj1 h1 h2 unfolding injective_def prod_injection_def by auto
      have e2: "snd a1 = snd a2"
        using inj2 h1 h2 unfolding injective_def prod_injection_def by auto
      show "a1 = a2" using e1 e2 by (cases a1; cases a2) auto
    qed
  qed
qed

definition sigT_injection ::
  "'i soft_type \<Rightarrow> ('i, 'a) type_family \<Rightarrow> 'b soft_type \<Rightarrow>
    ('i \<Rightarrow> ('a,'b) injection) \<Rightarrow> ('i \<times> 'a, 'i \<times> 'b) injection" where
  "sigT_injection I A B R x y \<longleftrightarrow>
    x \<in> soft_Sigma I A \<and>
    y \<in> soft_Sigma I (\<lambda>_. B) \<and>
    fst x = fst y \<and> R (fst x) (snd x) (snd y)"

text \<open>
  The guards above are the HOL representation of the source and target types
  of Rocq's dependent pair.  In particular, an empty fiber contributes no
  source element and does not require an arbitrary HOL inhabitant.
\<close>

lemma sigT_injection_iff [simp]:
  "sigT_injection I A B R (i, a) (j, b) \<longleftrightarrow>
    i \<in> I \<and> a \<in> A i \<and> j \<in> I \<and> b \<in> B \<and> i = j \<and> R i a b"
  unfolding sigT_injection_def by simp

lemma sigT_injection_valid:
  fixes R :: "'i \<Rightarrow> ('a,'b) injection"
  assumes valid: "\<And>i. i \<in> I \<Longrightarrow> valid_injection_on (A i) B (R i)"
  shows "valid_injection_on
    (soft_Sigma I A) (soft_Sigma I (\<lambda>_. B)) (sigT_injection I A B R)"
proof (rule valid_injection_onI)
  fix x y
  assume "sigT_injection I A B R x y"
  then show "x \<in> soft_Sigma I A \<and> y \<in> soft_Sigma I (\<lambda>_. B)"
    unfolding sigT_injection_def by blast
next
  fix x
  assume x: "x \<in> soft_Sigma I A"
  obtain i a where xp: "x = (i, a)" by (cases x)
  from x have i: "i \<in> I" and a: "a \<in> A i" unfolding xp by simp_all
  from valid_injection_on_imageD[OF valid[OF i] a]
  obtain b where b: "b \<in> B" and rab: "R i a b" by blast
  show "\<exists>y \<in> soft_Sigma I (\<lambda>_. B). sigT_injection I A B R x y"
    apply (rule bexI[where x="(i, b)"])
     using i a b rab unfolding xp sigT_injection_def apply simp
    using i b by simp
next
  fix x y1 y2
  assume x: "x \<in> soft_Sigma I A"
    and y1: "y1 \<in> soft_Sigma I (\<lambda>_. B)"
    and y2: "y2 \<in> soft_Sigma I (\<lambda>_. B)"
    and xy1: "sigT_injection I A B R x y1"
    and xy2: "sigT_injection I A B R x y2"
  obtain i a where xp: "x = (i, a)" by (cases x)
  obtain j1 b1 where y1p: "y1 = (j1, b1)" by (cases y1)
  obtain j2 b2 where y2p: "y2 = (j2, b2)" by (cases y2)
  from xy1 xy2 have eq: "i = j1" "i = j2"
    and rel: "R i a b1" "R i a b2"
    unfolding xp y1p y2p sigT_injection_def by auto
  from x y1 y2 have members: "i \<in> I" "a \<in> A i" "b1 \<in> B" "b2 \<in> B"
    unfolding xp y1p y2p using eq by auto
  have "b1 = b2"
    by (rule valid_injection_on_functionalD[OF valid[OF members(1)]
          members(2) members(3) members(4) rel(1) rel(2)])
  with eq show "y1 = y2" unfolding y1p y2p by simp
next
  fix x1 x2 y
  assume x1: "x1 \<in> soft_Sigma I A"
    and x2: "x2 \<in> soft_Sigma I A"
    and y: "y \<in> soft_Sigma I (\<lambda>_. B)"
    and x1y: "sigT_injection I A B R x1 y"
    and x2y: "sigT_injection I A B R x2 y"
  obtain i1 a1 where x1p: "x1 = (i1, a1)" by (cases x1)
  obtain i2 a2 where x2p: "x2 = (i2, a2)" by (cases x2)
  obtain j b where yp: "y = (j, b)" by (cases y)
  from x1y x2y have eq: "i1 = j" "i2 = j"
    and rel: "R i1 a1 b" "R i2 a2 b"
    unfolding x1p x2p yp sigT_injection_def by auto
  from x1 x2 y have members:
    "i1 \<in> I" "a1 \<in> A i1" "a2 \<in> A i1" "b \<in> B"
    unfolding x1p x2p yp using eq by auto
  have "a1 = a2"
    by (rule valid_injection_on_injectiveD[OF valid[OF members(1)]
          members(2) members(3) members(4) rel(1)])
       (use rel(2) eq in simp)
  with eq show "x1 = x2" unfolding x1p x2p by simp
qed

definition bijection_injection :: "('a,'b) bijection \<Rightarrow> ('a,'b) injection" where
  "bijection_injection R = R"

lemma bijection_injection_valid:
  "valid_bijection R \<Longrightarrow> valid_injection (bijection_injection R)"
  unfolding valid_bijection_def valid_injection_def bijection_injection_def by auto

definition nat2_nat_bijection :: "(nat + nat, nat) bijection" where
  "nat2_nat_bijection = FBuild_bijection sum_encode"

lemma nat2_nat_bijection_valid:
  "valid_bijection nat2_nat_bijection"
proof -
  have fi: "function_injective sum_encode"
    unfolding function_injective_def inj_def by (simp add: sum_encode_eq)
  have fs: "function_surjective sum_encode"
    unfolding function_surjective_def by (rule surj_sum_encode)
  show ?thesis
    unfolding nat2_nat_bijection_def by (rule FBuild_bijection_valid[OF fi fs])
qed

definition triangular_sum :: "nat \<Rightarrow> nat" where
  "triangular_sum = triangle"

lemma triangular_sum_simps:
  "triangular_sum 0 = 0"
  "triangular_sum (Suc n) = Suc n + triangular_sum n"
  unfolding triangular_sum_def by simp_all

definition natnat_nat_bijection :: "(nat \<times> nat, nat) bijection" where
  "natnat_nat_bijection = FBuild_bijection prod_encode"

lemma natnat_nat_bijection_relation:
  "natnat_nat_bijection p n \<longleftrightarrow>
    n = triangular_sum (fst p + snd p) + fst p"
proof (cases p)
  case (Pair a b)
  show ?thesis
    unfolding Pair natnat_nat_bijection_def FBuild_bijection_def
      prod_encode_def triangular_sum_def by (simp add: eq_commute)
qed

lemma natnat_nat_bijection_valid:
  "valid_bijection natnat_nat_bijection"
proof -
  have fi: "function_injective prod_encode"
    unfolding function_injective_def inj_def by (simp add: prod_encode_eq)
  have fs: "function_surjective prod_encode"
    unfolding function_surjective_def by (rule surj_prod_encode)
  show ?thesis
    unfolding natnat_nat_bijection_def by (rule FBuild_bijection_valid[OF fi fs])
qed

end
