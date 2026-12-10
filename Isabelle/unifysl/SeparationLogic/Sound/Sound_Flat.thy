theory Sound_Flat
  imports
    "../../PropositionalLogic/Semantics/PropositionalKripke"
    "../Semantics/FlatSemantics"
begin

text \<open>
  Rocq: Rocq/unifysl/SeparationLogic/Sound/Sound_Flat.v
  Rocq SHA-256: 4A4DBF7E708582E3AF59EBC6E4786B01332CBC8EC08FB8C334AA98237D1E5669
  Lean: Lean/unifysl/Unifysl/SeparationLogic/Sound/Sound_Flat.lean
  Lean SHA-256: B2BC8910736B78960413D0F7994A4A8E4FC19BB70F83984FE6A48296C997E503

  Rocq's world carrier is a dependent type.  In the Isabelle encoding all
  relations and separation operations used here are restricted to
  @{term "Kworlds M"}; raw values outside that carrier are unobservable.
  No closure, determinism, or unique-unit axiom is added.
\<close>

context Base.Semantics
begin

context
  fixes impp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and sepcon :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and wand :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and emp :: 'e
    and join :: "'w \<Rightarrow> 'w \<Rightarrow> 'w \<Rightarrow> bool"
    and unit_pred :: "'w \<Rightarrow> bool"
    and Kworlds :: "('k, 'w) type_family"
    and build_model :: "'k \<Rightarrow> 'w \<Rightarrow> 'm"
    and M :: 'k
    and R :: "'w \<Rightarrow> 'w \<Rightarrow> bool"
  assumes K: "KripkeMinimumSemantics impp Kworlds build_model denotation R M"
begin
notation impp (infixr "\<longrightarrow>\<^sub>p" 55)
notation sepcon (infixl "\<star>\<^sub>p" 65)
notation wand (infixr "-\<star>\<^sub>p" 55)


lemma sound_sepcon_comm:
  assumes S: "SepconSemantics sepcon join Kworlds build_model M denotation"
    and A: "SeparationAlgebra_on (Kworlds M) join"
    and refl: "reflp_on (Kworlds M) R"
    and mw: "m \<in> Kworlds M"
  shows "(build_model M m) |= ((x \<star>\<^sub>p y) \<longrightarrow>\<^sub>p (y \<star>\<^sub>p x))"
proof -
  interpret K: KripkeMinimumSemantics impp Kworlds build_model denotation R M
    by fact
  interpret A: SeparationAlgebra_on "Kworlds M" join by fact
  show ?thesis
  proof (rule iffD2[OF K.sat_impp[OF mw]])
    show "\<forall>n. R m n \<longrightarrow> n \<in> Kworlds M \<longrightarrow>
      ((build_model M n) |= (x \<star>\<^sub>p y)) \<longrightarrow>
      ((build_model M n) |= (y \<star>\<^sub>p x))"
    proof (intro allI impI)
    fix n
    assume rn: "R m n" and nw: "n \<in> Kworlds M"
      and hxy: "(build_model M n) |= (x \<star>\<^sub>p y)"
    obtain m1 m2 where j: "join_on (Kworlds M) join m1 m2 n"
      and hx: "(build_model M m1) |= x"
      and hy: "(build_model M m2) |= y"
      using iffD1[OF sat_sepcon[OF S nw] hxy] by blast
    have m1w: "m1 \<in> Kworlds M" and m2w: "m2 \<in> Kworlds M"
      using j by simp_all
    show "(build_model M n) |= (y \<star>\<^sub>p x)"
      using iffD2[OF sat_sepcon[OF S nw]] A.join_comm[OF j] m1w m2w hx hy
      by blast
    qed
  qed
qed

lemma sound_provable_sepcon_assoc1:
  assumes S: "SepconSemantics sepcon join Kworlds build_model M denotation"
    and A: "SeparationAlgebra_on (Kworlds M) join"
    and refl: "reflp_on (Kworlds M) R"
    and mw: "m \<in> Kworlds M"
  shows "(build_model M m) |= ((x \<star>\<^sub>p (y \<star>\<^sub>p z)) \<longrightarrow>\<^sub>p ((x \<star>\<^sub>p y) \<star>\<^sub>p z))"
proof -
  interpret K: KripkeMinimumSemantics impp Kworlds build_model denotation R M
    by fact
  interpret A: SeparationAlgebra_on "Kworlds M" join by fact
  show ?thesis
  proof (rule iffD2[OF K.sat_impp[OF mw]])
    show "\<forall>n. R m n \<longrightarrow> n \<in> Kworlds M \<longrightarrow>
      ((build_model M n) |= (x \<star>\<^sub>p (y \<star>\<^sub>p z))) \<longrightarrow>
      ((build_model M n) |= ((x \<star>\<^sub>p y) \<star>\<^sub>p z))"
    proof (intro allI impI)
    fix n
    assume rn: "R m n" and nw: "n \<in> Kworlds M"
      and hxyz: "(build_model M n) |= (x \<star>\<^sub>p (y \<star>\<^sub>p z))"
    obtain mx myz where j1: "join_on (Kworlds M) join mx myz n"
      and hx: "(build_model M mx) |= x"
      and hyz: "(build_model M myz) |= (y \<star>\<^sub>p z)"
      using iffD1[OF sat_sepcon[OF S nw] hxyz] by blast
    have mxw: "mx \<in> Kworlds M" and myzw: "myz \<in> Kworlds M"
      using j1 by simp_all
    obtain my mz where j2: "join_on (Kworlds M) join my mz myz"
      and hy: "(build_model M my) |= y"
      and hz: "(build_model M mz) |= z"
      using iffD1[OF sat_sepcon[OF S myzw] hyz] by blast
    have myw: "my \<in> Kworlds M" and mzw: "mz \<in> Kworlds M"
      using j2 by simp_all
    obtain mxy where jyx: "join_on (Kworlds M) join my mx mxy"
      and jzxy: "join_on (Kworlds M) join mz mxy n"
      using A.join_assoc[OF A.join_comm[OF j2] A.join_comm[OF j1]] by blast
    have jxy: "join_on (Kworlds M) join mx my mxy"
      by (rule A.join_comm[OF jyx])
    have jxyz: "join_on (Kworlds M) join mxy mz n"
      by (rule A.join_comm[OF jzxy])
    have mxyw: "mxy \<in> Kworlds M" using jyx by simp
    have hxy: "(build_model M mxy) |= (x \<star>\<^sub>p y)"
      using iffD2[OF sat_sepcon[OF S mxyw]] jxy mxw myw hx hy by blast
    show "(build_model M n) |= ((x \<star>\<^sub>p y) \<star>\<^sub>p z)"
      using iffD2[OF sat_sepcon[OF S nw]] jxyz mxyw mzw hxy hz by blast
    qed
  qed
qed

lemma sound_provables_wand_sepcon_adjoint:
  assumes S: "SepconSemantics sepcon join Kworlds build_model M denotation"
    and W: "WandSemantics wand join Kworlds build_model M denotation"
    and refl: "reflp_on (Kworlds M) R"
  shows "(\<forall>m\<in>Kworlds M. ((build_model M m) |= ((x \<star>\<^sub>p y) \<longrightarrow>\<^sub>p z))) \<longleftrightarrow>
    (\<forall>m\<in>Kworlds M. ((build_model M m) |= (x \<longrightarrow>\<^sub>p (y -\<star>\<^sub>p z))))"
proof
  interpret K: KripkeMinimumSemantics impp Kworlds build_model denotation R M
    by fact
  assume H: "\<forall>m\<in>Kworlds M. ((build_model M m) |= ((x \<star>\<^sub>p y) \<longrightarrow>\<^sub>p z))"
  show "\<forall>m\<in>Kworlds M. ((build_model M m) |= (x \<longrightarrow>\<^sub>p (y -\<star>\<^sub>p z)))"
  proof (intro ballI)
    fix m assume mw: "m \<in> Kworlds M"
    show "(build_model M m) |= (x \<longrightarrow>\<^sub>p (y -\<star>\<^sub>p z))"
    proof (rule iffD2[OF K.sat_impp[OF mw]])
      show "\<forall>n. R m n \<longrightarrow> n \<in> Kworlds M \<longrightarrow>
        ((build_model M n) |= x) \<longrightarrow>
        ((build_model M n) |= (y -\<star>\<^sub>p z))"
      proof (intro allI impI)
      fix n
      assume rmn: "R m n" and nw: "n \<in> Kworlds M"
        and hx: "(build_model M n) |= x"
      show "(build_model M n) |= (y -\<star>\<^sub>p z)"
      proof (rule iffD2[OF sat_wand[OF W nw]])
        show "\<forall>m1 m2. join_on (Kworlds M) join n m1 m2 \<longrightarrow>
          ((build_model M m1) |= y) \<longrightarrow>
          ((build_model M m2) |= z)"
        proof (intro allI impI)
        fix m1 m2
        assume j: "join_on (Kworlds M) join n m1 m2"
          and hy: "(build_model M m1) |= y"
        have m1w: "m1 \<in> Kworlds M" and m2w: "m2 \<in> Kworlds M"
          using j by auto
        have hsep: "(build_model M m2) |= (x \<star>\<^sub>p y)"
          by (rule iffD2[OF sat_sepcon[OF S m2w]]; use j hx hy in blast)
        have hz: "(build_model M m2) |= z"
          using iffD1[OF K.sat_impp[OF m2w] H[rule_format, OF m2w]]
            refl m2w hsep unfolding reflp_on_def by blast
        show "(build_model M m2) |= z" by (rule hz)
        qed
      qed
      qed
    qed
  qed
next
  interpret K: KripkeMinimumSemantics impp Kworlds build_model denotation R M
    by fact
  assume H: "\<forall>m\<in>Kworlds M. ((build_model M m) |= (x \<longrightarrow>\<^sub>p (y -\<star>\<^sub>p z)))"
  show "\<forall>m\<in>Kworlds M. ((build_model M m) |= ((x \<star>\<^sub>p y) \<longrightarrow>\<^sub>p z))"
  proof (intro ballI)
    fix m assume mw: "m \<in> Kworlds M"
    show "(build_model M m) |= ((x \<star>\<^sub>p y) \<longrightarrow>\<^sub>p z)"
    proof (rule iffD2[OF K.sat_impp[OF mw]])
      show "\<forall>n. R m n \<longrightarrow> n \<in> Kworlds M \<longrightarrow>
        ((build_model M n) |= (x \<star>\<^sub>p y)) \<longrightarrow>
        ((build_model M n) |= z)"
      proof (intro allI impI)
      fix n
      assume rmn: "R m n" and nw: "n \<in> Kworlds M"
        and hxy: "(build_model M n) |= (x \<star>\<^sub>p y)"
      obtain m1 m2 where j: "join_on (Kworlds M) join m1 m2 n"
        and hx: "(build_model M m1) |= x"
        and hy: "(build_model M m2) |= y"
        using iffD1[OF sat_sepcon[OF S nw] hxy] by blast
      have m1w: "m1 \<in> Kworlds M" and m2w: "m2 \<in> Kworlds M"
        using j by simp_all
      have hw: "(build_model M m1) |= (y -\<star>\<^sub>p z)"
        using iffD1[OF K.sat_impp[OF m1w] H[rule_format, OF m1w]]
          refl m1w hx unfolding reflp_on_def by blast
      show "(build_model M n) |= z"
        using iffD1[OF sat_wand[OF W m1w] hw] j m2w hy by blast
      qed
    qed
  qed
qed

lemma sound_provable_sepcon_mono:
  assumes S: "SepconSemantics sepcon join Kworlds build_model M denotation"
    and refl: "reflp_on (Kworlds M) R"
    and Hx: "\<And>m. m \<in> Kworlds M \<Longrightarrow>
      ((build_model M m) |= (x1 \<longrightarrow>\<^sub>p x2))"
    and Hy: "\<And>m. m \<in> Kworlds M \<Longrightarrow>
      ((build_model M m) |= (y1 \<longrightarrow>\<^sub>p y2))"
    and mw: "m \<in> Kworlds M"
  shows "(build_model M m) |= ((x1 \<star>\<^sub>p y1) \<longrightarrow>\<^sub>p (x2 \<star>\<^sub>p y2))"
proof -
  interpret K: KripkeMinimumSemantics impp Kworlds build_model denotation R M
    by fact
  show ?thesis
  proof (rule iffD2[OF K.sat_impp[OF mw]])
    show "\<forall>n. R m n \<longrightarrow> n \<in> Kworlds M \<longrightarrow>
      ((build_model M n) |= (x1 \<star>\<^sub>p y1)) \<longrightarrow>
      ((build_model M n) |= (x2 \<star>\<^sub>p y2))"
    proof (intro allI impI)
    fix n
    assume rmn: "R m n" and nw: "n \<in> Kworlds M"
      and hsep: "(build_model M n) |= (x1 \<star>\<^sub>p y1)"
    obtain m1 m2 where j: "join_on (Kworlds M) join m1 m2 n"
      and hx1: "(build_model M m1) |= x1"
      and hy1: "(build_model M m2) |= y1"
      using iffD1[OF sat_sepcon[OF S nw] hsep] by blast
    have m1w: "m1 \<in> Kworlds M" and m2w: "m2 \<in> Kworlds M"
      using j by simp_all
    have hx2: "(build_model M m1) |= x2"
      using iffD1[OF K.sat_impp[OF m1w] Hx[OF m1w]] refl m1w hx1
      unfolding reflp_on_def by blast
    have hy2: "(build_model M m2) |= y2"
      using iffD1[OF K.sat_impp[OF m2w] Hy[OF m2w]] refl m2w hy1
      unfolding reflp_on_def by blast
    show "(build_model M n) |= (x2 \<star>\<^sub>p y2)"
      using iffD2[OF sat_sepcon[OF S nw]] j m1w m2w hx2 hy2 by blast
    qed
  qed
qed

lemma sound_provable_sepcon_elim1:
  assumes I: "KripkeIntuitionisticSemantics Kworlds build_model denotation R M"
    and S: "SepconSemantics sepcon join Kworlds build_model M denotation"
    and A: "SeparationAlgebra_on (Kworlds M) join"
    and Inc: "IncreasingSeparationAlgebra_on (Kworlds M) R join"
    and mw: "m \<in> Kworlds M"
  shows "(build_model M m) |= ((x \<star>\<^sub>p y) \<longrightarrow>\<^sub>p x)"
proof -
  interpret K: KripkeMinimumSemantics impp Kworlds build_model denotation R M
    by fact
  interpret I: KripkeIntuitionisticSemantics Kworlds build_model denotation R M
    by fact
  interpret A: SeparationAlgebra_on "Kworlds M" join by fact
  interpret Inc: IncreasingSeparationAlgebra_on "Kworlds M" R join by fact
  show ?thesis
  proof (rule iffD2[OF K.sat_impp[OF mw]])
    show "\<forall>n. R m n \<longrightarrow> n \<in> Kworlds M \<longrightarrow>
      ((build_model M n) |= (x \<star>\<^sub>p y)) \<longrightarrow>
      ((build_model M n) |= x)"
    proof (intro allI impI)
    fix n
    assume rmn: "R m n" and nw: "n \<in> Kworlds M"
      and hsep: "(build_model M n) |= (x \<star>\<^sub>p y)"
    obtain m1 m2 where j: "join_on (Kworlds M) join m1 m2 n"
      and hx: "(build_model M m1) |= x"
      using iffD1[OF sat_sepcon[OF S nw] hsep] by blast
    have m1w: "m1 \<in> Kworlds M" and m2w: "m2 \<in> Kworlds M"
      using j by simp_all
    have m1n_on: "rel_on (Kworlds M) R m1 n"
      using Inc.all_increasing[of m2] A.join_comm[OF j]
      unfolding OrderedSA_Operations.increasing_def by blast
    have m1n: "R m1 n" using m1n_on by simp
    show "(build_model M n) |= x"
      using I.sat_mono[OF m1n hx m1w nw] .
    qed
  qed
qed

lemma sound_provable_sepcon_emp_derives:
  assumes I: "KripkeIntuitionisticSemantics Kworlds build_model denotation R M"
    and S: "SepconSemantics sepcon join Kworlds build_model M denotation"
    and E: "EmpSemantics emp unit_pred Kworlds build_model M denotation"
    and U: "UnitJoinOrderRelation_on (Kworlds M) R unit_pred join"
    and mw: "m \<in> Kworlds M"
  shows "(build_model M m) |= ((x \<star>\<^sub>p emp) \<longrightarrow>\<^sub>p x)"
proof -
  interpret K: KripkeMinimumSemantics impp Kworlds build_model denotation R M
    by fact
  interpret I: KripkeIntuitionisticSemantics Kworlds build_model denotation R M
    by fact
  interpret U: UnitJoinOrderRelation_on "Kworlds M" R unit_pred join by fact
  show ?thesis
  proof (rule iffD2[OF K.sat_impp[OF mw]])
    show "\<forall>n. R m n \<longrightarrow> n \<in> Kworlds M \<longrightarrow>
      ((build_model M n) |= (x \<star>\<^sub>p emp)) \<longrightarrow>
      ((build_model M n) |= x)"
    proof (intro allI impI)
    fix n
    assume rmn: "R m n" and nw: "n \<in> Kworlds M"
      and hsep: "(build_model M n) |= (x \<star>\<^sub>p emp)"
    obtain m1 m2 where j: "join_on (Kworlds M) join m1 m2 n"
      and hx: "(build_model M m1) |= x"
      and he: "(build_model M m2) |= emp"
      using iffD1[OF sat_sepcon[OF S nw] hsep] by blast
    have m1w: "m1 \<in> Kworlds M" and m2w: "m2 \<in> Kworlds M"
      using j by simp_all
    have u2: "unit_pred m2" using iffD1[OF sat_emp[OF E m2w] he] .
    have u2_on: "unit_on (Kworlds M) unit_pred m2" using m2w u2 by simp
    have m1n_on: "rel_on (Kworlds M) R m1 n"
      by (rule U.unit_join_order_min_2[OF u2_on j])
    have m1n: "R m1 n" using m1n_on by simp
    show "(build_model M n) |= x"
      using I.sat_mono[OF m1n hx m1w nw] .
    qed
  qed
qed

lemma sound_provable_derives_sepcon_emp:
  assumes I: "KripkeIntuitionisticSemantics Kworlds build_model denotation R M"
    and S: "SepconSemantics sepcon join Kworlds build_model M denotation"
    and E: "EmpSemantics emp unit_pred Kworlds build_model M denotation"
    and U: "UnitJoinOrderRelation_on (Kworlds M) R unit_pred join"
    and mw: "m \<in> Kworlds M"
  shows "(build_model M m) |= (x \<longrightarrow>\<^sub>p (x \<star>\<^sub>p emp))"
proof -
  interpret K: KripkeMinimumSemantics impp Kworlds build_model denotation R M
    by fact
  interpret I: KripkeIntuitionisticSemantics Kworlds build_model denotation R M
    by fact
  interpret U: UnitJoinOrderRelation_on "Kworlds M" R unit_pred join by fact
  show ?thesis
  proof (rule iffD2[OF K.sat_impp[OF mw]])
    show "\<forall>n. R m n \<longrightarrow> n \<in> Kworlds M \<longrightarrow>
      ((build_model M n) |= x) \<longrightarrow>
      ((build_model M n) |= (x \<star>\<^sub>p emp))"
    proof (intro allI impI)
    fix n
    assume rmn: "R m n" and nw: "n \<in> Kworlds M"
      and hx: "(build_model M n) |= x"
    obtain m1 m2 where j: "join_on (Kworlds M) join m1 m2 n"
      and nm1_on: "rel_on (Kworlds M) R n m1"
      and u2_on: "unit_on (Kworlds M) unit_pred m2"
      using U.unit_join_order_min_1[OF nw] by blast
    have nm1: "R n m1" and m1w: "m1 \<in> Kworlds M"
      and m2w: "m2 \<in> Kworlds M" and u2: "unit_pred m2"
      using nm1_on u2_on by auto
    have hx1: "(build_model M m1) |= x"
      by (rule I.sat_mono[OF nm1 hx nw m1w])
    have he: "(build_model M m2) |= emp"
      by (rule iffD2[OF sat_emp[OF E m2w]], rule u2)
    show "(build_model M n) |= (x \<star>\<^sub>p emp)"
      using iffD2[OF sat_sepcon[OF S nw]] j m1w m2w hx1 he by blast
    qed
  qed
qed

lemma sound_provable_sepcon_andp_emp_derives:
  fixes andp (infixl "&&" 65)
  assumes I: "KripkeIntuitionisticSemantics Kworlds build_model denotation R M"
    and S: "SepconSemantics sepcon join Kworlds build_model M denotation"
    and E: "EmpSemantics emp unit_pred Kworlds build_model M denotation"
    and And: "KripkeAndSemantics andp Kworlds build_model M denotation"
    and IS: "IncreasingSplitSmallerSeparationAlgebra_on
      (Kworlds M) R unit_pred join"
    and mw: "m \<in> Kworlds M"
  shows "(build_model M m) |= (((x \<star>\<^sub>p y) && emp) \<longrightarrow>\<^sub>p x)"
proof -
  interpret K: KripkeMinimumSemantics impp Kworlds build_model denotation R M
    by fact
  interpret I: KripkeIntuitionisticSemantics Kworlds build_model denotation R M
    by fact
  interpret IS: IncreasingSplitSmallerSeparationAlgebra_on
    "Kworlds M" R unit_pred join by fact
  show ?thesis
  proof (rule iffD2[OF K.sat_impp[OF mw]])
    show "\<forall>n. R m n \<longrightarrow> n \<in> Kworlds M \<longrightarrow>
      ((build_model M n) |= ((x \<star>\<^sub>p y) && emp)) \<longrightarrow>
      ((build_model M n) |= x)"
    proof (intro allI impI)
    fix n
    assume rmn: "R m n" and nw: "n \<in> Kworlds M"
      and h: "(build_model M n) |= ((x \<star>\<^sub>p y) && emp)"
    have hpair: "((build_model M n) |= (x \<star>\<^sub>p y)) \<and>
        ((build_model M n) |= emp)"
      using iffD1[OF KripkeAndSemantics.sat_andp[OF And nw] h] .
    obtain n1 n2 where j: "join_on (Kworlds M) join n1 n2 n"
      and hx: "(build_model M n1) |= x"
      using iffD1[OF sat_sepcon[OF S nw] conjunct1[OF hpair]] by blast
    have n1w: "n1 \<in> Kworlds M" and n2w: "n2 \<in> Kworlds M"
      using j by simp_all
    have un: "unit_pred n" using iffD1[OF sat_emp[OF E nw] conjunct2[OF hpair]] .
    have un_on: "unit_on (Kworlds M) unit_pred n" using nw un by simp
    have n1n_on: "rel_on (Kworlds M) R n1 n"
      by (rule IS.incr_split_smaller[OF un_on j])
    have n1n: "R n1 n" using n1n_on by simp
    show "(build_model M n) |= x"
      using I.sat_mono[OF n1n hx n1w nw] .
    qed
  qed
qed

lemma sound_provable_emp_dup:
  fixes andp (infixl "&&" 65)
  assumes S: "SepconSemantics sepcon join Kworlds build_model M denotation"
    and E: "EmpSemantics emp unit_pred Kworlds build_model M denotation"
    and And: "KripkeAndSemantics andp Kworlds build_model M denotation"
    and IJ: "IncreasingJoinSelfSeparationAlgebra_on (Kworlds M) unit_pred join"
    and mw: "m \<in> Kworlds M"
  shows "(build_model M m) |= ((x && emp) \<longrightarrow>\<^sub>p (x \<star>\<^sub>p x))"
proof -
  interpret K: KripkeMinimumSemantics impp Kworlds build_model denotation R M
    by fact
  interpret IJ: IncreasingJoinSelfSeparationAlgebra_on
    "Kworlds M" unit_pred join by fact
  show ?thesis
  proof (rule iffD2[OF K.sat_impp[OF mw]])
    show "\<forall>n. R m n \<longrightarrow> n \<in> Kworlds M \<longrightarrow>
      ((build_model M n) |= (x && emp)) \<longrightarrow>
      ((build_model M n) |= (x \<star>\<^sub>p x))"
    proof (intro allI impI)
    fix n
    assume rmn: "R m n" and nw: "n \<in> Kworlds M"
      and h: "(build_model M n) |= (x && emp)"
    have hpair: "((build_model M n) |= x) \<and>
        ((build_model M n) |= emp)"
      using iffD1[OF KripkeAndSemantics.sat_andp[OF And nw] h] .
    have un: "unit_pred n" using iffD1[OF sat_emp[OF E nw] conjunct2[OF hpair]] .
    have un_on: "unit_on (Kworlds M) unit_pred n" using nw un by simp
    show "(build_model M n) |= (x \<star>\<^sub>p x)"
      using iffD2[OF sat_sepcon[OF S nw]] IJ.incr_join_self[OF un_on]
        conjunct1[OF hpair] by blast
    qed
  qed
qed

end

end

end
