theory FunAssertion
  imports SimpleC_SL.Assertion CoreCTypes MonadLib.MonadErrHoare
begin

locale SL

setup \<open>Sign.add_path "SL"\<close>

type_synonym ParamSig = "SimpleCtype list"
type_synonym FuncSig = "ParamSig \<times> SimpleCtype"

datatype (plugins del: "quickcheck") RetType = VoidResult | IntResult int
type_synonym ParamTuple = "int list"
type_synonym FunSem = "ParamTuple \<Rightarrow> (mem, RetType) program"

fun RetType_wf :: "SimpleCtype \<Rightarrow> RetType \<Rightarrow> bool" where
  "RetType_wf (CT_basic CT_void) VoidResult = True"
| "RetType_wf (CT_basic CT_void) (IntResult _) = False"
| "RetType_wf _ VoidResult = False"
| "RetType_wf _ (IntResult _) = True"

definition ParamTuple_wf :: "ParamSig \<Rightarrow> ParamTuple \<Rightarrow> bool" where
  "ParamTuple_wf ts xs \<longleftrightarrow> length xs = length ts"

definition normalize_FunSem :: "FuncSig \<Rightarrow> FunSem \<Rightarrow> FunSem" where
  "normalize_FunSem s F = (\<lambda>xs.
    \<lparr>MonadErr.M.nrm = (\<lambda>m r m'. ParamTuple_wf (fst s) xs \<and>
       RetType_wf (snd s) r \<and> MonadErr.M.nrm (F xs) m r m'),
     MonadErr.M.err = (\<lambda>m. ParamTuple_wf (fst s) xs \<and> MonadErr.M.err (F xs) m)\<rparr>)"

definition FunSem_wf :: "FuncSig \<Rightarrow> FunSem \<Rightarrow> bool" where
  "FunSem_wf s F \<longleftrightarrow> normalize_FunSem s F = F"

typedef FunEnv = "{env :: FuncSig \<Rightarrow> int \<Rightarrow> FunSem option.
    \<forall>s p F. env s p = Some F \<longrightarrow> FunSem_wf s F}"
  by (rule exI[where x="\<lambda>_ _. None"]) simp

record state =
  st_mem :: mem
  st_chi :: FunEnv

type_synonym model = state
type_synonym expr = "model set"

setup \<open>Sign.parent_path\<close>

context SL
begin

abbreviation Build_state where "Build_state \<equiv> state.make"

lemma normalize_FunSem_idempotent:
  "normalize_FunSem s (normalize_FunSem s F) = normalize_FunSem s F"
  by (rule ext) (auto simp: normalize_FunSem_def)

lemma normalize_FunSem_wf: "FunSem_wf s (normalize_FunSem s F)"
  by (simp add: FunSem_wf_def normalize_FunSem_idempotent)

lemma normalize_FunSem_result_wf:
  "MonadErr.nrm (normalize_FunSem s F xs) m r m' \<Longrightarrow> RetType_wf (snd s) r"
  by (auto simp: normalize_FunSem_def)

definition empty_FunEnv :: FunEnv where
  "empty_FunEnv = Abs_FunEnv (\<lambda>_ _. None)"

definition lookup :: "FunEnv \<Rightarrow> FuncSig \<Rightarrow> int \<Rightarrow> FunSem option" where
  "lookup env = Rep_FunEnv env"

lemma lookup_wf: "lookup env s p = Some F \<Longrightarrow> FunSem_wf s F"
  using Rep_FunEnv[of env] unfolding lookup_def by blast

definition update_FunEnv :: "FunEnv \<Rightarrow> FuncSig \<Rightarrow> int \<Rightarrow> FunSem option \<Rightarrow> FunEnv" where
  "update_FunEnv env s p F = Abs_FunEnv
    ((Rep_FunEnv env)(s := (Rep_FunEnv env s)(p := map_option (normalize_FunSem s) F)))"

lemma update_FunEnv_valid:
  "(Rep_FunEnv env)(s := (Rep_FunEnv env s)(p := map_option (normalize_FunSem s) F))
    \<in> {env. \<forall>s p F. env s p = Some F \<longrightarrow> FunSem_wf s F}"
  using Rep_FunEnv[of env] normalize_FunSem_wf
  by (auto split: option.splits if_splits)

lemma lookup_update_same:
  "lookup (update_FunEnv env s p F) s p = map_option (normalize_FunSem s) F"
  unfolding update_FunEnv_def lookup_def
  by (simp only: Abs_FunEnv_inverse[OF update_FunEnv_valid] fun_upd_same)

lemma lookup_update_other:
  "(s',p') \<noteq> (s,p) \<Longrightarrow> lookup (update_FunEnv env s p F) s' p' = lookup env s' p'"
  unfolding update_FunEnv_def lookup_def
  by (simp add: Abs_FunEnv_inverse[OF update_FunEnv_valid])

lemma FunEnv_ext:
  "(\<And>s p. lookup env s p = lookup env' s p) \<Longrightarrow> env = env'"
  unfolding lookup_def by (metis Rep_FunEnv_inject ext)

lemma ParamTuple_empty: "ParamTuple_wf [] xs \<longleftrightarrow> xs = []"
  by (simp add: ParamTuple_wf_def)
lemma ParamTuple_singleton: "ParamTuple_wf [t] xs \<longleftrightarrow> (\<exists>x. xs = [x])"
  by (cases xs) (auto simp: ParamTuple_wf_def)
lemma ParamTuple_cons:
  "ParamTuple_wf (t # ts) xs \<longleftrightarrow> (\<exists>x ys. xs = x # ys \<and> ParamTuple_wf ts ys)"
  by (cases xs) (auto simp: ParamTuple_wf_def)

definition join :: "model \<Rightarrow> model \<Rightarrow> model \<Rightarrow> bool" where
  "join a b c \<longleftrightarrow> mem_join (st_mem a) (st_mem b) (st_mem c) \<and>
    st_chi c = st_chi a \<and> st_chi c = st_chi b"

definition is_unit :: "model \<Rightarrow> bool" where
  "is_unit st \<longleftrightarrow> mem_empty (st_mem st)"

sublocale names?: DerivedNamesSig join is_unit by unfold_locales

notation coq_prop ("\<lceil>_\<rceil>\<^sub>p" [0] 1000)
notation derivable1 (infix "|--" 70)
notation sepcon (infixl "\<star>\<^sub>p" 65)

theorem unit_join: "\<forall>n. \<exists>u. is_unit u \<and> join n u n"
proof
  fix n
  show "\<exists>u. is_unit u \<and> join n u n"
    by (rule exI[where x="\<lparr>st_mem=empty_mem,st_chi=st_chi n\<rparr>"])
       (simp add: is_unit_def join_def empty_mem_empty mem_join_emp2)
qed

theorem unit_spec:
  assumes "is_unit u" "join n u m"
  shows "n = m"
proof -
  have mem: "st_mem n = st_mem m"
    using assms unfolding is_unit_def join_def by (meson mem_join_unit_spec)
  have chi: "st_chi n = st_chi m" using assms by (simp add: join_def)
  show ?thesis by (rule state.equality) (use mem chi in auto)
qed

theorem join_comm: "join a b c \<Longrightarrow> join b a c"
  unfolding join_def using mem_join_comm by blast

theorem join_assoc:
  assumes "join a b ab" "join ab c abc"
  shows "\<exists>bc. join b c bc \<and> join a bc abc"
proof -
  obtain m where "mem_join (st_mem b) (st_mem c) m"
    "mem_join (st_mem a) m (st_mem abc)"
    using assms unfolding join_def by (metis mem_join_assoc2)
  then show ?thesis using assms unfolding join_def
    by (intro exI[where x="\<lparr>st_mem=m,st_chi=st_chi a\<rparr>"]) auto
qed

sublocale rules?: demo932 join is_unit
  by unfold_locales (use unit_join unit_spec join_comm join_assoc in blast)+

definition mstore :: "addr \<Rightarrow> int \<Rightarrow> expr" where
  "mstore p v = {st. \<exists>v'. Byte.eqm v v' \<and> st_mem st = single_byte_mem p v'}"

definition mstore_noninit :: "addr \<Rightarrow> expr" where
  "mstore_noninit p = {st. st_mem st = single_Noninit_mem p \<or>
    (\<exists>v. st_mem st = single_byte_mem p v)}"

theorem mstore_mstore_noninit: "st \<in> mstore p v \<Longrightarrow> st \<in> mstore_noninit p"
  by (auto simp: mstore_def mstore_noninit_def)

theorem mstore_eqm: "Byte.eqm v v' \<Longrightarrow> mstore p v |-- mstore p v'"
  unfolding mstore_def derivable1_def using Byte.eqm_sym Byte.eqm_trans by blast

theorem dup_mstore_noninit:
  "(mstore_noninit p \<star>\<^sub>p mstore_noninit p) |-- \<lceil>False\<rceil>\<^sub>p"
proof (unfold derivable1_def sepcon_def coq_prop_def, intro allI impI)
  fix st
  assume "st \<in> {st. \<exists>a b. join a b st \<and> a \<in> mstore_noninit p \<and> b \<in> mstore_noninit p}"
  then obtain a b where ab: "join a b st"
    and pa: "a \<in> mstore_noninit p" and pb: "b \<in> mstore_noninit p"
    by blast
  have ja: "mem_join (st_mem a) (st_mem b) (st_mem st)" using ab by (simp add: join_def)
  have na: "st_mem a p \<noteq> Noperm" using pa
    by (auto simp: mstore_noninit_def single_Noninit_mem_def single_byte_mem_def)
  have nb: "st_mem b p \<noteq> Noperm" using pb
    by (auto simp: mstore_noninit_def single_Noninit_mem_def single_byte_mem_def)
  show "st \<in> {st. False}" using mem_join_nonempty_conflict[OF ja na nb] by simp
qed

sublocale signature?: SeparationLogicSig join is_unit mstore mstore_noninit
  by unfold_locales
     (use mstore_mstore_noninit mstore_eqm dup_mstore_noninit
       in \<open>auto simp: derivable1_def sepcon_def coq_prop_def\<close>)

type_synonym Assertion = expr
type_synonym Spec = "FunSem \<Rightarrow> Assertion"

definition Spec_wf :: "FuncSig \<Rightarrow> Spec \<Rightarrow> bool" where
  "Spec_wf s S \<longleftrightarrow> (\<forall>F. \<not> FunSem_wf s F \<longrightarrow> S F = {})"

definition normalize_Spec :: "FuncSig \<Rightarrow> Spec \<Rightarrow> Spec" where
  "normalize_Spec s S F = (if FunSem_wf s F then S F else {})"

lemma normalize_Spec_wf: "Spec_wf s (normalize_Spec s S)"
  by (simp add: Spec_wf_def normalize_Spec_def)

lemma normalize_Spec_equality:
  "normalize_Spec s S = normalize_Spec s T \<longleftrightarrow>
    (\<forall>F. FunSem_wf s F \<longrightarrow> S F = T F)"
  by (auto simp: normalize_Spec_def fun_eq_iff)

definition HoareExpr_raw :: "Assertion \<Rightarrow> (mem,'r) program \<Rightarrow> ('r \<Rightarrow> Assertion) \<Rightarrow> Assertion" where
  "HoareExpr_raw P c Q = {st. Hoare
    (\<lambda>m. \<lparr>st_mem=m,st_chi=st_chi st\<rparr> \<in> P) c
    (\<lambda>r m. \<lparr>st_mem=m,st_chi=st_chi st\<rparr> \<in> Q r)}"

definition HoareExpr :: "Assertion \<Rightarrow> (mem,'r) program \<Rightarrow> ('r \<Rightarrow> Assertion) \<Rightarrow> Assertion" where
  "HoareExpr P c Q = {st. \<forall>frame. st \<in> HoareExpr_raw (P \<star>\<^sub>p frame) c (\<lambda>r. Q r \<star>\<^sub>p frame)}"

definition func_ptr_spec :: "FuncSig \<Rightarrow> int \<Rightarrow> Spec \<Rightarrow> Assertion" where
  "func_ptr_spec s f S = {st. f \<noteq> 0 \<and>
    (\<exists>F. lookup (st_chi st) s f = Some F \<and> st \<in> S F)}"

lemma func_ptr_spec_mono:
  "(\<And>F. FunSem_wf s F \<Longrightarrow> S1 F |-- S2 F) \<Longrightarrow> func_ptr_spec s f S1 |-- func_ptr_spec s f S2"
  using lookup_wf[where s=s] by (auto simp: func_ptr_spec_def derivable1_def; blast)

lemma func_ptr_spec_derivable1_Proper:
  "Proper ((=) \<Rightarrow>\<^sub>r ((\<lambda>S T. \<forall>F. FunSem_wf s F \<longrightarrow> S F |-- T F) \<Rightarrow>\<^sub>r derivable1)) (func_ptr_spec s)"
  by (auto simp: Proper_def respectful_def intro: func_ptr_spec_mono)

definition HoareFun :: "FuncSig \<Rightarrow> (ParamTuple \<Rightarrow> Assertion) \<Rightarrow>
    (ParamTuple \<Rightarrow> RetType \<Rightarrow> Assertion) \<Rightarrow> Spec" where
  "HoareFun s P Q F = {st. FunSem_wf s F \<and> (\<forall>xs. ParamTuple_wf (fst s) xs \<longrightarrow>
    st \<in> HoareExpr (P xs) (normalize_FunSem s F xs) (Q xs))}"

lemma HoareFun_Spec_wf: "Spec_wf s (HoareFun s P Q)"
  by (auto simp: Spec_wf_def HoareFun_def)

lemma HoareFun_on_valid_functions:
  "FunSem_wf s F \<Longrightarrow> HoareFun s P Q F =
    {st. \<forall>xs. ParamTuple_wf (fst s) xs \<longrightarrow> st \<in> HoareExpr (P xs) (F xs) (Q xs)}"
  by (simp add: HoareFun_def FunSem_wf_def)

definition corable :: "Assertion \<Rightarrow> bool" where
  "corable P \<longleftrightarrow> (\<forall>a b c. join a b c \<longrightarrow> (a \<in> P \<longleftrightarrow> c \<in> P))"

lemma HoareExpr_corable: "corable (HoareExpr P c Q)"
  by (auto simp: corable_def HoareExpr_def HoareExpr_raw_def join_def)

lemma HoareFun_corable: "corable (HoareFun s P Q F)"
  by (auto simp: corable_def HoareFun_def HoareExpr_def HoareExpr_raw_def join_def)

lemma func_ptr_spec_corable:
  assumes predicates: "\<And>F. FunSem_wf s F \<Longrightarrow> corable (S F)"
  shows "corable (func_ptr_spec s f S)"
proof (unfold corable_def, intro allI impI)
  fix a b c
  assume ab: "join a b c"
  have chi: "st_chi a = st_chi c" using ab by (auto simp: join_def)
  have same: "a \<in> S F \<longleftrightarrow> c \<in> S F" if "FunSem_wf s F" for F
    using predicates[OF that] ab unfolding corable_def by blast
  show "a \<in> func_ptr_spec s f S \<longleftrightarrow> c \<in> func_ptr_spec s f S"
    using same lookup_wf[where s=s] chi by (auto simp: func_ptr_spec_def; blast)
qed

lemma allp_corable: "(\<And>a. corable (P a)) \<Longrightarrow> corable (allp P)"
  by (auto simp: corable_def allp_def)

lemma func_ptr_spec_nonzero: "func_ptr_spec s f S |-- \<lceil>f \<noteq> 0\<rceil>\<^sub>p"
  by (auto simp: func_ptr_spec_def derivable1_def coq_prop_def)

lemma func_ptr_spec_nonzero':
  "func_ptr_spec s f S |-- andp (\<lceil>f \<noteq> 0\<rceil>\<^sub>p) (func_ptr_spec s f S)"
  by (auto simp: func_ptr_spec_def derivable1_def coq_prop_def andp_def)

lemma HoareExpr_raw_mono:
  "Proper ((\<lambda>P Q. Q |-- P) \<Rightarrow>\<^sub>r ((=) \<Rightarrow>\<^sub>r
    ((\<lambda>Q R. \<forall>r. Q r |-- R r) \<Rightarrow>\<^sub>r derivable1))) HoareExpr_raw"
  by (auto simp: Proper_def respectful_def HoareExpr_raw_def Hoare_def derivable1_def)

lemma isabelle_HoareExpr_consequence:
  assumes "P2 |-- P1" "\<And>r. Q1 r |-- Q2 r"
  shows "HoareExpr P1 c Q1 |-- HoareExpr P2 c Q2"
proof -
  have raw: "HoareExpr_raw (P1 \<star>\<^sub>p frame) c (\<lambda>r. Q1 r \<star>\<^sub>p frame) |--
    HoareExpr_raw (P2 \<star>\<^sub>p frame) c (\<lambda>r. Q2 r \<star>\<^sub>p frame)" for frame
    by (rule HoareExpr_raw_mono[proper_rule])
       (use assms in \<open>auto intro: derivable1_sepcon_mono derivable1_refl\<close>)
  show ?thesis using raw unfolding HoareExpr_def derivable1_def by blast
qed

lemma HoareExpr_mono:
  "Proper ((\<lambda>P Q. Q |-- P) \<Rightarrow>\<^sub>r ((=) \<Rightarrow>\<^sub>r
    ((\<lambda>Q R. \<forall>r. Q r |-- R r) \<Rightarrow>\<^sub>r derivable1))) HoareExpr"
  by (auto simp: Proper_def respectful_def intro: isabelle_HoareExpr_consequence)

lemma HoareExpr_exists:
  "logic_equiv (HoareExpr (exp P) c Q) (allp (\<lambda>a. HoareExpr (P a) c Q))"
proof -
  have sep: "exp P \<star>\<^sub>p frame = exp (\<lambda>a. P a \<star>\<^sub>p frame)" for P frame
    by (auto simp: exp_def sepcon_def)
  have ex: "Hoare (\<lambda>m. \<exists>a. P a m) c Q \<longleftrightarrow> (\<forall>a. Hoare (P a) c Q)" for P c Q
  proof
    assume h: "Hoare (\<lambda>m. \<exists>a. P a m) c Q"
    show "\<forall>a. Hoare (P a) c Q"
    proof
      fix a
      show "Hoare (P a) c Q" by (rule Hoare_cons_pre[OF _ h]) auto
    qed
  next
    assume h: "\<forall>a. Hoare (P a) c Q"
    show "Hoare (\<lambda>m. \<exists>a. P a m) c Q" by (rule Hoare_pre_ex) (use h in blast)
  qed
  have raw: "HoareExpr_raw (exp P) c Q = allp (\<lambda>a. HoareExpr_raw (P a) c Q)" for P c Q
    by (auto simp: HoareExpr_raw_def exp_def allp_def ex)
  have "HoareExpr (exp P) c Q = allp (\<lambda>a. HoareExpr (P a) c Q)"
    by (auto simp: HoareExpr_def sep raw allp_def)
  then show ?thesis by (simp add: logic_equiv_def derivable1_def)
qed

lemma HoareExpr_forget_frame: "HoareExpr P c Q |-- HoareExpr_raw P c Q"
proof -
  have emp: "P \<star>\<^sub>p emp = P" for P
    using logic_equiv_sepcon_emp[of P] unfolding logic_equiv_def derivable1_def by blast
  show ?thesis
  proof (unfold derivable1_def, intro allI impI)
    fix st
    assume h: "st \<in> HoareExpr P c Q"
    have frames: "\<forall>frame. st \<in> HoareExpr_raw (P \<star>\<^sub>p frame) c (\<lambda>r. Q r \<star>\<^sub>p frame)"
      using h by (simp add: HoareExpr_def)
    have base: "st \<in> HoareExpr_raw (P \<star>\<^sub>p emp) c (\<lambda>r. Q r \<star>\<^sub>p emp)"
      by (rule spec[OF frames])
    show "st \<in> HoareExpr_raw P c Q" using base by (simp add: emp)
  qed
qed

lemma isabelle_sepcon_assoc_eq:
  "(P \<star>\<^sub>p R) \<star>\<^sub>p frame = P \<star>\<^sub>p (R \<star>\<^sub>p frame)"
  using logic_equiv_sepcon_assoc[of P R frame]
  unfolding logic_equiv_def derivable1_def by blast

lemma frame_rule_sound:
  "HoareExpr P c Q |-- HoareExpr (P \<star>\<^sub>p R) c (\<lambda>r. Q r \<star>\<^sub>p R)"
proof (unfold derivable1_def, intro allI impI)
  fix st
  assume h: "st \<in> HoareExpr P c Q"
  show "st \<in> HoareExpr (P \<star>\<^sub>p R) c (\<lambda>r. Q r \<star>\<^sub>p R)"
    unfolding HoareExpr_def
  proof (intro CollectI allI)
    fix frame
    have base: "st \<in> HoareExpr_raw (P \<star>\<^sub>p (R \<star>\<^sub>p frame)) c
      (\<lambda>r. Q r \<star>\<^sub>p (R \<star>\<^sub>p frame))"
      using h unfolding HoareExpr_def by blast
    show "st \<in> HoareExpr_raw ((P \<star>\<^sub>p R) \<star>\<^sub>p frame) c
      (\<lambda>r. (Q r \<star>\<^sub>p R) \<star>\<^sub>p frame)"
      using base by (simp only: isabelle_sepcon_assoc_eq)
  qed
qed

lemma HoareFun_exists:
  "logic_equiv (HoareFun s (\<lambda>xs. exp (\<lambda>a. P a xs)) Q F)
    (allp (\<lambda>a. HoareFun s (P a) Q F))"
proof -
  have eq: "HoareExpr (exp P) c Q = allp (\<lambda>a. HoareExpr (P a) c Q)" for P c Q
    using HoareExpr_exists[of P c Q] unfolding logic_equiv_def derivable1_def by blast
  show ?thesis by (auto simp only: logic_equiv_def derivable1_def HoareFun_def allp_def eq mem_Collect_eq; blast)
qed

definition safety_mono :: "(mem,'r) program \<Rightarrow> bool" where
  "safety_mono c \<longleftrightarrow> (\<forall>m1. \<not> MonadErr.err c m1 \<longrightarrow>
    (\<forall>m2. mem_incl m1 m2 \<longrightarrow> \<not> MonadErr.err c m2))"

definition frame_property :: "(mem,'r) program \<Rightarrow> bool" where
  "frame_property c \<longleftrightarrow> (\<forall>m r m'. MonadErr.nrm c m r m' \<longrightarrow>
    (\<forall>m1 m2. mem_join m1 m2 m \<longrightarrow> \<not> MonadErr.err c m1 \<longrightarrow>
      (\<exists>m1'. mem_join m1' m2 m' \<and> MonadErr.nrm c m1 r m1')))"

definition frame_properties :: "(mem,'r) program \<Rightarrow> bool" where
  "frame_properties c \<longleftrightarrow> safety_mono c \<and> frame_property c"

definition funsem_frame_properties :: "FuncSig \<Rightarrow> FunSem \<Rightarrow> bool" where
  "funsem_frame_properties s F \<longleftrightarrow> (\<forall>xs. ParamTuple_wf (fst s) xs \<longrightarrow>
    frame_properties (normalize_FunSem s F xs))"

lemma isabelle_mem_sepcon_iff:
  "\<lparr>st_mem=m,st_chi=chi\<rparr> \<in> P \<star>\<^sub>p R \<longleftrightarrow>
    (\<exists>a b. mem_join a b m \<and> \<lparr>st_mem=a,st_chi=chi\<rparr> \<in> P \<and>
      \<lparr>st_mem=b,st_chi=chi\<rparr> \<in> R)"
proof
  assume "\<lparr>st_mem=m,st_chi=chi\<rparr> \<in> P \<star>\<^sub>p R"
  then obtain a b where h: "join a b \<lparr>st_mem=m,st_chi=chi\<rparr>" "a \<in> P" "b \<in> R"
    unfolding sepcon_def by blast
  have a: "a = \<lparr>st_mem=st_mem a,st_chi=chi\<rparr>"
    and b: "b = \<lparr>st_mem=st_mem b,st_chi=chi\<rparr>"
    using h(1) by (auto simp: join_def intro: state.equality)
  have pa: "\<lparr>st_mem=st_mem a,st_chi=chi\<rparr> \<in> P"
    using h(2) by (simp only: a[symmetric])
  have pb: "\<lparr>st_mem=st_mem b,st_chi=chi\<rparr> \<in> R"
    using h(3) by (simp only: b[symmetric])
  show "\<exists>a b. mem_join a b m \<and> \<lparr>st_mem=a,st_chi=chi\<rparr> \<in> P \<and>
    \<lparr>st_mem=b,st_chi=chi\<rparr> \<in> R"
    by (intro exI[where x="st_mem a"] exI[where x="st_mem b"])
       (use h(1) pa pb in \<open>auto simp: join_def\<close>)
next
  assume "\<exists>a b. mem_join a b m \<and> \<lparr>st_mem=a,st_chi=chi\<rparr> \<in> P \<and>
    \<lparr>st_mem=b,st_chi=chi\<rparr> \<in> R"
  then obtain a b where h: "mem_join a b m" "\<lparr>st_mem=a,st_chi=chi\<rparr> \<in> P"
    "\<lparr>st_mem=b,st_chi=chi\<rparr> \<in> R" by blast
  show "\<lparr>st_mem=m,st_chi=chi\<rparr> \<in> P \<star>\<^sub>p R"
    unfolding sepcon_def
    using h by (intro CollectI exI[where x="\<lparr>st_mem=a,st_chi=chi\<rparr>"]
      exI[where x="\<lparr>st_mem=b,st_chi=chi\<rparr>"]) (simp add: join_def)
qed

lemma HoareExpr_raw_frame_rule:
  assumes props: "frame_properties c"
  shows "HoareExpr_raw P c Q |-- HoareExpr_raw (P \<star>\<^sub>p R) c (\<lambda>r. Q r \<star>\<^sub>p R)"
proof (unfold derivable1_def, intro allI impI)
  fix st
  assume h: "st \<in> HoareExpr_raw P c Q"
  have base: "Hoare (\<lambda>m. \<lparr>st_mem=m,st_chi=st_chi st\<rparr> \<in> P) c
    (\<lambda>r m. \<lparr>st_mem=m,st_chi=st_chi st\<rparr> \<in> Q r)"
    using h by (simp add: HoareExpr_raw_def)
  have normal: "\<lparr>st_mem=m',st_chi=st_chi st\<rparr> \<in> Q r \<star>\<^sub>p R"
    if pre: "\<lparr>st_mem=m,st_chi=st_chi st\<rparr> \<in> P \<star>\<^sub>p R"
      and run: "MonadErr.nrm c m r m'" for m r m'
  proof -
    obtain a b where ab: "mem_join a b m"
      and pa: "\<lparr>st_mem=a,st_chi=st_chi st\<rparr> \<in> P"
      and rb: "\<lparr>st_mem=b,st_chi=st_chi st\<rparr> \<in> R"
      using pre isabelle_mem_sepcon_iff[where m=m and chi="st_chi st" and P=P and R=R] by blast
    have safe: "\<not> MonadErr.err c a" by (rule Hoare_noerrD[OF base, where s=a]) (rule pa)
    obtain a' where out: "mem_join a' b m'" "MonadErr.nrm c a r a'"
      using props run ab safe unfolding frame_properties_def frame_property_def by blast
    have "\<lparr>st_mem=a',st_chi=st_chi st\<rparr> \<in> Q r"
      by (rule Hoare_nrmD[OF base, where s=a and a=r and t=a']) (use pa out(2) in auto)
    then show ?thesis using out rb
      isabelle_mem_sepcon_iff[where m=m' and chi="st_chi st" and P="Q r" and R=R] by blast
  qed
  have safe: "\<not> MonadErr.err c m"
    if pre: "\<lparr>st_mem=m,st_chi=st_chi st\<rparr> \<in> P \<star>\<^sub>p R" for m
  proof -
    obtain a b where ab: "mem_join a b m" and pa: "\<lparr>st_mem=a,st_chi=st_chi st\<rparr> \<in> P"
      using pre isabelle_mem_sepcon_iff[where m=m and chi="st_chi st" and P=P and R=R] by blast
    have "\<not> MonadErr.err c a" by (rule Hoare_noerrD[OF base, where s=a]) (rule pa)
    then show ?thesis using props mem_join_incl_l[OF ab]
      unfolding frame_properties_def safety_mono_def by blast
  qed
  show "st \<in> HoareExpr_raw (P \<star>\<^sub>p R) c (\<lambda>r. Q r \<star>\<^sub>p R)"
    using normal safe by (auto simp: HoareExpr_raw_def Hoare_def)
qed

lemma HoareExpr_of_raw:
  assumes props: "frame_properties c"
  shows "HoareExpr_raw P c Q |-- HoareExpr P c Q"
proof (unfold derivable1_def, intro allI impI)
  fix st
  assume h: "st \<in> HoareExpr_raw P c Q"
  show "st \<in> HoareExpr P c Q"
    unfolding HoareExpr_def
  proof (intro CollectI allI)
    fix frame
    have step: "HoareExpr_raw P c Q |-- HoareExpr_raw (P \<star>\<^sub>p frame) c (\<lambda>r. Q r \<star>\<^sub>p frame)"
      by (rule HoareExpr_raw_frame_rule[OF props])
    show "st \<in> HoareExpr_raw (P \<star>\<^sub>p frame) c (\<lambda>r. Q r \<star>\<^sub>p frame)"
      using step h unfolding derivable1_def by blast
  qed
qed

definition allp_ret :: "SimpleCtype \<Rightarrow> (RetType \<Rightarrow> Assertion) \<Rightarrow> Assertion" where
  "allp_ret t P = {st. \<forall>r. RetType_wf t r \<longrightarrow> st \<in> P r}"

lemma isabelle_HoareExpr_mono_results:
  assumes "P2 |-- P1" "\<And>r. valid r \<Longrightarrow> Q1 r |-- Q2 r"
    "\<And>m r m'. MonadErr.nrm c m r m' \<Longrightarrow> valid r"
  shows "HoareExpr P1 c Q1 |-- HoareExpr P2 c Q2"
proof -
  have raw: "HoareExpr_raw (P1 \<star>\<^sub>p frame) c (\<lambda>r. Q1 r \<star>\<^sub>p frame) |--
    HoareExpr_raw (P2 \<star>\<^sub>p frame) c (\<lambda>r. Q2 r \<star>\<^sub>p frame)" for frame
  proof (unfold derivable1_def, intro allI impI)
    fix st
    assume h: "st \<in> HoareExpr_raw (P1 \<star>\<^sub>p frame) c (\<lambda>r. Q1 r \<star>\<^sub>p frame)"
    have base: "Hoare (\<lambda>m. \<lparr>st_mem=m,st_chi=st_chi st\<rparr> \<in> P1 \<star>\<^sub>p frame) c
      (\<lambda>r m. \<lparr>st_mem=m,st_chi=st_chi st\<rparr> \<in> Q1 r \<star>\<^sub>p frame)"
      using h by (simp add: HoareExpr_raw_def)
    have pre_weak: "(P2 \<star>\<^sub>p frame) |-- (P1 \<star>\<^sub>p frame)"
      by (rule derivable1_sepcon_mono[OF assms(1) derivable1_refl])
    have normal: "\<lparr>st_mem=m',st_chi=st_chi st\<rparr> \<in> Q2 r \<star>\<^sub>p frame"
      if pre: "\<lparr>st_mem=m,st_chi=st_chi st\<rparr> \<in> P2 \<star>\<^sub>p frame"
        and run: "MonadErr.nrm c m r m'" for m r m'
    proof -
      have old_pre: "\<lparr>st_mem=m,st_chi=st_chi st\<rparr> \<in> P1 \<star>\<^sub>p frame"
        using pre_weak pre unfolding derivable1_def by blast
      have old_post: "\<lparr>st_mem=m',st_chi=st_chi st\<rparr> \<in> Q1 r \<star>\<^sub>p frame"
        by (rule Hoare_nrmD[OF base, where s=m and a=r and t=m']) (use old_pre run in auto)
      have v: "valid r" by (rule assms(3)[OF run])
      have post_weak: "(Q1 r \<star>\<^sub>p frame) |-- (Q2 r \<star>\<^sub>p frame)"
        by (rule derivable1_sepcon_mono[OF assms(2)[OF v] derivable1_refl])
      show ?thesis using post_weak old_post unfolding derivable1_def by blast
    qed
    have safe: "\<not> MonadErr.err c m"
      if pre: "\<lparr>st_mem=m,st_chi=st_chi st\<rparr> \<in> P2 \<star>\<^sub>p frame" for m
    proof -
      have old_pre: "\<lparr>st_mem=m,st_chi=st_chi st\<rparr> \<in> P1 \<star>\<^sub>p frame"
        using pre_weak pre unfolding derivable1_def by blast
      show ?thesis by (rule Hoare_noerrD[OF base, where s=m]) (rule old_pre)
    qed
    show "st \<in> HoareExpr_raw (P2 \<star>\<^sub>p frame) c (\<lambda>r. Q2 r \<star>\<^sub>p frame)"
      using normal safe by (auto simp: HoareExpr_raw_def Hoare_def)
  qed
  show ?thesis using raw unfolding HoareExpr_def derivable1_def by blast
qed

lemma HoareFun_ramification:
  assumes ram: "\<And>xs. ParamTuple_wf (fst s) xs \<Longrightarrow>
    Pd xs |-- (Pb xs \<star>\<^sub>p allp_ret (snd s) (\<lambda>r. wand (Qb xs r) (Qd xs r)))"
  shows "HoareFun s Pb Qb F |-- HoareFun s Pd Qd F"
proof (unfold derivable1_def, intro allI impI)
  fix st
  assume h: "st \<in> HoareFun s Pb Qb F"
  have wf: "FunSem_wf s F" using h by (simp add: HoareFun_def)
  have point: "st \<in> HoareExpr (Pd xs) (normalize_FunSem s F xs) (Qd xs)"
    if xs: "ParamTuple_wf (fst s) xs" for xs
  proof -
  let ?R = "allp_ret (snd s) (\<lambda>r. wand (Qb xs r) (Qd xs r))"
  have post: "(Qb xs r \<star>\<^sub>p ?R) |-- Qd xs r" if "RetType_wf (snd s) r" for r
    using that join_comm unfolding derivable1_def sepcon_def allp_ret_def wand_def by blast
  have base: "st \<in> HoareExpr (Pb xs) (normalize_FunSem s F xs) (Qb xs)" using h xs by (simp add: HoareFun_def)
  have framed: "st \<in> HoareExpr (Pb xs \<star>\<^sub>p ?R) (normalize_FunSem s F xs) (\<lambda>r. Qb xs r \<star>\<^sub>p ?R)"
    using frame_rule_sound base unfolding derivable1_def by blast
  have step: "HoareExpr (Pb xs \<star>\<^sub>p ?R) (normalize_FunSem s F xs) (\<lambda>r. Qb xs r \<star>\<^sub>p ?R)
    |-- HoareExpr (Pd xs) (normalize_FunSem s F xs) (Qd xs)"
    by (rule isabelle_HoareExpr_mono_results[where valid="RetType_wf (snd s)", OF ram[OF xs] post])
       (auto intro: normalize_FunSem_result_wf)
  show ?thesis
    using step framed unfolding derivable1_def by blast
  qed
  show "st \<in> HoareFun s Pd Qd F" using wf point by (simp add: HoareFun_def)
qed

lemma HoareFun_conseq:
  assumes "\<And>xs. ParamTuple_wf (fst s) xs \<Longrightarrow> Pd xs |-- Pb xs"
    "\<And>xs r. ParamTuple_wf (fst s) xs \<Longrightarrow> RetType_wf (snd s) r \<Longrightarrow> Qb xs r |-- Qd xs r"
  shows "HoareFun s Pb Qb F |-- HoareFun s Pd Qd F"
proof -
  have step: "HoareExpr (Pb xs) (normalize_FunSem s F xs) (Qb xs) |--
    HoareExpr (Pd xs) (normalize_FunSem s F xs) (Qd xs)"
    if xs: "ParamTuple_wf (fst s) xs" for xs
    by (rule isabelle_HoareExpr_mono_results[where valid="RetType_wf (snd s)", OF assms(1)[OF xs] assms(2)[OF xs]])
       (auto intro: normalize_FunSem_result_wf)
  show ?thesis using step unfolding derivable1_def HoareFun_def by blast
qed

definition func_ptr_hoare :: "int \<Rightarrow> FuncSig \<Rightarrow> (ParamTuple \<Rightarrow> Assertion) \<Rightarrow>
    (ParamTuple \<Rightarrow> RetType \<Rightarrow> Assertion) \<Rightarrow> Assertion" where
  "func_ptr_hoare f s P Q = func_ptr_spec s f (HoareFun s P Q)"

lemma func_ptr_hoare_corable: "corable (func_ptr_hoare f s P Q)"
  unfolding func_ptr_hoare_def by (rule func_ptr_spec_corable) (rule HoareFun_corable)

end

setup \<open>Sign.add_path "SL"\<close>
locale Example = SL
setup \<open>Sign.parent_path\<close>

context SL.Example
begin

definition apply_sig :: SL.FuncSig where
  "apply_sig = ([CT_pointer (CT_function (CT_basic (CT_int Signed I32))
      [CT_basic (CT_int Signed I32)]), CT_basic (CT_int Signed I32)],
    CT_basic (CT_int Signed I32))"

definition unary_sig :: SL.FuncSig where
  "unary_sig = ([CT_basic (CT_int Signed I32)], CT_basic (CT_int Signed I32))"

definition apply_spec :: SL.Spec where
  "apply_spec applyF = {st. \<forall>P Q.
    st \<in> HoareFun apply_sig
      (\<lambda>args. case args of [f,x] \<Rightarrow>
        andp (func_ptr_hoare f unary_sig
          (\<lambda>ys. case ys of [y] \<Rightarrow> P y | _ \<Rightarrow> {})
          (\<lambda>ys r. case (ys,r) of ([y],IntResult z) \<Rightarrow> Q y z | _ \<Rightarrow> {}))
          (P x) | _ \<Rightarrow> {})
      (\<lambda>args r. case (args,r) of ([f,x],IntResult z) \<Rightarrow> Q x z | _ \<Rightarrow> {})
      applyF}"

definition apply_has_spec :: "int \<Rightarrow> SL.Assertion" where
  "apply_has_spec f = func_ptr_spec apply_sig f apply_spec"

end

context SL
begin

text \<open>IterSepconLibSig: removal uses take/drop, preserving the source index and list order.\<close>

lemma isabelle_itersepcon_fold_assoc:
  "foldl sepcon a xs = sepcon a (iter_sepcon xs)"
proof -
  have E: "sepcon a emp = a" for a
    using logic_equiv_sepcon_emp[of a] unfolding logic_equiv_def derivable1_def by blast
  have C: "sepcon a b = sepcon b a" for a b
    using logic_equiv_sepcon_comm[of a b] unfolding logic_equiv_def derivable1_def by blast
  have A: "sepcon a (sepcon b c) = sepcon (sepcon a b) c" for a b c
    using logic_equiv_sepcon_assoc[of a b c] unfolding logic_equiv_def derivable1_def by blast
  have H: "foldl sepcon (sepcon a b) xs = sepcon a (foldl sepcon b xs)" for a b
    by (induction xs arbitrary: b) (simp_all add: A[symmetric])
  show ?thesis unfolding iter_sepcon_def using H[of a emp] by (simp add: E)
qed

lemma isabelle_itersepcon_cons_eq:
  "iter_sepcon (x # xs) = sepcon x (iter_sepcon xs)"
proof -
  have E: "sepcon emp x = x"
    using logic_equiv_sepcon_emp[of x] logic_equiv_sepcon_comm[of emp x]
    unfolding logic_equiv_def derivable1_def by blast
  have "iter_sepcon (x # xs) = foldl sepcon x xs" by (simp add: iter_sepcon_def E)
  also have "... = sepcon x (iter_sepcon xs)" by (rule isabelle_itersepcon_fold_assoc)
  finally show ?thesis .
qed

lemma isabelle_itersepcon_remove_eq:
  "n < length xs \<Longrightarrow> iter_sepcon xs = sepcon (xs ! n) (iter_sepcon (take n xs @ drop (Suc n) xs))"
proof (induction xs arbitrary: n)
  case Nil then show ?case by simp
next
  case (Cons x xs)
  have C: "sepcon a b = sepcon b a" for a b
    using logic_equiv_sepcon_comm[of a b] unfolding logic_equiv_def derivable1_def by blast
  have A: "sepcon a (sepcon b c) = sepcon (sepcon a b) c" for a b c
    using logic_equiv_sepcon_assoc[of a b c] unfolding logic_equiv_def derivable1_def by blast
  show ?case using Cons by (cases n) (simp_all add: isabelle_itersepcon_cons_eq A C)
qed

lemma isabelle_itersepcon_replace_eq:
  "n < length xs \<Longrightarrow> iter_sepcon (xs[n:=v]) = sepcon v (iter_sepcon (take n xs @ drop (Suc n) xs))"
  using isabelle_itersepcon_remove_eq[of n "xs[n:=v]"]
  by (simp add: take_update_cancel drop_update_cancel)

lemma iter_sepcon_remove_nth:
  assumes "n < length xs"
  shows "logic_equiv (iter_sepcon xs)
    (sepcon (rocq_nth n xs d) (iter_sepcon (take n xs @ drop (Suc n) xs)))"
  using isabelle_itersepcon_remove_eq[OF assms]
  by (simp add: assms logic_equiv_def derivable1_def)

lemma iter_sepcon_replace_nth:
  assumes "n < length xs"
  shows "logic_equiv (iter_sepcon (replace_nth n xs v))
    (sepcon v (iter_sepcon (take n xs @ drop (Suc n) xs)))"
  using isabelle_itersepcon_replace_eq[OF assms]
  by (simp add: replace_nth_def logic_equiv_def derivable1_def)

lemma iter_sepcon_split_remove_nth:
  assumes "n < length xs"
  shows "derivable1 (iter_sepcon xs)
    (sepcon (rocq_nth n xs d) (iter_sepcon (take n xs @ drop (Suc n) xs)))"
  using iter_sepcon_remove_nth[OF assms]
  by (simp add: logic_equiv_def)

lemma iter_sepcon_merge_remove_nth:
  assumes "n < length xs"
  shows "derivable1 (sepcon v (iter_sepcon (take n xs @ drop (Suc n) xs)))
    (iter_sepcon (replace_nth n xs v))"
  using iter_sepcon_replace_nth[OF assms]
  by (simp add: logic_equiv_def)

lemma iter_sepcon_split_remove_Znth:
  assumes "0 \<le> i \<and> i < Zlength xs"
  shows "derivable1 (iter_sepcon xs)
    (sepcon (Znth i xs d) (iter_sepcon (take (nat i) xs @ drop (Suc (nat i)) xs)))"
proof -
  have bound: "nat i < length xs" using assms by (auto simp: Zlength_def)
  show ?thesis using iter_sepcon_split_remove_nth[OF bound, of d]
    by (simp add: Znth_def)
qed

lemma iter_sepcon_merge_remove_Znth:
  assumes "0 \<le> i \<and> i < Zlength xs"
  shows "derivable1 (sepcon v (iter_sepcon (take (nat i) xs @ drop (Suc (nat i)) xs)))
    (iter_sepcon (replace_Znth i v xs))"
proof -
  have bound: "nat i < length xs" using assms by (auto simp: Zlength_def)
  show ?thesis using iter_sepcon_merge_remove_nth[OF bound, of v]
    by (simp add: replace_Znth_def)
qed

definition tuple_unit_encode :: "unit \<Rightarrow> ParamTuple" where
  "tuple_unit_encode x = []"
definition tuple_unit_decode :: "ParamTuple \<Rightarrow> unit option" where
  "tuple_unit_decode xs = (if xs = [] then Some () else None)"
definition tuple_single_encode :: "int \<Rightarrow> ParamTuple" where
  "tuple_single_encode x = [x]"
definition tuple_single_decode :: "ParamTuple \<Rightarrow> int option" where
  "tuple_single_decode xs = (case xs of [x] \<Rightarrow> Some x | _ \<Rightarrow> None)"
definition tuple_prepend_encode :: "('a \<Rightarrow> ParamTuple) \<Rightarrow> int \<times> 'a \<Rightarrow> ParamTuple" where
  "tuple_prepend_encode encode pair = fst pair # encode (snd pair)"
definition tuple_prepend_decode :: "(ParamTuple \<Rightarrow> 'a option) \<Rightarrow> ParamTuple \<Rightarrow> (int \<times> 'a) option" where
  "tuple_prepend_decode decode xs = (case xs of [] \<Rightarrow> None | x # ys \<Rightarrow> map_option (Pair x) (decode ys))"

lemma tuple_unit_roundtrip: "tuple_unit_decode (tuple_unit_encode x) = Some x"
  by (simp add: tuple_unit_decode_def tuple_unit_encode_def)
lemma tuple_unit_carrier:
  "tuple_unit_decode xs = Some x \<longleftrightarrow> xs = tuple_unit_encode x"
  by (auto simp: tuple_unit_decode_def tuple_unit_encode_def)
lemma tuple_single_roundtrip: "tuple_single_decode (tuple_single_encode x) = Some x"
  by (simp add: tuple_single_decode_def tuple_single_encode_def)
lemma tuple_single_carrier:
  "tuple_single_decode xs = Some x \<longleftrightarrow> xs = tuple_single_encode x"
  by (auto simp: tuple_single_decode_def tuple_single_encode_def split: list.splits)
lemma tuple_prepend_roundtrip:
  "(\<And>a. decode (encode a) = Some a) \<Longrightarrow>
    tuple_prepend_decode decode (tuple_prepend_encode encode pair) = Some pair"
  by (cases pair) (simp add: tuple_prepend_decode_def tuple_prepend_encode_def)
lemma tuple_prepend_carrier:
  "(\<And>xs a. decode xs = Some a \<longleftrightarrow> xs = encode a) \<Longrightarrow>
    (tuple_prepend_decode decode xs = Some pair \<longleftrightarrow> xs = tuple_prepend_encode encode pair)"
  by (cases pair; cases xs) (auto simp: tuple_prepend_decode_def tuple_prepend_encode_def split: option.splits)

definition return_unit_decode :: "RetType \<Rightarrow> unit option" where
  "return_unit_decode r = (case r of VoidResult \<Rightarrow> Some () | _ \<Rightarrow> None)"
definition return_int_decode :: "RetType \<Rightarrow> int option" where
  "return_int_decode r = (case r of IntResult x \<Rightarrow> Some x | _ \<Rightarrow> None)"
lemma return_unit_carrier:
  "return_unit_decode r = Some x \<longleftrightarrow> r = VoidResult"
  by (cases r) (simp_all add: return_unit_decode_def)
lemma return_int_carrier:
  "return_int_decode r = Some x \<longleftrightarrow> r = IntResult x"
  by (cases r) (simp_all add: return_int_decode_def)

definition encode_program :: "('a \<Rightarrow> 'b) \<Rightarrow> (mem,'a) program \<Rightarrow> (mem,'b) program" where
  "encode_program encode c = \<lparr>MonadErr.M.nrm = (\<lambda>m b m'. \<exists>a. b = encode a \<and> MonadErr.nrm c m a m'),
    MonadErr.M.err = MonadErr.err c\<rparr>"

lemma Hoare_encode_program:
  "Hoare P (encode_program encode c) Q \<longleftrightarrow> Hoare P c (\<lambda>a. Q (encode a))"
  by (auto simp: encode_program_def Hoare_def)

lemma encode_program_injective:
  assumes "inj encode"
  shows "encode_program encode c = encode_program encode d \<longleftrightarrow> c = d"
proof
  assume h: "encode_program encode c = encode_program encode d"
  have normal: "MonadErr.nrm c = MonadErr.nrm d"
  proof (intro ext)
    fix m a m'
    have "MonadErr.nrm (encode_program encode c) m (encode a) m' =
      MonadErr.nrm (encode_program encode d) m (encode a) m'" using h by simp
    then show "MonadErr.nrm c m a m' = MonadErr.nrm d m a m'"
      using assms by (auto simp: encode_program_def inj_def)
  qed
  have error: "MonadErr.err c = MonadErr.err d"
  proof -
    have "MonadErr.err (encode_program encode c) = MonadErr.err (encode_program encode d)"
      using h by simp
    then show ?thesis by (simp add: encode_program_def)
  qed
  show "c = d" by (rule MonadErr.M.equality) (use normal error in auto)
qed simp

lemma HoareExpr_raw_encode_program:
  "HoareExpr_raw P (encode_program encode c) Q = HoareExpr_raw P c (\<lambda>a. Q (encode a))"
  by (auto simp: HoareExpr_raw_def Hoare_encode_program)

lemma HoareExpr_encode_program:
  "HoareExpr P (encode_program encode c) Q = HoareExpr P c (\<lambda>a. Q (encode a))"
  by (auto simp: HoareExpr_def HoareExpr_raw_encode_program)

definition lift_mem :: "mem set \<Rightarrow> Assertion" where
  "lift_mem P = {st. st_mem st \<in> P}"

lemma lift_mem_sepcon:
  "lift_mem (DerivedNamesSig.sepcon Assertion.SL.join P Q) = lift_mem P \<star>\<^sub>p lift_mem Q"
proof (rule set_eqI)
  fix st
  have eta: "st = \<lparr>st_mem=st_mem st,st_chi=st_chi st\<rparr>" by simp
  have dst: "\<lparr>st_mem=st_mem st,st_chi=st_chi st\<rparr> \<in> lift_mem P \<star>\<^sub>p lift_mem Q \<longleftrightarrow>
    (\<exists>a b. mem_join a b (st_mem st) \<and> a \<in> P \<and> b \<in> Q)"
    using isabelle_mem_sepcon_iff[of "st_mem st" "st_chi st" "lift_mem P" "lift_mem Q"]
    by (simp add: lift_mem_def)
  have src: "st \<in> lift_mem (DerivedNamesSig.sepcon Assertion.SL.join P Q) \<longleftrightarrow>
    (\<exists>a b. mem_join a b (st_mem st) \<and> a \<in> P \<and> b \<in> Q)"
    by (simp add: lift_mem_def DerivedNamesSig.sepcon_def Assertion.SL.join_def)
  show "st \<in> lift_mem (DerivedNamesSig.sepcon Assertion.SL.join P Q) \<longleftrightarrow>
    st \<in> lift_mem P \<star>\<^sub>p lift_mem Q" using src dst eta by metis
qed

end
end
