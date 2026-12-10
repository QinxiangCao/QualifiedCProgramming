theory ConAssertion
  imports "./CommonAssertion" "./Support/STS_Carrier_Sets"
begin

text \<open>Rocq SeparationLogic/ConAssertion.v. Associated source types are
  represented pointwise by carriers and their complete set representations.\<close>
type_synonym ('s,'ts) STS_state_transition = "('s \<times> 'ts) \<Rightarrow> ('s \<times> 'ts) \<Rightarrow> bool"
record ('t,'s,'ts) STS =
  token :: "'t set"
  STS_state :: "'s set"
  Transition :: "('s,'ts) STS_state_transition"
  InvownedToken :: "'s \<Rightarrow> 'ts"

record ('ss,'ts) Lstate =
  s_mem :: mem
  s_STS :: 'ss
  s_token :: 'ts

definition qcp_normalize_STS where
  "qcp_normalize_STS S e = S\<lparr>
    Transition := (\<lambda>a b. fst a \<in> STS_state S \<and> fst b \<in> STS_state S \<and> Transition S a b),
    InvownedToken := (\<lambda>s. if s \<in> STS_state S then InvownedToken S s else e)\<rparr>"

definition mk_Lstate :: "mem \<Rightarrow> 'ss \<Rightarrow> 'ts \<Rightarrow> ('ss,'ts) Lstate" where
  "mk_Lstate m s t = \<lparr>s_mem=m, s_STS=s, s_token=t\<rparr>"

theorem Lstate_eq_split:
  "s_mem a = s_mem b \<Longrightarrow> s_STS a = s_STS b \<Longrightarrow>
   s_token a = s_token b \<Longrightarrow> a = b"
  for a b :: "('ss,'ts) Lstate"
  by (cases a; cases b) auto

(* Source-order operation/property contexts. *)
locale STS_Operations =
  Tokens: Carrier_Set_Operations "token S" td te +
  States: Carrier_Set_Operations "STS_state S" sd se
  for S :: "('t,'s,'ts) STS"
    and td :: "'ts \<Rightarrow> 't set" and te :: "'t set \<Rightarrow> 'ts"
    and sd :: "'ss \<Rightarrow> 's set" and se :: "'s set \<Rightarrow> 'ss"
begin
definition dictionary_wf where
  "dictionary_wf \<longleftrightarrow>
    (\<forall>a b. fst a \<notin> STS_state S \<or> fst b \<notin> STS_state S \<longrightarrow> \<not> Transition S a b) \<and>
    (\<forall>s. s \<notin> STS_state S \<longrightarrow> InvownedToken S s = Tokens.rep_empty)"
definition TokenSet_join where
  "TokenSet_join a b c \<longleftrightarrow>
    c = Tokens.rep_union a b \<and> Tokens.rep_inter a b = Tokens.rep_empty"
definition valid_transtion where
  "valid_transtion a b \<longleftrightarrow> (\<exists>f.
    TokenSet_join (InvownedToken S (fst a)) (snd a) f \<and>
    TokenSet_join (InvownedToken S (fst b)) (snd b) f)"
definition valid_Lstate :: "('ss,'ts) Lstate \<Rightarrow> bool" where
  "valid_Lstate ls \<longleftrightarrow> (\<forall>s\<in>sd (s_STS ls).
    Tokens.rep_inter (s_token ls) (InvownedToken S s) = Tokens.rep_empty)"
definition transtion_disjoint_preserved where
  "transtion_disjoint_preserved T \<longleftrightarrow>
    (\<forall>s1\<in>STS_state S. \<forall>s2\<in>STS_state S. \<forall>t1 t2.
      T (s1,t1) (s2,t2) \<longrightarrow>
      Tokens.rep_inter t1 (InvownedToken S s1) = Tokens.rep_empty \<and>
      Tokens.rep_inter t2 (InvownedToken S s2) = Tokens.rep_empty)"
definition transition_token_preserved where
  "transition_token_preserved T \<longleftrightarrow>
    (\<forall>s1\<in>STS_state S. \<forall>s2\<in>STS_state S. \<forall>t1 t2 f.
      T (s1,t1) (s2,t2) \<longrightarrow>
      (TokenSet_join t1 (InvownedToken S s1) f \<longleftrightarrow>
       TokenSet_join t2 (InvownedToken S s2) f))"
definition STS_state_join where
  "STS_state_join a b c \<longleftrightarrow> c = States.rep_inter a b"
definition state_join :: "('ss,'ts) Lstate \<Rightarrow> ('ss,'ts) Lstate \<Rightarrow> ('ss,'ts) Lstate \<Rightarrow> bool" where
  "state_join a b c \<longleftrightarrow>
    mem_join (s_mem a) (s_mem b) (s_mem c) \<and>
    TokenSet_join (s_token a) (s_token b) (s_token c) \<and>
    STS_state_join (s_STS a) (s_STS b) (s_STS c)"
end
locale STS_Representation = STS_Operations S td te sd se +
  Tokens: Carrier_Set_Representation "token S" td te +
  States: Carrier_Set_Representation "STS_state S" sd se
  for S :: "('t,'s,'ts) STS"
    and td :: "'ts \<Rightarrow> 't set" and te :: "'t set \<Rightarrow> 'ts"
    and sd :: "'ss \<Rightarrow> 's set" and se :: "'s set \<Rightarrow> 'ss"
begin
theorem valid_state_join:
  "state_join a b c \<Longrightarrow> valid_Lstate a \<Longrightarrow> valid_Lstate b \<Longrightarrow> valid_Lstate c"
  unfolding state_join_def TokenSet_join_def STS_state_join_def valid_Lstate_def
  by (auto simp: Tokens.decode_injective[symmetric] Tokens.decode_union Tokens.decode_inter
      Tokens.decode_empty States.decode_inter)

lemma token_join_comm:
  "TokenSet_join a b c \<Longrightarrow> TokenSet_join b a c"
  by (simp add: TokenSet_join_def Tokens.union_comm Tokens.inter_comm)

lemmas token_view = Tokens.decode_injective[symmetric] Tokens.decode_empty
  Tokens.decode_union Tokens.decode_inter Tokens.decode_complement Tokens.decode_full

end

context STS_Operations
begin
definition rely_closed :: "('ss,'ts) Lstate \<Rightarrow> ('s,'ts) STS_state_transition \<Rightarrow> bool" where
  "rely_closed ls T \<longleftrightarrow>
    (\<forall>s1\<in>STS_state S. \<forall>s2\<in>STS_state S.
      s1 \<in> sd (s_STS ls) \<longrightarrow>
      T (s1, Tokens.rep_complement (Tokens.rep_union (s_token ls) (InvownedToken S s1)))
        (s2, Tokens.rep_complement (Tokens.rep_union (s_token ls) (InvownedToken S s2))) \<longrightarrow>
      s2 \<in> sd (s_STS ls))"
definition Closed_transition where
  "Closed_transition T \<longleftrightarrow>
    (\<forall>s1\<in>STS_state S. \<forall>s2\<in>STS_state S. \<forall>t1 t2 t3.
      T (s1,t1) (s2,t2) \<longrightarrow>
      Tokens.rep_inter t1 t3 = Tokens.rep_empty \<longrightarrow>
      Tokens.rep_inter t3 (InvownedToken S s1) = Tokens.rep_empty \<longrightarrow>
      T (s1, Tokens.rep_union t1 t3) (s2, Tokens.rep_union t2 t3))"
end

context STS_Representation
begin
theorem keep_rely_closed:
  assumes joined: "state_join ls1 ls2 ls3"
    and valid1: "valid_Lstate ls1" and valid2: "valid_Lstate ls2"
    and closed1: "rely_closed ls1 (Transition S)"
    and closed2: "rely_closed ls2 (Transition S)"
    and disjoint_preserved: "transtion_disjoint_preserved (Transition S)"
    and token_preserved: "transition_token_preserved (Transition S)"
    and extensible: "Closed_transition (Transition S)"
  shows "rely_closed ls3 (Transition S)"
  unfolding rely_closed_def
proof (intro ballI impI)
  fix s1 s2
  assume legal1: "s1 \<in> STS_state S" and legal2: "s2 \<in> STS_state S"
    and source_state: "s1 \<in> sd (s_STS ls3)"
    and transition: "Transition S
      (s1, Tokens.rep_complement (Tokens.rep_union (s_token ls3) (InvownedToken S s1)))
      (s2, Tokens.rep_complement (Tokens.rep_union (s_token ls3) (InvownedToken S s2)))"
  from joined have tj: "TokenSet_join (s_token ls1) (s_token ls2) (s_token ls3)"
    and sj: "s_STS ls3 = States.rep_inter (s_STS ls1) (s_STS ls2)"
    unfolding state_join_def STS_state_join_def by blast+
  from tj have tv: "s_token ls3 = Tokens.rep_union (s_token ls1) (s_token ls2)"
    and disjoint: "Tokens.rep_inter (s_token ls1) (s_token ls2) = Tokens.rep_empty"
    unfolding TokenSet_join_def by blast+
  have source1: "s1 \<in> sd (s_STS ls1)" and source2: "s1 \<in> sd (s_STS ls2)"
    using source_state sj by (auto simp: States.decode_inter)
  have owned1: "Tokens.rep_inter (s_token ls1) (InvownedToken S s1) = Tokens.rep_empty"
    using valid1 source1 unfolding valid_Lstate_def by blast
  have owned2: "Tokens.rep_inter (s_token ls2) (InvownedToken S s1) = Tokens.rep_empty"
    using valid2 source2 unfolding valid_Lstate_def by blast
  let ?a = "s_token ls1"
  let ?b = "s_token ls2"
  let ?frame = "Tokens.rep_complement (Tokens.rep_union ?a ?b)"
  let ?from = "Tokens.rep_complement (Tokens.rep_union (Tokens.rep_union ?a ?b) (InvownedToken S s1))"
  let ?to = "Tokens.rep_complement (Tokens.rep_union (Tokens.rep_union ?a ?b) (InvownedToken S s2))"
  have tr: "Transition S (s1, ?from) (s2, ?to)" using transition tv by simp
  have source_frame: "TokenSet_join ?from (InvownedToken S s1) ?frame"
    using owned1 owned2 Tokens.decode_valid[of "InvownedToken S s1"]
    unfolding TokenSet_join_def by (auto simp: token_view)
  have target_frame: "TokenSet_join ?to (InvownedToken S s2) ?frame"
    using token_preserved tr source_frame legal1 legal2
    unfolding transition_token_preserved_def by blast
  have from_left: "Tokens.rep_union ?from ?b = Tokens.rep_complement (Tokens.rep_union ?a (InvownedToken S s1))"
    using disjoint owned2 Tokens.decode_valid[of ?b] by (auto simp: token_view)
  have to_left: "Tokens.rep_union ?to ?b = Tokens.rep_complement (Tokens.rep_union ?a (InvownedToken S s2))"
    using disjoint target_frame Tokens.decode_valid[of ?b]
    unfolding TokenSet_join_def by (auto simp: token_view)
  have frame_left: "Tokens.rep_inter ?from ?b = Tokens.rep_empty"
    by (auto simp: token_view)
  have extended_left: "Transition S (s1, Tokens.rep_union ?from ?b) (s2, Tokens.rep_union ?to ?b)"
    using extensible tr frame_left owned2 legal1 legal2 unfolding Closed_transition_def by blast
  have result1: "s2 \<in> sd (s_STS ls1)"
    using closed1 source1 extended_left from_left to_left legal1 legal2
    unfolding rely_closed_def by metis
  have from_right: "Tokens.rep_union ?from ?a = Tokens.rep_complement (Tokens.rep_union ?b (InvownedToken S s1))"
    using disjoint owned1 Tokens.decode_valid[of ?a] by (auto simp: token_view)
  have to_right: "Tokens.rep_union ?to ?a = Tokens.rep_complement (Tokens.rep_union ?b (InvownedToken S s2))"
    using disjoint target_frame Tokens.decode_valid[of ?a]
    unfolding TokenSet_join_def by (auto simp: token_view)
  have frame_right: "Tokens.rep_inter ?from ?a = Tokens.rep_empty"
    by (auto simp: token_view)
  have extended_right: "Transition S (s1, Tokens.rep_union ?from ?a) (s2, Tokens.rep_union ?to ?a)"
    using extensible tr frame_right owned1 legal1 legal2 unfolding Closed_transition_def by blast
  have result2: "s2 \<in> sd (s_STS ls2)"
    using closed2 source2 extended_right from_right to_right legal1 legal2
    unfolding rely_closed_def by metis
  show "s2 \<in> sd (s_STS ls3)" using result1 result2 sj
    by (simp add: States.decode_inter)
qed

end

context STS_Operations
begin
definition state_empty :: "('ss,'ts) Lstate \<Rightarrow> bool" where
  "state_empty ls \<longleftrightarrow> mem_empty (s_mem ls) \<and>
    s_token ls = Tokens.rep_empty \<and> s_STS ls = States.rep_full"
definition empty_state :: "('ss,'ts) Lstate" where
  "empty_state = mk_Lstate empty_mem States.rep_full Tokens.rep_empty"
lemma empty_state_is_empty: "state_empty empty_state"
  by (simp add: state_empty_def empty_state_def mk_Lstate_def)
end

context STS_Representation
begin
lemma state_join_comm:
  "state_join a b c \<Longrightarrow> state_join b a c"
  unfolding state_join_def STS_state_join_def
  by (metis token_join_comm mem_join_comm States.inter_comm)

lemma state_join_unit:
  "state_join n empty_state n"
  unfolding state_join_def TokenSet_join_def STS_state_join_def empty_state_def mk_Lstate_def
  by (simp add: Tokens.union_empty States.inter_full Tokens.decode_injective[symmetric]
      Tokens.decode_inter Tokens.decode_empty mem_join_emp2)

lemma state_join_unit_spec:
  assumes "state_empty u" "state_join n u m"
  shows "n=m"
proof (rule Lstate_eq_split)
  show "s_mem n = s_mem m" using assms mem_join_unit_spec
    unfolding state_empty_def state_join_def by blast
  show "s_STS n = s_STS m" using assms
    by (auto simp: state_empty_def state_join_def STS_state_join_def States.inter_full)
  show "s_token n = s_token m" using assms
    by (auto simp: state_empty_def state_join_def TokenSet_join_def Tokens.union_empty)
qed

lemma state_join_assoc:
  assumes xy: "state_join x y xy" and xyz: "state_join xy z xyz"
  shows "\<exists>yz. state_join y z yz \<and> state_join x yz xyz"
proof -
  obtain yz_mem where first_mem: "mem_join (s_mem y) (s_mem z) yz_mem"
    and last_mem: "mem_join (s_mem x) yz_mem (s_mem xyz)"
    using xy xyz mem_join_assoc2 unfolding state_join_def by blast
  let ?yz = "mk_Lstate yz_mem (States.rep_inter (s_STS y) (s_STS z))
    (Tokens.rep_union (s_token y) (s_token z))"
  have first: "state_join y z ?yz"
    using xy xyz first_mem unfolding state_join_def TokenSet_join_def STS_state_join_def
    by (auto simp: mk_Lstate_def token_view)
  have last: "state_join x ?yz xyz"
    using xy xyz last_mem unfolding state_join_def TokenSet_join_def STS_state_join_def
    by (auto simp: mk_Lstate_def token_view States.decode_injective[symmetric] States.decode_inter)
  show ?thesis using first last by blast
qed
end
(* CSL layer. *)
locale STS_def = STS_Representation sts td te sd se
  for sts :: "('t,'s,'ts) STS" and td :: "'ts \<Rightarrow> 't set" and te :: "'t set \<Rightarrow> 'ts"
    and sd :: "'ss \<Rightarrow> 's set" and se :: "'s set \<Rightarrow> 'ss" +
  assumes dictionary_valid: dictionary_wf

setup \<open>Sign.add_path "CSL"\<close>
type_synonym ('ss,'ts) model = "('ss,'ts) Lstate"
type_synonym ('ss,'ts) expr = "('ss,'ts) model set"
setup \<open>Sign.parent_path\<close>

locale CSL_Operations = STS_Operations S td te sd se
  for S :: "('t,'s,'ts) STS" and td :: "'ts \<Rightarrow> 't set" and te :: "'t set \<Rightarrow> 'ts"
    and sd :: "'ss \<Rightarrow> 's set" and se :: "'s set \<Rightarrow> 'ss"
begin
definition join where "join = state_join"
definition is_unit where "is_unit = state_empty"
sublocale names?: DerivedNamesSig join is_unit by unfold_locales
end
locale CSL = CSL_Operations S td te sd se + STS_def S td te sd se
  for S :: "('t,'s,'ts) STS" and td :: "'ts \<Rightarrow> 't set" and te :: "'t set \<Rightarrow> 'ts"
    and sd :: "'ss \<Rightarrow> 's set" and se :: "'s set \<Rightarrow> 'ss"
begin
theorem unit_join: "\<forall>n. \<exists>u. is_unit u \<and> join n u n"
  unfolding join_def is_unit_def using state_join_unit empty_state_is_empty by blast
theorem unit_spec: "is_unit u \<Longrightarrow> join n u m \<Longrightarrow> n=m"
  unfolding join_def is_unit_def by (rule state_join_unit_spec)
theorem join_comm: "join x y z \<Longrightarrow> join y x z"
  unfolding join_def by (rule state_join_comm)
theorem join_assoc:
  "join x y xy \<Longrightarrow> join xy z xyz \<Longrightarrow> \<exists>yz. join y z yz \<and> join x yz xyz"
  unfolding join_def by (rule state_join_assoc)
sublocale rules?: demo932 join is_unit
  by unfold_locales (use unit_join unit_spec join_comm join_assoc in blast)+
end

context CSL_Operations
begin
definition mstore :: "addr \<Rightarrow> int \<Rightarrow> ('ss,'ts) Lstate set" where
  "mstore p v = {ls. \<exists>w. Byte.eqm v w \<and> s_mem ls = single_byte_mem p w \<and>
    s_STS ls = States.rep_full \<and> s_token ls = Tokens.rep_empty}"
definition mstore_noninit :: "addr \<Rightarrow> ('ss,'ts) Lstate set" where
  "mstore_noninit p = {ls. s_STS ls = States.rep_full \<and> s_token ls = Tokens.rep_empty \<and>
    (s_mem ls = single_Noninit_mem p \<or> (\<exists>w. s_mem ls = single_byte_mem p w))}"
end

context CSL
begin
notation derivable1 (infix "|--" 70)
notation sepcon (infixl "\<star>\<^sub>p" 65)
notation coq_prop ("\<lceil>_\<rceil>\<^sub>p" [0] 1000)

theorem mstore_mstore_noninit:
  "ls \<in> mstore p v \<Longrightarrow> ls \<in> mstore_noninit p"
  unfolding mstore_def mstore_noninit_def by blast
theorem mstore_eqm:
  shows "Byte.eqm v v' \<Longrightarrow> (mstore p v |-- mstore p v')"
  unfolding mstore_def derivable1_def using Byte.eqm_sym Byte.eqm_trans by blast
theorem dup_mstore_noninit:
  shows "(mstore_noninit p \<star>\<^sub>p mstore_noninit p) |-- (\<lceil>False\<rceil>\<^sub>p)"
proof (unfold derivable1_def sepcon_def coq_prop_def, intro allI impI)
  fix ls
  assume "ls \<in> {ls. \<exists>a b. join a b ls \<and> a \<in> mstore_noninit p \<and> b \<in> mstore_noninit p}"
  then obtain a b where joined: "mem_join (s_mem a) (s_mem b) (s_mem ls)"
    and left: "a \<in> mstore_noninit p" and right: "b \<in> mstore_noninit p"
    unfolding join_def state_join_def by blast
  have na: "s_mem a p \<noteq> Noperm" using left
    by (auto simp: mstore_noninit_def single_Noninit_mem_def single_byte_mem_def)
  have nb: "s_mem b p \<noteq> Noperm" using right
    by (auto simp: mstore_noninit_def single_Noninit_mem_def single_byte_mem_def)
  have False using joined na nb by (rule mem_join_nonempty_conflict)
  then show "ls \<in> {m. False}" by simp
qed
sublocale signature?: SeparationLogicSig join is_unit mstore mstore_noninit
  by unfold_locales
    (use mstore_mstore_noninit mstore_eqm dup_mstore_noninit
      in \<open>auto simp: derivable1_def sepcon_def coq_prop_def\<close>)
end

context CSL_Operations
begin
definition at_states :: "'ss \<Rightarrow> ('ss,'ts) Lstate set" where
  "at_states P = {ls. s_mem ls = empty_mem \<and> s_STS ls = P \<and> s_token ls = Tokens.rep_empty}"
definition has_tokens :: "'ts \<Rightarrow> ('ss,'ts) Lstate set" where
  "has_tokens P = {ls. s_mem ls = empty_mem \<and> s_STS ls = States.rep_empty \<and> s_token ls = P}"
end
definition naive_S :: "(unit,unit,unit) STS" where
  "naive_S = \<lparr>token={}, STS_state={}, Transition=(\<lambda>_ _. False), InvownedToken=(\<lambda>_. ())\<rparr>"

interpretation naive: STS_Representation naive_S "\<lambda>_. {}" "\<lambda>_. ()" "\<lambda>_. {}" "\<lambda>_. ()"
  unfolding naive_S_def by unfold_locales auto

lemma naive_state_only_memory:
  "a=b \<longleftrightarrow> s_mem a = s_mem b" for a b :: "(unit,unit) Lstate"
  by (cases a; cases b) auto

lemma naive_join_is_memory:
  "naive.state_join a b c \<longleftrightarrow> mem_join (s_mem a) (s_mem b) (s_mem c)"
  for a b c :: "(unit,unit) Lstate"
  by (simp add: naive.state_join_def naive.TokenSet_join_def naive.STS_state_join_def
      naive.Tokens.rep_union_def naive.Tokens.rep_inter_def naive.Tokens.rep_empty_def naive.States.rep_inter_def)

locale STS_naive
begin
definition sts where "sts = naive_S"
end
interpretation naive_CSL: CSL naive_S "\<lambda>_. {}" "\<lambda>_. ()" "\<lambda>_. {}" "\<lambda>_. ()"
  unfolding naive_S_def
  by unfold_locales (auto simp: STS_Operations.dictionary_wf_def Carrier_Set_Operations.rep_empty_def)
end
