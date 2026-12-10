theory CriticalSTS
  imports "./ConAssertion" "./ArrayLib"
begin

record 'state critical_STS =
  critical_STS_state :: "'state set"
  critical_STS_transition :: "'state \<Rightarrow> 'state \<Rightarrow> bool"

datatype (plugins del: "quickcheck") 'state critical_state =
    inside_state 'state
  | outside_state 'state

definition critical_state_carrier where
  "critical_state_carrier C = inside_state ` critical_STS_state C \<union>
    outside_state ` critical_STS_state C"

locale Critical_STS_Operations = fixes base :: "'state critical_STS"
begin
inductive critical_transition ::
  "'state critical_state \<Rightarrow>
   unit set \<Rightarrow> 'state critical_state \<Rightarrow> unit set \<Rightarrow> bool"
  where
  CT_enter_critical:
    "s \<in> critical_STS_state base \<Longrightarrow>
     critical_transition (outside_state s) ({} :: unit set)
      (inside_state s) (UNIV :: unit set)"
| CT_exit_critical:
    "s1 \<in> critical_STS_state base \<Longrightarrow> s2 \<in> critical_STS_state base \<Longrightarrow>
     critical_STS_transition base s1 s2 \<Longrightarrow>
     critical_transition (inside_state s1) (UNIV :: unit set)
      (outside_state s2) ({} :: unit set)"

lemma critical_transition_carriers:
  "critical_transition a ta b tb \<Longrightarrow>
    a \<in> critical_state_carrier base \<and> b \<in> critical_state_carrier base"
  by (erule critical_transition.cases) (auto simp: critical_state_carrier_def)
end

definition critical_STS_to_STS ::
  "'state critical_STS \<Rightarrow> (unit,'state critical_state,unit set) STS" where
  "critical_STS_to_STS base =
    \<lparr>token=UNIV, STS_state=critical_state_carrier base,
     Transition=(\<lambda>(a :: 'state critical_state \<times> unit set)
        (b :: 'state critical_state \<times> unit set).
        Critical_STS_Operations.critical_transition base (fst a) (snd a) (fst b) (snd b)),
     InvownedToken=(\<lambda>s :: 'state critical_state.
       if s \<in> critical_state_carrier base then
        (case s of inside_state _ \<Rightarrow> ({} :: unit set) | outside_state _ \<Rightarrow> UNIV)
       else {})\<rparr>"

locale critical_STS_def = fixes c_sts :: "'state critical_STS"

locale critical_STS_to_STS_def = critical_STS_def c_sts
  for c_sts :: "'state critical_STS"
begin

definition sts :: "(unit,'state critical_state,unit set) STS" where
  "sts = critical_STS_to_STS c_sts"

definition RTrans :: "'state \<Rightarrow> 'state \<Rightarrow> bool" where
  "RTrans = critical_STS_transition c_sts"

definition GTrans :: "'state \<Rightarrow> 'state \<Rightarrow> bool" where
  "GTrans = critical_STS_transition c_sts"

end

text \<open>The codec obligation represents all subsets of the legal carrier,
including the empty-carrier case. It is not a new transition law.\<close>
locale Critical_STS_Representation = critical_STS_to_STS_def c_sts +
  StateSets: Carrier_Set_Representation "critical_state_carrier c_sts" decode encode
  for c_sts :: "'state critical_STS"
    and decode :: "'ss \<Rightarrow> 'state critical_state set"
    and encode :: "'state critical_state set \<Rightarrow> 'ss"
begin
sublocale model: STS_def sts id id decode encode
  apply unfold_locales
  using StateSets.decode_valid StateSets.decode_encode StateSets.encode_decode
    Critical_STS_Operations.critical_transition_carriers[of c_sts]
  by (auto simp: sts_def critical_STS_to_STS_def STS_Operations.dictionary_wf_def
      Carrier_Set_Operations.rep_empty_def)
end

locale CriticalCSL_Operations = critical_STS_to_STS_def c_sts +
  R1: CSL_Operations "critical_STS_to_STS c_sts" id id decode encode
  for c_sts :: "'state critical_STS"
    and decode :: "'ss \<Rightarrow> 'state critical_state set"
    and encode :: "'state critical_state set \<Rightarrow> 'ss"
begin

definition InsideCritical ::
  "'state \<Rightarrow> ('ss,unit set) Lstate set" where
  "InsideCritical s = R1.sepcon
    (R1.at_states (encode {inside_state s})) (R1.has_tokens UNIV)"

definition OutsideCritical ::
  "'state \<Rightarrow> ('ss,unit set) Lstate set" where
  "OutsideCritical s = {st. \<exists>s'\<in>critical_STS_state c_sts.
    critical_STS_transition c_sts s s' \<and>
    st \<in> R1.at_states (encode
      {cs. \<exists>s''\<in>critical_STS_state c_sts.
        cs = outside_state s'' \<and> critical_STS_transition c_sts s' s''})}"

end

locale CriticalCSL = CriticalCSL_Operations c_sts decode encode +
  Critical_STS_Representation c_sts decode encode
  for c_sts :: "'state critical_STS"
    and decode :: "'ss \<Rightarrow> 'state critical_state set"
    and encode :: "'state critical_state set \<Rightarrow> 'ss"
begin
sublocale R1: CSL "critical_STS_to_STS c_sts" id id decode encode
  using model.STS_def_axioms unfolding sts_def
  by (simp only: CSL_def)
end

end
