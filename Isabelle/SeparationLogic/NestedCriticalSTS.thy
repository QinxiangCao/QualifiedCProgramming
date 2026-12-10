theory NestedCriticalSTS
  imports "./CriticalSTS"
begin

record 'state nested_critical_state =
  handlers_of_NCS :: "int list"
  state_of_NCS :: 'state

definition nested_critical_state_carrier where
  "nested_critical_state_carrier C = {s. state_of_NCS s \<in> critical_STS_state C}"

locale Nested_STS_Operations = fixes base :: "'state critical_STS"
begin
inductive nested_critical_transition ::
  "'state nested_critical_state \<Rightarrow> nat set \<Rightarrow>
   'state nested_critical_state \<Rightarrow> nat set \<Rightarrow> bool"
  where
  NCT_enter_critical:
    "s \<in> critical_STS_state base \<Longrightarrow>
     (\<And>n. length l \<le> n \<Longrightarrow> n \<notin> t) \<Longrightarrow>
     nested_critical_transition
      \<lparr>handlers_of_NCS = l, state_of_NCS = s\<rparr> t
      \<lparr>handlers_of_NCS = h # l, state_of_NCS = s\<rparr> (t \<union> {length l})"
| NCT_exit_critical:
    "s1 \<in> critical_STS_state base \<Longrightarrow> s2 \<in> critical_STS_state base \<Longrightarrow>
     (\<And>n. length l \<le> n \<Longrightarrow> n \<notin> t) \<Longrightarrow>
     critical_STS_transition base s1 s2 \<Longrightarrow>
     nested_critical_transition
      \<lparr>handlers_of_NCS = h # l, state_of_NCS = s1\<rparr> (t \<union> {length l})
      \<lparr>handlers_of_NCS = l, state_of_NCS = s2\<rparr> t"

lemma nested_transition_carriers:
  "nested_critical_transition a ta b tb \<Longrightarrow>
    a \<in> nested_critical_state_carrier base \<and> b \<in> nested_critical_state_carrier base"
  by (erule nested_critical_transition.cases) (auto simp: nested_critical_state_carrier_def)
end

definition nested_critical_STS_to_STS ::
  "'state critical_STS \<Rightarrow>
   (nat,'state nested_critical_state,nat set) STS" where
  "nested_critical_STS_to_STS base =
    \<lparr>token=UNIV, STS_state=nested_critical_state_carrier base,
     Transition=(\<lambda>(a :: 'state nested_critical_state \<times> nat set)
        (b :: 'state nested_critical_state \<times> nat set).
        Nested_STS_Operations.nested_critical_transition base (fst a) (snd a) (fst b) (snd b)),
     InvownedToken=(\<lambda>s. if s \<in> nested_critical_state_carrier base
       then {n. length (handlers_of_NCS s) \<le> n} else {})\<rparr>"

locale nested_critical_STS_def = fixes nc_sts :: "'state critical_STS"

locale nested_critical_STS_to_STS_def = nested_critical_STS_def nc_sts
  for nc_sts :: "'state critical_STS"
begin

definition sts :: "(nat,'state nested_critical_state,nat set) STS" where
  "sts = nested_critical_STS_to_STS nc_sts"

definition RTrans :: "'state \<Rightarrow> 'state \<Rightarrow> bool" where
  "RTrans = critical_STS_transition nc_sts"

definition GTrans :: "'state \<Rightarrow> 'state \<Rightarrow> bool" where
  "GTrans = critical_STS_transition nc_sts"

end

locale Nested_STS_Representation = nested_critical_STS_to_STS_def nc_sts +
  StateSets: Carrier_Set_Representation "nested_critical_state_carrier nc_sts" decode encode
  for nc_sts :: "'state critical_STS"
    and decode :: "'ss \<Rightarrow> 'state nested_critical_state set"
    and encode :: "'state nested_critical_state set \<Rightarrow> 'ss"
begin
sublocale model: STS_def sts id id decode encode
  apply unfold_locales
  using StateSets.decode_valid StateSets.decode_encode StateSets.encode_decode
    Nested_STS_Operations.nested_transition_carriers[of nc_sts]
  by (auto simp: sts_def nested_critical_STS_to_STS_def STS_Operations.dictionary_wf_def
      Carrier_Set_Operations.rep_empty_def)
end

locale NestedCriticalCSL_Operations = nested_critical_STS_to_STS_def nc_sts +
  R1: CSL_Operations "nested_critical_STS_to_STS nc_sts" id id decode encode
  for nc_sts :: "'state critical_STS"
    and decode :: "'ss \<Rightarrow> 'state nested_critical_state set"
    and encode :: "'state nested_critical_state set \<Rightarrow> 'ss"
begin

definition Critical ::
  "int list \<Rightarrow> 'state \<Rightarrow> ('ss,nat set) Lstate set" where
  "Critical hs s = {st.
    (hs = [] \<and> (\<exists>s'\<in>critical_STS_state nc_sts. st \<in> R1.sepcon
      (R1.at_states (encode
        {cs. \<exists>s''\<in>critical_STS_state nc_sts.
          cs = \<lparr>handlers_of_NCS = [], state_of_NCS = s''\<rparr> \<and>
          critical_STS_transition nc_sts s' s''}))
      (R1.has_tokens {}))) \<or>
    (hs \<noteq> [] \<and> st \<in> R1.sepcon
      (R1.at_states (encode
        {cs. \<exists>prefix. cs = \<lparr>handlers_of_NCS = prefix @ hs, state_of_NCS = s\<rparr>}))
      (R1.has_tokens {n. n < length hs}))}"

end

locale NestedCriticalCSL = NestedCriticalCSL_Operations nc_sts decode encode +
  Nested_STS_Representation nc_sts decode encode
  for nc_sts :: "'state critical_STS"
    and decode :: "'ss \<Rightarrow> 'state nested_critical_state set"
    and encode :: "'state nested_critical_state set \<Rightarrow> 'ss"
begin
sublocale R1: CSL "nested_critical_STS_to_STS nc_sts" id id decode encode
  using model.STS_def_axioms unfolding sts_def
  by (simp only: CSL_def)
end

end
