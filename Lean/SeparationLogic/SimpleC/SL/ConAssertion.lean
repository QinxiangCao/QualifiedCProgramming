import SetsClass.SetsClass
import SimpleC.SL.CommonAssertion
import SimpleC.CoreLang.CTypes
import SimpleC.SL.CValueType
import MonadLib.MonadErr.MonadErrHoare

namespace SimpleC.SL.ConAssertion

open AUXLib
open CompCert
open SimpleC.SL.Mem
open SimpleC.SL.CommonAssertion
open Unifysl.LogicGenerator.demo932

structure STS : Type 1 where
  token : Type
  STS_state : Type
  Transition : (STS_state × (token -> Prop)) -> (STS_state × (token -> Prop)) -> Prop
  InvownedToken : STS_state -> token -> Prop

abbrev TokenSet (S : STS) : Type := S.token -> Prop

abbrev STS_state_transition (S : STS) : Type :=
  (S.STS_state × TokenSet S) -> (S.STS_state × TokenSet S) -> Prop

structure Lstate (S : STS) : Type where
  s_mem : mem
  s_STS : S.STS_state -> Prop
  s_token : TokenSet S

theorem Lstate_eq_split {S : STS} (left right : Lstate S)
    (hmem : left.s_mem = right.s_mem)
    (hstates : Sets.equiv left.s_STS right.s_STS)
    (htokens : Sets.equiv left.s_token right.s_token) : left = right := by
  cases left with
  | mk leftMem leftStates leftTokens =>
    cases right with
    | mk rightMem rightStates rightTokens =>
      change leftMem = rightMem at hmem
      change Sets.equiv leftStates rightStates at hstates
      change Sets.equiv leftTokens rightTokens at htokens
      have hstates' : leftStates = rightStates := pred_ext1 _ _ _ hstates
      have htokens' : leftTokens = rightTokens := pred_ext1 _ _ _ htokens
      cases hmem
      cases hstates'
      cases htokens'
      rfl

def TokenSet_join {S : STS} (s1 s2 s3 : TokenSet S) : Prop :=
  Sets.equiv s3 (Sets.union s1 s2) ∧
    Sets.equiv (Sets.intersect s1 s2) Sets.empty

def valid_transtion {S : STS}
    (s1 s2 : S.STS_state × TokenSet S) : Prop :=
  exists tokenFrame,
    TokenSet_join (S.InvownedToken s1.1) s1.2 tokenFrame ∧
      TokenSet_join (S.InvownedToken s2.1) s2.2 tokenFrame

def valid_Lstate {S : STS} (state : Lstate S) : Prop :=
  forall stsState, state.s_STS stsState ->
    Sets.equiv (Sets.intersect state.s_token (S.InvownedToken stsState)) Sets.empty

def transtion_disjoint_preserved {S : STS}
    (transition : STS_state_transition S) : Prop :=
  forall s1 s2 token1 token2,
    transition (s1, token1) (s2, token2) ->
      Sets.equiv (Sets.intersect token1 (S.InvownedToken s1)) Sets.empty ∧
      Sets.equiv (Sets.intersect token2 (S.InvownedToken s2)) Sets.empty

def transition_token_preserved {S : STS}
    (transition : STS_state_transition S) : Prop :=
  forall s1 s2 token1 token2 tokenFrame,
    transition (s1, token1) (s2, token2) ->
      (TokenSet_join token1 (S.InvownedToken s1) tokenFrame ↔
        TokenSet_join token2 (S.InvownedToken s2) tokenFrame)

def STS_state_join {S : STS}
    (s1 s2 s3 : S.STS_state -> Prop) : Prop :=
  Sets.equiv s3 (Sets.intersect s1 s2)

def state_join {S : STS} (s1 s2 s3 : Lstate S) : Prop :=
  mem_join s1.s_mem s2.s_mem s3.s_mem ∧
    TokenSet_join s1.s_token s2.s_token s3.s_token ∧
    STS_state_join s1.s_STS s2.s_STS s3.s_STS

theorem valid_state_join {S : STS} (s1 s2 s3 : Lstate S)
    (hjoin : state_join s1 s2 s3)
    (hvalid1 : valid_Lstate s1) (hvalid2 : valid_Lstate s2) :
    valid_Lstate s3 := by
  rcases hjoin with ⟨_, ⟨htokens, _⟩, hstates⟩
  intro stsState hstate3 token
  constructor
  · intro hbad
    have hstate12 := (hstates stsState).mp hstate3
    have htoken12 := (htokens token).mp hbad.1
    rcases htoken12 with htoken1 | htoken2
    · exact ((hvalid1 stsState hstate12.1 token).mp ⟨htoken1, hbad.2⟩).elim
    · exact ((hvalid2 stsState hstate12.2 token).mp ⟨htoken2, hbad.2⟩).elim
  · intro hfalse
    exact hfalse.elim

def rely_closed {S : STS} (state : Lstate S)
    (transition : STS_state_transition S) : Prop :=
  forall s1 s2,
    state.s_STS s1 ->
    transition
      (s1, Sets.complement (Sets.union state.s_token (S.InvownedToken s1)))
      (s2, Sets.complement (Sets.union state.s_token (S.InvownedToken s2))) ->
    state.s_STS s2

def Closed_transition {S : STS}
    (transition : STS_state_transition S) : Prop :=
  forall s1 s2 token1 token2 token3,
    transition (s1, token1) (s2, token2) ->
    Sets.equiv (Sets.intersect token1 token3) Sets.empty ->
    Sets.equiv (Sets.intersect token3 (S.InvownedToken s1)) Sets.empty ->
    transition (s1, Sets.union token1 token3) (s2, Sets.union token2 token3)

private theorem complement_token_join {S : STS}
    (owned frame inv : TokenSet S)
    (hOwnedInv : Sets.equiv (Sets.intersect owned inv) Sets.empty)
    (hFrameInv : Sets.equiv (Sets.intersect frame inv) Sets.empty) :
    TokenSet_join
      (Sets.complement (Sets.union (Sets.union owned frame) inv)) inv
      (Sets.complement (Sets.union owned frame)) := by
  constructor
  · intro token
    constructor
    · intro hOutside
      by_cases hInv : inv token
      · exact Or.inr hInv
      · exact Or.inl fun hAny => hAny.elim hOutside hInv
    · intro hJoined hOwnedOrFrame
      rcases hJoined with hOutside | hInv
      · exact hOutside (Or.inl hOwnedOrFrame)
      · rcases hOwnedOrFrame with hOwned | hFrame
        · exact ((hOwnedInv token).mp ⟨hOwned, hInv⟩).elim
        · exact ((hFrameInv token).mp ⟨hFrame, hInv⟩).elim
  · intro token
    constructor
    · intro hbad
      exact hbad.1 (Or.inr hbad.2)
    · intro hfalse
      exact hfalse.elim

private theorem token_join_frame_facts {S : STS}
    (owned frame inv base : TokenSet S)
    (hOwnedFrame : Sets.equiv (Sets.intersect owned frame) Sets.empty)
    (hjoin : TokenSet_join base inv
      (Sets.complement (Sets.union owned frame))) :
    Sets.equiv (Sets.union base frame)
        (Sets.complement (Sets.union owned inv)) ∧
      Sets.equiv (Sets.intersect base frame) Sets.empty ∧
      Sets.equiv (Sets.intersect frame inv) Sets.empty := by
  rcases hjoin with ⟨hcover, hInvBase⟩
  constructor
  · intro token
    constructor
    · intro hBaseOrFrame
      intro hOwnedOrInv
      rcases hBaseOrFrame with hBase | hFrame
      · rcases hOwnedOrInv with hOwned | hInv
        · exact (hcover token).mpr (Or.inl hBase) (Or.inl hOwned)
        · exact ((hInvBase token).mp ⟨hBase, hInv⟩).elim
      · rcases hOwnedOrInv with hOwned | hInv
        · exact ((hOwnedFrame token).mp ⟨hOwned, hFrame⟩).elim
        · exact (hcover token).mpr (Or.inr hInv) (Or.inr hFrame)
    · intro hOutside
      by_cases hFrame : frame token
      · exact Or.inr hFrame
      · have hWhole : Sets.complement (Sets.union owned frame) token :=
          fun h => h.elim (fun hOwned => hOutside (Or.inl hOwned)) hFrame
        rcases (hcover token).mp hWhole with hBase | hInv
        · exact Or.inl hBase
        · exact (hOutside (Or.inr hInv)).elim
  · constructor
    · intro token
      constructor
      · intro hbad
        exact (hcover token).mpr (Or.inl hbad.1) (Or.inr hbad.2)
      · intro hfalse
        exact hfalse.elim
    · intro token
      constructor
      · intro hbad
        exact (hcover token).mpr (Or.inr hbad.2) (Or.inr hbad.1)
      · intro hfalse
        exact hfalse.elim

theorem keep_rely_closed {S : STS} (ls1 ls2 ls3 : Lstate S)
    (hjoin : state_join ls1 ls2 ls3)
    (hvalid1 : valid_Lstate ls1)
    (hvalid2 : valid_Lstate ls2)
    (hrely1 : rely_closed ls1 S.Transition)
    (hrely2 : rely_closed ls2 S.Transition)
    (_hdisjoint : transtion_disjoint_preserved S.Transition)
    (hpreserved : transition_token_preserved S.Transition)
    (hclosed : Closed_transition S.Transition) :
    rely_closed ls3 S.Transition := by
  rcases hjoin with ⟨_, htokenJoin, hstateJoin⟩
  rcases htokenJoin with ⟨htokenEq, htokenDisjoint⟩
  intro before after hstateBefore htransition
  have hstatesBefore := (hstateJoin before).mp hstateBefore
  have hvalid1Before := hvalid1 before hstatesBefore.1
  have hvalid2Before := hvalid2 before hstatesBefore.2
  have hls3Token : ls3.s_token = Sets.union ls1.s_token ls2.s_token :=
    pred_ext1 _ _ _ htokenEq
  rw [hls3Token] at htransition
  apply (hstateJoin after).mpr
  constructor
  · let inputBase : TokenSet S :=
      Sets.complement
        (Sets.union (Sets.union ls1.s_token ls2.s_token) (S.InvownedToken before))
    let outputBase : TokenSet S :=
      Sets.complement
        (Sets.union (Sets.union ls1.s_token ls2.s_token) (S.InvownedToken after))
    let commonFrame : TokenSet S :=
      Sets.complement (Sets.union ls1.s_token ls2.s_token)
    have hjoinBefore : TokenSet_join inputBase (S.InvownedToken before) commonFrame :=
      complement_token_join ls1.s_token ls2.s_token (S.InvownedToken before)
        hvalid1Before hvalid2Before
    have hjoinAfter : TokenSet_join outputBase (S.InvownedToken after) commonFrame :=
      (hpreserved before after inputBase outputBase commonFrame htransition).mp hjoinBefore
    have hinputFacts :=
      token_join_frame_facts ls1.s_token ls2.s_token (S.InvownedToken before)
        inputBase htokenDisjoint hjoinBefore
    have houtputFacts :=
      token_join_frame_facts ls1.s_token ls2.s_token (S.InvownedToken after)
        outputBase htokenDisjoint hjoinAfter
    have hframed := hclosed before after inputBase outputBase ls2.s_token
      htransition hinputFacts.2.1 hinputFacts.2.2
    have hinputEq : Sets.union inputBase ls2.s_token =
        Sets.complement (Sets.union ls1.s_token (S.InvownedToken before)) :=
      pred_ext1 _ _ _ hinputFacts.1
    have houtputEq : Sets.union outputBase ls2.s_token =
        Sets.complement (Sets.union ls1.s_token (S.InvownedToken after)) :=
      pred_ext1 _ _ _ houtputFacts.1
    rw [hinputEq, houtputEq] at hframed
    exact hrely1 before after hstatesBefore.1 hframed
  · have hcomm : Sets.union ls2.s_token ls1.s_token =
        Sets.union ls1.s_token ls2.s_token :=
      pred_ext1 _ _ _ (Sets_union_comm ls2.s_token ls1.s_token)
    let inputBase : TokenSet S :=
      Sets.complement
        (Sets.union (Sets.union ls2.s_token ls1.s_token) (S.InvownedToken before))
    let outputBase : TokenSet S :=
      Sets.complement
        (Sets.union (Sets.union ls2.s_token ls1.s_token) (S.InvownedToken after))
    let commonFrame : TokenSet S :=
      Sets.complement (Sets.union ls2.s_token ls1.s_token)
    have htokenDisjoint' :
        Sets.equiv (Sets.intersect ls2.s_token ls1.s_token) Sets.empty :=
      Sets_equiv_trans (Sets_intersect_comm ls2.s_token ls1.s_token)
        htokenDisjoint
    have hjoinBefore : TokenSet_join inputBase (S.InvownedToken before) commonFrame :=
      complement_token_join ls2.s_token ls1.s_token (S.InvownedToken before)
        hvalid2Before hvalid1Before
    have htransition' : S.Transition (before, inputBase) (after, outputBase) := by
      simpa [inputBase, outputBase, hcomm] using htransition
    have hjoinAfter : TokenSet_join outputBase (S.InvownedToken after) commonFrame :=
      (hpreserved before after inputBase outputBase commonFrame htransition').mp hjoinBefore
    have hinputFacts :=
      token_join_frame_facts ls2.s_token ls1.s_token (S.InvownedToken before)
        inputBase htokenDisjoint' hjoinBefore
    have houtputFacts :=
      token_join_frame_facts ls2.s_token ls1.s_token (S.InvownedToken after)
        outputBase htokenDisjoint' hjoinAfter
    have hframed := hclosed before after inputBase outputBase ls1.s_token
      htransition' hinputFacts.2.1 hinputFacts.2.2
    have hinputEq : Sets.union inputBase ls1.s_token =
        Sets.complement (Sets.union ls2.s_token (S.InvownedToken before)) :=
      pred_ext1 _ _ _ hinputFacts.1
    have houtputEq : Sets.union outputBase ls1.s_token =
        Sets.complement (Sets.union ls2.s_token (S.InvownedToken after)) :=
      pred_ext1 _ _ _ houtputFacts.1
    rw [hinputEq, houtputEq] at hframed
    exact hrely2 before after hstatesBefore.2 hframed

def state_empty {S : STS} (state : Lstate S) : Prop :=
  mem_empty state.s_mem ∧
    Sets.equiv state.s_token Sets.empty ∧
    Sets.equiv state.s_STS Sets.full

def empty_state {S : STS} : Lstate S where
  s_mem := empty_mem
  s_STS := Sets.full
  s_token := Sets.empty

theorem empty_state_is_empty {S : STS} : state_empty (empty_state : Lstate S) := by
  exact ⟨empty_mem_empty, Sets_equiv_refl _, Sets_equiv_refl _⟩

structure STS_def : Type 1 where
  sts : STS

namespace ResourceCSLImpl

def Names (spec : STS_def) : LanguageSig.{0} where
  model := Lstate spec.sts
  join := state_join
  is_unit := state_empty

def DerivedNames (spec : STS_def) : DerivedNamesSig (Names spec) := {}

def PrimitiveRules (spec : STS_def) :
    PrimitiveRuleSig (Names spec) (DerivedNames spec) where
  unit_join := by
    intro state
    refine ⟨empty_state, empty_state_is_empty, ?_⟩
    exact ⟨mem_join_emp2 state.s_mem,
      ⟨Sets_equiv_symm (Sets_union_empty state.s_token),
        Sets_intersect_empty state.s_token⟩,
      Sets_equiv_symm (Sets_intersect_full state.s_STS)⟩
  unit_spec := by
    intro state result unit hunit hjoin
    rcases hunit with ⟨hunitMem, hunitToken, hunitStates⟩
    rcases hjoin with ⟨hjoinMem, ⟨hresultToken, _⟩, hresultStates⟩
    have hunitMem' := mem_empty_IS_empty_mem' unit.s_mem hunitMem
    have hmem : state.s_mem = result.s_mem := by
      rw [hunitMem'] at hjoinMem
      exact (mem_join_emp_r state.s_mem result.s_mem hjoinMem).symm
    apply Lstate_eq_split state result hmem
    · intro stsState
      have hu := hunitStates stsState
      have hr := hresultStates stsState
      constructor
      · intro hs
        exact hr.mpr ⟨hs, hu.mpr trivial⟩
      · intro hs
        exact (hr.mp hs).1
    · intro token
      have hu := hunitToken token
      have hr := hresultToken token
      constructor
      · intro ht
        exact hr.mpr (Or.inl ht)
      · intro ht
        rcases hr.mp ht with ht | hunit
        · exact ht
        · exact (hu.mp hunit).elim
  join_comm := by
    intro left right result hjoin
    rcases hjoin with ⟨hmem, ⟨htokenEq, htokenDisjoint⟩, hstateEq⟩
    exact ⟨mem_join_comm hmem,
      ⟨Sets_equiv_trans htokenEq (Sets_union_comm left.s_token right.s_token),
        Sets_equiv_trans (Sets_intersect_comm right.s_token left.s_token)
          htokenDisjoint⟩,
      Sets_equiv_trans hstateEq (Sets_intersect_comm left.s_STS right.s_STS)⟩
  join_assoc := by
    intro left middle right leftMiddle result hjoinLM hjoinResult
    rcases hjoinLM with ⟨hmemLM, ⟨htokenLM, htokenDisjointLM⟩, hstateLM⟩
    rcases hjoinResult with
      ⟨hmemResult, ⟨htokenResult, htokenDisjointResult⟩, hstateResult⟩
    let middleRight : Lstate spec.sts := {
      s_mem := merge middle.s_mem right.s_mem
      s_STS := Sets.intersect middle.s_STS right.s_STS
      s_token := Sets.union middle.s_token right.s_token }
    refine ⟨middleRight, ?_, ?_⟩
    · refine ⟨?_, ?_, Sets_equiv_refl _⟩
      · apply disjoint_merge_mem_join
        have hdisjointLeftMiddleRight := mem_join_disjoint hmemResult
        have hdisjointRightLeftMiddle := disjoint_comm hdisjointLeftMiddleRight
        exact disjoint_comm (disjoint_mem_join_r hdisjointRightLeftMiddle hmemLM)
      · constructor
        · exact Sets_equiv_refl _
        · intro token
          constructor
          · intro hbad
            have hMiddleInCombined := (htokenLM token).mpr (Or.inr hbad.1)
            exact ((htokenDisjointResult token).mp ⟨hMiddleInCombined, hbad.2⟩).elim
          · intro hfalse
            exact hfalse.elim
    · refine ⟨?_, ?_, ?_⟩
      · have hleftMiddleEq : leftMiddle.s_mem = merge left.s_mem middle.s_mem :=
          mem_join_eqmerge hmemLM
        rw [hleftMiddleEq] at hmemResult
        exact mem_join_merge_assoc_l (mem_join_disjoint hmemLM) hmemResult
      · constructor
        · intro token
          constructor
          · intro hResult
            rcases (htokenResult token).mp hResult with hLM | hRight
            · rcases (htokenLM token).mp hLM with hLeft | hMiddle
              · exact Or.inl hLeft
              · exact Or.inr (Or.inl hMiddle)
            · exact Or.inr (Or.inr hRight)
          · intro hCombined
            rcases hCombined with hLeft | hMiddle | hRight
            · exact (htokenResult token).mpr <| Or.inl <| (htokenLM token).mpr <| Or.inl hLeft
            · exact (htokenResult token).mpr <| Or.inl <| (htokenLM token).mpr <| Or.inr hMiddle
            · exact (htokenResult token).mpr <| Or.inr hRight
        · intro token
          constructor
          · intro hbad
            rcases hbad.2 with hMiddle | hRight
            · exact ((htokenDisjointLM token).mp ⟨hbad.1, hMiddle⟩).elim
            · have hLeftInCombined := (htokenLM token).mpr (Or.inl hbad.1)
              exact ((htokenDisjointResult token).mp ⟨hLeftInCombined, hRight⟩).elim
          · intro hfalse
            exact hfalse.elim
      · intro stsState
        constructor
        · intro hResult
          have hLMRight := (hstateResult stsState).mp hResult
          have hLeftMiddle := (hstateLM stsState).mp hLMRight.1
          exact ⟨hLeftMiddle.1, hLeftMiddle.2, hLMRight.2⟩
        · intro hAll
          exact (hstateResult stsState).mpr
            ⟨(hstateLM stsState).mpr ⟨hAll.1, hAll.2.1⟩, hAll.2.2⟩

def Context (spec : STS_def) : Facade.Context.{0, 0} where
  Names := Names spec
  DerivedNames := DerivedNames spec
  Rules := PrimitiveRules spec

def mstore (spec : STS_def) (p : addr) (value : Int) : (Context spec).expr :=
  fun state => exists stored,
    Byte.eqm value stored ∧
      state.s_mem = single_byte_mem p stored ∧
      Sets.equiv state.s_STS Sets.full ∧
      Sets.equiv state.s_token Sets.empty

def mstore_noninit (spec : STS_def) (p : addr) : (Context spec).expr :=
  fun state =>
    Sets.equiv state.s_STS Sets.full ∧
      Sets.equiv state.s_token Sets.empty ∧
      (state.s_mem = single_Noninit_mem p ∨
        exists value, state.s_mem = single_byte_mem p value)

theorem mstore_mstore_noninit (spec : STS_def)
    (p : addr) (value : Int) (state : Lstate spec.sts)
    (hstore : mstore spec p value state) : mstore_noninit spec p state := by
  rcases hstore with ⟨stored, _, hmem, hstates, htokens⟩
  exact ⟨hstates, htokens, Or.inr ⟨stored, hmem⟩⟩

theorem mstore_eqm (spec : STS_def) (p : addr) (value value' : Int)
    (heqm : Byte.eqm value value') :
    (Context spec).derivable1 (mstore spec p value) (mstore spec p value') := by
  intro state hstore
  rcases hstore with ⟨stored, hvalue, hrest⟩
  exact ⟨stored, Byte.eqm_trans _ _ _ (Byte.eqm_sym _ _ heqm) hvalue, hrest⟩

theorem dup_mstore_noninit (spec : STS_def) (p : addr) :
    (Context spec).derivable1
      ((Context spec).sepcon (mstore_noninit spec p) (mstore_noninit spec p))
      ((Context spec).coq_prop False) := by
  intro state hsep
  rcases hsep with ⟨left, right, hjoin, hleft, hright⟩
  have hmemJoin := hjoin.1
  have hrightNonempty : right.s_mem p ≠ Noperm := by
    rcases hright.2.2 with hrightMem | ⟨rightValue, hrightMem⟩
    · rw [hrightMem]
      simp [single_Noninit_mem, addr_eqb]
    · rw [hrightMem]
      simp [single_byte_mem, addr_eqb]
  rcases hleft.2.2 with hleftMem | ⟨leftValue, hleftMem⟩
  · have hat : left.s_mem p = Noninit := by
      rw [hleftMem]
      simp [single_Noninit_mem, addr_eqb]
    exact hrightNonempty
      (mem_join_Some1 left.s_mem right.s_mem state.s_mem p hmemJoin hat).1
  · have hat : left.s_mem p = value leftValue := by
      rw [hleftMem]
      simp [single_byte_mem, addr_eqb]
    exact hrightNonempty
      (mem_join_Some3 left.s_mem right.s_mem state.s_mem p leftValue hmemJoin hat).1

def at_states (spec : STS_def) (states : spec.sts.STS_state -> Prop) :
    (Context spec).expr :=
  fun state =>
    state.s_mem = empty_mem ∧
      Sets.equiv states state.s_STS ∧
      Sets.equiv state.s_token Sets.empty

def has_tokens (spec : STS_def) (tokens : TokenSet spec.sts) :
    (Context spec).expr :=
  fun state =>
    state.s_mem = empty_mem ∧
      Sets.equiv state.s_STS Sets.empty ∧
      Sets.equiv tokens state.s_token

def SeparationLogic (spec : STS_def) : SeparationLogicSig where
  toContext := Context spec
  mstore := mstore spec
  mstore_noninit := mstore_noninit spec
  mstore_mstore_noninit := mstore_mstore_noninit spec
  mstore_eqm := mstore_eqm spec
  dup_mstore_noninit := dup_mstore_noninit spec

end ResourceCSLImpl

/-! The function environment is shared by separating conjunction. Function
semantics operate on the complete memory/STS/token resource. -/
namespace CSLImpl
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes MonadLib

abbrev ParamSig := List SimpleCtype
abbrev FuncSig := ParamSig × SimpleCtype

abbrev RetType := CValueType.ValueType
abbrev ParamTuple := CValueType.ParamTuple

abbrev resource (spec : STS_def) := Lstate spec.sts

abbrev FunSem (spec : STS_def) (s : FuncSig) := ParamTuple s.1 → program (resource spec) (RetType s.2)
abbrev FunEnv (spec : STS_def) := (s : FuncSig) → Int → Option (FunSem spec s)

structure state (spec : STS_def) where
  /-- The complete memory/STS/token resource. -/
  st_mem : resource spec
  st_χ : FunEnv spec

abbrev model (spec : STS_def) := (state spec)
abbrev expr (spec : STS_def) := (state spec) → Prop
abbrev Assertion (spec : STS_def) := (expr spec)

def join (spec : STS_def) (left right result : state spec) : Prop :=
  state_join left.st_mem right.st_mem result.st_mem ∧
    result.st_χ = left.st_χ ∧ result.st_χ = right.st_χ

def is_unit (spec : STS_def) (st : state spec) : Prop := state_empty st.st_mem

def Names (spec : STS_def) : LanguageSig.{0} where
  model := (state spec)
  join := (join spec)
  is_unit := (is_unit spec)

def DerivedNames (spec : STS_def) : DerivedNamesSig (Names spec) := {}

def PrimitiveRules (spec : STS_def) : PrimitiveRuleSig (Names spec) (DerivedNames spec) where
  unit_join := by
    intro st
    obtain ⟨u, hu, hj⟩ := (ResourceCSLImpl.PrimitiveRules spec).unit_join st.st_mem
    exact ⟨⟨u, st.st_χ⟩, hu, hj, rfl, rfl⟩
  unit_spec := by
    rintro ⟨r, chi⟩ ⟨r', chi'⟩ ⟨u, _⟩ hu ⟨hj, hchi, _⟩
    have heq := (ResourceCSLImpl.PrimitiveRules spec).unit_spec r r' u hu hj
    cases heq
    cases hchi
    rfl
  join_comm := by
    intro l r st hj
    exact ⟨(ResourceCSLImpl.PrimitiveRules spec).join_comm _ _ _ hj.1, hj.2.2, hj.2.1⟩
  join_assoc := by
    intro l m r lm st hl hr
    obtain ⟨mr, hm, hfinal⟩ :=
      (ResourceCSLImpl.PrimitiveRules spec).join_assoc _ _ _ _ _ hl.1 hr.1
    refine ⟨⟨mr, l.st_χ⟩, ⟨hm, ?_, ?_⟩, ⟨hfinal, ?_, ?_⟩⟩
    · exact hl.2.1.symm.trans hl.2.2
    · exact hl.2.1.symm.trans (hr.2.1.symm.trans hr.2.2)
    · exact hr.2.1.trans hl.2.1
    · exact hr.2.1.trans hl.2.1

def Context (spec : STS_def) : Facade.Context.{0, 0} where
  Names := (Names spec)
  DerivedNames := (DerivedNames spec)
  Rules := (PrimitiveRules spec)

abbrev derivable1 (spec : STS_def) := (Context spec).derivable1
abbrev logic_equiv (spec : STS_def) := (Context spec).logic_equiv
abbrev sepcon (spec : STS_def) := (Context spec).sepcon
abbrev andp (spec : STS_def) := (Context spec).andp
abbrev coq_prop (spec : STS_def) := (Context spec).coq_prop
abbrev emp (spec : STS_def) := (Context spec).emp
abbrev wand (spec : STS_def) := (Context spec).wand

def mstore (spec : STS_def) (p v : Int) : expr spec := fun st => ResourceCSLImpl.mstore spec p v st.st_mem
def mstore_noninit (spec : STS_def) (p : Int) : expr spec := fun st => ResourceCSLImpl.mstore_noninit spec p st.st_mem

def SeparationLogic (spec : STS_def) : SeparationLogicSig where
  toContext := (Context spec)
  mstore := (mstore spec)
  mstore_noninit := (mstore_noninit spec)
  mstore_mstore_noninit := by
    intro p v st h
    exact ResourceCSLImpl.mstore_mstore_noninit spec p v st.st_mem h
  mstore_eqm := by
    intro p v v' heq st h
    exact ResourceCSLImpl.mstore_eqm spec p v v' heq st.st_mem h
  dup_mstore_noninit := by
    intro p st h
    rcases h with ⟨left, right, hj, hl, hr⟩
    exact ResourceCSLImpl.dup_mstore_noninit spec p st.st_mem
      ⟨left.st_mem, right.st_mem, hj.1, hl, hr⟩

abbrev mstore_mstore_noninit (spec : STS_def) := (SeparationLogic spec).mstore_mstore_noninit
abbrev mstore_eqm (spec : STS_def) := (SeparationLogic spec).mstore_eqm
abbrev dup_mstore_noninit (spec : STS_def) := (SeparationLogic spec).dup_mstore_noninit

abbrev Spec (spec : STS_def) (s : FuncSig) := FunSem spec s → (Assertion spec)

def HoareExpr_raw (spec : STS_def) {R : Type} (P : Assertion spec) (c : program (resource spec) R)
    (Q : R → (Assertion spec)) : Assertion spec := fun st =>
  Hoare (fun m => P ⟨m, st.st_χ⟩) c (fun r m => Q r ⟨m, st.st_χ⟩)

def HoareExpr (spec : STS_def) {R : Type} (P : Assertion spec) (c : program (resource spec) R)
    (Q : R → (Assertion spec)) : Assertion spec := fun st =>
  ∀ frame : Assertion spec, HoareExpr_raw spec (sepcon spec P frame) c (fun r => sepcon spec (Q r) frame) st

def func_ptr_spec (spec : STS_def) {s : FuncSig} (f : Int) (S : Spec spec s) : Assertion spec := fun st =>
  f ≠ 0 ∧ ∃ F, st.st_χ s f = some F ∧ S F st

def HoareFun (spec : STS_def) (s : FuncSig) (P : ParamTuple s.1 → (Assertion spec))
    (Q : ParamTuple s.1 → RetType s.2 → (Assertion spec)) : Spec spec s := fun F st =>
  ∀ θ, HoareExpr spec (P θ) (F θ) (Q θ) st

def corable (spec : STS_def) (P : Assertion spec) : Prop :=
  ∀ st1 st2 st, join spec st1 st2 st → (P st1 ↔ P st)

theorem func_ptr_spec_mono (spec : STS_def) {s : FuncSig} (f : Int) (S1 S2 : Spec spec s)
    (h : ∀ F, derivable1 spec (S1 F) (S2 F)) :
    derivable1 spec (func_ptr_spec spec f S1) (func_ptr_spec spec f S2) := by
  rintro st ⟨hn, F, hf, hs⟩
  exact ⟨hn, F, hf, h F st hs⟩

theorem func_ptr_spec_nonzero (spec : STS_def) {s : FuncSig} (f : Int) (S : Spec spec s) :
    derivable1 spec (func_ptr_spec spec f S) (coq_prop spec (f ≠ 0)) := by
  intro st h
  exact h.1

theorem func_ptr_spec_nonzero' (spec : STS_def) {s : FuncSig} (f : Int) (S : Spec spec s) :
    derivable1 spec (func_ptr_spec spec f S) (andp spec (coq_prop spec (f ≠ 0)) (func_ptr_spec spec f S)) := by
  intro st h
  exact ⟨h.1, h⟩

theorem HoareExpr_corable (spec : STS_def) {R : Type} (P : Assertion spec) (c : program (resource spec) R)
    (Q : R → (Assertion spec)) : corable spec (HoareExpr spec P c Q) := by
  intro st1 st2 st hj
  unfold HoareExpr HoareExpr_raw
  simp only [hj.2.1]

theorem HoareFun_corable (spec : STS_def) {s : FuncSig} (P : ParamTuple s.1 → (Assertion spec))
    (Q : ParamTuple s.1 → RetType s.2 → (Assertion spec)) (F : FunSem spec s) :
    corable spec (HoareFun spec s P Q F) := by
  intro st1 st2 st hj
  exact ⟨fun h θ => (HoareExpr_corable spec (P θ) (F θ) (Q θ) st1 st2 st hj).mp (h θ),
    fun h θ => (HoareExpr_corable spec (P θ) (F θ) (Q θ) st1 st2 st hj).mpr (h θ)⟩

theorem func_ptr_spec_corable (spec : STS_def) {s : FuncSig} (f : Int) (S : Spec spec s)
    (h : ∀ F, corable spec (S F)) : corable spec (func_ptr_spec spec f S) := by
  intro st1 st2 st hj
  constructor
  · rintro ⟨hn, F, hf, hs⟩
    exact ⟨hn, F, by simpa only [hj.2.1] using hf, (h F st1 st2 st hj).mp hs⟩
  · rintro ⟨hn, F, hf, hs⟩
    exact ⟨hn, F, by simpa only [hj.2.1] using hf, (h F st1 st2 st hj).mpr hs⟩

def func_ptr_hoare (spec : STS_def) (f : Int) (s : FuncSig) (P : ParamTuple s.1 → (Assertion spec))
    (Q : ParamTuple s.1 → RetType s.2 → (Assertion spec)) : Assertion spec :=
  func_ptr_spec spec f (HoareFun spec s P Q)

theorem func_ptr_hoare_corable (spec : STS_def) {s : FuncSig} (f : Int) (P : ParamTuple s.1 → (Assertion spec))
    (Q : ParamTuple s.1 → RetType s.2 → (Assertion spec)) : corable spec (func_ptr_hoare spec f s P Q) :=
  func_ptr_spec_corable spec f _ (HoareFun_corable spec P Q)


abbrev exp (spec : STS_def) (P : α → (Assertion spec)) : Assertion spec := fun st => ∃ a, P a st
abbrev allp (spec : STS_def) (P : α → (Assertion spec)) : Assertion spec := fun st => ∀ a, P a st

theorem allp_corable (spec : STS_def) (P : α → (Assertion spec)) (h : ∀ a, corable spec (P a)) :
    corable spec (allp spec P) := by
  intro l r st hj
  exact ⟨fun hp a => (h a l r st hj).mp (hp a),
    fun hp a => (h a l r st hj).mpr (hp a)⟩

theorem HoareExpr_raw_monotone (spec : STS_def) {R : Type} {P1 P2 : Assertion spec}
    {c : program (resource spec) R} {Q1 Q2 : R → (Assertion spec)}
    (hP : derivable1 spec P2 P1) (hQ : ∀ r, derivable1 spec (Q1 r) (Q2 r)) :
    derivable1 spec (HoareExpr_raw spec P1 c Q1) (HoareExpr_raw spec P2 c Q2) := by
  intro st h
  exact ⟨fun a m1 m2 hp hc => hQ a _ (h.1 a m1 m2 (hP _ hp) hc),
    fun m hp => h.2 m (hP _ hp)⟩

theorem HoareExpr_monotone (spec : STS_def) {R : Type} {P1 P2 : Assertion spec}
    {c : program (resource spec) R} {Q1 Q2 : R → (Assertion spec)}
    (hP : derivable1 spec P2 P1) (hQ : ∀ r, derivable1 spec (Q1 r) (Q2 r)) :
    derivable1 spec (HoareExpr spec P1 c Q1) (HoareExpr spec P2 c Q2) := by
  intro st h frame
  apply HoareExpr_raw_monotone spec (P1 := sepcon spec P1 frame) (Q1 := fun r => sepcon spec (Q1 r) frame) _ _ st (h frame)
  · rintro s ⟨l, r, hj, hp, hf⟩
    exact ⟨l, r, hj, hP l hp, hf⟩
  · rintro a s ⟨l, r, hj, hq, hf⟩
    exact ⟨l, r, hj, hQ a l hq, hf⟩

instance func_ptr_spec_derivable1_Proper (spec : STS_def) {s : FuncSig} :
    Proper (respectful Eq (respectful (pointwise_relation (FunSem spec s) (derivable1 spec))
      (derivable1 spec))) (@func_ptr_spec spec s) where
  proper := by
    rintro f _ rfl S T h
    exact func_ptr_spec_mono spec f S T h

instance HoareExpr_raw_mono (spec : STS_def) {R : Type} :
    Proper (respectful (flipRel (derivable1 spec)) (respectful Eq
      (respectful (pointwise_relation R (derivable1 spec)) (derivable1 spec))))
      (@HoareExpr_raw spec R) where
  proper := by
    rintro P1 P2 hp c _ rfl Q1 Q2 hq
    exact HoareExpr_raw_monotone spec hp hq

instance HoareExpr_mono (spec : STS_def) {R : Type} :
    Proper (respectful (flipRel (derivable1 spec)) (respectful Eq
      (respectful (pointwise_relation R (derivable1 spec)) (derivable1 spec))))
      (@HoareExpr spec R) where
  proper := by
    rintro P1 P2 hp c _ rfl Q1 Q2 hq
    exact HoareExpr_monotone spec hp hq

theorem HoareExpr_exists (spec : STS_def) {A R : Type} (P : A → (Assertion spec))
    (c : program (resource spec) R) (Q : R → (Assertion spec)) :
    logic_equiv spec (HoareExpr spec (exp spec P) c Q) (allp spec (fun a => HoareExpr spec (P a) c Q)) := by
  constructor
  · intro st h x
    apply HoareExpr_monotone spec (P1 := exp spec P) (Q1 := Q) _ (fun _ _ hq => hq) st h
    intro s hp
    exact ⟨x, hp⟩
  · intro st h frame
    constructor
    · rintro a m1 m2 ⟨l, r, hj, ⟨x, hp⟩, hf⟩ hc
      exact (h x frame).1 a m1 m2 ⟨l, r, hj, hp, hf⟩ hc
    · rintro m ⟨l, r, hj, ⟨x, hp⟩, hf⟩ hc
      exact (h x frame).2 m ⟨l, r, hj, hp, hf⟩ hc

theorem HoareExpr_forget_frame (spec : STS_def) {A : Type} (P : Assertion spec)
    (c : program (resource spec) A) (Q : A → (Assertion spec)) :
    derivable1 spec (HoareExpr spec P c Q) (HoareExpr_raw spec P c Q) := by
  intro st h
  exact HoareExpr_raw_monotone spec ((Context spec).derivable1_sepcon_emp_r P)
    (fun a => (Context spec).derivable1_sepcon_emp_l (Q a)) st (h (emp spec))

theorem frame_rule_sound (spec : STS_def) {A : Type} (c : program (resource spec) A)
    (P : Assertion spec) (Q : A → (Assertion spec)) (R : Assertion spec) :
    derivable1 spec (HoareExpr spec P c Q)
      (HoareExpr spec (sepcon spec P R) c (fun a => sepcon spec (Q a) R)) := by
  intro st h frame
  exact HoareExpr_raw_monotone spec (((Context spec).logic_equiv_sepcon_assoc P R frame).2)
    (fun a => (Context spec).derivable1_sepcon_assoc1 (Q a) R frame) st (h (sepcon spec R frame))

theorem HoareFun_exists (spec : STS_def) {A : Type} {s : FuncSig}
    (P : A → ParamTuple s.1 → (Assertion spec))
    (Q : ParamTuple s.1 → RetType s.2 → (Assertion spec)) (F : FunSem spec s) :
    logic_equiv spec (HoareFun spec s (fun θ => exp spec (fun a => P a θ)) Q F)
      (allp spec (fun a => HoareFun spec s (P a) Q F)) := by
  constructor
  · intro st h a θ
    exact (HoareExpr_exists spec (fun a => P a θ) (F θ) (Q θ)).1 st (h θ) a
  · intro st h θ
    exact (HoareExpr_exists spec (fun a => P a θ) (F θ) (Q θ)).2 st (fun a => h a θ)

def resource_incl (spec : STS_def) (r1 r2 : resource spec) : Prop :=
  ∃ frame, state_join r1 frame r2

def safety_mono (spec : STS_def) {A : Type} (c : program (resource spec) A) : Prop :=
  ∀ m1, ¬ c.err m1 → ∀ m2, resource_incl spec m1 m2 → ¬ c.err m2

def frame_property (spec : STS_def) {A : Type} (c : program (resource spec) A) : Prop :=
  ∀ m a m', c.nrm m a m' → ∀ m1 m2, state_join m1 m2 m → ¬ c.err m1 →
    ∃ m1', state_join m1' m2 m' ∧ c.nrm m1 a m1'

def frame_properties (spec : STS_def) {A : Type} (c : program (resource spec) A) : Prop :=
  safety_mono spec c ∧ frame_property spec c

def funsem_frame_properties (spec : STS_def) {s : FuncSig} (F : FunSem spec s) : Prop :=
  ∀ θ, frame_properties spec (F θ)

theorem HoareExpr_raw_frame_rule (spec : STS_def) {A : Type} (c : program (resource spec) A)
    (P : Assertion spec) (Q : A → (Assertion spec)) (R : Assertion spec) (hlocal : frame_properties spec c) :
    derivable1 spec (HoareExpr_raw spec P c Q)
      (HoareExpr_raw spec (sepcon spec P R) c (fun a => sepcon spec (Q a) R)) := by
  rintro ⟨m, χ⟩ ⟨hnrm, herr⟩
  constructor
  · rintro a m0 m' ⟨⟨m1, χ1⟩, ⟨m2, χ2⟩, ⟨hj, hχ1, hχ2⟩, hp, hr⟩ hc
    change χ = χ1 at hχ1
    change χ = χ2 at hχ2
    subst χ1
    subst χ2
    obtain ⟨m1', hj', hc'⟩ := hlocal.2 m0 a m' hc m1 m2 hj (herr m1 hp)
    exact ⟨⟨m1', χ⟩, ⟨m2, χ⟩, ⟨hj', rfl, rfl⟩, hnrm a m1 m1' hp hc', hr⟩
  · rintro m0 ⟨⟨m1, χ1⟩, ⟨m2, χ2⟩, ⟨hj, hχ1, hχ2⟩, hp, _⟩ hc
    change χ = χ1 at hχ1
    subst χ1
    exact hlocal.1 m1 (herr m1 hp) m0 ⟨m2, hj⟩ hc

theorem HoareExpr_of_raw (spec : STS_def) {A : Type} (P : Assertion spec) (c : program (resource spec) A)
    (Q : A → (Assertion spec)) (hlocal : frame_properties spec c) :
    derivable1 spec (HoareExpr_raw spec P c Q) (HoareExpr spec P c Q) := by
  intro st h frame
  exact HoareExpr_raw_frame_rule spec c P Q frame hlocal st h

theorem HoareFun_conseq (spec : STS_def) {s : FuncSig} (Pbase Pderived : ParamTuple s.1 → (Assertion spec))
    (Qbase Qderived : ParamTuple s.1 → RetType s.2 → (Assertion spec))
    (hp : ∀ θ, derivable1 spec (Pderived θ) (Pbase θ))
    (hq : ∀ θ r, derivable1 spec (Qbase θ r) (Qderived θ r)) (F : FunSem spec s) :
    derivable1 spec (HoareFun spec s Pbase Qbase F) (HoareFun spec s Pderived Qderived F) := by
  intro st h θ
  exact HoareExpr_monotone spec (hp θ) (hq θ) st (h θ)

theorem HoareFun_ramification (spec : STS_def) {s : FuncSig}
    (Pbase Pderived : ParamTuple s.1 → (Assertion spec))
    (Qbase Qderived : ParamTuple s.1 → RetType s.2 → (Assertion spec))
    (hram : ∀ θ, derivable1 spec (Pderived θ)
      (sepcon spec (Pbase θ) (allp spec (fun r => wand spec (Qbase θ r) (Qderived θ r)))))
    (F : FunSem spec s) :
    derivable1 spec (HoareFun spec s Pbase Qbase F) (HoareFun spec s Pderived Qderived F) := by
  intro st h θ
  have hpost : ∀ r, (derivable1 spec)
      (sepcon spec (Qbase θ r) (allp spec (fun r' => wand spec (Qbase θ r') (Qderived θ r'))))
      (Qderived θ r) := by
    rintro r st ⟨l, rr, hj, hq, hw⟩
    exact hw r l st ((PrimitiveRules spec).join_comm _ _ _ hj) hq
  exact HoareExpr_monotone spec (hram θ) hpost st
    (frame_rule_sound spec (F θ) (Pbase θ) (Qbase θ) _ st (h θ))

def at_states (spec : STS_def) (states : spec.sts.STS_state → Prop) : expr spec :=
  fun st => ResourceCSLImpl.at_states spec states st.st_mem

def has_tokens (spec : STS_def) (tokens : TokenSet spec.sts) : expr spec :=
  fun st => ResourceCSLImpl.has_tokens spec tokens st.st_mem

end CSLImpl

/-- Resource-only logic used by the concurrent logic's Resource module. -/
structure ResourceRules (spec : STS_def) extends SeparationLogicSig where
  at_states : (spec.sts.STS_state → Prop) → toSeparationLogicSig.expr
  has_tokens : TokenSet spec.sts → toSeparationLogicSig.expr

def ResourceCSL (spec : STS_def) : ResourceRules spec where
  toSeparationLogicSig := ResourceCSLImpl.SeparationLogic spec
  at_states := ResourceCSLImpl.at_states spec
  has_tokens := ResourceCSLImpl.has_tokens spec

namespace ResourceCSL
export ResourceCSLImpl (Names DerivedNames PrimitiveRules Context mstore mstore_noninit
  mstore_mstore_noninit mstore_eqm dup_mstore_noninit at_states has_tokens)
abbrev iter_sepcon_remove_nth (spec : STS_def) := (ResourceCSL spec).iter_sepcon_remove_nth
abbrev iter_sepcon_replace_nth (spec : STS_def) := (ResourceCSL spec).iter_sepcon_replace_nth
abbrev iter_sepcon_split_remove_nth (spec : STS_def) := (ResourceCSL spec).iter_sepcon_split_remove_nth
abbrev iter_sepcon_merge_remove_nth (spec : STS_def) := (ResourceCSL spec).iter_sepcon_merge_remove_nth
abbrev iter_sepcon_split_remove_Znth (spec : STS_def) := (ResourceCSL spec).iter_sepcon_split_remove_Znth
abbrev iter_sepcon_merge_remove_Znth (spec : STS_def) := (ResourceCSL spec).iter_sepcon_merge_remove_Znth
end ResourceCSL

structure CSL (_spec : STS_def) : Type 1 where
  mk ::

def CSL.canonical (spec : STS_def) : CSL spec := .mk

abbrev CSL.Resource {spec : STS_def} (_logic : CSL spec) := ResourceCSL spec

abbrev CSL.toSeparationLogicSig {spec : STS_def} (_logic : CSL spec) :
    SeparationLogicSig := @CSLImpl.SeparationLogic spec

abbrev CSL.iter_sepcon_remove_nth {spec : STS_def} (logic : CSL spec) := logic.toSeparationLogicSig.iter_sepcon_remove_nth
abbrev CSL.iter_sepcon_replace_nth {spec : STS_def} (logic : CSL spec) := logic.toSeparationLogicSig.iter_sepcon_replace_nth
abbrev CSL.iter_sepcon_split_remove_nth {spec : STS_def} (logic : CSL spec) := logic.toSeparationLogicSig.iter_sepcon_split_remove_nth
abbrev CSL.iter_sepcon_merge_remove_nth {spec : STS_def} (logic : CSL spec) := logic.toSeparationLogicSig.iter_sepcon_merge_remove_nth
abbrev CSL.iter_sepcon_split_remove_Znth {spec : STS_def} (logic : CSL spec) := logic.toSeparationLogicSig.iter_sepcon_split_remove_Znth
abbrev CSL.iter_sepcon_merge_remove_Znth {spec : STS_def} (logic : CSL spec) := logic.toSeparationLogicSig.iter_sepcon_merge_remove_Znth

abbrev CSL.toContext {spec : STS_def} (_logic : CSL spec) := @CSLImpl.Context spec
abbrev CSL.model {spec : STS_def} (logic : CSL spec) := logic.toContext.model
abbrev CSL.expr {spec : STS_def} (logic : CSL spec) := logic.toContext.expr
abbrev CSL.join {spec : STS_def} (logic : CSL spec) := logic.toContext.join
abbrev CSL.is_unit {spec : STS_def} (logic : CSL spec) := logic.toContext.is_unit
abbrev CSL.sepcon {spec : STS_def} (logic : CSL spec) := logic.toContext.sepcon
abbrev CSL.wand {spec : STS_def} (logic : CSL spec) := logic.toContext.wand
abbrev CSL.orp {spec : STS_def} (logic : CSL spec) := logic.toContext.orp
abbrev CSL.andp {spec : STS_def} (logic : CSL spec) := logic.toContext.andp
abbrev CSL.impp {spec : STS_def} (logic : CSL spec) := logic.toContext.impp
abbrev CSL.exp {spec : STS_def} (logic : CSL spec) := logic.toContext.exp
abbrev CSL.allp {spec : STS_def} (logic : CSL spec) := logic.toContext.allp
abbrev CSL.emp {spec : STS_def} (logic : CSL spec) := logic.toContext.emp
abbrev CSL.coq_prop {spec : STS_def} (logic : CSL spec) := logic.toContext.coq_prop
abbrev CSL.truep {spec : STS_def} (logic : CSL spec) := logic.toContext.truep
abbrev CSL.derivable1 {spec : STS_def} (logic : CSL spec) := logic.toContext.derivable1
abbrev CSL.logic_equiv {spec : STS_def} (logic : CSL spec) := logic.toContext.logic_equiv

abbrev CSL.mstore {spec : STS_def} (_logic : CSL spec) := @CSLImpl.mstore spec
abbrev CSL.mstore_noninit {spec : STS_def} (_logic : CSL spec) :=
  CSLImpl.mstore_noninit spec
abbrev CSL.mstore_mstore_noninit {spec : STS_def} (_logic : CSL spec) :=
  CSLImpl.mstore_mstore_noninit spec
abbrev CSL.mstore_eqm {spec : STS_def} (_logic : CSL spec) :=
  CSLImpl.mstore_eqm spec
abbrev CSL.dup_mstore_noninit {spec : STS_def} (_logic : CSL spec) :=
  CSLImpl.dup_mstore_noninit spec
abbrev CSL.at_states {spec : STS_def} (_logic : CSL spec) := @CSLImpl.at_states spec
abbrev CSL.has_tokens {spec : STS_def} (_logic : CSL spec) := @CSLImpl.has_tokens spec

abbrev CSL.ParamSig {spec : STS_def} (_logic : CSL spec) := @CSLImpl.ParamSig
abbrev CSL.FuncSig {spec : STS_def} (_logic : CSL spec) := @CSLImpl.FuncSig
abbrev CSL.RetType {spec : STS_def} (_logic : CSL spec) := @CSLImpl.RetType
abbrev CSL.ParamTuple {spec : STS_def} (_logic : CSL spec) := @CSLImpl.ParamTuple
abbrev CSL.resource {spec : STS_def} (_logic : CSL spec) := @CSLImpl.resource spec
abbrev CSL.FunSem {spec : STS_def} (_logic : CSL spec) := @CSLImpl.FunSem spec
abbrev CSL.FunEnv {spec : STS_def} (_logic : CSL spec) := @CSLImpl.FunEnv spec
abbrev CSL.Assertion {spec : STS_def} (_logic : CSL spec) := @CSLImpl.Assertion spec
abbrev CSL.Spec {spec : STS_def} (_logic : CSL spec) := @CSLImpl.Spec spec
abbrev CSL.HoareExpr_raw {spec : STS_def} (_logic : CSL spec) := @CSLImpl.HoareExpr_raw spec
abbrev CSL.HoareExpr {spec : STS_def} (_logic : CSL spec) := @CSLImpl.HoareExpr spec
abbrev CSL.func_ptr_spec {spec : STS_def} (_logic : CSL spec) := @CSLImpl.func_ptr_spec spec
abbrev CSL.HoareFun {spec : STS_def} (_logic : CSL spec) := @CSLImpl.HoareFun spec
abbrev CSL.corable {spec : STS_def} (_logic : CSL spec) := @CSLImpl.corable spec
abbrev CSL.func_ptr_spec_mono {spec : STS_def} (_logic : CSL spec) := @CSLImpl.func_ptr_spec_mono spec
abbrev CSL.func_ptr_spec_derivable1_Proper {spec : STS_def} (_logic : CSL spec) :=
  @CSLImpl.func_ptr_spec_derivable1_Proper spec
abbrev CSL.func_ptr_spec_nonzero {spec : STS_def} (_logic : CSL spec) := @CSLImpl.func_ptr_spec_nonzero spec
abbrev CSL.func_ptr_spec_nonzero' {spec : STS_def} (_logic : CSL spec) := @CSLImpl.func_ptr_spec_nonzero' spec
abbrev CSL.HoareExpr_corable {spec : STS_def} (_logic : CSL spec) := @CSLImpl.HoareExpr_corable spec
abbrev CSL.HoareFun_corable {spec : STS_def} (_logic : CSL spec) := @CSLImpl.HoareFun_corable spec
abbrev CSL.func_ptr_spec_corable {spec : STS_def} (_logic : CSL spec) := @CSLImpl.func_ptr_spec_corable spec
abbrev CSL.func_ptr_hoare {spec : STS_def} (_logic : CSL spec) := @CSLImpl.func_ptr_hoare spec
abbrev CSL.func_ptr_hoare_corable {spec : STS_def} (_logic : CSL spec) := @CSLImpl.func_ptr_hoare_corable spec
abbrev CSL.allp_corable {spec : STS_def} (_logic : CSL spec) {α : Type} := @CSLImpl.allp_corable α spec
abbrev CSL.HoareExpr_raw_mono {spec : STS_def} (_logic : CSL spec) := @CSLImpl.HoareExpr_raw_mono spec
abbrev CSL.HoareExpr_mono {spec : STS_def} (_logic : CSL spec) := @CSLImpl.HoareExpr_mono spec
abbrev CSL.HoareExpr_exists {spec : STS_def} (_logic : CSL spec) := @CSLImpl.HoareExpr_exists spec
abbrev CSL.HoareExpr_forget_frame {spec : STS_def} (_logic : CSL spec) := @CSLImpl.HoareExpr_forget_frame spec
abbrev CSL.frame_rule_sound {spec : STS_def} (_logic : CSL spec) := @CSLImpl.frame_rule_sound spec
abbrev CSL.HoareFun_exists {spec : STS_def} (_logic : CSL spec) := @CSLImpl.HoareFun_exists spec
abbrev CSL.resource_incl {spec : STS_def} (_logic : CSL spec) := @CSLImpl.resource_incl spec
abbrev CSL.safety_mono {spec : STS_def} (_logic : CSL spec) := @CSLImpl.safety_mono spec
abbrev CSL.frame_property {spec : STS_def} (_logic : CSL spec) := @CSLImpl.frame_property spec
abbrev CSL.frame_properties {spec : STS_def} (_logic : CSL spec) := @CSLImpl.frame_properties spec
abbrev CSL.funsem_frame_properties {spec : STS_def} (_logic : CSL spec) := @CSLImpl.funsem_frame_properties spec
abbrev CSL.HoareExpr_raw_frame_rule {spec : STS_def} (_logic : CSL spec) := @CSLImpl.HoareExpr_raw_frame_rule spec
abbrev CSL.HoareExpr_of_raw {spec : STS_def} (_logic : CSL spec) := @CSLImpl.HoareExpr_of_raw spec
abbrev CSL.HoareFun_conseq {spec : STS_def} (_logic : CSL spec) := @CSLImpl.HoareFun_conseq spec
abbrev CSL.HoareFun_ramification {spec : STS_def} (_logic : CSL spec) := @CSLImpl.HoareFun_ramification spec

def naive_S : STS where
  token := PEmpty
  STS_state := PEmpty
  Transition := fun _ _ => False
  InvownedToken := fun _ _ => False

def STS_naive : STS_def := ⟨naive_S⟩

end SimpleC.SL.ConAssertion
