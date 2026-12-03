import SimpleC.SL.ConAssertion

namespace ConAssertionTests

open AUXLib
open CompCert
open SimpleC.SL.Mem
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.DerivedPredSigCompat
open SimpleC.SL.ConAssertion
open scoped SimpleC.SL.SAC

#check STS
#check TokenSet
#check STS_state_transition
#check Lstate
#check Lstate_eq_split
#check TokenSet_join
#check valid_transtion
#check valid_Lstate
#check transtion_disjoint_preserved
#check transition_token_preserved
#check STS_state_join
#check state_join
#check valid_state_join
#check rely_closed
#check Closed_transition
#check keep_rely_closed
#check state_empty
#check empty_state
#check empty_state_is_empty
#check STS_def
#check CSL
#check CSL.canonical
#check naive_S
#check STS_naive

#check CSLImpl.Names
#check CSLImpl.DerivedNames
#check CSLImpl.PrimitiveRules
#check CSLImpl.Context
#check CSLImpl.mstore
#check CSLImpl.mstore_noninit
#check CSLImpl.mstore_mstore_noninit
#check CSLImpl.mstore_eqm
#check CSLImpl.dup_mstore_noninit
#check CSLImpl.at_states
#check CSLImpl.has_tokens

def NaiveCSL : CSL STS_naive := CSL.canonical STS_naive

local instance : SacContext := ⟨NaiveCSL.toSeparationLogicSig⟩

example (spec : STS_def) (logic : CSL spec) :
    logic.toSeparationLogicSig = CSLImpl.SeparationLogic spec := rfl

example (spec : STS_def) (logic : CSL spec) :
    logic.at_states = CSLImpl.at_states spec := rfl

example (spec : STS_def) (logic : CSL spec) :
    logic.has_tokens = CSLImpl.has_tokens spec := rfl

example {S : STS} (transition : STS_state_transition S)
    (hpreserved : transition_token_preserved transition)
    (s1 s2 : S.STS_state) (token1 token2 frame : TokenSet S)
    (htransition : transition (s1, token1) (s2, token2)) :
    TokenSet_join token1 (S.InvownedToken s1) frame ↔
      TokenSet_join token2 (S.InvownedToken s2) frame :=
  hpreserved s1 s2 token1 token2 frame htransition

example (state : NaiveCSL.model) :
    NaiveCSL.join state ⟨empty_state, state.st_χ⟩ state := by
  exact ⟨⟨mem_join_emp2 state.st_mem.s_mem,
    ⟨Sets_equiv_symm (Sets_union_empty state.st_mem.s_token),
      Sets_intersect_empty state.st_mem.s_token⟩,
    Sets_equiv_symm (Sets_intersect_full state.st_mem.s_STS)⟩, rfl, rfl⟩

example (χ : NaiveCSL.FunEnv) : NaiveCSL.is_unit ⟨empty_state, χ⟩ :=
  empty_state_is_empty

def byteState (p value : Int) : NaiveCSL.model where
  st_mem := ⟨single_byte_mem p value, Sets.full, Sets.empty⟩
  st_χ := fun _ _ => none

example (p value : Int) : NaiveCSL.mstore p value (byteState p value) := by
  exact ⟨value, Byte.eqm_refl value, rfl, Sets_equiv_refl _, Sets_equiv_refl _⟩

example (p value : Int) : NaiveCSL.mstore p value |-- NaiveCSL.mstore_noninit p := by
  exact NaiveCSL.mstore_mstore_noninit p value

example (p value : Int) : NaiveCSL.mstore p value |-- EX stored, NaiveCSL.mstore p stored := by
  Exists value
  entailer!

example (χ : NaiveCSL.FunEnv) : NaiveCSL.at_states Sets.full ⟨empty_state, χ⟩ := by
  exact ⟨rfl, Sets_equiv_refl _, Sets_equiv_refl _⟩

example (χ : NaiveCSL.FunEnv) : NaiveCSL.has_tokens Sets.empty
    ⟨⟨empty_mem, Sets.empty, Sets.empty⟩, χ⟩ := by
  exact ⟨rfl, Sets_equiv_refl _, Sets_equiv_refl _⟩

#print axioms SimpleC.SL.ConAssertion.Lstate_eq_split
#print axioms SimpleC.SL.ConAssertion.valid_state_join
#print axioms SimpleC.SL.ConAssertion.keep_rely_closed
#print axioms SimpleC.SL.ConAssertion.CSLImpl.PrimitiveRules
#print axioms SimpleC.SL.ConAssertion.CSLImpl.dup_mstore_noninit

section FunctionPointers
open MonadLib SimpleC.Common.CTypes SimpleC.CoreLang.CTypes

variable (spec : STS_def) (logic : CSL spec)

example : logic.Resource.model = Lstate spec.sts := rfl

example {s : CSLImpl.FuncSig} :
    Proper (respectful Eq (respectful (pointwise_relation (CSLImpl.FunSem spec s)
      (logic.derivable1)) logic.derivable1)) (@CSLImpl.func_ptr_spec spec s) := inferInstance

example {R : Type} :
    Proper (respectful (flipRel logic.derivable1) (respectful Eq
      (respectful (pointwise_relation R logic.derivable1) logic.derivable1)))
      (@CSLImpl.HoareExpr_raw spec R) := inferInstance

example {R : Type} :
    Proper (respectful (flipRel logic.derivable1) (respectful Eq
      (respectful (pointwise_relation R logic.derivable1) logic.derivable1)))
      (@CSLImpl.HoareExpr_raw spec R) := @CSLImpl.HoareExpr_raw_mono spec R

example {R : Type} :
    Proper (respectful (flipRel logic.derivable1) (respectful Eq
      (respectful (pointwise_relation R logic.derivable1) logic.derivable1)))
      (@CSLImpl.HoareExpr spec R) := inferInstance

example {R : Type} :
    Proper (respectful (flipRel logic.derivable1) (respectful Eq
      (respectful (pointwise_relation R logic.derivable1) logic.derivable1)))
      (@CSLImpl.HoareExpr spec R) := @CSLImpl.HoareExpr_mono spec R

-- Joining resources cannot change the function environment.
example (left right result : logic.model) (hj : logic.join left right result) :
    left.st_χ = right.st_χ := hj.2.1.symm.trans hj.2.2

example (left right result : logic.model) (hne : left.st_χ ≠ right.st_χ) :
    ¬ logic.join left right result := fun hj => hne (hj.2.1.symm.trans hj.2.2)

example {s : logic.FuncSig} (S : logic.Spec s) (st : logic.model) :
    ¬ logic.func_ptr_spec 0 S st := fun h => h.1 rfl

example {s : logic.FuncSig} (f : Int) (S : logic.Spec s) (st : logic.model)
    (hmissing : st.st_χ s f = none) : ¬ logic.func_ptr_spec f S st := by
  rintro ⟨_, F, hf, _⟩
  rw [hmissing] at hf
  contradiction

-- Return preserves arbitrary assertions, including STS states and tokens,
-- and every disjoint frame, in every shared environment.
theorem return_spec (P : logic.Assertion) (st : logic.model) :
    logic.HoareExpr P (MonadErr.ret ()) (fun _ => P) st := by
  intro frame
  constructor
  · rintro _ _ _ hp ⟨rfl, rfl⟩
    exact hp
  · intro _ _ hfalse
    exact hfalse

example (states : spec.sts.STS_state → Prop) (tokens : TokenSet spec.sts)
    (frame : logic.Assertion) (st : logic.model) :
    logic.HoareExpr
      (logic.sepcon (logic.sepcon (logic.at_states states) (logic.has_tokens tokens)) frame)
      (MonadErr.ret ())
      (fun _ => logic.sepcon (logic.sepcon (logic.at_states states) (logic.has_tokens tokens)) frame) st :=
  logic.frame_rule_sound _ _ _ frame st (return_spec spec logic _ st)

def voidSig : CSLImpl.FuncSig := ([], .CT_basic .CT_void)

example (f : Int) (st : logic.model) (hn : f ≠ 0)
    (hf : st.st_χ voidSig f = some (fun _ => MonadErr.ret ())) (P : logic.Assertion) :
    logic.func_ptr_hoare f voidSig (fun _ => P) (fun _ _ => P) st := by
  refine ⟨hn, (fun _ => MonadErr.ret ()), hf, ?_⟩
  intro _
  exact return_spec spec logic P st

example {s : logic.FuncSig} (f : Int) (P : logic.ParamTuple s.1 → logic.Assertion)
    (Q : logic.ParamTuple s.1 → logic.RetType s.2 → logic.Assertion)
    (left right result : logic.model) (hj : logic.join left right result) :
    logic.func_ptr_hoare f s P Q left ↔ logic.func_ptr_hoare f s P Q result :=
  logic.func_ptr_hoare_corable f P Q left right result hj

#print axioms CSLImpl.HoareExpr_corable
#print axioms CSLImpl.frame_rule_sound
#print axioms CSLImpl.HoareExpr_raw_frame_rule
#print axioms CSLImpl.HoareFun_ramification
#print axioms return_spec
end FunctionPointers

end ConAssertionTests
