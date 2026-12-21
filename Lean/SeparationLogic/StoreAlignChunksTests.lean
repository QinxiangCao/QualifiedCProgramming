import SimpleC.SL.SeparationLogic
import Lean.Util.CollectAxioms

set_option autoImplicit false

namespace StoreAlignChunksTests
open SimpleC.SL.CArch SimpleC.SL.CommonAssertion
open SimpleC.SL.StoreAux SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC

-- No default architecture, endian, C environment, or allocation assumption is
-- hidden in the empty-padding rule.
theorem zero_core_signature (arch : CArchSig) (rules : SeparationLogicSig) :
    rules.derivable1 rules.emp (DerivedPredSig.store_align_n arch rules 0) :=
  @StoreLibSig.emp_to_store_align_zero arch rules

theorem zero_facade_signature [s : SacContext] [a : SacArchContext] :
    s.CRules.derivable1 s.CRules.emp
      (DerivedPredSig.store_align_n a.Arch s.CRules 0) :=
  @emp_to_store_align_zero s a

-- Exact Coq signature: arbitrary signed sizes, caller architecture and rules.
theorem core_signature (arch : CArchSig) (rules : SeparationLogicSig)
    (head : Int) (tail : List Int) :
    rules.derivable1 (StoreLibSig.store_align_chunks (Arch := arch) rules head tail)
      (DerivedPredSig.store_align_n arch rules
        (StoreLibSig.store_align_chunks_size head tail)) :=
  @StoreLibSig.store_align_chunks_merge arch rules head tail

theorem empty_tail (arch : CArchSig) (rules : SeparationLogicSig) (head : Int) :
    StoreLibSig.store_align_chunks (Arch := arch) rules head [] =
      DerivedPredSig.store_align_n arch rules head := rfl

theorem cons_tail (arch : CArchSig) (rules : SeparationLogicSig)
    (head n : Int) (tail : List Int) :
    StoreLibSig.store_align_chunks (Arch := arch) rules head (n :: tail) =
      rules.sepcon (DerivedPredSig.store_align_n arch rules head)
        (StoreLibSig.store_align_chunks (Arch := arch) rules n tail) := rfl

def size_signature : Int → List Int → Int := @StoreLibSig.store_align_chunks_size
theorem empty_size (head : Int) : size_signature head [] = head := rfl
theorem cons_size (head n : Int) (tail : List Int) :
    size_signature head (n :: tail) = head + size_signature n tail := rfl
theorem signed_size : size_signature (-4) [0, 7, -2] = 1 := rfl

theorem signed_merge (arch : CArchSig) (rules : SeparationLogicSig) :
    rules.derivable1 (StoreLibSig.store_align_chunks (Arch := arch) rules (-4) [0, 7, -2])
      (DerivedPredSig.store_align_n arch rules 1) :=
  StoreLibSig.store_align_chunks_merge rules (-4) [0, 7, -2]

-- The empty-tail case still retains a negative head; it must not be rewritten
-- to emp, truncated to zero, or made dependent on a nonnegativity hypothesis.
theorem negative_empty_tail (arch : CArchSig) (rules : SeparationLogicSig) :
    StoreLibSig.store_align_chunks (Arch := arch) rules (-3) [] =
      DerivedPredSig.store_align_n arch rules (-3) := rfl

theorem negative_empty_merge (arch : CArchSig) (rules : SeparationLogicSig) :
    rules.derivable1 (StoreLibSig.store_align_chunks (Arch := arch) rules (-3) [])
      (DerivedPredSig.store_align_n arch rules (-3)) :=
  @StoreLibSig.store_align_chunks_merge arch rules (-3) []

-- No CEnv or endianness binder is needed for this operation.
theorem facade_signature [s : SacContext] [a : SacArchContext]
    (head : Int) (tail : List Int) :
    SacContext.rules.derivable1 (@store_align_chunks s a head tail)
      (DerivedPredSig.store_align_n SacContext.arch SacContext.rules
        (store_align_chunks_size head tail)) :=
  @store_align_chunks_merge s a head tail

theorem aggregate_signature (rules : AggregateRules) (head : Int) (tail : List Int) :
    rules.derivable1 (rules.store_align_chunks head tail)
      (DerivedPredSig.store_align_n rules.Arch rules.toSeparationLogicSig
        (store_align_chunks_size head tail)) :=
  rules.store_align_chunks_merge head tail

section Narrow
local instance : SacContext := ⟨Snaive_C_Rules32⟩
local instance : SacArchContext := ⟨Arch32⟩
theorem emp32 : SacContext.rules.emp |--
    DerivedPredSig.store_align_n Arch32 SacContext.rules 0 :=
  emp_to_store_align_zero

theorem merge32 : store_align_chunks 0 [4, 0, 8] |--
    DerivedPredSig.store_align_n Arch32 SacContext.rules 12 :=
  store_align_chunks_merge 0 [4, 0, 8]
end Narrow

section Wide
local instance : SacContext := ⟨Snaive_C_Rules64⟩
local instance : SacArchContext := ⟨Arch64⟩
theorem emp64 : SacContext.rules.emp |--
    DerivedPredSig.store_align_n Arch64 SacContext.rules 0 :=
  emp_to_store_align_zero

theorem merge64 : store_align_chunks 0 [8, 0, 4] |--
    DerivedPredSig.store_align_n Arch64 SacContext.rules 12 :=
  store_align_chunks_merge 0 [8, 0, 4]
theorem empty64 : store_align_chunks 0 [] |--
    DerivedPredSig.store_align_n Arch64 SacContext.rules 0 :=
  store_align_chunks_merge 0 []
end Wide

open Lean Elab Command in
run_cmd do
  let roots := #[``StoreLibSig.store_align_chunks, ``StoreLibSig.store_align_chunks_size,
    ``StoreLibSig.store_align_chunks_merge, ``core_signature, ``signed_merge,
    ``StoreLibSig.emp_to_store_align_zero, ``zero_core_signature,
    ``zero_facade_signature, ``negative_empty_tail, ``negative_empty_merge,
    ``facade_signature, ``aggregate_signature, ``emp32, ``emp64,
    ``merge32, ``merge64, ``empty64]
  let env ← getEnv
  let (_, state) := ((roots.forM Lean.CollectAxioms.collect).run env).run {}
  for ax in state.axioms do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Alignment chunks declarations depend on {ax}"
  logInfo "Alignment chunks: generic signatures, 32/64-bit applications and axiom audit passed"

end StoreAlignChunksTests
