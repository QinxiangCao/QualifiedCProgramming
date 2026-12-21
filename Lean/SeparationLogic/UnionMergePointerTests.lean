import SimpleC.SL.CNotation

open SimpleC.SL.CNotation SimpleC.SL.CommonAssertion SimpleC.SL.CArch
open scoped SimpleC

example [CEnv] [arch : SacArchContext] :
    sizeof(PTR) = arch.Arch.ptr_size_Z := sizeof_ptr

section
local instance : SacArchContext := ⟨Arch64⟩
example : sizeof(PTR) = 8 := by
  normalize_ptr_size
  rfl

-- A mismatched explicit CEnv must not be silently replaced by EmptyCEnv.
local instance : CEnv := emptyCEnvOfPtrSize 4
example : sizeof_front_end_type? FET_ptr = none := rfl
example : sizeof(PTR) = 8 := rfl
example : eval_addr_expr (RE_add_pi (RE_const 0 FET_ptr) 1) = 8 := rfl
example : sizeof_front_end_type FET_int = 4 := rfl
end

section
-- The active 32-bit instance wins. The older, compatible 64-bit one must not
-- override the selected ABI.
local instance (priority := low) : SacArchContext := ⟨Arch64⟩
local instance : SacArchContext := ⟨Arch32⟩
local instance : CEnv := emptyCEnvOfPtrSize 8
example : sizeof_front_end_type? FET_ptr = none := rfl
example : sizeof(PTR) = 4 := rfl
example : sizeof_front_end_type FET_ptr = 4 := rfl
end

example : @sizeof_front_end_type? (emptyCEnvOfPtrSize 16) ⟨Arch32⟩ FET_ptr = none := rfl

example (arch : CArchSig) : arch.ptr_size_Z = Int.ofNat arch.ptr_size := by
  eval_ptr_size
  rfl
