import SimpleC.stdlib.glibc.strlen_memory

namespace SimpleC.stdlib.glibc.strlen_word_lib
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.SeparationLogic
open SimpleC.stdlib.glibc.strlen_memory
open scoped SimpleC.SL.SAC CoqZ
local instance : SacContext := ⟨StrlenLittleEndian.memory⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch64⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.LittleEndian⟩

def sl_addr (p : Int) := p
namespace ObjectString
noncomputable def store_string (s capacity : Int) (m : List Int) : Assertion :=
  EX tail : List Int,
    “StrlenLittleEndian.valid_string m” &&
    StrlenLittleEndian.memory.UCharArray.full s capacity (m ++ 0 :: tail)
noncomputable def store_string_exact (s : Int) (m : List Int) : Assertion :=
  store_string s (Zlength m + 1) m
end ObjectString
def sl_word_matches (w : Int) (bytes : List Int) (offset : Int) : Prop :=
  ∀ j : Int, 0 ≤ j ∧ j < 8 → Z.modulo (Z.div w (Z.pow 256 j)) 256 = Znth (offset + j) bytes 0
def sl_suffix (w i : Int) : Int := Z.div w (Z.pow 256 i)
def sl_byte (w i : Int) : Int := Z.modulo (sl_suffix w i) 256
def sl_found (w start r : Int) : Prop :=
  (start ≤ r ∧ r ≤ 8) ∧
  (∀ i, start ≤ i ∧ i < r → sl_byte w i ≠ 0) ∧
  (r < 8 → sl_byte w r = 0)

end SimpleC.stdlib.glibc.strlen_word_lib
