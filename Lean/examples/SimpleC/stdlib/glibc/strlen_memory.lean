import SimpleC.SL.LeanPrinterPrelude

namespace SimpleC.stdlib.glibc.strlen_memory.StrlenLittleEndian
open SimpleC.SL.SeparationLogic
/- The selected model surface of the Coq module instantiated at Arch64/LittleEndian.
   Other exported library lemmas are outside this goal-support migration. -/
def memory : AggregateRules :=
  { naive_C_Rules with Arch := SimpleC.SL.CArch.Arch64, Endian := SimpleC.SL.CArch.LittleEndian }
def valid_char (z : Int) : Prop := 0 < z ∧ z < 256
def valid_string (s : List Int) : Prop := AUXLib.Forall valid_char s
end SimpleC.stdlib.glibc.strlen_memory.StrlenLittleEndian
