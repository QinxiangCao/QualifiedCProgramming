import SimpleC.Common.COps
import SimpleC.CSE.CExprValHelper

open SimpleC.Common.COps SimpleC.CSE.CExprValHelper
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes
open SimpleC.SL.Mem SimpleC.SL.CArch SimpleC.SL.SeparationLogic

example : assign_binop CO_ASSIGN = none := rfl
example : assign_binop CO_SHR_ASSIGN = some CO_SHR := rfl
example (a : addr) (m : mem) : load_mem_n_bytes a 0 m = some #v[] := rfl
example : load_mem_by_type 0 (CT_basic CT_bool) (fun _ => .Noninit) = none := rfl
example : load_mem_by_type 0 (CT_basic CT_bool) (fun _ => .value 73) = some 1 := by decide
example : load_mem_by_type 0 (CT_basic (CT_int Signed I8)) (fun _ => .value 255) = some (-1) := by decide
example : load_mem_by_type_of_ptr_size 2 0 (CT_pointer (CT_basic CT_void))
    (fun a => if a = 1 then .value 1 else .value 2) = some 513 := by decide
example : load_mem_by_type64 0 (CT_pointer (CT_basic CT_void))
    (store_mem_by_type64 (CT_pointer (CT_basic CT_void)) 0 4294967297 empty_mem) =
      some 4294967297 := by decide
example : load_mem_by_type 0 (CT_pointer (CT_basic CT_void))
    (store_mem_by_type (CT_pointer (CT_basic CT_void)) 0 4294967297 empty_mem) =
      some 1 := by decide
example : store_mem_noninit_by_length 10 2 empty_mem 11 = .Noninit := rfl
example : store_mem_noninit_by_length 10 2 empty_mem 12 = .Noperm := rfl
example : val_signed_compute1 (· + ·) 127 1 (-128) 127 = none := rfl
example : val_signed_compute2 Z.quot (-128) (-1) (-128) = none := rfl
example : val_unsigned_compute2 Z.quot 1 0 = none := rfl
example : val_signed_shl 1 (-1) 8 = none := rfl
example : val_unsigned_shl 255 1 8 = some 253 := by decide
example : val_unsigned_shr 2 (-1) 8 = some 0 := by decide

#print axioms store_bytes_load_same
#print axioms store_bytes_Z_load_same
