import SimpleC.SL.SeparationLogic

open SimpleC.SL.SeparationLogic

-- Paired with Rocq SeparationLogic/EndianBindingTests.v. These test the public
-- Rules bindings (not merely the standalone endian implementations).
example : naive_C_Rules.n_bytes_to_Z 2 #v[1, 2] = 258 := by decide
example : naive_C_Rules32.n_bytes_to_Z 2 #v[1, 2] = 258 := by decide
example : naive_C_Rules64.n_bytes_to_Z 2 #v[1, 2] = 258 := by decide
example : Snaive_C_Rules.n_bytes_to_Z 2 #v[1, 2] = 513 := by decide
example : Snaive_C_Rules32.n_bytes_to_Z 2 #v[1, 2] = 513 := by decide
example : Snaive_C_Rules64.n_bytes_to_Z 2 #v[1, 2] = 513 := by decide

example : naive_C_Rules.Z_to_n_bytes 258 2 = #v[1, 2] := by decide
example : naive_C_Rules32.Z_to_n_bytes 258 2 = #v[1, 2] := by decide
example : naive_C_Rules64.Z_to_n_bytes 258 2 = #v[1, 2] := by decide
example : Snaive_C_Rules.Z_to_n_bytes 258 2 = #v[2, 1] := by decide
example : Snaive_C_Rules32.Z_to_n_bytes 258 2 = #v[2, 1] := by decide
example : Snaive_C_Rules64.Z_to_n_bytes 258 2 = #v[2, 1] := by decide

example : naive_C_Rules.ptr_size = 4 := rfl
example : naive_C_Rules32.ptr_size = 4 := rfl
example : naive_C_Rules64.ptr_size = 8 := rfl
example : Snaive_C_Rules.ptr_size = 4 := rfl
example : Snaive_C_Rules32.ptr_size = 4 := rfl
example : Snaive_C_Rules64.ptr_size = 8 := rfl
