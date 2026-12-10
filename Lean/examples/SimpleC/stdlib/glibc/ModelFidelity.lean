import SimpleC.stdlib.glibc.memmove_contract_lib
import SimpleC.stdlib.glibc.strlen_word_lib
import SimpleC.stdlib.glibc.horspool_memmem_rel_lib
import SimpleC.stdlib.glibc.strstr_tw_bridge_lib
import SimpleC.stdlib.glibc.two_way_rel_lib
import SimpleC.stdlib.musl.strstr_rel_lib
import SimpleC.stdlib.musl.monad.search_cursor_refinement

/- Executable acceptance examples for the selected model surface, not proofs
   of the generated C verification conditions. Source evidence is recorded
   in diagnostics/proof-repair-20261202/lean-stdlib-source-contracts.log. -/
namespace SimpleC.stdlib.glibc.ModelFidelity
open AUXLib MonadLib
open SimpleC.stdlib.glibc.memmove_model SimpleC.stdlib.glibc.memmove_lib
open SimpleC.stdlib.glibc.strlen_word_lib SimpleC.stdlib.glibc.strlen_memory
open SimpleC.stdlib.glibc.horspool_memmem_lib
open SimpleC.stdlib.musl.monad.search_cursor_refinement
open scoped CoqZ

universe u v
example (A : Type u) (B : Type v) (a : A) (b : B) :
    two_way_rel_lib.maketuple a b = (a, b) := rfl
example (A : Type u) (B : Type v) (f : A → B) (a : A) :
    two_way_rel_lib.applyf f a = f a := rfl
set_option pp.universes true in
#check @two_way_rel_lib.maketuple (Type 1) (Type 2)
set_option pp.universes true in
#check @two_way_rel_lib.applyf (Type 1) (Type 2)
example : two_way_rel_lib.maxsuf_state = (((Int × Int) × Int) × Int) := rfl
example (i j k p : Int) :
    (match ((((i, j), k), p) : two_way_rel_lib.maxsuf_state) with
      | (((first, _), _), _) => first) = i := rfl
example (text patn : List Int) (pos : Int) :
    two_way_rel_lib.first_occur text patn pos =
      (two_way_rel_lib.no_occur text patn pos ∧ sublist pos (pos + Zlength patn) text = patn) := rfl
example (needle : List Int) :
    two_way_rel_lib.maxsuf_fwd needle =
      two_way_rel_lib.maxsuf_cal compare needle (((-1, 0), 1), 1) := rfl
example (base ptr stride : Int) :
    two_way_rel_lib.uchar_ptr_option_repr base ptr stride =
      (if ptr = 0 then none else some (Z.div (ptr - base) stride)) := rfl
example : two_way_rel_lib.uchar_ptr_option_repr 0 5 (-2) = some (-3) := by
  unfold two_way_rel_lib.uchar_ptr_option_repr Z.div
  decide
example : two_way_rel_lib.uchar_ptr_option_repr 0 5 0 = some 0 := by
  unfold two_way_rel_lib.uchar_ptr_option_repr Z.div
  decide
example : two_way_rel_lib.uchar_ptr_option_repr 3 0 (-2) = none := by
  unfold two_way_rel_lib.uchar_ptr_option_repr Z.div
  decide

example (m : mm_memory) (s d n a : Int) :
    mm_snapshot m s d n a = (if d ≤ a ∧ a < d + n then m (s + a - d) else m a) := rfl
example (m : mm_memory) (base len : Int) :
    mm_cells base len m = (List.range len.toNat).map (fun k => m (base + Int.ofNat k)) := rfl
example : hp_hash 1 0 = 248 := by decide
example (previous current : Int) :
    hp_hash previous current = Z.modulo (current - 8 * previous) 256 := by
  exact (Int.fmod_eq_emod_of_nonneg _ (by decide : (0 : Int) ≤ 256)).symm
example (c : Int) : c / 64 = Z.div c 64 := by
  exact (Int.fdiv_eq_ediv_of_nonneg c (by decide : (0 : Int) ≤ 64)).symm
example (c : Int) : c % 64 = Z.modulo c 64 := by
  exact (Int.fmod_eq_emod_of_nonneg c (by decide : (0 : Int) ≤ 64)).symm
example : StrlenLittleEndian.memory.Arch.ptr_size = 8 := rfl
example : StrlenLittleEndian.memory.Arch.addr_max_unsigned = 18446744073709551615 := rfl
example : StrlenLittleEndian.memory.Endian = SimpleC.SL.CArch.LittleEndian := rfl
example : SimpleC.SL.CArch.LittleEndian.n_bytes_to_Z 2 ⟨#[1, 2], rfl⟩ = 513 := rfl
example (w i : Int) : sl_suffix w i = Z.div w (Z.pow 256 i) := rfl
example : sl_suffix 256 (-1) = 0 := by decide
example : StrlenLittleEndian.valid_string [255] :=
  AUXLib.Forall.cons (by unfold StrlenLittleEndian.valid_char; decide) AUXLib.Forall.nil
example : ¬ StrlenLittleEndian.valid_string [0] := by
  intro h
  cases h with
  | cons h _ => exact (by unfold StrlenLittleEndian.valid_char; decide : ¬ StrlenLittleEndian.valid_char 0) h
example (hay : List Int) (c base result : Int) :
    SimpleC.stdlib.musl.strstr_rel_lib.strchr_result hay c base result =
      ((result = 0 ∧ ∀ i, ¬ SimpleC.stdlib.musl.strstr_rel_lib.first_byte_at hay (Z.land c 255) i) ∨
       (∃ i, SimpleC.stdlib.musl.strstr_rel_lib.first_byte_at hay (Z.land c 255) i ∧
         result = base + i ∧ result ≠ 0)) := rfl
example (text patn : List Int) (cut p remembered pos memory : Int) :
    search_cursor text patn cut p remembered pos memory =
      (∃ periodic q, cursor_config periodic patn p q memory remembered ∧
       ∀ X : Option Int → Unit → Prop,
         safeExec ATrue (SimpleC.stdlib.musl.monad.two_way_rel_lib.two_way_generic_prog text patn) X →
         safeExec ATrue (cursor_program periodic text patn cut q pos memory) X) := rfl

#print axioms two_way_rel_lib.maketuple
#print axioms two_way_rel_lib.critical_factorization_prog
#print axioms two_way_rel_lib.generic_match_periodic_from
#print axioms ObjectString.store_string
#print axioms SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator
#print axioms SimpleC.stdlib.musl.strstr_rel_lib.strstr_result
#print axioms search_cursor

end SimpleC.stdlib.glibc.ModelFidelity
