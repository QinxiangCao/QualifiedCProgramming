import SimpleC.CSE.AsrtDenote
import SimpleC.CSE.CExprValHelper

namespace SimpleC.CSE.SoundLemma

open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.Mem SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic SimpleC.CSE.CExprValHelper

theorem signed_last_nbits_mod (v n : Int) (_hn : 0 ≤ n) :
    signed_last_nbits (Z.modulo v (Z.pow 2 n)) n = signed_last_nbits v n := by
  simp only [signed_last_nbits, Z.modulo, Int.fmod_fmod]

theorem unsigned_last_nbits_mod (v n : Int) (_hn : 0 ≤ n) :
    unsigned_last_nbits (Z.modulo v (Z.pow 2 n)) n = unsigned_last_nbits v n := by
  exact Int.fmod_fmod _ _

theorem sign_ext_correct (n v : Int) (hn : 0 ≤ n ∧ n < 32)
    (hv : -Z.pow 2 n ≤ v ∧ v < Z.pow 2 n) :
    CompCert.Int.sign_ext (n + 1) (CompCert.Int.repr (Z.modulo v (Z.pow 2 (n + 1)))) =
      CompCert.Int.repr v := by
  apply congrArg CompCert.Int.repr
  unfold Zbits.Zsign_ext
  rw [if_neg (by omega)]
  change signed_last_nbits (unsigned_last_nbits (Z.modulo v (Z.pow 2 (n+1))) 32) (n+1) = v
  rw [signed_unsigned_revolutive_less _ _ _ (by omega) (by decide) (by omega),
      signed_last_nbits_mod _ _ (by omega)]
  exact signed_last_nbits_eq _ _ (by omega) (by simpa using hv)

theorem store_bool_load_mem (a v : Int) (m : mem)
    (h : AsrtDenote.poly_store (CT_basic CT_bool) a v m) :
    load_mem_by_type a (CT_basic CT_bool) m = some v := by
  obtain ⟨⟨_, hv⟩, hs⟩ := h
  have hl := store_bytes_Z_load_same a 1 v m ((CRules.store_byte_equiv_store_bytes_Z a v).1 m hs)
  change (load_mem_by_length a 1 m).map _ = _
  rw [hl]
  rcases hv with rfl | rfl <;> rfl

theorem store_int_load_mem (s : Signedness) (i : IntSize) (a v : Int) (m : mem)
    (h : AsrtDenote.poly_store (CT_basic (CT_int s i)) a v m) :
    load_mem_by_type a (CT_basic (CT_int s i)) m = some v := by
  have hw : 8 * Int.ofNat (int_size_bytes i) = int_width_Z i := by cases i <;> rfl
  have hi : 0 < int_width_Z i := by cases i <;> decide
  have hb : CRules.store_bytes_Z a (int_size_bytes i) v m := by cases s <;> cases i <;> exact h.2
  have hl := store_bytes_Z_load_same _ _ _ _ hb
  rw [hw] at hl
  simp only [load_mem_by_type, load_mem_by_type_of_ptr_size, hl, Option.map_some]
  cases s with
  | Signed =>
    change some (signed_last_nbits (Z.modulo v (Z.pow 2 (int_width_Z i))) (int_width_Z i)) = some v
    rw [signed_last_nbits_mod v (int_width_Z i) (by omega)]
    exact congrArg some (signed_last_nbits_eq _ _ hi (by cases i <;> exact h.1.2))
  | Unsigned =>
    change some (unsigned_last_nbits (Z.modulo v (Z.pow 2 (int_width_Z i))) (int_width_Z i)) = some v
    rw [unsigned_last_nbits_mod v (int_width_Z i) (by omega)]
    exact congrArg some (unsigned_last_nbits_eq _ _ (by cases i <;> exact h.1.2))

theorem store_ptr_load_mem (t : SimpleCtype) (a v : Int) (m : mem)
    (h : AsrtDenote.poly_store (CT_pointer t) a v m) :
    load_mem_by_type a (CT_pointer t) m = some v := by
  have hl := store_bytes_Z_load_same a 4 v m h.2
  change (load_mem_by_length a 4 m).map (fun z => unsigned_last_nbits z 32) = some v
  change load_mem_by_length a 4 m = some (Z.modulo v (Z.pow 2 32)) at hl
  rw [hl, Option.map_some, unsigned_last_nbits_mod _ _ (by decide)]
  have hr : 0 ≤ v ∧ v ≤ 4294967295 := h.1.2
  apply congrArg some
  apply unsigned_last_nbits_eq
  change 0 ≤ v ∧ v < 4294967296
  omega

open SimpleC.ASRT.ExprDef SimpleC.ASRT.AsrtDef SimpleC.CSE.CStateDef AsrtDenote

theorem find_local_sound (J : asgn) (l : List «local») (i : String) (v : expr_Z) (s : VarsAddrType)
    (hf : find_local l i = some v) (hs : local_list_denote J l s) :
    ∃ a : Int, eeval J v = some a ∧ s i = some a := by
  have h := hs _ (find_local_some _ _ _ hf)
  cases he : eeval J v with
  | none => simp [local_denote, he] at h
  | some a => exact ⟨a, rfl, by simpa [local_denote, he] using h⟩

private theorem dataAt_load (t : SimpleCtype) (a v : Int) (m : mem) (h : poly_store t a v m) :
    load_mem_by_type a t m = some v := by
  cases t <;> try contradiction
  case CT_pointer u => exact store_ptr_load_mem u a v m h
  case CT_basic b =>
    cases b with
    | CT_void | CT_float | CT_double | CT_long_double => contradiction
    | CT_bool => exact store_bool_load_mem a v m h
    | CT_int s i => exact store_int_load_mem s i a v m h

theorem find_sep_sound (J : asgn) (l : List Separation) (x : expr_Z) (t : SimpleCtype)
    (v : expr_Z) (m : mem) (hf : find_sep l x t = some v) (hm : sep_list_denote J l m) :
    ∃ a b, eeval J x = some a ∧ eeval J v = some b ∧ load_mem_by_type a t m = some b := by
  have hin := find_sep_some _ _ _ _ hf
  clear hf
  induction l generalizing m with
  | nil => cases hin
  | cons head tail ih =>
    obtain ⟨m₁,m₂,hj,hs,ht⟩ := hm
    rcases List.mem_cons.mp hin with he | hin
    · subst head
      cases ha : eeval J x with
      | none => simp [sep_denote, ha] at hs
      | some a =>
        cases hv : eeval J v with
        | none => simp [sep_denote, ha, hv] at hs
        | some b =>
          have hload := dataAt_load t a b m₁ (by simpa [sep_denote, ha, hv] using hs)
          exact ⟨a,b,rfl,rfl,mem_incl_load_mem_by_type_same _ _ _ _ (mem_join_incl_l _ _ _ hj) _ hload⟩
    · obtain ⟨a,b,ha,hb,hload⟩ := ih m₂ ht hin
      exact ⟨a,b,ha,hb,mem_incl_load_mem_by_type_same _ _ _ _ (mem_join_incl_r _ _ _ hj) _ hload⟩

theorem delete_var_in_asrts_cons (a : assertion) (l : Assertion) (i : String) (t : SimpleCtype) :
    delete_var_in_asrts (a :: l) i t =
      match delete_var_in_asrt a i t, delete_var_in_asrts l i t with
      | some q, some qs => some (q :: qs)
      | _, _ => none := by
  simp only [delete_var_in_asrts, List.mapM_cons]
  cases delete_var_in_asrt a i t <;> cases l.mapM (fun x => delete_var_in_asrt x i t) <;> rfl

theorem delete_var_in_RetAsrt_cons (a : ret_asrt) (l : RetAsrt) (i : String) (t : SimpleCtype) :
    delete_var_in_RetAsrt (a :: l) i t =
      match delete_var_in_ret_asrt a i t, delete_var_in_RetAsrt l i t with
      | some q, some qs => some (q :: qs)
      | _, _ => none := by
  simp only [delete_var_in_RetAsrt, List.mapM_cons]
  cases delete_var_in_ret_asrt a i t <;> cases l.mapM (fun x => delete_var_in_ret_asrt x i t) <;> rfl

end SimpleC.CSE.SoundLemma
