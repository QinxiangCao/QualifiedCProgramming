import SimpleC.CSE.CStateDef
import SimpleC.CoreLang.CTypes
import SimpleC.SL.SeparationLogic

namespace SimpleC.CSE.CExprValHelper

open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.CSE.CStateDef
open SimpleC.SL.Mem SimpleC.SL.CArch SimpleC.SL.IntLib SimpleC.SL.SeparationLogic

def Zero (_t : SimpleCtype) : val := 0
def One (_t : SimpleCtype) : val := 1

def load_mem_n_bytes (pos : addr) : (n : Nat) → mem → Option (Vector Int n)
  | 0, _ => some #v[]
  | n + 1, m =>
    match m pos, load_mem_n_bytes (pos + 1) n m with
    | .value b, some tail => some (vector_cons b tail)
    | _, _ => none

theorem load_mem_n_bytes_same (m₁ m₂ : mem) (n : Nat) (a : Int)
    (h : ∀ p : Int, a ≤ p → p < a + Int.ofNat n → m₁ p = m₂ p) :
    load_mem_n_bytes a n m₁ = load_mem_n_bytes a n m₂ := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [load_mem_n_bytes]
    have hc : Int.ofNat (n + 1) = Int.ofNat n + 1 := rfl
    have hn : 0 ≤ Int.ofNat n := Int.natCast_nonneg _
    rw [h a (by omega) (by omega), ih (a + 1) (by intro p hp hp'; apply h <;> omega)]

theorem mem_incl_load_mem_n_bytes_same (m₁ m₂ : mem) (a : addr) (n : Nat)
    (h : mem_incl m₁ m₂) (v : Vector Int n) (hv : load_mem_n_bytes a n m₁ = some v) :
    load_mem_n_bytes a n m₂ = some v := by
  induction n generalizing a with
  | zero => exact hv
  | succ n ih =>
    cases he : m₁ a <;> simp only [load_mem_n_bytes, he] at hv
    case Noperm | Noninit => contradiction
    case value b =>
      cases ht : load_mem_n_bytes (a + 1) n m₁ with
      | none => simp [ht] at hv
      | some bs =>
        have he₂ := h a (by simp [he])
        simpa [load_mem_n_bytes, he₂, he, ht, ih (a+1) bs ht] using hv

theorem store_bytes_load_same (a : addr) (n : Nat) (v : Vector Int n) (m : mem)
    (h : CRules.store_bytes a n v m) :
    match load_mem_n_bytes a n m with
    | some v' => CRules.bytes_eqm n v v'
    | none => False := by
  induction n generalizing a m with
  | zero => trivial
  | succ n ih =>
    rcases h with ⟨m₁, m₂, hj, ⟨b, hb, hm⟩, hs⟩
    subst m₁
    have he := (mem_join_Some3 _ _ _ a b hj (single_mem_get_eq a b)).2
    have ht := ih (a+1) (vector_tail v) m₂ hs
    cases hl : load_mem_n_bytes (a+1) n m₂ with
    | none => simp [hl] at ht
    | some bs =>
      have hl' := mem_incl_load_mem_n_bytes_same _ _ _ _ (mem_join_incl_r _ _ _ hj) _ hl
      simp only [load_mem_n_bytes, he, hl']
      change Byte.eqm (vector_head v) (vector_head (vector_cons b bs)) ∧
        byte_vector_eqm n (vector_tail v) (vector_tail (vector_cons b bs))
      rw [vector_head_cons, vector_tail_cons]
      exact ⟨hb, by simpa [hl] using ht⟩

def load_mem_by_length (pos : addr) (length : Nat) (m : mem) : Option Int :=
  (load_mem_n_bytes pos length m).map (CRules.n_bytes_to_Z length)

theorem mem_incl_load_mem_by_length_same (m₁ m₂ : mem) (a : addr) (n : Nat)
    (h : mem_incl m₁ m₂) (v : Int) (hv : load_mem_by_length a n m₁ = some v) :
    load_mem_by_length a n m₂ = some v := by
  cases he : load_mem_n_bytes a n m₁ with
  | none => simp [load_mem_by_length, he] at hv
  | some bs =>
    simpa only [load_mem_by_length, he, mem_incl_load_mem_n_bytes_same _ _ _ _ h _ he] using hv

def load_mem_by_type_of_ptr_size (ptr_size : Nat) (pos : addr) (t : SimpleCtype) (m : mem) : Option val :=
  match t with
  | CT_basic CT_bool => (load_mem_by_length pos 1 m).map fun z => if z = 0 then 0 else 1
  | CT_basic (CT_int s i) => (load_mem_by_length pos (int_size_bytes i) m).map fun z =>
      match s with
      | Signed => signed_last_nbits z (int_width_Z i)
      | Unsigned => unsigned_last_nbits z (int_width_Z i)
  | CT_pointer _ => (load_mem_by_length pos ptr_size m).map fun z => unsigned_last_nbits z (8 * Int.ofNat ptr_size)
  | _ => none

def load_mem_by_type := load_mem_by_type_of_ptr_size Arch32.ptr_size
def load_mem_by_type64 := load_mem_by_type_of_ptr_size Arch64.ptr_size

theorem mem_incl_load_mem_by_type_same (m₁ m₂ : mem) (a : addr) (t : SimpleCtype)
    (h : mem_incl m₁ m₂) (v : val) (hv : load_mem_by_type a t m₁ = some v) :
    load_mem_by_type a t m₂ = some v := by
  have transfer {n : Nat} (f : Int → Int)
      (hx : (load_mem_by_length a n m₁).map f = some v) :
      (load_mem_by_length a n m₂).map f = some v := by
    obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp hx
    simp [mem_incl_load_mem_by_length_same _ _ _ _ h _ hb]
  cases t <;> simp only [load_mem_by_type, load_mem_by_type_of_ptr_size] at hv ⊢
  case CT_basic t => cases t <;> first | exact hv | exact transfer _ hv
  all_goals first | exact hv | exact transfer _ hv

def store_mem_vector (pos : addr) : (length : Nat) → Vector Int length → mem → mem
  | 0, _, m => m
  | n+1, bytes, m => fun a =>
    if a = pos then .value (vector_head bytes) else store_mem_vector (pos+1) n (vector_tail bytes) m a

def store_mem_by_length (pos : addr) (v : Int) (length : Nat) (m : mem) : mem :=
  store_mem_vector pos length (CRules.Z_to_n_bytes v length) m

def store_mem_noninit_by_length (pos : addr) : Nat → mem → mem
  | 0, m => m
  | n+1, m => fun a => if a = pos then .Noninit else store_mem_noninit_by_length (pos+1) n m a

theorem store_bytes_Z_load_same (a : addr) (n : Nat) (v : Int) (m : mem)
    (h : CRules.store_bytes_Z a n v m) :
    load_mem_by_length a n m = some (Z.modulo v (Z.pow 2 (8 * Int.ofNat n))) := by
  rcases h with ⟨bytes, hval, hs⟩
  have hload := store_bytes_load_same a n bytes m hs
  cases he : load_mem_n_bytes a n m with
  | none => simp [he] at hload
  | some bs =>
    have heq := CRules.Endian.eqm_bytes_to_Z_eq n bytes bs (by simpa [he] using hload)
    exact (by simpa [load_mem_by_length, he] using congrArg some (heq.symm.trans hval.symm))

def store_mem_by_type_of_ptr_size (ptr_size : Nat) (t : SimpleCtype) (pos : addr) (v : Int) (m : mem) : mem :=
  match t with
  | CT_basic CT_bool => store_mem_by_length pos (if v = 0 then 0 else 1) 1 m
  | CT_basic (CT_int _ i) => store_mem_by_length pos v (int_size_bytes i) m
  | CT_pointer _ => store_mem_by_length pos v ptr_size m
  | _ => m

def store_mem_by_type := store_mem_by_type_of_ptr_size Arch32.ptr_size
def store_mem_by_type64 := store_mem_by_type_of_ptr_size Arch64.ptr_size

def store_mem_noninit_by_type_of_ptr_size (ptr_size : Nat) (t : SimpleCtype) (pos : addr) (m : mem) : mem :=
  match t with
  | CT_basic CT_bool => store_mem_noninit_by_length pos 1 m
  | CT_basic (CT_int _ i) => store_mem_noninit_by_length pos (int_size_bytes i) m
  | CT_pointer _ => store_mem_noninit_by_length pos ptr_size m
  | _ => m

def store_mem_noninit_by_type := store_mem_noninit_by_type_of_ptr_size Arch32.ptr_size
def store_mem_noninit_by_type64 := store_mem_noninit_by_type_of_ptr_size Arch64.ptr_size

def val_signed_compute1 (f : Int → Int → Int) (a b type_min type_max : Int) : Option Int :=
  let res := f a b
  if type_min ≤ res && res ≤ type_max then some res else none

def val_signed_compute2 (f : Int → Int → Int) (a b type_min : Int) : Option Int :=
  if b = 0 || (a = type_min && b = -1) then none else some (f a b)

def val_unsigned_compute2 (f : Int → Int → Int) (a b : Int) : Option Int :=
  if b = 0 then none else some (f a b)

def val_signed_shl (a b size : Int) : Option Int :=
  if b < 0 || b ≥ size then none else
    let res := a * Z.pow 2 b
    let range := Z.pow 2 size
    if -range ≤ res && res < range then some res else none

def val_signed_shr (a b size : Int) : Option Int :=
  if b < 0 || b ≥ size || a < 0 then none else some (Z.div a (Z.pow 2 b))

def val_unsigned_shl (a b size : Int) : Option Int :=
  if b ≥ size then none else some (Z.rem (a * Z.pow 2 b) (Z.pow 2 size + 1))

def val_unsigned_shr (a b size : Int) : Option Int :=
  if b ≥ size then none else some (Z.div a (Z.pow 2 b))

end SimpleC.CSE.CExprValHelper
