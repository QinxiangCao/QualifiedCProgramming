import SimpleC.SL.FunAssertion
import SimpleC.SL.StringLib

/-! Logical stdarg interface. Keep the pack encoding in sync with
SeparationLogic/Variadic.v. The extra argument is a logical input to the
function semantics and is never stored as part of the C calling convention. -/
namespace SimpleC.SL.Variadic
open Coq.Numbers.BinNums
open SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib SimpleC.SL.StringLib
open SimpleC.SL.Mem SimpleC.SL.FunAssertion

inductive va_arg where
  | IntArg (v : Int)
  | UIntArg (v : Int)
  | LongArg (v : Int)
  | ULongArg (v : Int)
  | LongLongArg (v : Int)
  | ULongLongArg (v : Int)
  | Int128Arg (v : Int)
  | UInt128Arg (v : Int)
  | PtrIntArg (v : Int)
  | PtrUIntArg (v : Int)
  | PtrCharArg (v : Int)
  | PtrSCharArg (v : Int)
  | PtrVoidArg (v : Int)
  | VaPtrArg (type_key : CoqString) (addr : Int)
  | DoubleArg (v : fp64)
  | LongDoubleArg (v : fp128)

export va_arg (IntArg UIntArg LongArg ULongArg LongLongArg ULongLongArg Int128Arg
  UInt128Arg PtrIntArg PtrUIntArg PtrCharArg PtrSCharArg PtrVoidArg VaPtrArg DoubleArg LongDoubleArg)

def va_at (args : List va_arg) (k : Int) (v : va_arg) : Prop :=
  0 ≤ k ∧ args[k.toNat]? = some v

theorem va_at_head (x : va_arg) (xs : List va_arg) (y : va_arg) :
    va_at (x :: xs) 0 y ↔ x = y := by simp [va_at]

theorem va_at_tail (x : va_arg) (xs : List va_arg) (k : Int) (y : va_arg)
    (h : 0 < k) : va_at (x :: xs) k y ↔ va_at xs (k - 1) y := by
  unfold va_at
  rw [show k.toNat = (k - 1).toNat + 1 by omega]
  simp only [List.getElem?_cons_succ, show 0 ≤ k by omega, show 0 ≤ k - 1 by omega]

theorem va_at_nil (k : Int) (y : va_arg) : ¬ va_at [] k y := by simp [va_at]

def va_pair : positive → positive → positive
  | xH, q => xO q
  | xO p, q => xI (xO (va_pair p q))
  | xI p, q => xI (xI (va_pair p q))

def va_Z : Int → positive
  | .ofNat 0 => xH
  | .ofNat (n + 1) => xO (positive.ofNat (n + 1))
  | .negSucc n => xI (positive.ofNat (n + 1))

def va_type_code : CoqString → positive
  | [] => xH
  | ch :: rest => xO (va_pair (va_Z ch.toNat) (va_type_code rest))

noncomputable def va_encode_arg : va_arg → positive
  | IntArg z => va_pair 1 (va_Z z)
  | UIntArg z => va_pair 2 (va_Z z)
  | LongArg z => va_pair 3 (va_Z z)
  | ULongArg z => va_pair 4 (va_Z z)
  | LongLongArg z => va_pair 5 (va_Z z)
  | ULongLongArg z => va_pair 6 (va_Z z)
  | Int128Arg z => va_pair 7 (va_Z z)
  | UInt128Arg z => va_pair 8 (va_Z z)
  | PtrIntArg z => va_pair 9 (va_Z z)
  | PtrUIntArg z => va_pair 10 (va_Z z)
  | PtrCharArg z => va_pair 11 (va_Z z)
  | PtrSCharArg z => va_pair 15 (va_Z z)
  | PtrVoidArg z => va_pair 12 (va_Z z)
  | VaPtrArg key z => va_pair 16 (va_pair (va_type_code key) (va_Z z))
  | DoubleArg f => va_pair 13 (va_Z (bits_of_fp64 f))
  | LongDoubleArg f => va_pair 14 (va_Z (bits_of_fp128 f))

noncomputable def va_encode_args : List va_arg → positive
  | [] => xH
  | x :: xs => xO (va_pair (va_encode_arg x) (va_encode_args xs))

def va_cursor_mem (ap : Int) (args : List va_arg) (k : Int) (m : mem) : Prop :=
  m = single_byte_mem (-ap - 1) (va_pair (va_encode_args args) (va_Z k)).toInt

def va_spent_mem (ap : Int) (args : List va_arg) (k : Int) (m : mem) : Prop :=
  m = single_byte_mem (-ap - 1) (-(va_pair (va_encode_args args) (va_Z k)).toInt)

def va_inactive_mem (ap : Int) (m : mem) : Prop :=
  m = single_byte_mem (-ap - 1) 0

theorem va_pair_injective (p q p' q' : positive)
    (h : va_pair p q = va_pair p' q') : p = p' ∧ q = q' := by
  induction p generalizing p' with
  | xH => cases p' <;> simp [va_pair] at *; assumption
  | xO p ih | xI p ih =>
    cases p' <;> simp [va_pair] at h ⊢
    exact ih _ h

theorem va_Z_injective (x y : Int) (h : va_Z x = va_Z y) : x = y := by
  have aux (n m : Nat) (e : positive.ofNat (n+1) = positive.ofNat (m+1)) : n = m := by
    have := congrArg positive.toNat e
    simp only [positive.toNat_ofNat] at this
    omega
  match x, y with
  | .ofNat 0, .ofNat 0 => rfl
  | .ofNat (n+1), .ofNat (m+1) => rw [aux n m (positive.xO.inj h)]
  | .negSucc n, .negSucc m => rw [aux n m (positive.xI.inj h)]
  | .ofNat 0, .ofNat (_+1) | .ofNat (_+1), .ofNat 0
  | .ofNat 0, .negSucc _ | .ofNat (_+1), .negSucc _
  | .negSucc _, .ofNat 0 | .negSucc _, .ofNat (_+1) => simp [va_Z] at h

theorem va_type_code_injective (x y : CoqString) (h : va_type_code x = va_type_code y) :
    x = y := by
  induction x generalizing y with
  | nil => cases y <;> simp [va_type_code] at *
  | cons x xs ih =>
    cases y with
    | nil => simp [va_type_code] at h
    | cons y ys =>
      obtain ⟨a,b⟩ := va_pair_injective _ _ _ _ (positive.xO.inj h)
      have eq : (x.toNat : Int) = y.toNat := va_Z_injective _ _ a
      rw [ih ys b, UInt8.toNat_inj.mp (Int.ofNat_inj.mp eq)]

theorem va_ptr_encoding_injective (t : CoqString) (p : Int) (u : CoqString) (q : Int)
    (h : va_encode_arg (VaPtrArg t p) = va_encode_arg (VaPtrArg u q)) :
    t = u ∧ p = q := by
  unfold va_encode_arg at h
  obtain ⟨ht,hp⟩ := va_pair_injective _ _ _ _ (va_pair_injective _ _ _ _ h).2
  exact ⟨va_type_code_injective _ _ ht, va_Z_injective _ _ hp⟩

theorem va_cursor_not_inactive (ap : Int) (args : List va_arg) (k : Int) (m : mem)
    (h : va_cursor_mem ap args k m) : ¬ va_inactive_mem ap m := by
  intro hi
  have e := congrFun (h.symm.trans hi) (-ap - 1)
  rw [single_mem_get_eq, single_mem_get_eq] at e
  have ez : ((va_pair (va_encode_args args) (va_Z k)).toNat : Int) = 0 := mem_var.value.inj e
  have := positive.toNat_pos (va_pair (va_encode_args args) (va_Z k))
  omega

theorem va_spent_not_cursor (ap : Int) (args : List va_arg) (k : Int)
    (args' : List va_arg) (k' : Int) (m : mem)
    (h : va_spent_mem ap args k m) : ¬ va_cursor_mem ap args' k' m := by
  intro hc
  have e := congrFun (h.symm.trans hc) (-ap - 1)
  rw [single_mem_get_eq, single_mem_get_eq] at e
  have ez : -((va_pair (va_encode_args args) (va_Z k)).toNat : Int) =
      ((va_pair (va_encode_args args') (va_Z k')).toNat : Int) := mem_var.value.inj e
  have := positive.toNat_pos (va_pair (va_encode_args args) (va_Z k))
  omega

theorem va_spent_not_inactive (ap : Int) (args : List va_arg) (k : Int) (m : mem)
    (h : va_spent_mem ap args k m) : ¬ va_inactive_mem ap m := by
  intro hi
  have e := congrFun (h.symm.trans hi) (-ap - 1)
  rw [single_mem_get_eq, single_mem_get_eq] at e
  have ez : -((va_pair (va_encode_args args) (va_Z k)).toNat : Int) = 0 := mem_var.value.inj e
  have := positive.toNat_pos (va_pair (va_encode_args args) (va_Z k))
  omega

def va_pack_slot := CT_alias "$qcp.va_args" 0
def va_sig (s : FuncSig) : FuncSig := (va_pack_slot :: s.1, s.2)

noncomputable def va_params (ts : ParamSig) (args : List va_arg) :
    ParamTuple ts → ParamTuple (va_pack_slot :: ts) := by
  cases ts with
  | nil => exact fun _ => (va_encode_args args).toInt
  | cons _ _ => exact fun xs => ((va_encode_args args).toInt, xs)

def HoareVaFun (s : FuncSig)
    (P : List va_arg → ParamTuple s.1 → Assertion)
    (Q : List va_arg → ParamTuple s.1 → RetType s.2 → Assertion) :
    Spec (va_sig s) := fun F st =>
  ∀ args xs, HoareExpr (P args xs) (F (va_params s.1 args xs)) (Q args xs) st

def va_cursor (ap : Int) (args : List va_arg) (k : Int) : Assertion :=
  fun st => va_cursor_mem ap args k st.st_mem

def va_spent (ap : Int) (args : List va_arg) (k : Int) : Assertion :=
  fun st => va_spent_mem ap args k st.st_mem

def va_inactive (ap : Int) : Assertion :=
  fun st => va_inactive_mem ap st.st_mem

end SimpleC.SL.Variadic
