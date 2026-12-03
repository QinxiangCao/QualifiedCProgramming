import SimpleC.ASRT.AsrtDefAux

namespace SimpleC.ASRT.SepDef

open SimpleC.ASRT.PolyExpr_eq_rect SimpleC.ASRT.ExprDef
open SimpleC.CoreLang.CTypes SimpleC.ASRT.AsrtDefAux

mutual
private def ctypeDec : (t u : SimpleCtype) → Decidable (t = u)
  | CT_basic t, u => by
    cases u <;> try (apply isFalse; intro h; solve | cases h)
    case CT_basic u => exact decidable_of_iff (t = u) (by simp)
  | CT_pointer t, u => by
    cases u <;> try (apply isFalse; intro h; solve | cases h)
    case CT_pointer u =>
      letI := ctypeDec t u
      exact decidable_of_iff (t = u) (by simp)
  | CT_array t n, u => by
    cases u <;> try (apply isFalse; intro h; solve | cases h)
    case CT_array u m =>
      letI := ctypeDec t u
      exact decidable_of_iff (t = u ∧ n = m) (by simp)
  | CT_function r ts, u => by
    cases u <;> try (apply isFalse; intro h; solve | cases h)
    case CT_function s us =>
      letI := ctypeDec r s
      letI := ctypesDec ts us
      exact decidable_of_iff (r = s ∧ ts = us) (by simp)
  | CT_struct k n, u | CT_union k n, u | CT_enum k n, u | CT_alias k n, u => by
    cases u <;> try (apply isFalse; intro h; solve | cases h)
    rename_i j m
    exact decidable_of_iff (k = j ∧ n = m) (by simp)
private def ctypesDec : (ts us : List SimpleCtype) → Decidable (ts = us)
  | [], [] => isTrue rfl
  | [], _ :: _ | _ :: _, [] => isFalse (by simp)
  | t :: ts, u :: us =>
    letI := ctypeDec t u
    letI := ctypesDec ts us
    decidable_of_iff (t = u ∧ ts = us) (by simp)
end
local instance : DecidableEq SimpleCtype := ctypeDec

inductive Separation where
  | DataAt (addr : expr_Z) (ty : SimpleCtype) (v : expr (Ctype_to_expr_type ty))
  | UndefDataAt (addr : expr_Z) (ty : SimpleCtype)
  | SepPred (e : expr (TArrow mem_type Prop_type))
export Separation (DataAt UndefDataAt SepPred)

def find_sep : List Separation → expr_Z → SimpleCtype → Option expr_Z
  | [], _, _ => none
  | DataAt a t v :: l, x, ty => if a = x ∧ t = ty then some v else find_sep l x ty
  | _ :: l, x, ty => find_sep l x ty

theorem find_sep_some (l : List Separation) (x : expr_Z) (ty : SimpleCtype) (v : expr_Z)
    (h : find_sep l x ty = some v) : DataAt x ty v ∈ l := by
  induction l with
  | nil => contradiction
  | cons head tail ih =>
    cases head with
    | DataAt a t w =>
      simp only [find_sep] at h
      split at h
      · obtain ⟨rfl,rfl⟩ := ‹a = x ∧ t = ty›; cases h; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h)
    | UndefDataAt | SepPred => exact List.mem_cons_of_mem _ (ih h)

def free_mem_sep : List Separation → expr_Z → SimpleCtype → Option (List Separation)
  | [], _, _ => none
  | h :: l, x, ty =>
    let tail := (free_mem_sep l x ty).map (h :: ·)
    match h with
    | DataAt a t _ | UndefDataAt a t => if a = x ∧ t = ty then some l else tail
    | SepPred _ => tail

end SimpleC.ASRT.SepDef
