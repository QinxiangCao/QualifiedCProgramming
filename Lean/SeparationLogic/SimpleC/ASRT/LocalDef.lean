import SimpleC.ASRT.ExprDef

namespace SimpleC.ASRT.LocalDef

open SimpleC.ASRT.PolyExpr_eq_rect SimpleC.ASRT.ExprDef

inductive «local» where
  | Avar (i : var_name) (v : expr_Z)
export «local» (Avar)

def find_local : List «local» → var_name → Option expr_Z
  | [], _ => none
  | Avar j v :: l, i => if j = i then some v else find_local l i

def delete_local : List «local» → var_name → Option (List «local»)
  | [], _ => none
  | Avar j v :: l, i => if j = i then some l else (delete_local l i).map (Avar j v :: ·)

theorem find_local_some (l : List «local») (i : var_name) (v : expr_Z)
    (h : find_local l i = some v) : Avar i v ∈ l := by
  induction l with
  | nil => contradiction
  | cons head tail ih =>
    rcases head with ⟨j,w⟩
    simp only [find_local] at h
    split at h
    · cases ‹j = i›; cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

end SimpleC.ASRT.LocalDef
