import SimpleC.ASRT.LocalDef
import SimpleC.ASRT.SepDef
import SimpleC.ASRT.PropDef

namespace SimpleC.ASRT.AsrtDef

open SimpleC.ASRT.PolyExpr_eq_rect SimpleC.ASRT.ExprDef
open SimpleC.CoreLang.CTypes

export SimpleC.ASRT.AsrtDefAux (Ctype_to_expr_type Ctype_to_expr_type_ZType)
export SimpleC.ASRT.LocalDef («local» Avar find_local find_local_some delete_local)
export SimpleC.ASRT.SepDef (Separation DataAt UndefDataAt SepPred find_sep find_sep_some free_mem_sep)
export SimpleC.ASRT.PropDef (Proposition)

structure assertion where
  mk_A ::
  Prop_list : List Proposition
  Local_list : List «local»
  Sep_list : List Separation
  Exist_list : List (var_name × type)

export assertion (mk_A Prop_list Local_list Sep_list Exist_list)

abbrev Assertion := List assertion
abbrev ret_asrt := Option expr_Z × assertion
abbrev RetAsrt := List ret_asrt

def delete_var_in_asrt (a : assertion) (i : var_name) (ty : SimpleCtype) : Option assertion := do
  let ls ← delete_local a.Local_list i
  let addr ← find_local a.Local_list i
  let ss ← free_mem_sep a.Sep_list addr ty
  return {a with Local_list := ls, Sep_list := ss}

def delete_var_in_ret_asrt (p : ret_asrt) (i : var_name) (ty : SimpleCtype) : Option ret_asrt := do
  return (p.1, ← delete_var_in_asrt p.2 i ty)

def delete_var_in_asrts (xs : Assertion) (i : var_name) (ty : SimpleCtype) : Option Assertion :=
  xs.mapM (fun x => delete_var_in_asrt x i ty)

def delete_var_in_RetAsrt (xs : RetAsrt) (i : var_name) (ty : SimpleCtype) : Option RetAsrt :=
  xs.mapM (fun x => delete_var_in_ret_asrt x i ty)

end SimpleC.ASRT.AsrtDef
