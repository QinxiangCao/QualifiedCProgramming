import SimpleC.CSE.SoundLemma

namespace CSESoundContracts
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.ASRT.PolyExpr_eq_rect
open SimpleC.ASRT.ExprDef SimpleC.ASRT.AsrtDef SimpleC.CSE.SoundLemma SimpleC.CSE.AsrtDenote
open SimpleC.CSE.CExprValHelper SimpleC.SL.Mem

example (xs : List Proposition) : Prop_list (mk_A xs [] [] []) = xs := rfl
example (a : SimpleC.ASRT.PropDef.PropAtom) : Bool := match a with
  | SimpleC.ASRT.PropDef.PTrue => true
  | _ => false
example : SimpleC.ASRT.PolyExpr_eq_rect.teval (Build_type_asgn (fun _ _ => Type) (fun _ => Type) (fun _ => Type)) (TConst "universe") = Type := rfl
example (J : type_asgn) (s : SimpleC.ASRT.PolyExpr_eq_rect.asgn J) := match s with
  | Build_asgn _ vars _ => vars

example (J : type_asgn) (i : String) : get_tc_of_type_asgn J i = J.tc i := rfl
example (J : type_asgn) (i : String) : get_tv_of_type_asgn J i = J.tv i := rfl
example (J : type_asgn) (i : String) (args : List Type) :
    get_tcr_of_type_asgn J i args = J.tcr i args := rfl
example (J : type_asgn) (s : SimpleC.ASRT.PolyExpr_eq_rect.asgn J) (i : String) (t : type) :
    get_vJ_of_asgn s (i,t) = s.vJ (i,t) := rfl
example (J : type_asgn) (s : SimpleC.ASRT.PolyExpr_eq_rect.asgn J) (key : ConstKey) (args : List Type) :
    get_cJ_of_asgn s key args = s.cJ key args := rfl

example : builtin_cJ_list.map (fun entry => entry.1.1.1) =
    ["true","false","nil","cons","Some","None","pair","O","S","Z0","Zpos","Zneg","xH","xI","xO",
     "Z.add","Z.sub","Z.mul","Z.div","Z.modulo","Z.opp","Z.lnot","ZNotBool","Z.pow","unsigned_last_nbits",
     "Z.le","Z.lt","Z.ge","Z.gt","Zneq","Z.eq"] := rfl

private def zeroE : expr_Z := EConst "Z0" [] Z_type
private def notE := EConst "ZNotBool" [] (TArrow Z_type Z_type)
example : SimpleC.ASRT.ExprDef.eeval empty_expr_asgn (EApp notE zeroE) = some (1 : Int) := rfl
example : SimpleC.ASRT.ExprDef.eeval empty_expr_asgn (EApp notE (EApp notE zeroE)) = some (0 : Int) := rfl
private def plusE := EConst "Z.add" [] (TArrow Z_type (TArrow Z_type Z_type))
private def nilE := EConst "nil" [("A", Z_type)] (TCtor "list" [TVar "A"])
private def boolTy := CT_basic CT_bool

example : SimpleC.ASRT.ExprDef.eeval empty_expr_asgn (EApp (EApp plusE zeroE) zeroE) = some (0 : Int) := rfl
example : SimpleC.ASRT.ExprDef.eeval empty_expr_asgn nilE = some ([] : List Int) := rfl
example : CompCert.Int.unsigned (CompCert.Int.sign_ext 8 (CompCert.Int.repr 128)) = 4294967168 := rfl
example : CompCert.Int.unsigned (CompCert.Int.sign_ext 0 (CompCert.Int.repr 255)) = 0 := rfl
example (n v : Int) (hn : 0 ≤ n ∧ n < 32) (h : -Z.pow 2 n ≤ v ∧ v < Z.pow 2 n) :=
  sign_ext_correct n v hn h

example (x : expr_Z) : find_local [Avar "y" x, Avar "x" zeroE] "x" = some zeroE := rfl
example (v : expr_Z) : find_sep [UndefDataAt zeroE boolTy, DataAt zeroE boolTy v] zeroE boolTy = some v := rfl
example : load_mem_by_type 0 boolTy (single_byte_mem 0 0) = some 0 := by
  let cell := single_byte_mem 0 0
  have hs : poly_store boolTy 0 (0 : Int) cell :=
    ⟨⟨⟨⟨by decide, by decide, by decide⟩, rfl⟩, .inl rfl⟩, ⟨0, Byte.eqm_refl _, rfl⟩⟩
  have hm : sep_list_denote empty_expr_asgn [DataAt zeroE boolTy zeroE] cell :=
    ⟨cell, empty_mem, mem_join_emp2 _, hs, fun _ => rfl⟩
  obtain ⟨a,b,ha,hb,hload⟩ := find_sep_sound empty_expr_asgn _ zeroE boolTy zeroE _ rfl hm
  change some (0 : Int) = some a at ha
  change some (0 : Int) = some b at hb
  cases ha; cases hb; exact hload

private def duplicate : assertion := ⟨[], [Avar "x" zeroE, Avar "x" zeroE], [UndefDataAt zeroE boolTy], []⟩
private def singleLocal : assertion := ⟨[], [Avar "x" zeroE], [], []⟩
example : delete_var_in_asrt duplicate "x" boolTy = some singleLocal := rfl
example : delete_var_in_asrts [duplicate, singleLocal] "x" boolTy = none := rfl
example : delete_var_in_RetAsrt [(none, duplicate)] "x" boolTy = some [(none, singleLocal)] := rfl

#print axioms sign_ext_correct
#print axioms find_sep_sound
#print axioms find_local_sound
#print axioms delete_var_in_RetAsrt_cons

end CSESoundContracts
