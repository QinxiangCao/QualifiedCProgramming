import SimpleC.ASRT.PolyExpr_eq_rect
import SimpleC.SL.IntLib
import SimpleC.SL.Mem
import AUXLib.Idents

namespace SimpleC.ASRT.ExprDef

open SimpleC.ASRT.PolyExpr_eq_rect
open SimpleC.SL.IntLib SimpleC.SL.Mem

def builtin_tJ : type_asgn.{0} where
  tcr
    | "list", [a] => List a
    | "option", [a] => Option a
    | "prod", [a,b] => a × b
    | _, _ => Unit
  tc
    | "nat" => Nat
    | "Z" => Int
    | "Prop" => Prop
    | "mem" => mem
    | "positive" => AUXLib.positive
    | _ => Unit
  tv _ := Unit

abbrev Z_type := TConst "Z"
abbrev Prop_type := TConst "Prop"
abbrev mem_type := TConst "mem"
abbrev expr_Z := expr Z_type
abbrev teval := PolyExpr_eq_rect.teval builtin_tJ
abbrev asgn := PolyExpr_eq_rect.asgn builtin_tJ

private abbrev n := TConst "nat"
private abbrev p := TConst "positive"
private abbrev z := Z_type
private abbrev pr := Prop_type
private abbrev a := TVar "A"
private abbrev b := TVar "B"
private abbrev lst := TCtor "list" [a]
private abbrev opt := TCtor "option" [a]
private abbrev pairTy := TCtor "prod" [a,b]
local infixr:65 " ~> " => TArrow

private abbrev Entry := (p : ConstKey) × ConstValue builtin_tJ p
private abbrev mk := make_cJ_list_item builtin_tJ

private def mono (name : String) (ty : type) (v : teval ty) : Entry :=
  mk name [] ty fun | [] => some v | _ => none

private def posNat : AUXLib.positive → Nat
  | .xH => 1
  | .xO x => 2 * posNat x
  | .xI x => 2 * posNat x + 1

def builtin_cJ_list : List Entry := [
  mono "true" pr True,
  mono "false" pr False,
  mk "nil" ["A"] lst (fun | [_] => some [] | _ => none),
  mk "cons" ["A"] (a ~> lst ~> lst) (fun | [_] => some List.cons | _ => none),
  mk "Some" ["A"] (a ~> opt) (fun | [_] => some some | _ => none),
  mk "None" ["A"] opt (fun | [_] => some none | _ => none),
  mk "pair" ["A","B"] (a ~> b ~> pairTy) (fun | [_,_] => some Prod.mk | _ => none),
  mono "O" n (0 : Nat),
  mono "S" (n ~> n) (Nat.succ),
  mono "Z0" z (0 : Int),
  mono "Zpos" (p ~> z) (fun x => Int.ofNat (posNat x)),
  mono "Zneg" (p ~> z) (fun x => -Int.ofNat (posNat x)),
  mono "xH" (p) (AUXLib.xH),
  mono "xI" (p ~> p) (AUXLib.xI),
  mono "xO" (p ~> p) (AUXLib.xO),
  mono "Z.add" (z ~> z ~> z) (fun (x y : Int) => x + y),
  mono "Z.sub" (z ~> z ~> z) (fun (x y : Int) => x - y),
  mono "Z.mul" (z ~> z ~> z) (fun (x y : Int) => x * y),
  mono "Z.div" (z ~> z ~> z) (Z.div),
  mono "Z.modulo" (z ~> z ~> z) (Z.modulo),
  mono "Z.opp" (z ~> z) (fun (x : Int) => -x),
  mono "Z.lnot" (z ~> z) (fun (x : Int) => -x-1),
  mono "ZNotBool" (z ~> z) ZNotBool,
  mono "Z.pow" (z ~> z ~> z) (Z.pow),
  mono "unsigned_last_nbits" (z ~> z ~> z) (unsigned_last_nbits),
  mono "Z.le" (z ~> z ~> pr) (fun (x y : Int) => x ≤ y),
  mono "Z.lt" (z ~> z ~> pr) (fun (x y : Int) => x < y),
  mono "Z.ge" (z ~> z ~> pr) (fun (x y : Int) => x ≥ y),
  mono "Z.gt" (z ~> z ~> pr) (fun (x y : Int) => x > y),
  mono "Zneq" (z ~> z ~> pr) ((· ≠ ·)),
  mono "Z.eq" (z ~> z ~> pr) ((· = ·))]

private def override (entry : Entry) (cJ : const_asgn builtin_tJ) : const_asgn builtin_tJ :=
  fun p => if h : p = entry.1 then h.symm ▸ entry.2 else cJ p

def add_builtin_cJ (cJ : const_asgn builtin_tJ) : const_asgn builtin_tJ :=
  builtin_cJ_list.foldl (fun acc e => override e acc) cJ

def add_builtin_asgn (J : asgn) : asgn :=
  {J with cJ := add_builtin_cJ J.cJ}

def eeval (J : asgn) {t : type} (e : expr t) : Option (teval t) :=
  PolyExpr_eq_rect.eeval (add_builtin_asgn J) e

def empty_expr_asgn : asgn := ⟨fun _ => none, fun _ _ => none⟩

end SimpleC.ASRT.ExprDef
