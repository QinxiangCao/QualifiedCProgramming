import SimpleC.EE.sll_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

namespace SimpleC.EE

open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC

local instance sll_shape_libSacContext : SacContext := ⟨naive_C_Rules⟩

variable [SimpleC.SL.CNotation.CEnv]

def listrep (x : addr) : Assertion :=
  EX l : List Int, sll x l

def lseg (x y : addr) : Assertion :=
  EX l : List Int, sllseg x y l

def listboxseg (x y : addr) : Assertion :=
  EX l : List Int, sllbseg x y l

def sll_tag (_x : addr) : Prop := True

theorem listrep_zero (x : Int) (hx : x = NULL) :
    listrep x |-- emp := by
  unfold listrep
  Intros l
  sep_apply (sll_zero x l hx)
  entailer!

theorem listrep_nonzero (x : Int) (hx : x ≠ NULL) :
    listrep x |--
      EX y : Int, EX a : Int,
        naive_C_Rules.poly_store FET_int (data_addr x) a **
        naive_C_Rules.poly_store FET_ptr (next_addr x) y **
        listrep y := by
  unfold listrep
  Intros l
  sep_apply (sll_not_zero x l hx)
  Intros y a l0
  Exists y a
  Exists l0
  entailer!

theorem lseg_len1 (x a y : Int) (hx : x ≠ NULL) :
    naive_C_Rules.poly_store FET_int (data_addr x) a **
      naive_C_Rules.poly_store FET_ptr (next_addr x) y |--
      lseg x y := by
  pre_process_default
  unfold lseg
  sep_apply (sllseg_len1 x a y hx)
  Exists [a]
  entailer!

theorem lseg_lseg (x y z : Int) :
    lseg x y ** lseg y z |-- lseg x z := by
  unfold lseg
  Intros l1 l2
  Exists (l1 ++ l2)
  sep_apply (sllseg_sllseg x y z l1 l2)
  entailer!

theorem lseg_listrep (x y : addr) :
    lseg x y ** listrep y |-- listrep x := by
  unfold lseg listrep
  Intros l1 l2
  Exists (l1 ++ l2)
  sep_apply (sllseg_sll x y l1 l2)
  entailer!

end SimpleC.EE
