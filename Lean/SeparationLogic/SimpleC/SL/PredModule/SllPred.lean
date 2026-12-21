import SimpleC.SL.Mem
import Unifysl.LogicGenerator.demo932.Facade

namespace SimpleC.SL.PredModule.GenericSllPredSig

open SimpleC.SL.Mem
open Unifysl.LogicGenerator.demo932

variable (R : Facade.Context.{0, 0}) {A : Type}

def generic_sll (store_data : addr → A → R.expr)
    (store_link : addr → addr → R.expr) (x : addr) : List A → R.expr
  | [] => R.andp (R.coq_prop (x = 0)) R.emp
  | a :: l => R.andp (R.coq_prop (x ≠ 0))
      (R.exp addr fun y => R.sepcon
        (R.sepcon (store_data x a) (store_link x y))
        (generic_sll store_data store_link y l))

def generic_sllseg (store_data : addr → A → R.expr)
    (store_link : addr → addr → R.expr) (x y : addr) : List A → R.expr
  | [] => R.andp (R.coq_prop (x = y)) R.emp
  | a :: l => R.andp (R.coq_prop (x ≠ 0))
      (R.exp addr fun z => R.sepcon
        (R.sepcon (store_data x a) (store_link x z))
        (generic_sllseg store_data store_link z y l))

def generic_sllbseg (store_data : addr → A → R.expr)
    (store_link_slot : addr → addr → R.expr) (link_addr : addr → addr)
    (x y : addr) : List A → R.expr
  | [] => R.andp (R.coq_prop (x = y)) R.emp
  | a :: l => R.exp addr fun z => R.andp (R.coq_prop (z ≠ 0))
      (R.sepcon (R.sepcon (store_link_slot x z) (store_data z a))
        (generic_sllbseg store_data store_link_slot link_addr (link_addr z) y l))

theorem generic_sll_zero (store_data : addr → A → R.expr)
    (store_link : addr → addr → R.expr) (x : addr) (l : List A) (hx : x = 0) :
    R.derivable1 (generic_sll R store_data store_link x l)
      (R.andp (R.coq_prop (l = [])) R.emp) := by
  subst x
  cases l with
  | nil =>
      intro state h
      exact ⟨rfl, h.2⟩
  | cons a l =>
      intro state h
      exact (h.1 rfl).elim

theorem generic_sll_not_zero (store_data : addr → A → R.expr)
    (store_link : addr → addr → R.expr) (x : addr) (l : List A) (hx : x ≠ 0) :
    R.derivable1 (generic_sll R store_data store_link x l)
      (R.exp addr fun y => R.exp A fun a => R.exp (List A) fun l0 =>
        R.andp (R.coq_prop (l = a :: l0))
          (R.sepcon (R.sepcon (store_data x a) (store_link x y))
            (generic_sll R store_data store_link y l0))) := by
  cases l with
  | nil =>
      intro state h
      exact (hx h.1).elim
  | cons a l =>
      intro state h
      rcases h with ⟨_, y, hspatial⟩
      exact ⟨y, a, l, rfl, hspatial⟩

theorem generic_sll_not_zero' (store_data : addr → A → R.expr)
    (store_link : addr → addr → R.expr) (x : addr) (l : List A) (hx : x ≠ 0) :
    R.derivable1 (generic_sll R store_data store_link x l)
      (R.coq_prop (l ≠ [])) := by
  cases l with
  | nil =>
      intro state h
      exact (hx h.1).elim
  | cons a l =>
      intro _ _
      change a :: l ≠ []
      intro h
      cases h

theorem generic_sllseg_len1 (store_data : addr → A → R.expr)
    (store_link : addr → addr → R.expr) (x : addr) (a : A) (y : addr) (hx : x ≠ 0) :
    R.derivable1 (R.sepcon (store_data x a) (store_link x y))
      (generic_sllseg R store_data store_link x y [a]) := by
  intro state h
  rcases R.unit_join state with ⟨unit, hunit, hjoin⟩
  exact ⟨hx, y, state, unit, hjoin, h, rfl, hunit⟩

theorem generic_sllseg_sllseg (store_data : addr → A → R.expr)
    (store_link : addr → addr → R.expr) (x y z : addr) (l1 l2 : List A) :
    R.derivable1
      (R.sepcon (generic_sllseg R store_data store_link x y l1)
        (generic_sllseg R store_data store_link y z l2))
      (generic_sllseg R store_data store_link x z (l1 ++ l2)) := by
  induction l1 generalizing x with
  | nil =>
      simp only [List.nil_append, generic_sllseg]
      intro state h
      rcases h with ⟨left, right, hjoin, ⟨hxy, hunit⟩, hright⟩
      subst x
      have hrightState := R.unit_spec right state left hunit
        (R.join_comm left right state hjoin)
      subst state
      exact hright
  | cons a l1 ih =>
      simp only [List.cons_append, generic_sllseg]
      intro state h
      rcases h with ⟨left, right, hjoin, hleft, hright⟩
      rcases hleft with ⟨hx, z0, stores, rest, hstoresRest, hstores, hrec⟩
      rcases R.join_assoc stores rest right left state hstoresRest hjoin with
        ⟨restRight, hrestRight, hstoresResult⟩
      have htail := ih z0 restRight ⟨rest, right, hrestRight, hrec, hright⟩
      exact ⟨hx, z0, stores, restRight, hstoresResult, hstores, htail⟩

theorem generic_sllseg_sll (store_data : addr → A → R.expr)
    (store_link : addr → addr → R.expr) (x y : addr) (l1 l2 : List A) :
    R.derivable1
      (R.sepcon (generic_sllseg R store_data store_link x y l1)
        (generic_sll R store_data store_link y l2))
      (generic_sll R store_data store_link x (l1 ++ l2)) := by
  induction l1 generalizing x with
  | nil =>
      simp only [List.nil_append, generic_sllseg]
      intro state h
      rcases h with ⟨left, right, hjoin, ⟨hxy, hunit⟩, hright⟩
      subst x
      have hrightState := R.unit_spec right state left hunit
        (R.join_comm left right state hjoin)
      subst state
      exact hright
  | cons a l1 ih =>
      simp only [List.cons_append, generic_sllseg, generic_sll]
      intro state h
      rcases h with ⟨left, right, hjoin, hleft, hright⟩
      rcases hleft with ⟨hx, z0, stores, rest, hstoresRest, hstores, hrec⟩
      rcases R.join_assoc stores rest right left state hstoresRest hjoin with
        ⟨restRight, hrestRight, hstoresResult⟩
      have htail := ih z0 restRight ⟨rest, right, hrestRight, hrec, hright⟩
      exact ⟨hx, z0, stores, restRight, hstoresResult, hstores, htail⟩

-- Pure heap reassociation used by the slot-segment conversion. No property of
-- a scalar store or a concrete field-address computation is needed.
private theorem join_pair_pair_reassoc
    (p d n s pd ns result : R.model)
    (hpd : R.join p d pd) (hns : R.join n s ns)
    (hresult : R.join pd ns result) :
    ∃ dn dns, R.join d n dn ∧ R.join dn s dns ∧ R.join p dns result := by
  rcases R.join_assoc p d ns pd result hpd hresult with ⟨dns, hdns, hpdns⟩
  rcases R.join_assoc s n d ns dns (R.join_comm n s ns hns)
      (R.join_comm d ns dns hdns) with ⟨dn, hnd, hsdn⟩
  exact ⟨dn, dns, R.join_comm n d dn hnd, R.join_comm s dn dns hsdn, hpdns⟩

theorem generic_sllbseg_2_sllseg (store_data : addr → A → R.expr)
    (store_link store_link_slot : addr → addr → R.expr) (link_addr : addr → addr)
    (Hslot : ∀ x y, R.derivable1 (store_link_slot (link_addr x) y) (store_link x y))
    (x y z : addr) (l : List A) :
    R.derivable1
      (R.sepcon (generic_sllbseg R store_data store_link_slot link_addr x y l)
        (store_link_slot y z))
      (R.exp addr fun y' => R.sepcon (store_link_slot x y')
        (generic_sllseg R store_data store_link y' z l)) := by
  induction l generalizing x with
  | nil =>
      simp only [generic_sllbseg]
      intro state h
      rcases h with ⟨left, right, hjoin, ⟨hxy, hunit⟩, hstore⟩
      subst x
      have hrightState := R.unit_spec right state left hunit
        (R.join_comm left right state hjoin)
      subst state
      rcases R.unit_join right with ⟨unit, hunit, hrightUnit⟩
      exact ⟨z, right, unit, hrightUnit, hstore, rfl, hunit⟩
  | cons a l ih =>
      simp only [generic_sllbseg]
      intro state h
      rcases h with ⟨left, right, hjoin, hleft, hright⟩
      rcases hleft with ⟨xv, hxv, stores, tail, hstoresTail, hstores, htail⟩
      rcases R.join_assoc stores tail right left state hstoresTail hjoin with
        ⟨tailRight, htailRight, hstoresResult⟩
      rcases ih (link_addr xv) tailRight ⟨tail, right, htailRight, htail, hright⟩ with
        ⟨next, nextState, segState, hnextSeg, hnext, hseg⟩
      rcases hstores with ⟨ptrState, dataState, hptrData, hptr, hdata⟩
      rcases join_pair_pair_reassoc R ptrState dataState nextState segState
          stores tailRight state hptrData hnextSeg hstoresResult with
        ⟨dataNext, bodyState, hdataNext, hbody, hresult⟩
      exact ⟨xv, ptrState, bodyState, hresult, hptr,
        hxv, next, dataNext, segState, hbody,
        ⟨dataState, nextState, hdataNext, hdata, Hslot xv next nextState hnext⟩, hseg⟩

theorem generic_sllbseg_len1 (store_data : addr → A → R.expr)
    (store_link_slot : addr → addr → R.expr) (link_addr : addr → addr)
    (x y : addr) (a : A) (hy : y ≠ 0) :
    R.derivable1 (R.sepcon (store_link_slot x y) (store_data y a))
      (generic_sllbseg R store_data store_link_slot link_addr x (link_addr y) [a]) := by
  intro state h
  rcases R.unit_join state with ⟨unit, hunit, hjoin⟩
  exact ⟨y, hy, state, unit, hjoin, h, rfl, hunit⟩

theorem generic_sllbseg_sllbseg (store_data : addr → A → R.expr)
    (store_link_slot : addr → addr → R.expr) (link_addr : addr → addr)
    (x y z : addr) (l1 l2 : List A) :
    R.derivable1
      (R.sepcon (generic_sllbseg R store_data store_link_slot link_addr x y l1)
        (generic_sllbseg R store_data store_link_slot link_addr y z l2))
      (generic_sllbseg R store_data store_link_slot link_addr x z (l1 ++ l2)) := by
  induction l1 generalizing x with
  | nil =>
      simp only [List.nil_append, generic_sllbseg]
      intro state h
      rcases h with ⟨left, right, hjoin, ⟨hxy, hunit⟩, hright⟩
      subst x
      have hrightState := R.unit_spec right state left hunit
        (R.join_comm left right state hjoin)
      subst state
      exact hright
  | cons a l1 ih =>
      simp only [List.cons_append, generic_sllbseg]
      intro state h
      rcases h with ⟨left, right, hjoin, hleft, hright⟩
      rcases hleft with ⟨u, hu, stores, tail, hstoresTail, hstores, htail⟩
      rcases R.join_assoc stores tail right left state hstoresTail hjoin with
        ⟨tailRight, htailRight, hstoresResult⟩
      have hcombined := ih (link_addr u) tailRight ⟨tail, right, htailRight, htail, hright⟩
      exact ⟨u, hu, stores, tailRight, hstoresResult, hstores, hcombined⟩

theorem generic_sllseg_0_sll (store_data : addr → A → R.expr)
    (store_link : addr → addr → R.expr) (x : addr) (l : List A) :
    R.derivable1 (generic_sllseg R store_data store_link x 0 l)
      (generic_sll R store_data store_link x l) := by
  induction l generalizing x with
  | nil =>
      exact R.derivable1_refl _
  | cons a l ih =>
      intro state h
      rcases h with ⟨hx, z, stores, tail, hjoin, hstores, htail⟩
      exact ⟨hx, z, stores, tail, hjoin, hstores, ih z tail htail⟩

end SimpleC.SL.PredModule.GenericSllPredSig
