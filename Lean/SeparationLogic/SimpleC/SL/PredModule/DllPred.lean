import Unifysl.LogicGenerator.demo932.Facade

namespace SimpleC.SL.PredModule.GenericDllPredSig

open Unifysl.LogicGenerator.demo932

variable (R : Facade.Context.{0, 0})
variable {A : Type}
variable (store_data : Int → A → R.expr)
variable (store_next store_prev : Int → Int → R.expr)

def generic_dlistrep (x prev : Int) : List A → R.expr
  | [] => R.andp (R.coq_prop (x = 0)) R.emp
  | a :: rest => R.andp (R.coq_prop (x ≠ 0))
      (R.exp Int fun y =>
        R.sepcon (R.sepcon (R.sepcon (store_data x a) (store_next x y))
          (store_prev x prev))
          (generic_dlistrep y x rest))

def generic_dllseg (x y px py : Int) : List A → R.expr
  | [] => R.andp (R.coq_prop (x = y))
      (R.andp (R.coq_prop (px = py)) R.emp)
  | a :: rest => R.andp (R.coq_prop (x ≠ 0))
      (R.exp Int fun z =>
        R.sepcon (R.sepcon (R.sepcon (store_data x a) (store_next x z))
          (store_prev x px))
          (generic_dllseg z y x py rest))

def generic_store_queue
    (store_queue_head store_queue_tail : Int → Int → R.expr)
    (x : Int) (l : List A) : R.expr :=
  R.exp Int fun h => R.exp Int fun t =>
    R.sepcon (R.sepcon (store_queue_head x h) (store_queue_tail x t))
      (generic_dllseg R store_data store_next store_prev h 0 0 t l)

private theorem dll_emp_left (P : R.expr) : R.derivable1 (R.sepcon R.emp P) P :=
  R.derivable1_trans _ _ _ (R.derivable1_sepcon_comm _ _)
    (R.derivable1_sepcon_emp_l _)

-- Reassociate only this internal proof frame. No new user-facing tactic or
-- predicate-specific automation is needed to extend a prefix past a last node.
private theorem dll_frame_three (H X D N P Q : R.expr)
    (h : R.derivable1 (R.sepcon H X) Q) :
    R.derivable1 (R.sepcon H (R.sepcon (R.sepcon (R.sepcon X D) N) P))
      (R.sepcon (R.sepcon (R.sepcon Q D) N) P) := by
  have h1 := R.derivable1_trans _ _ _ (R.derivable1_sepcon_assoc1 H X D)
    (R.derivable1_sepcon_mono _ _ _ _ h (R.derivable1_refl D))
  have h2 := R.derivable1_trans _ _ _ (R.derivable1_sepcon_assoc1 H (R.sepcon X D) N)
    (R.derivable1_sepcon_mono _ _ _ _ h1 (R.derivable1_refl N))
  exact R.derivable1_trans _ _ _
    (R.derivable1_sepcon_assoc1 H (R.sepcon (R.sepcon X D) N) P)
    (R.derivable1_sepcon_mono _ _ _ _ h2 (R.derivable1_refl P))

theorem generic_dllseg_len1 (x px nx : Int) (a : A) (hx : x ≠ 0) :
    R.derivable1
      (R.sepcon (R.sepcon (store_data x a) (store_next x nx)) (store_prev x px))
      (generic_dllseg R store_data store_next store_prev x nx px x [a]) := by
  intro state hs
  rcases R.derivable1_sepcon_emp_r _ state hs with ⟨head, tail, hjoin, hh, ht⟩
  exact ⟨hx, nx, head, tail, hjoin, hh, rfl, rfl, ht⟩

theorem generic_dllseg_dllseg (x y z px py pz : Int) (l1 l2 : List A) :
    R.derivable1
      (R.sepcon (generic_dllseg R store_data store_next store_prev x y px py l1)
        (generic_dllseg R store_data store_next store_prev y z py pz l2))
      (generic_dllseg R store_data store_next store_prev x z px pz (l1 ++ l2)) := by
  induction l1 generalizing x px with
  | nil =>
    intro state hs
    rcases hs with ⟨left, right, hjoin, hleft, hright⟩
    rcases hleft with ⟨hxy, hpxpy, hunit⟩
    subst x
    subst px
    exact dll_emp_left R _ state ⟨left, right, hjoin, hunit, hright⟩
  | cons a l1 ih =>
    intro state hs
    rcases hs with ⟨left, right, hjoin, hleft, hright⟩
    rcases hleft with ⟨hx, u, head, tail, hheadTail, hhead, htail⟩
    rcases R.join_assoc head tail right left state hheadTail hjoin with
      ⟨tailRight, htailRight, hheadResult⟩
    have hcombined := ih u x tailRight ⟨tail, right, htailRight, htail, hright⟩
    exact ⟨hx, u, head, tailRight, hheadResult, hhead, hcombined⟩

theorem generic_dllseg_head_zero (x y px py : Int) (l : List A) (hx : x = 0) :
    R.derivable1 (generic_dllseg R store_data store_next store_prev x y px py l)
      (R.andp (R.coq_prop (y = 0)) (R.andp (R.coq_prop (px = py))
        (R.andp (R.coq_prop (l = [])) R.emp))) := by
  cases l with
  | nil =>
    intro state hs
    exact ⟨hs.1.symm.trans hx, hs.2.1, rfl, hs.2.2⟩
  | cons a rest =>
    intro state hs
    exact False.elim (hs.1 hx)

theorem generic_dllseg_head_neq (x y px py : Int) (l : List A) (hxy : x ≠ y) :
    R.derivable1 (generic_dllseg R store_data store_next store_prev x y px py l)
      (R.exp Int fun z => R.exp A fun a => R.exp (List A) fun rest =>
        R.andp (R.coq_prop (l = a :: rest))
          (R.sepcon (R.sepcon (R.sepcon (store_data x a) (store_next x z))
            (store_prev x px))
            (generic_dllseg R store_data store_next store_prev z y x py rest))) := by
  cases l with
  | nil =>
    intro state hs
    exact False.elim (hxy hs.1)
  | cons a rest =>
    intro state hs
    rcases hs.2 with ⟨z, hbody⟩
    exact ⟨z, a, rest, rfl, hbody⟩

theorem generic_dllseg_head_neq_destruct_tail_aux (x y px py : Int) (l : List A) :
    R.derivable1 (generic_dllseg R store_data store_next store_prev x y px py l)
      (R.orp
        (R.andp (R.coq_prop (x = y)) (R.andp (R.coq_prop (px = py))
          (R.andp (R.coq_prop (l = [])) R.emp)))
        (R.exp Int fun z => R.exp (List A) fun rest => R.exp A fun a =>
          R.andp (R.coq_prop (py ≠ 0)) (R.andp (R.coq_prop (l = rest ++ [a]))
            (R.sepcon (R.sepcon (R.sepcon
              (generic_dllseg R store_data store_next store_prev x py px z rest)
              (store_data py a)) (store_next py y)) (store_prev py z))))) := by
  induction l generalizing x px with
  | nil =>
    intro state hs
    exact Or.inl ⟨hs.1, hs.2.1, rfl, hs.2.2⟩
  | cons a l ih =>
    intro state hs
    rcases hs with ⟨hx, u, head, tail, hjoin, hhead, htail⟩
    rcases ih u x tail htail with hempty | hlast
    · rcases hempty with ⟨huy, hxpy, hl, hunit⟩
      subst u
      subst py
      subst l
      have hnode := R.derivable1_sepcon_emp_l _ state
        ⟨head, tail, hjoin, hhead, hunit⟩
      have hprefix : R.derivable1 (store_data x a)
          (R.sepcon (generic_dllseg R store_data store_next store_prev x x px px [])
            (store_data x a)) := by
        intro s hdata
        have hs := R.derivable1_sepcon_comm _ _ s
          (R.derivable1_sepcon_emp_r _ s hdata)
        rcases hs with ⟨empty, data, hj, he, hd⟩
        exact ⟨empty, data, hj, ⟨rfl, rfl, he⟩, hd⟩
      have hresult := R.derivable1_sepcon_mono _ _ _ _
        (R.derivable1_sepcon_mono _ _ _ _ hprefix (R.derivable1_refl _))
        (R.derivable1_refl _) state hnode
      exact Or.inr ⟨px, [], a, hx, rfl, hresult⟩
    · rcases hlast with ⟨z, rest, last, hpy, hl, hbody⟩
      have hprefix : R.derivable1
          (R.sepcon (R.sepcon (R.sepcon (store_data x a) (store_next x u))
            (store_prev x px))
            (generic_dllseg R store_data store_next store_prev u py x z rest))
          (generic_dllseg R store_data store_next store_prev x py px z (a :: rest)) := by
        intro s hprefixBody
        exact ⟨hx, u, hprefixBody⟩
      have hresult := dll_frame_three R _ _ _ _ _ _ hprefix state
        ⟨head, tail, hjoin, hhead, hbody⟩
      have hlist : l = rest ++ [last] := hl
      have hcons : a :: l = (a :: rest) ++ [last] := by
        simpa only [List.cons_append] using congrArg (List.cons a) hlist
      exact Or.inr ⟨z, a :: rest, last, hpy, hcons, hresult⟩

theorem generic_dllseg_head_neq_destruct_tail (x y px py : Int) (l : List A)
    (hxy : x ≠ y) :
    R.derivable1 (generic_dllseg R store_data store_next store_prev x y px py l)
      (R.exp Int fun z => R.exp (List A) fun rest => R.exp A fun a =>
        R.andp (R.coq_prop (py ≠ 0)) (R.andp (R.coq_prop (l = rest ++ [a]))
          (R.sepcon (R.sepcon (R.sepcon
            (generic_dllseg R store_data store_next store_prev x py px z rest)
            (store_data py a)) (store_next py y)) (store_prev py z)))) := by
  intro state hs
  rcases generic_dllseg_head_neq_destruct_tail_aux R store_data store_next store_prev
      x y px py l state hs with hempty | hlast
  · exact False.elim (hxy hempty.1)
  · exact hlast

theorem generic_dllseg_head_neq_destruct_tail' (x y px py : Int) (l : List A)
    (hpxpy : px ≠ py) :
    R.derivable1 (generic_dllseg R store_data store_next store_prev x y px py l)
      (R.exp Int fun z => R.exp (List A) fun rest => R.exp A fun a =>
        R.andp (R.coq_prop (py ≠ 0)) (R.andp (R.coq_prop (l = rest ++ [a]))
          (R.sepcon (R.sepcon (R.sepcon
            (generic_dllseg R store_data store_next store_prev x py px z rest)
            (store_data py a)) (store_next py y)) (store_prev py z)))) := by
  intro state hs
  rcases generic_dllseg_head_neq_destruct_tail_aux R store_data store_next store_prev
      x y px py l state hs with hempty | hlast
  · exact False.elim (hpxpy hempty.2.1)
  · exact hlast

theorem generic_dll_zero (x prev : Int) (l : List A) (hx : x = 0) :
    R.derivable1 (generic_dlistrep R store_data store_next store_prev x prev l)
      (R.andp (R.coq_prop (l = [])) R.emp) := by
  cases l with
  | nil =>
    intro state hs
    exact ⟨rfl, hs.2⟩
  | cons a rest =>
    intro state hs
    exact False.elim (hs.1 hx)

theorem generic_dll_not_zero (x prev : Int) (l : List A) (hx : x ≠ 0) :
    R.derivable1 (generic_dlistrep R store_data store_next store_prev x prev l)
      (R.exp Int fun y => R.exp A fun a => R.exp (List A) fun rest =>
        R.andp (R.coq_prop (l = a :: rest))
          (R.sepcon (R.sepcon (R.sepcon (store_data x a) (store_next x y))
            (store_prev x prev))
            (generic_dlistrep R store_data store_next store_prev y x rest))) := by
  cases l with
  | nil =>
    intro state hs
    exact False.elim (hx hs.1)
  | cons a rest =>
    intro state hs
    rcases hs.2 with ⟨y, hbody⟩
    exact ⟨y, a, rest, rfl, hbody⟩

theorem generic_dllseg_dlistrep (x y px py : Int) (l1 l2 : List A) :
    R.derivable1
      (R.sepcon (generic_dllseg R store_data store_next store_prev x y px py l1)
        (generic_dlistrep R store_data store_next store_prev y py l2))
      (generic_dlistrep R store_data store_next store_prev x px (l1 ++ l2)) := by
  induction l1 generalizing x px with
  | nil =>
    intro state hs
    rcases hs with ⟨left, right, hjoin, hleft, hright⟩
    rcases hleft with ⟨hxy, hpxpy, hunit⟩
    subst x
    subst px
    exact dll_emp_left R _ state ⟨left, right, hjoin, hunit, hright⟩
  | cons a l1 ih =>
    intro state hs
    rcases hs with ⟨left, right, hjoin, hleft, hright⟩
    rcases hleft with ⟨hx, u, head, tail, hheadTail, hhead, htail⟩
    rcases R.join_assoc head tail right left state hheadTail hjoin with
      ⟨tailRight, htailRight, hheadResult⟩
    have hcombined := ih u x tailRight ⟨tail, right, htailRight, htail, hright⟩
    exact ⟨hx, u, head, tailRight, hheadResult, hhead, hcombined⟩

end SimpleC.SL.PredModule.GenericDllPredSig
