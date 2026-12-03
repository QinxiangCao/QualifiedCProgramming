import SimpleC.SL.LeanPrinterPrelude
import MonadLib.MonadErr.monadesafe_lib
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_iter_twice_rel_lib
open MonadLib MonadLib.MonadErr
def maketuple {A B : Type} (a : A) (b : B) : A × B := (a,b)
def range (l : List Int) : Prop := (l.length : Int) ≤ 100 ∧ ∀ x ∈ l, -100 ≤ x ∧ x ≤ 100
def list_sum (l : List Int) : Int := l.sum
abbrev MretTy := List Int × Int
abbrev IterState := (List Int × List Int) × Int
def glibc_slist_clean_iter_twice_M_loop_M1 (a : IterState) : MONAD MretTy := MonadErr.ret (a.1.1 ++ a.1.2,a.2)
def glibc_slist_clean_iter_twice_M_loop_M2 (a : IterState) : MONAD IterState :=
  match a.1.2 with
  | [] => MonadErr.ret a
  | v :: [] => MonadErr.bind (MonadLib.assert (-2147483648 ≤ a.2 + v ∧ a.2 + v ≤ 2147483647))
      (fun _ => MonadErr.ret ((a.1.1 ++ [v],[]),a.2+v))
  | v :: w :: rest => MonadErr.bind (MonadLib.assert (-2147483648 ≤ a.2 + v ∧ a.2 + v ≤ 2147483647))
      (fun _ => MonadErr.bind (MonadLib.assert (-2147483648 ≤ a.2 + v + w ∧ a.2 + v + w ≤ 2147483647))
        (fun _ => MonadErr.ret ((a.1.1 ++ [v,w],rest),a.2+v+w)))
def glibc_slist_clean_iter_twice_guardP (a : IterState) : Prop := a.1.2 ≠ []
def glibc_slist_clean_iter_twice_M_loop_end (r : MretTy) : MONAD MretTy := MonadErr.ret r
def glibc_slist_clean_iter_twice_M_loop_body (a : IterState) : MONAD (CntOrBrk IterState MretTy) :=
  choice (MonadErr.bind (testPure (¬glibc_slist_clean_iter_twice_guardP a)) (fun _ =>
    MonadErr.bind (glibc_slist_clean_iter_twice_M_loop_M1 a) (fun r => «break» r)))
    (MonadErr.bind (testPure (glibc_slist_clean_iter_twice_guardP a)) (fun _ =>
      MonadErr.bind (glibc_slist_clean_iter_twice_M_loop_M2 a) (fun r => «continue» r)))
noncomputable def glibc_slist_clean_iter_twice_M_loop_aux := repeat_break glibc_slist_clean_iter_twice_M_loop_body
noncomputable def glibc_slist_clean_iter_twice_M_loop (l1 l2 : List Int) (s : Int) := glibc_slist_clean_iter_twice_M_loop_aux ((l1,l2),s)
def glibc_slist_clean_iter_twice_M_loop_before (l : List Int) : MONAD IterState := MonadErr.ret (([],l),0)
noncomputable def glibc_slist_clean_iter_twice_M (l : List Int) : MONAD MretTy :=
  MonadErr.bind (glibc_slist_clean_iter_twice_M_loop_before l) (fun s =>
    MonadErr.bind (glibc_slist_clean_iter_twice_M_loop_aux s) glibc_slist_clean_iter_twice_M_loop_end)

theorem list_sum_app (l1 l2 : List Int) : list_sum (l1 ++ l2) = list_sum l1 + list_sum l2 := List.sum_append
theorem list_sum_singleton (x : Int) : list_sum ([x]) = x := Int.add_zero _
theorem list_sum_range_bound (l : List Int) (h : ∀ x ∈ l, -100 ≤ x ∧ x ≤ 100) :
    -100 * (l.length : Int) ≤ list_sum l ∧ list_sum l ≤ 100 * (l.length : Int) := by
  induction l with
  | nil => simp only [list_sum,List.sum_nil,List.length_nil,Int.natCast_zero,Int.mul_zero,le_refl,and_self]
  | cons x xs ih =>
    have hx := h x (List.mem_cons_self ..)
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp only [list_sum,List.sum_cons,List.length_cons,Int.natCast_add,Int.natCast_one] at *
    omega

private def inv (target : List Int) (a : IterState) : Prop :=
  a.1.1 ++ a.1.2 = target ∧ a.2 = list_sum a.1.1 ∧ range target

private theorem step_inv (pref rest target : List Int) (s v : Int)
    (h : inv target ((pref,v::rest),s)) :
    (-2147483648 ≤ s+v ∧ s+v ≤ 2147483647) ∧ inv target ((pref++[v],rest),s+v) := by
  rcases h with ⟨ht,hs,hlen,hall⟩
  dsimp only at ht hs hlen hall
  subst target
  have hp : ∀ x ∈ pref, -100 ≤ x ∧ x ≤ 100 := fun x hx => hall x (List.mem_append_left _ hx)
  have hv := hall v (List.mem_append_right _ (List.mem_cons_self ..))
  have hb := list_sum_range_bound pref hp
  simp only [List.length_append,List.length_cons,Int.natCast_add,Int.natCast_one] at hlen
  constructor
  · omega
  · refine ⟨?_,?_,⟨?_,hall⟩⟩
    · simp only [List.append_assoc,List.singleton_append]
    · rw [list_sum_app,list_sum_singleton]; omega
    · simpa only [List.length_append,List.length_cons,Int.natCast_add,Int.natCast_one] using hlen

theorem glibc_slist_clean_iter_twice_M_loop_aux_Hoare (pref rest target : List Int) (s : Int) :
    Hoare (fun _ : Unit => inv target ((pref,rest),s))
      (glibc_slist_clean_iter_twice_M_loop_aux ((pref,rest),s)) (fun r _ => r = (target,list_sum target)) := by
  refine Hoare_repeat_break glibc_slist_clean_iter_twice_M_loop_body (fun a _ => inv target a)
    (fun r _ => r = (target,list_sum target)) ?_ ((pref,rest),s)
  rintro ⟨⟨pre,remaining⟩,acc⟩
  cases remaining with
  | nil =>
    simp only [Hoare,glibc_slist_clean_iter_twice_M_loop_body,glibc_slist_clean_iter_twice_M_loop_M1,
      glibc_slist_clean_iter_twice_M_loop_M2,glibc_slist_clean_iter_twice_guardP,choice,testPure,
      MonadErr.bind,MonadErr.nrm_nrm,MonadErr.nrm_err,MonadErr.ret,«break»,«continue»,inv,List.append_nil]
    aesop
  | cons v rest =>
    cases rest with
    | nil =>
      have hs := step_inv pre [] target acc v
      simp only [Hoare,glibc_slist_clean_iter_twice_M_loop_body,glibc_slist_clean_iter_twice_M_loop_M1,
        glibc_slist_clean_iter_twice_M_loop_M2,glibc_slist_clean_iter_twice_guardP,choice,testPure,
        MonadErr.bind,MonadErr.nrm_nrm,MonadErr.nrm_err,MonadErr.ret,MonadLib.assert,«break»,«continue»]
      aesop
    | cons w rest =>
      have hs : inv target ((pre,v::w::rest),acc) →
          (-2147483648 ≤ acc+v ∧ acc+v ≤ 2147483647) ∧
          (-2147483648 ≤ acc+v+w ∧ acc+v+w ≤ 2147483647) ∧
          inv target ((pre++[v,w],rest),acc+v+w) := by
        intro hp
        have h1 := step_inv pre (w::rest) target acc v hp
        have h2 := step_inv (pre++[v]) rest target (acc+v) w h1.2
        refine ⟨h1.1,h2.1,?_⟩
        simpa only [List.append_assoc,List.singleton_append] using h2.2
      simp only [Hoare,glibc_slist_clean_iter_twice_M_loop_body,glibc_slist_clean_iter_twice_M_loop_M1,
        glibc_slist_clean_iter_twice_M_loop_M2,glibc_slist_clean_iter_twice_guardP,choice,testPure,
        MonadErr.bind,MonadErr.nrm_nrm,MonadErr.nrm_err,MonadErr.ret,MonadLib.assert,«break»,«continue»]
      aesop

theorem glibc_slist_clean_iter_twice_M_Hoare (l : List Int) :
    Hoare (fun _ : Unit => range l) (glibc_slist_clean_iter_twice_M l) (fun r _ => r = (l,list_sum l)) := by
  have ht := glibc_slist_clean_iter_twice_M_loop_aux_Hoare [] l l 0
  constructor
  · rintro r s1 s2 hp ⟨s,sm,⟨rfl,_⟩,r0,sr,hr,⟨rfl,_⟩⟩
    exact ht.1 r sm sr ⟨rfl,rfl,hp⟩ hr
  · rintro s hp (hf | ⟨l0,sm,⟨rfl,_⟩,he⟩)
    · exact hf
    · rcases he with he | ⟨_,_,_,hf⟩
      · exact ht.2 sm ⟨rfl,rfl,hp⟩ he
      · exact hf
end SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_iter_twice_rel_lib
