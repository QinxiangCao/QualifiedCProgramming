import SimpleC.SL.LeanPrinterPrelude
import MonadLib.MonadErr.monadesafe_lib
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_merge_rel_lib
open MonadLib MonadLib.MonadErr
abbrev MretTy := List Int
abbrev MergeState := (List Int × List Int) × List Int
inductive early_result (S Ret : Type) where
  | Continue : S → early_result S Ret
  | ReturnNow : Ret → early_result S Ret
def glibc_slist_clean_merge_M_loop_M1 (a : MergeState) : MONAD MretTy := MonadErr.ret (a.1.1 ++ a.1.2)
def glibc_slist_clean_merge_M_loop_M2 (a : MergeState) : MONAD (early_result MergeState MretTy) :=
  match a.2 with
  | [] => MonadErr.ret (.Continue a)
  | y :: ys => match a.1.2 with
    | [] => MonadErr.ret (.ReturnNow (a.1.1 ++ y::ys))
    | c :: [] => MonadErr.ret (.ReturnNow ((a.1.1 ++ [c,y]) ++ ys))
    | c :: d :: cs => MonadErr.ret (.Continue ((a.1.1 ++ [c,y],d::cs),ys))
def glibc_slist_clean_merge_guardP (a : MergeState) : Prop := a.2 ≠ []
def glibc_slist_clean_merge_M_loop_end (r : MretTy) : MONAD MretTy := MonadErr.ret r
def glibc_slist_clean_merge_M_after_loop (r : early_result MretTy MretTy) : MONAD MretTy :=
  match r with
  | .Continue r => glibc_slist_clean_merge_M_loop_end r
  | .ReturnNow r => MonadErr.ret r
def glibc_slist_clean_merge_M_loop_body (a : MergeState) : MONAD (CntOrBrk MergeState (early_result MretTy MretTy)) :=
  choice (MonadErr.bind (testPure (¬glibc_slist_clean_merge_guardP a)) (fun _ =>
    MonadErr.bind (glibc_slist_clean_merge_M_loop_M1 a) (fun r => «break» (.Continue r))))
    (MonadErr.bind (testPure (glibc_slist_clean_merge_guardP a)) (fun _ =>
      MonadErr.bind (glibc_slist_clean_merge_M_loop_M2 a) (fun r => match r with
        | .Continue s => «continue» s
        | .ReturnNow r => «break» (.ReturnNow r))))
noncomputable def glibc_slist_clean_merge_M_loop_aux := repeat_break glibc_slist_clean_merge_M_loop_body
noncomputable def glibc_slist_clean_merge_M_loop (l1 l2 l3 : List Int) := glibc_slist_clean_merge_M_loop_aux ((l1,l2),l3)
def glibc_slist_clean_merge_M_loop_before (l1 l2 : List Int) : MONAD (early_result MergeState MretTy) :=
  match l1 with
  | [] => MonadErr.ret (.ReturnNow l2)
  | _::_ => MonadErr.ret (.Continue (([],l1),l2))
noncomputable def glibc_slist_clean_merge_M (l1 l2 : List Int) : MONAD MretTy :=
  MonadErr.bind (glibc_slist_clean_merge_M_loop_before l1 l2) (fun e => match e with
    | .Continue s => MonadErr.bind (glibc_slist_clean_merge_M_loop_aux s) glibc_slist_clean_merge_M_after_loop
    | .ReturnNow r => MonadErr.ret r)

theorem glibc_slist_clean_merge_insert_perm (pref cs ys target : List Int) (c y : Int)
    (h : ((pref ++ c::cs) ++ y::ys).Perm target) :
    (((pref ++ [c,y]) ++ cs) ++ ys).Perm target := by
  have hm : (y :: (cs ++ ys)).Perm (cs ++ y::ys) := List.perm_middle.symm
  have hp := (hm.cons c).append_left pref
  apply List.Perm.trans ?_ h
  simpa only [List.append_assoc,List.cons_append,List.nil_append] using hp
private def result (target : List Int) (r : early_result MretTy MretTy) : Prop :=
  match r with
  | .Continue r | .ReturnNow r => r.Perm target

theorem glibc_slist_clean_merge_M_loop_aux_Hoare (pref cursor ys target : List Int) :
    Hoare (fun _ : Unit => ((pref ++ cursor) ++ ys).Perm target)
      (glibc_slist_clean_merge_M_loop_aux ((pref,cursor),ys)) (fun r _ => result target r) := by
  refine Hoare_repeat_break glibc_slist_clean_merge_M_loop_body
    (fun a _ => ((a.1.1 ++ a.1.2) ++ a.2).Perm target) (fun r _ => result target r) ?_ ((pref,cursor),ys)
  rintro ⟨⟨pre,cs⟩,ys⟩
  have hstep := glibc_slist_clean_merge_insert_perm pre
  cases ys with
  | nil =>
    simp only [Hoare,glibc_slist_clean_merge_M_loop_body,glibc_slist_clean_merge_M_loop_M1,
      glibc_slist_clean_merge_M_loop_M2,glibc_slist_clean_merge_guardP,choice,testPure,
      MonadErr.bind,MonadErr.nrm_nrm,MonadErr.nrm_err,MonadErr.ret,«break»,«continue»,result,List.append_nil]
    aesop
  | cons y ys =>
    cases cs with
    | nil =>
      simp only [Hoare,glibc_slist_clean_merge_M_loop_body,glibc_slist_clean_merge_M_loop_M1,
        glibc_slist_clean_merge_M_loop_M2,glibc_slist_clean_merge_guardP,choice,testPure,
        MonadErr.bind,MonadErr.nrm_nrm,MonadErr.nrm_err,MonadErr.ret,«break»,«continue»,result,List.append_nil]
      aesop
    | cons c cs =>
      have hp := glibc_slist_clean_merge_insert_perm pre cs ys target c y
      cases cs <;>
        simp only [Hoare,glibc_slist_clean_merge_M_loop_body,glibc_slist_clean_merge_M_loop_M1,
          glibc_slist_clean_merge_M_loop_M2,glibc_slist_clean_merge_guardP,choice,testPure,
          MonadErr.bind,MonadErr.nrm_nrm,MonadErr.nrm_err,MonadErr.ret,«break»,«continue»,result,
          List.append_assoc,List.cons_append,List.nil_append] at hp ⊢ <;> aesop

theorem glibc_slist_clean_merge_M_Hoare (l1 l2 : List Int) :
    Hoare ATrue (glibc_slist_clean_merge_M l1 l2) (fun r _ => r.Perm (l1 ++ l2)) := by
  cases l1 with
  | nil =>
    constructor
    · rintro r s1 s2 _ ⟨e,se,⟨rfl,_⟩,⟨rfl,_⟩⟩; exact List.Perm.refl _
    · rintro s _ (hf | ⟨e,se,⟨rfl,_⟩,hf⟩) <;> exact hf
  | cons c cs =>
    have ht := glibc_slist_clean_merge_M_loop_aux_Hoare [] (c::cs) l2 ((c::cs)++l2)
    constructor
    · rintro r s1 s2 _ ⟨e,se,⟨rfl,_⟩,re,sr,hr,he⟩
      have h := ht.1 re se sr (List.Perm.refl _) hr
      cases re <;> rcases he with ⟨rfl,_⟩ <;> exact h
    · rintro s _ (hf | ⟨e,se,⟨rfl,_⟩,he⟩)
      · exact hf
      · rcases he with he | ⟨re,sr,_,hf⟩
        · exact ht.2 se (List.Perm.refl _) he
        · cases re <;> exact hf
end SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_merge_rel_lib
