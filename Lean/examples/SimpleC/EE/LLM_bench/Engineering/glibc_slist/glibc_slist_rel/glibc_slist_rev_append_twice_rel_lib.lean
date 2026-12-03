import SimpleC.SL.LeanPrinterPrelude
import MonadLib.MonadErr.monadesafe_lib
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_rev_append_twice_rel_lib
open MonadLib MonadLib.MonadErr
abbrev MretTy := List Int
def glibc_slist_clean_rev_append_twice_M_loop_M1 (a : List Int × List Int) : MONAD MretTy := MonadErr.ret a.2
def glibc_slist_clean_rev_append_twice_M_loop_M2 (a : List Int × List Int) : MONAD (List Int × List Int) :=
  match a.1 with
  | [] => MonadErr.ret a
  | v :: [] => MonadErr.ret ([], v :: a.2)
  | v :: w :: rest => MonadErr.ret (rest, w :: v :: a.2)
def glibc_slist_clean_rev_append_twice_guardP (a : List Int × List Int) : Prop := a.1 ≠ []
def glibc_slist_clean_rev_append_twice_M_loop_end (r : MretTy) : MONAD MretTy := MonadErr.ret r
def glibc_slist_clean_rev_append_twice_M_loop_body (a : List Int × List Int) : MONAD (CntOrBrk (List Int × List Int) MretTy) :=
  choice (MonadErr.bind (testPure (¬glibc_slist_clean_rev_append_twice_guardP a)) (fun _ =>
    MonadErr.bind (glibc_slist_clean_rev_append_twice_M_loop_M1 a) (fun r => «break» r)))
    (MonadErr.bind (testPure (glibc_slist_clean_rev_append_twice_guardP a)) (fun _ =>
      MonadErr.bind (glibc_slist_clean_rev_append_twice_M_loop_M2 a) (fun r => «continue» r)))
noncomputable def glibc_slist_clean_rev_append_twice_M_loop_aux := repeat_break glibc_slist_clean_rev_append_twice_M_loop_body
noncomputable def glibc_slist_clean_rev_append_twice_M_loop (l1 l2 : List Int) := glibc_slist_clean_rev_append_twice_M_loop_aux (l1,l2)
def glibc_slist_clean_rev_append_twice_M_loop_before (l1 l2 : List Int) : MONAD (List Int × List Int) := MonadErr.ret (l1,l2)
noncomputable def glibc_slist_clean_rev_append_twice_M (l1 l2 : List Int) : MONAD MretTy :=
  MonadErr.bind (glibc_slist_clean_rev_append_twice_M_loop_before l1 l2) (fun s =>
    MonadErr.bind (glibc_slist_clean_rev_append_twice_M_loop_aux s) glibc_slist_clean_rev_append_twice_M_loop_end)

theorem glibc_slist_clean_rev_append_twice_M_loop_aux_Hoare (rest acc target : List Int) :
    Hoare (fun _ : Unit => rest.reverse ++ acc = target)
      (glibc_slist_clean_rev_append_twice_M_loop_aux (rest,acc)) (fun r _ => r = target) := by
  refine Hoare_repeat_break glibc_slist_clean_rev_append_twice_M_loop_body
    (fun s _ => s.1.reverse ++ s.2 = target) (fun r _ => r = target) ?_ (rest,acc)
  rintro ⟨rest,acc⟩
  cases rest with
  | nil =>
    simp only [Hoare,glibc_slist_clean_rev_append_twice_M_loop_body,glibc_slist_clean_rev_append_twice_M_loop_M1,
      glibc_slist_clean_rev_append_twice_M_loop_M2,glibc_slist_clean_rev_append_twice_guardP,choice,testPure,
      MonadErr.bind,MonadErr.nrm_nrm,MonadErr.nrm_err,MonadErr.ret,«break»,«continue»,
      List.reverse_nil,List.reverse_cons,List.nil_append,List.append_assoc,List.singleton_append] <;> aesop
  | cons v rest =>
    cases rest <;>
    simp only [Hoare,glibc_slist_clean_rev_append_twice_M_loop_body,glibc_slist_clean_rev_append_twice_M_loop_M1,
      glibc_slist_clean_rev_append_twice_M_loop_M2,glibc_slist_clean_rev_append_twice_guardP,choice,testPure,
      MonadErr.bind,MonadErr.nrm_nrm,MonadErr.nrm_err,MonadErr.ret,«break»,«continue»,
      List.reverse_nil,List.reverse_cons,List.nil_append,List.append_assoc,List.singleton_append] <;> aesop

theorem glibc_slist_clean_rev_append_twice_M_Hoare (l1 l2 : List Int) :
    Hoare ATrue (glibc_slist_clean_rev_append_twice_M l1 l2) (fun r _ => r = l1.reverse ++ l2) := by
  have ht := glibc_slist_clean_rev_append_twice_M_loop_aux_Hoare l1 l2 (l1.reverse ++ l2)
  have hi : l1.reverse ++ l2 = l1.reverse ++ l2 := rfl
  constructor
  · rintro r s1 s2 _ ⟨s,sm,⟨rfl,_⟩,r0,sr,hr,⟨rfl,_⟩⟩
    exact ht.1 r sm sr hi hr
  · rintro s _ (hf | ⟨l0,sm,⟨rfl,_⟩,he⟩)
    · exact hf
    · rcases he with he | ⟨_,_,_,hf⟩
      · exact ht.2 sm hi he
      · exact hf
end SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_rev_append_twice_rel_lib
