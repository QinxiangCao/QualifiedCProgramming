import SimpleC.SL.LeanPrinterPrelude
import MonadLib.MonadErr.monadesafe_lib
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_rev_rel_lib
open MonadLib MonadLib.MonadErr
abbrev MretTy := List Int
def glibc_slist_clean_rev_M_loop_M1 (a : List Int × List Int) : MONAD MretTy := MonadErr.ret a.1
def glibc_slist_clean_rev_M_loop_M2 (a : List Int × List Int) : MONAD (List Int × List Int) :=
  match a.2 with
  | [] => MonadErr.ret a
  | v :: rest => MonadErr.ret (v :: a.1, rest)
def glibc_slist_clean_rev_guardP (a : List Int × List Int) : Prop := a.2 ≠ []
def glibc_slist_clean_rev_M_loop_end (r : MretTy) : MONAD MretTy := MonadErr.ret r
def glibc_slist_clean_rev_M_loop_body (a : List Int × List Int) : MONAD (CntOrBrk (List Int × List Int) MretTy) :=
  choice (MonadErr.bind (testPure (¬glibc_slist_clean_rev_guardP a)) (fun _ =>
    MonadErr.bind (glibc_slist_clean_rev_M_loop_M1 a) (fun r => «break» r)))
    (MonadErr.bind (testPure (glibc_slist_clean_rev_guardP a)) (fun _ =>
      MonadErr.bind (glibc_slist_clean_rev_M_loop_M2 a) (fun r => «continue» r)))
noncomputable def glibc_slist_clean_rev_M_loop_aux := repeat_break glibc_slist_clean_rev_M_loop_body
noncomputable def glibc_slist_clean_rev_M_loop (l1 l2 : List Int) := glibc_slist_clean_rev_M_loop_aux (l1,l2)
def glibc_slist_clean_rev_M_loop_before (l : List Int) : MONAD (List Int × List Int) := MonadErr.ret ([],l)
noncomputable def glibc_slist_clean_rev_M (l : List Int) : MONAD MretTy :=
  MonadErr.bind (glibc_slist_clean_rev_M_loop_before l) (fun s =>
    MonadErr.bind (glibc_slist_clean_rev_M_loop_aux s) glibc_slist_clean_rev_M_loop_end)

theorem glibc_slist_clean_rev_M_loop_aux_Hoare (acc rest target : List Int) :
    Hoare (fun _ : Unit => rest.reverse ++ acc = target)
      (glibc_slist_clean_rev_M_loop_aux (acc,rest)) (fun r _ => r = target) := by
  refine Hoare_repeat_break glibc_slist_clean_rev_M_loop_body
    (fun s _ => s.2.reverse ++ s.1 = target) (fun r _ => r = target) ?_ (acc,rest)
  rintro ⟨acc,rest⟩
  cases rest <;>
    simp only [Hoare,glibc_slist_clean_rev_M_loop_body,glibc_slist_clean_rev_M_loop_M1,
      glibc_slist_clean_rev_M_loop_M2,glibc_slist_clean_rev_guardP,choice,testPure,
      MonadErr.bind,MonadErr.nrm_nrm,MonadErr.nrm_err,MonadErr.ret,«break»,«continue»,
      List.reverse_nil,List.reverse_cons,List.nil_append,List.append_assoc,List.singleton_append] <;> aesop

theorem glibc_slist_clean_rev_M_Hoare (l : List Int) :
    Hoare ATrue (glibc_slist_clean_rev_M l) (fun r _ => r = l.reverse) := by
  have ht := glibc_slist_clean_rev_M_loop_aux_Hoare [] l l.reverse
  have hi : l.reverse ++ [] = l.reverse := List.append_nil _
  constructor
  · rintro r s1 s2 _ ⟨s,sm,⟨rfl,_⟩,r0,sr,hr,⟨rfl,_⟩⟩
    exact ht.1 r sm sr hi hr
  · rintro s _ (hf | ⟨l0,sm,⟨rfl,_⟩,he⟩)
    · exact hf
    · rcases he with he | ⟨_,_,_,hf⟩
      · exact ht.2 sm hi he
      · exact hf
end SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_rev_rel_lib
