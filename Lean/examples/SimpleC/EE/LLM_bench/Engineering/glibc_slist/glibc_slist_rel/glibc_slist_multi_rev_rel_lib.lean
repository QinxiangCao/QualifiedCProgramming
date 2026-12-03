import SimpleC.SL.LeanPrinterPrelude
import MonadLib.MonadErr.monadesafe_lib
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_rev_rel_lib
open MonadLib MonadLib.MonadErr
abbrev MretTy := List Int
def rev_append_local_M_loop_M1 (a : List Int × List Int) : MONAD MretTy := MonadErr.ret a.2
def rev_append_local_M_loop_M2 (a : List Int × List Int) : MONAD (List Int × List Int) :=
  match a.1 with
  | [] => MonadErr.ret a
  | v :: rest => MonadErr.ret (rest, v :: a.2)
def rev_append_local_guardP (a : List Int × List Int) : Prop := a.1 ≠ []
def rev_append_local_M_loop_end (r : MretTy) : MONAD MretTy := MonadErr.ret r
def rev_append_local_M_loop_body (a : List Int × List Int) : MONAD (CntOrBrk (List Int × List Int) MretTy) :=
  choice (MonadErr.bind (testPure (¬rev_append_local_guardP a)) (fun _ =>
    MonadErr.bind (rev_append_local_M_loop_M1 a) (fun r => «break» r)))
    (MonadErr.bind (testPure (rev_append_local_guardP a)) (fun _ =>
      MonadErr.bind (rev_append_local_M_loop_M2 a) (fun r => «continue» r)))
noncomputable def rev_append_local_M_loop_aux := repeat_break rev_append_local_M_loop_body
noncomputable def rev_append_local_M_loop (l1 l2 : List Int) := rev_append_local_M_loop_aux (l1,l2)
def rev_append_local_M_loop_before (l1 l2 : List Int) : MONAD (List Int × List Int) := MonadErr.ret (l1,l2)
noncomputable def rev_append_local_M (l1 l2 : List Int) : MONAD MretTy :=
  MonadErr.bind (rev_append_local_M_loop_before l1 l2) (fun s =>
    MonadErr.bind (rev_append_local_M_loop_aux s) rev_append_local_M_loop_end)

theorem rev_append_local_M_loop_aux_Hoare (rest acc target : List Int) :
    Hoare (fun _ : Unit => rest.reverse ++ acc = target)
      (rev_append_local_M_loop_aux (rest,acc)) (fun r _ => r = target) := by
  refine Hoare_repeat_break rev_append_local_M_loop_body
    (fun s _ => s.1.reverse ++ s.2 = target) (fun r _ => r = target) ?_ (rest,acc)
  rintro ⟨rest,acc⟩
  cases rest <;>
    simp only [Hoare,rev_append_local_M_loop_body,rev_append_local_M_loop_M1,
      rev_append_local_M_loop_M2,rev_append_local_guardP,choice,testPure,
      MonadErr.bind,MonadErr.nrm_nrm,MonadErr.nrm_err,MonadErr.ret,«break»,«continue»,
      List.reverse_nil,List.reverse_cons,List.nil_append,List.append_assoc,List.singleton_append] <;> aesop

theorem rev_append_local_M_Hoare (l1 l2 : List Int) :
    Hoare ATrue (rev_append_local_M l1 l2) (fun r _ => r = l1.reverse ++ l2) := by
  have ht := rev_append_local_M_loop_aux_Hoare l1 l2 (l1.reverse ++ l2)
  have hi : l1.reverse ++ l2 = l1.reverse ++ l2 := rfl
  constructor
  · rintro r s1 s2 _ ⟨s,sm,⟨rfl,_⟩,r0,sr,hr,⟨rfl,_⟩⟩
    exact ht.1 r sm sr hi hr
  · rintro s _ (hf | ⟨l0,sm,⟨rfl,_⟩,he⟩)
    · exact hf
    · rcases he with he | ⟨_,_,_,hf⟩
      · exact ht.2 sm hi he
      · exact hf
noncomputable def glibc_slist_clean_multi_rev_M (l1 l2 : List Int) : MONAD (List Int) :=
  MonadErr.bind (rev_append_local_M l1 []) (fun r => MonadErr.bind (rev_append_local_M l2 r) MonadErr.ret)
theorem glibc_slist_clean_multi_rev_M_Hoare (l1 l2 : List Int) :
    Hoare ATrue (glibc_slist_clean_multi_rev_M l1 l2) (fun r _ => r = l2.reverse ++ l1.reverse) := by
  have h1 := rev_append_local_M_Hoare l1 []
  have h2 := rev_append_local_M_Hoare l2 l1.reverse
  constructor
  · rintro r s1 s2 _ ⟨xy,sm,hr,r0,sr,hr0,⟨rfl,_⟩⟩
    have hxy : xy = l1.reverse := by simpa only [List.append_nil] using h1.1 xy s1 sm trivial hr
    subst xy
    exact h2.1 r sm sr trivial hr0
  · rintro s _ (he | ⟨xy,sm,hr,he⟩)
    · exact h1.2 s trivial he
    · have hxy : xy = l1.reverse := by simpa only [List.append_nil] using h1.1 xy s sm trivial hr
      subst xy
      rcases he with he | ⟨_,_,_,hf⟩
      · exact h2.2 sm trivial he
      · exact hf
end SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_rev_rel_lib
