import SimpleC.SL.LeanPrinterPrelude
import MonadLib.MonadErr.monadesafe_lib
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_free_rel_lib
open MonadLib MonadLib.MonadErr
abbrev MretTy := Unit
def glibc_slist_clean_free_M_loop_M1 (_ : List Int) : MONAD Unit := MonadErr.ret ()
def glibc_slist_clean_free_M_loop_M2 (xs : List Int) : MONAD (List Int) := MonadErr.ret xs.tail
def glibc_slist_clean_free_guardP (xs : List Int) : Prop := xs ≠ []
def glibc_slist_clean_free_M_loop_end (r : Unit) : MONAD Unit := MonadErr.ret r
def glibc_slist_clean_free_M_loop_body (a : List Int) : MONAD (CntOrBrk (List Int) Unit) :=
  choice (MonadErr.bind (testPure (¬glibc_slist_clean_free_guardP a)) (fun _ =>
    MonadErr.bind (glibc_slist_clean_free_M_loop_M1 a) (fun r => «break» r)))
    (MonadErr.bind (testPure (glibc_slist_clean_free_guardP a)) (fun _ =>
      MonadErr.bind (glibc_slist_clean_free_M_loop_M2 a) (fun r => «continue» r)))
noncomputable def glibc_slist_clean_free_M_loop_aux := repeat_break glibc_slist_clean_free_M_loop_body
noncomputable def glibc_slist_clean_free_M_loop (l : List Int) : MONAD Unit := glibc_slist_clean_free_M_loop_aux l
def glibc_slist_clean_free_M_loop_before (l : List Int) : MONAD (List Int) := MonadErr.ret l
noncomputable def glibc_slist_clean_free_M (l : List Int) : MONAD Unit :=
  MonadErr.bind (glibc_slist_clean_free_M_loop_before l) (fun s =>
    MonadErr.bind (glibc_slist_clean_free_M_loop_aux s) glibc_slist_clean_free_M_loop_end)
theorem glibc_slist_clean_free_M_loop_aux_Hoare (l : List Int) :
    Hoare ATrue (glibc_slist_clean_free_M_loop_aux l) (fun r _ => r = ()) := by
  refine Hoare_repeat_break glibc_slist_clean_free_M_loop_body (fun _ _ => True) (fun r _ => r = ()) ?_ l
  intro a
  simp only [Hoare,glibc_slist_clean_free_M_loop_body,glibc_slist_clean_free_M_loop_M1,
    glibc_slist_clean_free_M_loop_M2,choice,testPure,MonadErr.bind,MonadErr.nrm_nrm,
    MonadErr.nrm_err,MonadErr.ret,«break»,«continue»]
  aesop
theorem glibc_slist_clean_free_M_Hoare (l : List Int) :
    Hoare ATrue (glibc_slist_clean_free_M l) (fun r _ => r = ()) := by
  have ht := glibc_slist_clean_free_M_loop_aux_Hoare l
  constructor
  · rintro r s1 s2 _ ⟨s,sm,⟨rfl,_⟩,r0,sr,hr,⟨rfl,_⟩⟩
    exact ht.1 r sm sr trivial hr
  · rintro s _ (hf | ⟨l0,sm,⟨rfl,_⟩,he⟩)
    · exact hf
    · rcases he with he | ⟨_,_,_,hf⟩
      · exact ht.2 sm trivial he
      · exact hf
end SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_free_rel_lib
