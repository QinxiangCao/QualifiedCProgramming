import SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.list_append_raw_rel_lib
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
namespace SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_copy_rel_lib
open MonadLib MonadLib.MonadErr
open SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.list_append_raw_rel_lib (list_append_raw_M list_append_raw_M_Hoare)
def maketuple {A B : Type} (a : A) (b : B) : A × B := (a,b)
abbrev MretTy := List Int × List Int
abbrev CopyState := (List Int × List Int) × List Int
inductive early_result (S Ret : Type) where
  | Continue : S → early_result S Ret
  | ReturnNow : Ret → early_result S Ret
def glibc_slist_clean_copy_M_loop_M1 (a : CopyState) : MONAD MretTy := MonadErr.ret (a.1.1 ++ a.1.2,a.2)
noncomputable def glibc_slist_clean_copy_M_loop_M2 (a : CopyState) : MONAD (early_result CopyState MretTy) :=
  match a.1.2 with
  | [] => MonadErr.ret (.Continue a)
  | v :: rest => choice (MonadErr.ret (.ReturnNow (a.1.1 ++ a.1.2,[])))
    (MonadErr.bind (list_append_raw_M a.2 [v]) (fun r => MonadErr.ret (.Continue ((a.1.1 ++ [v],rest),r))))
def glibc_slist_clean_copy_guardP (a : CopyState) : Prop := a.1.2 ≠ []
def glibc_slist_clean_copy_M_loop_end (r : MretTy) : MONAD MretTy := MonadErr.ret r
def glibc_slist_clean_copy_M_after_loop (r : early_result MretTy MretTy) : MONAD MretTy :=
  match r with
  | .Continue r => glibc_slist_clean_copy_M_loop_end r
  | .ReturnNow r => MonadErr.ret r
noncomputable def glibc_slist_clean_copy_M_loop_body (a : CopyState) : MONAD (CntOrBrk CopyState (early_result MretTy MretTy)) :=
  choice (MonadErr.bind (testPure (¬glibc_slist_clean_copy_guardP a)) (fun _ =>
    MonadErr.bind (glibc_slist_clean_copy_M_loop_M1 a) (fun r => «break» (.Continue r))))
    (MonadErr.bind (testPure (glibc_slist_clean_copy_guardP a)) (fun _ =>
      MonadErr.bind (glibc_slist_clean_copy_M_loop_M2 a) (fun r => match r with
        | .Continue s => «continue» s
        | .ReturnNow r => «break» (.ReturnNow r))))
noncomputable def glibc_slist_clean_copy_M_loop_aux := repeat_break glibc_slist_clean_copy_M_loop_body
noncomputable def glibc_slist_clean_copy_M_loop (l1 l2 l3 : List Int) := glibc_slist_clean_copy_M_loop_aux ((l1,l2),l3)
def glibc_slist_clean_copy_M_loop_before (l : List Int) : MONAD CopyState := MonadErr.ret (([],l),[])
noncomputable def glibc_slist_clean_copy_M (l : List Int) : MONAD MretTy :=
  MonadErr.bind (glibc_slist_clean_copy_M_loop_before l) (fun s =>
    MonadErr.bind (glibc_slist_clean_copy_M_loop_aux s) glibc_slist_clean_copy_M_after_loop)
noncomputable def residual_prog_in_glibc_slist_clean_copy_M_call_1 (l1 : List Int) (v : Int) (rest r : List Int) : MONAD MretTy :=
  MonadErr.bind («continue» ((l1 ++ [v],rest),r)) (fun step =>
    MonadErr.bind (match step with
      | .by_continue a => repeat_break glibc_slist_clean_copy_M_loop_body a
      | .by_break b => MonadErr.ret b) glibc_slist_clean_copy_M_after_loop)
def glibc_slist_clean_copy_result (src copied : List Int) : Prop := copied = src ∨ copied = []
private def invariant (src : List Int) (s : CopyState) : Prop := s.1.1 ++ s.1.2 = src ∧ s.2 = s.1.1
private def result (src : List Int) (r : early_result MretTy MretTy) : Prop :=
  match r with
  | .Continue r | .ReturnNow r => r.1 = src ∧ glibc_slist_clean_copy_result src r.2

theorem glibc_slist_clean_copy_M_loop_aux_Hoare (pref rest copied src : List Int) :
    Hoare (fun _ : Unit => pref ++ rest = src ∧ copied = pref)
      (glibc_slist_clean_copy_M_loop_aux ((pref,rest),copied)) (fun r _ => result src r) := by
  refine Hoare_repeat_break glibc_slist_clean_copy_M_loop_body (fun s _ => invariant src s) (fun r _ => result src r) ?_ ((pref,rest),copied)
  rintro ⟨⟨pre,remaining⟩,acc⟩
  cases remaining with
  | nil =>
    simp only [Hoare,glibc_slist_clean_copy_M_loop_body,glibc_slist_clean_copy_guardP,
      glibc_slist_clean_copy_M_loop_M1,glibc_slist_clean_copy_M_loop_M2,
      choice,testPure,MonadErr.bind,MonadErr.nrm_nrm,MonadErr.nrm_err,MonadErr.ret,
      «break»,«continue»,invariant,result,glibc_slist_clean_copy_result,List.append_nil]
    aesop
  | cons v rest =>
    have ha := list_append_raw_M_Hoare acc [v]
    constructor
    · rintro r s1 s2 hp (hstop | hstep)
      · rcases hstop with ⟨_,_,⟨_,hn⟩,_⟩
        exact False.elim (hn (List.cons_ne_nil _ _))
      · rcases hstep with ⟨_,_,_,e,se,he,hr⟩
        rcases he with ⟨rfl,_⟩ | ⟨app,sa,haRun,⟨rfl,_⟩⟩
        · rcases hr with ⟨rfl,_⟩
          exact ⟨hp.1,Or.inr rfl⟩
        · rcases hr with ⟨rfl,_⟩
          have happ := ha.1 app _ sa trivial haRun
          exact ⟨by simpa only [List.append_assoc,List.singleton_append] using hp.1,
            happ.trans (congrArg (fun xs => xs ++ [v]) hp.2)⟩
    · rintro s hp (hf | he)
      · rcases hf with hf | ⟨_,_,_,hf | ⟨_,_,_,hf⟩⟩ <;> exact hf
      · rcases he with hf | ⟨_,_,_,he⟩
        · exact hf
        · rcases he with (hf | he) | ⟨e,se,he,hr⟩
          · exact hf
          · rcases he with he | ⟨_,_,_,hf⟩
            · exact ha.2 _ trivial he
            · exact hf
          · cases e <;> exact hr

theorem glibc_slist_clean_copy_M_Hoare (src : List Int) :
    Hoare ATrue (glibc_slist_clean_copy_M src)
      (fun r _ => r.1 = src ∧ glibc_slist_clean_copy_result src r.2) := by
  have ht := glibc_slist_clean_copy_M_loop_aux_Hoare [] src [] src
  constructor
  · rintro r s1 s2 _ ⟨s,sm,⟨rfl,_⟩,re,sr,hr,he⟩
    have h := ht.1 re sm sr ⟨rfl,rfl⟩ hr
    cases re <;> rcases he with ⟨rfl,_⟩ <;> exact h
  · rintro s _ (hf | ⟨s0,sm,⟨rfl,_⟩,he⟩)
    · exact hf
    · rcases he with he | ⟨re,sr,_,hf⟩
      · exact ht.2 sm ⟨rfl,rfl⟩ he
      · cases re <;> exact hf
end SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_copy_rel_lib
