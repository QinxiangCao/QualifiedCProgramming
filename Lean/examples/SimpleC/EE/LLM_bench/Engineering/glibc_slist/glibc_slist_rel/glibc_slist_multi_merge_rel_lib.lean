import SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_merge_rel_lib
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_lib
open MonadLib MonadLib.MonadErr
abbrev MretTy := List Int
abbrev MergeState := ((List Int × List Int) × List Int) × List Int
inductive early_result (S Ret : Type) where
  | Continue : S → early_result S Ret
  | ReturnNow : Ret → early_result S Ret
def glibc_slist_clean_multi_merge_M_loop_M1 (a : MergeState) : MONAD MretTy := MonadErr.ret (a.1.1.1 ++ a.1.1.2)
private def insert_state (pref cs ys zs : List Int) (c node : Int) : MergeState :=
  match cs with
  | [] => (((pref++[c],[node]),ys),zs)
  | _::_ => (((pref++[c,node],cs),ys),zs)
def glibc_slist_clean_multi_merge_M_loop_M2 (a : MergeState) : MONAD MergeState :=
  match a.1.1.2 with
  | [] => MonadErr.ret a
  | c::cs => choice
      (MonadErr.bind (testPure (a.1.2 ≠ [])) (fun _ => match a.1.2 with
        | [] => MonadErr.ret a
        | node::ys => MonadErr.ret (insert_state a.1.1.1 cs ys a.2 c node)))
      (MonadErr.bind (testPure (a.2 ≠ [])) (fun _ => match a.2 with
        | [] => MonadErr.ret a
        | node::zs => MonadErr.ret (insert_state a.1.1.1 cs a.1.2 zs c node)))
def glibc_slist_clean_multi_merge_guardP (a : MergeState) : Prop := a.1.2 ≠ [] ∨ a.2 ≠ []
def glibc_slist_clean_multi_merge_M_loop_end (r : MretTy) : MONAD MretTy := MonadErr.ret r
def glibc_slist_clean_multi_merge_M_loop_body (a : MergeState) : MONAD (CntOrBrk MergeState MretTy) :=
  choice (MonadErr.bind (testPure (¬glibc_slist_clean_multi_merge_guardP a)) (fun _ =>
    MonadErr.bind (glibc_slist_clean_multi_merge_M_loop_M1 a) (fun r => «break» r)))
    (MonadErr.bind (testPure (glibc_slist_clean_multi_merge_guardP a)) (fun _ =>
      MonadErr.bind (glibc_slist_clean_multi_merge_M_loop_M2 a) (fun r => «continue» r)))
noncomputable def glibc_slist_clean_multi_merge_M_loop_aux := repeat_break glibc_slist_clean_multi_merge_M_loop_body
noncomputable def glibc_slist_clean_multi_merge_M_loop (l1 l2 l3 l4 : List Int) := glibc_slist_clean_multi_merge_M_loop_aux (((l1,l2),l3),l4)
def glibc_slist_clean_multi_merge_M_loop_before (l1 l2 l3 : List Int) : MONAD (early_result MergeState MretTy) :=
  match l1,l2 with
  | [],[] => MonadErr.ret (.ReturnNow l3)
  | [],_::_ => MonadErr.ret (.Continue ((([],l2),[]),l3))
  | _::_,_ => MonadErr.ret (.Continue ((([],l1),l2),l3))
noncomputable def glibc_slist_clean_multi_merge_M (l1 l2 l3 : List Int) : MONAD MretTy :=
  MonadErr.bind (glibc_slist_clean_multi_merge_M_loop_before l1 l2 l3) (fun e => match e with
    | .Continue s => MonadErr.bind (glibc_slist_clean_multi_merge_M_loop_aux s) glibc_slist_clean_multi_merge_M_loop_end
    | .ReturnNow r => MonadErr.ret r)
private def contents (a : MergeState) : List Int := ((a.1.1.1 ++ a.1.1.2) ++ a.1.2) ++ a.2
private theorem insert_y (pref cs ys zs : List Int) (c y : Int) :
    (contents (insert_state pref cs ys zs c y)).Perm (contents (((pref,c::cs),y::ys),zs)) := by
  have hp := (glibc_slist_merge_rel_lib.glibc_slist_clean_merge_insert_perm pref cs ys ((pref++c::cs)++y::ys) c y (List.Perm.refl _)).append_right zs
  cases cs <;> simpa only [contents,insert_state,List.append_assoc,List.cons_append,List.nil_append] using hp
private theorem insert_z (pref cs ys zs : List Int) (c z : Int) :
    (contents (insert_state pref cs ys zs c z)).Perm (contents (((pref,c::cs),ys),z::zs)) := by
  have hp : (z :: ((cs++ys)++zs)).Perm ((cs++ys)++z::zs) := List.perm_middle.symm
  have hp := (hp.cons c).append_left pref
  cases cs <;> simpa only [contents,insert_state,List.append_assoc,List.cons_append,List.nil_append] using hp
private theorem step_preserves (a : MergeState) (target : List Int) :
    Hoare (fun _ : Unit => (contents a).Perm target) (glibc_slist_clean_multi_merge_M_loop_M2 a)
      (fun r _ => (contents r).Perm target) := by
  rcases a with ⟨⟨⟨pref,cs⟩,ys⟩,zs⟩
  cases cs with
  | nil => exact Hoare_ret _ _ _ (fun _ => id)
  | cons c cs =>
    constructor
    · rintro r s1 s2 hp (hy | hz)
      · rcases hy with ⟨_,_,⟨_,hn⟩,hr⟩
        cases ys with
        | nil => exact False.elim (hn rfl)
        | cons y ys =>
          rcases hr with ⟨rfl,_⟩
          exact (insert_y pref cs ys zs c y).trans hp
      · rcases hz with ⟨_,_,⟨_,hn⟩,hr⟩
        cases zs with
        | nil => exact False.elim (hn rfl)
        | cons z zs =>
          rcases hr with ⟨rfl,_⟩
          exact (insert_z pref cs ys zs c z).trans hp
    · rintro s hp (he | he) <;> rcases he with he | ⟨_,_,_,he⟩
      all_goals first | exact he | cases ys <;> cases zs <;> exact he

theorem glibc_slist_clean_multi_merge_M_loop_aux_Hoare (pref cs ys zs target : List Int) :
    Hoare (fun _ : Unit => (((pref++cs)++ys)++zs).Perm target)
      (glibc_slist_clean_multi_merge_M_loop_aux (((pref,cs),ys),zs)) (fun r _ => r.Perm target) := by
  refine Hoare_repeat_break glibc_slist_clean_multi_merge_M_loop_body
    (fun a _ => (contents a).Perm target) (fun r _ => r.Perm target) ?_ (((pref,cs),ys),zs)
  rintro a
  have ht := step_preserves a target
  constructor
  · rintro r s1 s2 hp (hstop | hstep)
    · rcases hstop with ⟨_,_,⟨_,hn⟩,v,sv,⟨rfl,_⟩,⟨rfl,_⟩⟩
      have hy : a.1.2 = [] := by by_contra h; exact hn (Or.inl h)
      have hz : a.2 = [] := by by_contra h; exact hn (Or.inr h)
      simpa only [contents,hy,hz,List.append_nil] using hp
    · rcases hstep with ⟨_,_,⟨rfl,_⟩,a',sa,hr,⟨rfl,_⟩⟩
      exact ht.1 a' s1 sa hp hr
  · rintro s hp (he | he)
    · rcases he with he | ⟨_,_,_,he | ⟨_,_,_,he⟩⟩ <;> exact he
    · rcases he with he | ⟨_,_,⟨rfl,_⟩,he⟩
      · exact he
      · rcases he with he | ⟨_,_,_,hf⟩
        · exact ht.2 s hp he
        · exact hf

theorem glibc_slist_clean_multi_merge_M_Hoare (l1 l2 l3 : List Int) :
    Hoare ATrue (glibc_slist_clean_multi_merge_M l1 l2 l3) (fun r _ => r.Perm ((l1++l2)++l3)) := by
  cases l1 with
  | nil =>
    cases l2 with
    | nil =>
      constructor
      · rintro r s1 s2 _ ⟨e,se,⟨rfl,_⟩,⟨rfl,_⟩⟩; exact List.Perm.refl _
      · rintro s _ (hf | ⟨e,se,⟨rfl,_⟩,hf⟩) <;> exact hf
    | cons c cs =>
      have ht := glibc_slist_clean_multi_merge_M_loop_aux_Hoare [] (c::cs) [] l3 ((c::cs)++l3)
      constructor
      · rintro r s1 s2 _ ⟨e,se,⟨rfl,_⟩,re,sr,hr,⟨rfl,_⟩⟩
        exact ht.1 r se sr (by simp only [List.nil_append,List.append_nil]; exact List.Perm.refl _) hr
      · rintro s _ (hf | ⟨e,se,⟨rfl,_⟩,he⟩)
        · exact hf
        · rcases he with he | ⟨_,_,_,hf⟩
          · exact ht.2 se (by simp only [List.nil_append,List.append_nil]; exact List.Perm.refl _) he
          · exact hf
  | cons c cs =>
    have ht := glibc_slist_clean_multi_merge_M_loop_aux_Hoare [] (c::cs) l2 l3 (((c::cs)++l2)++l3)
    constructor
    · rintro r s1 s2 _ ⟨e,se,⟨rfl,_⟩,re,sr,hr,⟨rfl,_⟩⟩
      exact ht.1 r se sr (List.Perm.refl _) hr
    · rintro s _ (hf | ⟨e,se,⟨rfl,_⟩,he⟩)
      · exact hf
      · rcases he with he | ⟨_,_,_,hf⟩
        · exact ht.2 se (List.Perm.refl _) he
        · exact hf
end SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_lib
