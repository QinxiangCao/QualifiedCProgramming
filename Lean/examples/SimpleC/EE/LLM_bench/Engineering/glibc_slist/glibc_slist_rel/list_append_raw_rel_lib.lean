import SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.list_tail_rel_lib
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.list_append_raw_rel_lib
open MonadLib MonadLib.MonadErr
open SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.list_tail_rel_lib (list_tail_M list_tail_M_Hoare)
abbrev MretTy := List Int × List Int
inductive early_result (S Ret : Type) where
  | Continue : S → early_result S Ret
  | ReturnNow : Ret → early_result S Ret
def list_append_raw_M_before (l1 l2 : List Int) : MONAD (early_result MretTy (List Int)) :=
  match l1 with
  | [] => MonadErr.ret (.ReturnNow l2)
  | _ :: _ => MonadErr.ret (.Continue (l1,l2))
noncomputable def list_append_raw_M_normal (s : MretTy) : MONAD (List Int) :=
  MonadErr.bind (list_tail_M s.1) (fun r => MonadErr.ret (r.1 ++ (r.2 :: s.2)))
noncomputable def list_append_raw_M (l1 l2 : List Int) : MONAD (List Int) :=
  MonadErr.bind (list_append_raw_M_before l1 l2) (fun e => match e with
    | .Continue s => list_append_raw_M_normal s
    | .ReturnNow r => MonadErr.ret r)
def residual_prog_in_list_append_raw_M_call_1 (l2 : List Int) (r : List Int × Int) : MONAD (List Int) :=
  MonadErr.ret (r.1 ++ (r.2 :: l2))
theorem list_append_raw_M_Hoare (l1 l2 : List Int) :
    Hoare ATrue (list_append_raw_M l1 l2) (fun r _ => r = l1 ++ l2) := by
  cases l1 with
  | nil =>
    constructor
    · rintro r s1 s2 _ ⟨e,s0,⟨rfl,_⟩,⟨rfl,_⟩⟩
      rfl
    · rintro s _ (hf | ⟨e,s0,⟨rfl,_⟩,hf⟩) <;> exact hf
  | cons x xs =>
    have ht := list_tail_M_Hoare (x::xs) (List.cons_ne_nil _ _)
    constructor
    · rintro r s1 s2 _ ⟨e,s0,⟨rfl,_⟩,tail,sm,hr,⟨rfl,_⟩⟩
      have he := ht.1 tail s0 sm trivial hr
      rw [he,List.append_assoc]
      rfl
    · rintro s _ (hf | ⟨e,s0,⟨rfl,_⟩,he⟩)
      · exact hf
      · rcases he with he | ⟨_,_,_,hf⟩
        · exact ht.2 s0 trivial he
        · exact hf
end SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.list_append_raw_rel_lib
