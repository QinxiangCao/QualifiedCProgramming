import SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.list_append_raw_rel_lib
namespace SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_append_rel_lib
open MonadLib MonadLib.MonadErr
open SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.list_append_raw_rel_lib
noncomputable def glibc_slist_clean_multi_append_M (x y z : List Int) : MONAD (List Int) :=
  MonadErr.bind (list_append_raw_M x y) (fun r => MonadErr.bind (list_append_raw_M r z) MonadErr.ret)
noncomputable def residual_prog_in_glibc_slist_clean_multi_append_M_call_1 (z r : List Int) : MONAD (List Int) :=
  MonadErr.bind (list_append_raw_M r z) MonadErr.ret
def residual_prog_in_glibc_slist_clean_multi_append_M_call_2 (r : List Int) : MONAD (List Int) := MonadErr.ret r
theorem glibc_slist_clean_multi_append_M_Hoare (l1 l2 l3 : List Int) :
    Hoare ATrue (glibc_slist_clean_multi_append_M l1 l2 l3) (fun r _ => r = (l1 ++ l2) ++ l3) := by
  have h1 := list_append_raw_M_Hoare l1 l2
  have h2 := list_append_raw_M_Hoare (l1 ++ l2) l3
  constructor
  · rintro r s1 s2 _ ⟨xy,sm,hr,r0,sr,hr0,⟨rfl,_⟩⟩
    have hxy := h1.1 xy s1 sm trivial hr
    subst xy
    exact h2.1 r sm sr trivial hr0
  · rintro s _ (he | ⟨xy,sm,hr,he⟩)
    · exact h1.2 s trivial he
    · have hxy := h1.1 xy s sm trivial hr
      subst xy
      rcases he with he | ⟨_,_,_,hf⟩
      · exact h2.2 sm trivial he
      · exact hf
end SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_append_rel_lib
