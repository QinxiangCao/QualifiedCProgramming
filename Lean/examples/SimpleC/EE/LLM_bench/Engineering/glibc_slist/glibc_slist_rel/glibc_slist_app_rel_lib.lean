import SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.list_append_raw_rel_lib
namespace SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_app_rel_lib
open MonadLib MonadLib.MonadErr
open SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.list_append_raw_rel_lib
noncomputable def glibc_slist_clean_app_M (x y : List Int) : MONAD (List Int) := list_append_raw_M x y
def residual_prog_in_glibc_slist_clean_app_M_call_1 (r : List Int) : MONAD (List Int) := MonadErr.ret r
theorem glibc_slist_clean_app_M_Hoare (l1 l2 : List Int) :
    Hoare ATrue (glibc_slist_clean_app_M l1 l2) (fun r _ => r = l1 ++ l2) :=
  list_append_raw_M_Hoare l1 l2
end SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_app_rel_lib
