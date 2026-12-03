import SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_iter_rel_lib
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_iter_back_rel_lib
open MonadLib MonadLib.MonadErr
abbrev range := glibc_slist_iter_rel_lib.range
abbrev list_sum := glibc_slist_iter_rel_lib.list_sum
def maketuple {A B : Type} (a : A) (b : B) : A × B := (a,b)
def residual_prog_in_glibc_slist_clean_iter_back_M_call_1 (v : Int) (r : List Int × Int) : MONAD (List Int × Int) :=
  MonadErr.bind (MonadLib.assert (-2147483648 ≤ r.2 + v ∧ r.2 + v ≤ 2147483647))
    (fun _ => MonadErr.ret (v :: r.1,r.2+v))
def glibc_slist_clean_iter_back_M : List Int → MONAD (List Int × Int)
  | [] => MonadErr.ret ([],0)
  | v::rest => MonadErr.bind (glibc_slist_clean_iter_back_M rest)
      (residual_prog_in_glibc_slist_clean_iter_back_M_call_1 v)

theorem range_cons_inv (v : Int) (xs : List Int) (h : range (v::xs)) :
    range xs ∧ (-100 ≤ v ∧ v ≤ 100) := by
  rcases h with ⟨hl,ha⟩
  refine ⟨⟨?_,fun x hx => ha x (List.mem_cons_of_mem v hx)⟩,ha v (List.mem_cons_self ..)⟩
  simp only [List.length_cons,Int.natCast_add,Int.natCast_one] at hl
  omega

theorem glibc_slist_clean_iter_back_M_Hoare (l : List Int) :
    Hoare (fun _ : Unit => range l) (glibc_slist_clean_iter_back_M l) (fun r _ => r = (l,list_sum l)) := by
  induction l with
  | nil =>
    constructor
    · rintro r s1 s2 _ ⟨rfl,_⟩; rfl
    · intro s _ h; exact h
  | cons v xs ih =>
    have bounds (hp : range (v::xs)) : -2147483648 ≤ list_sum xs + v ∧ list_sum xs + v ≤ 2147483647 := by
      rcases range_cons_inv v xs hp with ⟨⟨hl,ha⟩,hv⟩
      have hb := glibc_slist_iter_rel_lib.list_sum_range_bound xs ha
      change -100 * (xs.length : Int) ≤ list_sum xs ∧ list_sum xs ≤ 100 * (xs.length : Int) at hb
      omega
    constructor
    · rintro r s1 s2 hp ⟨re,sr,hrec,_,_,_,⟨rfl,_⟩⟩
      have he := ih.1 re s1 sr (range_cons_inv v xs hp).1 hrec
      subst re
      simp only [list_sum,glibc_slist_iter_rel_lib.list_sum,List.sum_cons,Int.add_comm]
    · rintro s hp (he | ⟨re,sr,hrec,he⟩)
      · exact ih.2 s (range_cons_inv v xs hp).1 he
      · have hr := ih.1 re s sr (range_cons_inv v xs hp).1 hrec
        subst re
        rcases he with he | ⟨_,_,_,hf⟩
        · exact he (bounds hp)
        · exact hf
end SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_iter_back_rel_lib
