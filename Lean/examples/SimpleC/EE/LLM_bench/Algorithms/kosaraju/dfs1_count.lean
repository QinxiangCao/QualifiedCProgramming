import SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_refinement
namespace Kosaraju
open AUXLib SumLib GraphLib MonadLib MonadLib.MonadErr
noncomputable section

theorem count_pred_congr {A:Type} (p q:A → Prop) (l:List A)
    (h:∀x,x∈l → (p x ↔ q x)) : count_pred p l=count_pred q l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have he:=h a (List.mem_cons_self)
    have ht:=ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [count_pred,ht]
    rw [propext he]
theorem count_pred_mono {A:Type} (p q:A → Prop) (l:List A)
    (h:∀x,x∈l → p x → q x) : count_pred p l≤count_pred q l := by
  induction l with
  | nil => exact le_refl _
  | cons a l ih =>
    have ha:=h a List.mem_cons_self
    have ht:=ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [count_pred]
    split_ifs with hp hq hq
    · omega
    · exact False.elim (hq (ha hp))
    · omega
    · exact ht
theorem count_pred_extra {A:Type} (p:A → Prop) (l:List A) (u:A)
    (hd:l.Nodup) (hu:u∈l) (hp:¬p u) : count_pred (fun x => p x ∨ x=u) l=count_pred p l+1 := by
  classical
  induction l with
  | nil => cases hu
  | cons a l ih =>
    rcases List.nodup_cons.mp hd with ⟨han,hd⟩
    by_cases hau:a=u
    · subst a
      have ht:count_pred (fun x => p x ∨ x=u) l=count_pred p l := by
        apply count_pred_congr
        intro x hx
        have hne:x≠u := by intro he; subst x; exact han hx
        exact or_iff_left hne
      simp only [count_pred,or_true,ite_true,if_neg hp,ht]
    · have hut:u∈l := (List.mem_cons.mp hu).resolve_left (Ne.symm hau)
      have ht:=ih hd hut
      simp only [count_pred,hau,or_false,ht]
      split <;> omega
theorem cardV_congr {g:AdjGraph} (hg:AdjGraphValid g) (p q:Int → Prop)
    (h:∀v,adj_vvalid g v → (p v ↔ q v)) : cardV g p=cardV g q :=
  count_pred_congr p q _ (fun v hv => h v ((bijective_vertices g hg v).mp hv))
theorem cardV_mono {g:AdjGraph} (hg:AdjGraphValid g) (p q:Int → Prop)
    (h:∀v,adj_vvalid g v → p v → q v) : cardV g p≤cardV g q :=
  count_pred_mono p q _ (fun v hv => h v ((bijective_vertices g hg v).mp hv))
theorem cardV_extra {g:AdjGraph} (hg:AdjGraphValid g) (p:Int → Prop) (u:Int)
    (hu:adj_vvalid g u) (hp:¬p u) : cardV g (fun x => p x ∨ x=u)=cardV g p+1 :=
  count_pred_extra p _ u (bijective_listV_NoDup g hg) ((bijective_vertices g hg u).mpr hu) hp
theorem dfs1_strict_unfinished {g:AdjGraph} {s:KSt} {u:Int} (hg:AdjGraphValid g)
    (hi:DFSFinishInv g s) (hu:adj_vvalid g u) (hv:s.visited1 u) (hz:s.finish u=0) :
    s.timer<cardV g s.visited1 := by
  have he:=cardV_extra hg (fun x => s.finish x≠0) u hu (by intro h; exact h hz)
  have hm:=cardV_mono hg (fun x => s.finish x≠0 ∨ x=u) s.visited1 (by
    intro x hx hh
    rcases hh with hh|rfl
    · by_contra h; exact hh (hi.1.2.1 x h)
    · exact hv)
  have ht:=hi.1.1
  change s.timer=cardV g (fun x => s.finish x≠0) at ht
  change cardV g (fun x => s.finish x≠0 ∨ x=u)=cardV g (fun x => s.finish x≠0)+1 at he
  omega

theorem dfs1_inv_visit {g:AdjGraph} {s t:KSt} {u:Int} (hg:AdjGraphValid g)
    (hi:DFSFinishInv g s) (hu:adj_vvalid g u) (hn:¬s.visited1 u)
    (hv:(visit1 u).nrm s () t) : DFSFinishInv g t := by
  rcases hv with ⟨hvis,ht,hf,_,_,_⟩
  have hm:=cardV_mono hg s.visited1 t.visited1 (fun v _ h => (hvis v).mpr (Or.inl h))
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_⟩
  · change t.timer=cardV g (fun v => t.finish v≠0)
    rw [ht,hf]; exact hi.1.1
  · intro v hn'
    rw [hf]; exact hi.1.2.1 v (fun h => hn' ((hvis v).mpr (Or.inl h)))
  · rw [ht]; exact le_trans hi.1.2.2.1 hm
  · intro v hv'
    rw [hf,ht]
    rcases (hvis v).mp hv' with hh|he
    · exact hi.1.2.2.2 v hh
    · subst v; rw [hi.1.2.1 u hn]; omega
  · intro v hn' hv'
    rcases (hvis v).mp hv' with hh|rfl
    · exact hi.2.1 v hn' hh
    · exact hn' hu
  · intro v hn'; rw [hf]; exact hi.2.2 v hn'

theorem dfs1_inv_finish {g:AdjGraph} {s t:KSt} {u:Int} (hg:AdjGraphValid g)
    (hi:DFSFinishInv g s) (hu:adj_vvalid g u) (hv:s.visited1 u) (hz:s.finish u=0)
    (hs:(set_finish u s.timer).nrm s () t) : DFSFinishInv g t := by
  rcases hs with ⟨ht,hfu,hfo,hv1,hv2,hsid,hnext⟩
  have he:=cardV_extra hg (fun x => s.finish x≠0) u hu (by intro h; exact h hz)
  have hc:=cardV_congr hg (fun x => t.finish x≠0) (fun x => s.finish x≠0 ∨ x=u) (by
    intro x hx
    change t.finish x≠0 ↔ s.finish x≠0 ∨ x=u
    by_cases hh:x=u
    · subst x; rw [hfu]; simp only [or_true]; exact iff_true_intro (by omega)
    · rw [hfo x hh]; exact (or_iff_left hh).symm)
  have hstrict:=dfs1_strict_unfinished hg hi hu hv hz
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_⟩
  · change t.timer=cardV g (fun x => t.finish x≠0)
    rw [ht,hc,he]; exact congrArg (·+1) hi.1.1
  · intro v hnv
    have hne:v≠u := by intro h; subst v; exact hnv (hv1 ▸ hv)
    rw [hfo v hne]; exact hi.1.2.1 v (fun h => hnv (hv1 ▸ h))
  · rw [ht,hv1]; omega
  · intro v hv'
    rw [hv1] at hv'
    by_cases h:v=u
    · subst v; rw [hfu,ht]
    · rw [hfo v h,ht]; have := hi.1.2.2.2 v hv'; omega
  · intro v hn hmark; rw [hv1] at hmark; exact hi.2.1 v hn hmark
  · intro v hn
    have hne:v≠u := by intro h; subst v; exact hn hu
    rw [hfo v hne]; exact hi.2.2 v hn
end
end Kosaraju
