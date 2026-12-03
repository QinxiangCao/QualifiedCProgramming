import SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_frame
import SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_order_graph
namespace Kosaraju
open GraphLib
noncomputable section

structure FinishOrderPost (g:AdjGraph) (u:Int) (base s:KSt) : Prop where
  frame : finish_frame g base s
  root : s.visited1 u
  closed_new : ∀v w,s.visited1 v → ¬base.visited1 v → rev_step g v w → s.visited1 w
  reach_new : ∀v,s.visited1 v → ¬base.visited1 v → rev_reachable g u v
  timer_mono : base.timer≤s.timer
  strict_new : ∀v,s.visited1 v → ¬base.visited1 v → base.timer<s.finish v
  root_last : ∀v,s.visited1 v → ¬base.visited1 v → s.finish v≤s.finish u
  nonclosed : nonclosed_reaches g u base → nonclosed_reaches g u s
  order : nonclosed_reaches g u base →
    ∀a b,s.visited1 a → ¬base.visited1 a → s.visited1 b → ¬base.visited1 b →
      rev_reachable g a b → ¬rev_reachable g b a →
        ∃c,mutually_reachable g a c ∧ s.finish b<s.finish c

structure FinishOrderLoop (g:AdjGraph) (u:Int) (base s:KSt) (edges:(Int×Int) → Prop) : Prop where
  frame : finish_frame g base s
  root : s.visited1 u
  root_finish : s.finish u=base.finish u
  closed_new : ∀v w,s.visited1 v → ¬base.visited1 v → v≠u → rev_step g v w → s.visited1 w
  reach_new : ∀v,s.visited1 v → ¬base.visited1 v → rev_reachable g u v
  timer_mono : base.timer≤s.timer
  strict_new : ∀v,s.visited1 v → ¬base.visited1 v → v≠u → base.timer<s.finish v
  scanned : ∀e v,edges e → step_aux g e v u → s.visited1 v
  nonclosed : nonclosed_reaches g u base → nonclosed_reaches g u s
  order : nonclosed_reaches g u base →
    ∀a b,s.visited1 a → ¬base.visited1 a → s.visited1 b → ¬base.visited1 b →
      rev_reachable g a b → ¬rev_reachable g b a →
        (∃c,mutually_reachable g a c ∧ s.finish b<s.finish c) ∨ mutually_reachable g a u

theorem finish_order_loop_visit {g:AdjGraph} {u:Int} {base s:KSt}
    (hg:AdjGraphValid g) (hi:DFSFinishInv g base) (hu:adj_vvalid g u) (hn:¬base.visited1 u)
    (hs:(visit1 u).nrm base () s) : FinishOrderLoop g u base s (fun _ => False) := by
  have hinv:=dfs1_inv_visit hg hi hu hn hs
  rcases hs with ⟨hv,ht,hf,hv2,hsid,hnext⟩
  have newroot : ∀v,s.visited1 v → ¬base.visited1 v → v=u := by
    intro v hv' hn'; exact ((hv v).mp hv').resolve_left hn'
  refine ⟨⟨hinv,fun v h => (hv v).mpr (Or.inl h),fun _ _ => congrFun hf _,hv2,hsid,hnext⟩,
    (hv u).mpr (Or.inr rfl),congrFun hf u,?_,?_,by omega,?_,?_,?_,?_⟩
  · intro v w hv' hn' hne; exact False.elim (hne (newroot v hv' hn'))
  · intro v hv' hn'; rw [newroot v hv' hn']; exact rev_refl g u
  · intro v hv' hn' hne; exact False.elim (hne (newroot v hv' hn'))
  · intro e v he; exact False.elim he
  · intro h v hv' hnc
    rcases (hv v).mp hv' with hv'|he
    · exact h v hv' (fun hcl => hnc (fun w hw => (hv w).mpr (Or.inl (hcl w hw))))
    · rw [he]; exact rev_refl g u
  · intro _ a b ha hna hb hnb hr hnr
    have hea:=newroot a ha hna; have heb:=newroot b hb hnb
    rw [hea,heb] at hnr
    exact False.elim (hnr (rev_refl g u))

theorem finish_order_loop_recurse {g:AdjGraph} {u v:Int} {base s t:KSt} {edges:(Int×Int) → Prop}
    (hl:FinishOrderLoop g u base s edges) (hn:¬s.visited1 v) (hstep:step_aux g (v,u) v u)
    (hc:FinishOrderPost g v s t) : FinishOrderLoop g u base t (fun e => edges e ∨ e=(v,u)) := by
  have huv:rev_reachable g u v := rev_step_reach ⟨(v,u),hstep⟩
  have reachnew : ∀x,t.visited1 x → ¬base.visited1 x → rev_reachable g u x := by
    intro x hx hn'
    by_cases hs:s.visited1 x
    · exact hl.reach_new x hs hn'
    · exact rev_trans huv (hc.reach_new x hx hs)
  refine ⟨finish_frame_trans hl.frame hc.frame,hc.frame.2.1 u hl.root,
    (hc.frame.2.2.1 u hl.root).trans hl.root_finish,?_,reachnew,
    le_trans hl.timer_mono hc.timer_mono,?_,?_,?_,?_⟩
  · intro x w hx hnb hxu hsw
    by_cases hs:s.visited1 x
    · exact hc.frame.2.1 w (hl.closed_new x w hs hnb hxu hsw)
    · exact hc.closed_new x w hx hs hsw
  · intro x hx hnb hxu
    by_cases hs:s.visited1 x
    · rw [hc.frame.2.2.1 x hs]; exact hl.strict_new x hs hnb hxu
    · exact lt_of_le_of_lt hl.timer_mono (hc.strict_new x hx hs)
  · intro e w he hw
    rcases he with he|rfl
    · exact hc.frame.2.1 w (hl.scanned e w he hw)
    · have he:v=w := (Prod.mk.inj hw.1).1
      rw [←he]; exact hc.root
  · intro h; exact nonclosed_extend hc.frame.2.1 hc.closed_new (hl.nonclosed h)
  · intro h a b ha hna hb hnb hr hnr
    have hnc:=hl.nonclosed h
    have hncv:nonclosed_reaches g v s := fun x hx hn' => rev_trans (hnc x hx hn') huv
    by_cases hsa:s.visited1 a
    · by_cases hsb:s.visited1 b
      · rcases hl.order h a b hsa hna hsb hnb hr hnr with ⟨c,hmut,hlt⟩|hmut
        · by_cases hsc:s.visited1 c
          · left; exact ⟨c,hmut,by rw [hc.frame.2.2.1 b hsb,hc.frame.2.2.1 c hsc]; exact hlt⟩
          · right
            exact rev_mutual (nonclosed_path hnc hsa hsc hmut.2) (hl.reach_new a hsa hna)
        · exact Or.inr hmut
      · right
        exact rev_mutual (nonclosed_path hnc hsa hsb hr) (hl.reach_new a hsa hna)
    · by_cases hsb:s.visited1 b
      · left
        refine ⟨a,⟨rev_refl g a,rev_refl g a⟩,?_⟩
        rw [hc.frame.2.2.1 b hsb]
        exact lt_of_le_of_lt (hl.frame.1.1.2.2.2 b hsb) (hc.strict_new a ha hsa)
      · exact Or.inl (hc.order hncv a b ha hsa hb hsb hr hnr)
theorem finish_order_loop_finish {g:AdjGraph} {u:Int} {base s t:KSt} {edges:(Int×Int) → Prop}
    (hg:AdjGraphValid g) (hb:DFSFinishInv g base) (hu:adj_vvalid g u) (hn:¬base.visited1 u)
    (hl:FinishOrderLoop g u base s edges)
    (hc:∀e v,step_aux g e v u → edges e ∨ s.visited1 v)
    (ht:(set_finish u s.timer).nrm s () t) : FinishOrderPost g u base t := by
  have hz:s.finish u=0 := hl.root_finish.trans (hb.1.2.1 u hn)
  have hi:=dfs1_inv_finish hg hl.frame.1 hu hl.root hz ht
  rcases ht with ⟨htimer,hfu,hfo,hvis,hv2,hsid,hnext⟩
  have hnew : ∀v w,t.visited1 v → ¬base.visited1 v → rev_step g v w → t.visited1 w := by
    intro v w hv hn' hstep
    rw [hvis] at hv ⊢
    by_cases he:v=u
    · subst v
      rcases hstep with ⟨e,he⟩
      exact (hc e w he).elim (fun h => hl.scanned e w h he) id
    · exact hl.closed_new v w hv hn' he hstep
  have hmono:∀v,base.visited1 v → t.visited1 v := by
    intro v hv; rw [hvis]; exact hl.frame.2.1 v hv
  refine ⟨⟨hi,hmono,?_,hv2.trans hl.frame.2.2.2.1,hsid.trans hl.frame.2.2.2.2.1,
    hnext.trans hl.frame.2.2.2.2.2⟩,?_,hnew,?_,?_,?_,?_,?_,?_⟩
  · intro v hv
    have hne:v≠u := by intro he; subst v; exact hn hv
    exact (hfo v hne).trans (hl.frame.2.2.1 v hv)
  · rw [hvis]; exact hl.root
  · intro v hv hn'; rw [hvis] at hv; exact hl.reach_new v hv hn'
  · have := hl.timer_mono; omega
  · intro v hv hn'
    rw [hvis] at hv
    by_cases he:v=u
    · subst v; rw [hfu]; have := hl.timer_mono; omega
    · rw [hfo v he]; exact hl.strict_new v hv hn' he
  · intro v hv hn'
    have hd:=hi.1.2.2.2 v hv
    rw [hfu,htimer] at *; exact hd
  · exact fun h => nonclosed_extend hmono hnew h
  · intro h a b ha hna hb' hnb hr hnr
    rw [hvis] at ha hb'
    have hbu:b≠u := by intro he; subst b; exact hnr (hl.reach_new a ha hna)
    rw [hfo b hbu]
    rcases hl.order h a b ha hna hb' hnb hr hnr with ⟨c,hmut,hlt⟩|hmut
    · refine ⟨c,hmut,?_⟩
      by_cases he:c=u
      · subst c
        rw [hfu]
        have := hl.frame.1.1.2.2.2 b hb'; omega
      · rw [hfo c he]; exact hlt
    · refine ⟨u,hmut,?_⟩
      rw [hfu]; have := hl.frame.1.1.2.2.2 b hb'; omega
end
end Kosaraju
