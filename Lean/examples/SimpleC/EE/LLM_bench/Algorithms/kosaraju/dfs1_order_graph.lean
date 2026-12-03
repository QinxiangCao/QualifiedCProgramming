import SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_contracts
namespace Kosaraju
open GraphLib
noncomputable section

def rev_reachable (g:AdjGraph) (a b:Int) : Prop := reachable g b a
def rev_step (g:AdjGraph) (a b:Int) : Prop := GraphLib.step g b a
def nonclosed_reaches (g:AdjGraph) (root:Int) (s:KSt) : Prop :=
  ∀v,s.visited1 v → ¬(∀w,rev_step g v w → s.visited1 w) → rev_reachable g v root
def rev_closed (g:AdjGraph) (s:KSt) : Prop :=
  ∀v w,s.visited1 v → rev_reachable g v w → s.visited1 w
def finish_order_on_marked (g:AdjGraph) (s:KSt) : Prop :=
  ∀a b,s.visited1 a → s.visited1 b → rev_reachable g a b → ¬rev_reachable g b a →
    ∃c,mutually_reachable g a c ∧ s.finish b<s.finish c

theorem rev_refl (g:AdjGraph) (a:Int) : rev_reachable g a a := ⟨0,rfl⟩
theorem rev_trans {g:AdjGraph} {a b c:Int} (h:rev_reachable g a b) (h':rev_reachable g b c) :
    rev_reachable g a c := reachable_trans c b a h' h
theorem rev_step_reach {g:AdjGraph} {a b:Int} (h:rev_step g a b) : rev_reachable g a b :=
  step_rt g b a h
theorem rev_mutual {g:AdjGraph} {a b:Int} (h:rev_reachable g a b) (h':rev_reachable g b a) :
    mutually_reachable g a b := ⟨h',h⟩
theorem rev_boundary {g:AdjGraph} (visited:Int → Prop) {a b:Int}
    (ha:visited a) (hb:¬visited b) (hr:rev_reachable g a b) :
    ∃v,visited v ∧ ¬(∀w,rev_step g v w → visited w) ∧ rev_reachable g a v := by
  change clos_refl_trans (GraphLib.step g) b a at hr
  revert ha hb
  induction hr using clos_refl_trans_induction_n1 with
  | hrefl x => intro hx hn; exact False.elim (hn hx)
  | hstep x z y hxz hzy ih =>
    intro hy hx
    by_cases hz:visited z
    · rcases ih hz hx with ⟨v,hv,hn,hreach⟩
      exact ⟨v,hv,hn,reachable_step_reachable v z y hreach hzy⟩
    · exact ⟨y,hy,fun h => hz (h z hzy),rev_refl g y⟩

theorem nonclosed_path {g:AdjGraph} {u a b:Int} {s:KSt}
    (hr:nonclosed_reaches g u s) (ha:s.visited1 a) (hb:¬s.visited1 b)
    (hab:rev_reachable g a b) : rev_reachable g a u := by
  rcases rev_boundary s.visited1 ha hb hab with ⟨v,hv,hn,hav⟩
  exact rev_trans hav (hr v hv hn)

theorem nonclosed_from_closed {g:AdjGraph} {s:KSt} (h:rev_closed g s) (u:Int) :
    nonclosed_reaches g u s := by
  intro v hv hn
  exact False.elim (hn (fun w hw => h v w hv (rev_step_reach hw)))

theorem nonclosed_extend {g:AdjGraph} {u:Int} {s t:KSt}
    (hmono:∀v,s.visited1 v → t.visited1 v)
    (hnew:∀v w,t.visited1 v → ¬s.visited1 v → rev_step g v w → t.visited1 w)
    (h:nonclosed_reaches g u s) : nonclosed_reaches g u t := by
  intro v hv hn
  by_cases hs:s.visited1 v
  · exact h v hs (fun hc => hn (fun w hw => hmono w (hc w hw)))
  · exact False.elim (hn (fun w hw => hnew v w hv hs hw))

theorem rev_closed_extend {g:AdjGraph} {s t:KSt} (h:rev_closed g s)
    (hmono:∀v,s.visited1 v → t.visited1 v)
    (hnew:∀v w,t.visited1 v → ¬s.visited1 v → rev_step g v w → t.visited1 w) : rev_closed g t := by
  intro v w hv hr
  change clos_refl_trans (GraphLib.step g) w v at hr
  revert hv
  induction hr using clos_refl_trans_induction_n1 with
  | hrefl x => exact id
  | hstep x z y hxz hzy ih =>
    intro hy
    by_cases hs:s.visited1 y
    · exact hmono x (h y x hs (reachable_step_reachable x z y hxz hzy))
    · exact ih (hnew y z hy hs hzy)
end
end Kosaraju
