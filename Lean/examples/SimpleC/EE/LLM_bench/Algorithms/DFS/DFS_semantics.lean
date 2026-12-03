import SimpleC.SL.LeanPrinterPrelude
import MonadLib.StateRelMonad.StateRelHoare
import MonadLib.StateRelMonad.safeexec_lib
import Mathlib.Logic.Relation
set_option maxHeartbeats 2000000
namespace QCPDFS
open AUXLib FP MonadLib.StateRelMonad
open scoped MonadLib.MonadNotation
variable {V : Type}
abbrev State (V : Type) := V → Prop
def visit (u:V) : program (State V) Unit := update' (fun s v => s v ∨ v=u)
def dfsF (edge:V→V→Prop) (W:V→program (State V) Unit) (u:V) : program (State V) Unit :=
  MonadLib.StateRelMonad.bind (visit u) (fun _ => whileP (fun s => ∃v,edge u v ∧ ¬s v)
    (MonadLib.StateRelMonad.bind (get (fun s v => edge u v ∧ ¬s v)) W))
def dfs (edge:V→V→Prop) : V→program (State V) Unit := Lfix (dfsF edge)
def Reach (edge:V→V→Prop) := Relation.ReflTransGen edge
def Summary (edge:V→V→Prop) (u:V) (before after:State V) : Prop :=
  (∀v,before v→after v) ∧ after u ∧
  (∀v,after v→before v ∨ Reach edge u v) ∧
  (∀v,after v→¬before v→∀w,edge v w→after w) ∧
  (∀w,edge u w→after w)
theorem dfs_unfold (edge:V→V→Prop) :
    dfs edge = dfsF edge (dfs edge) := by
  apply funext;intro u;apply funext;intro s;apply funext;intro a;apply funext;intro t
  apply propext
  exact Lfix_fixpoint' (dfsF edge) (by unfold dfsF whileP whileP_f;state_mono_cont_auto) u s a t

theorem while_invariant {S:Type} (cond:S→Prop) (body:program S Unit) (inv:S→Prop)
    (step:∀s t a, inv s→cond s→body s a t→inv t) :
    Hoare inv (whileP cond body) (fun _ t=>inv t ∧ ¬cond t) := by
  unfold whileP Rec
  apply Hoare_fix'
  intro W ih s a t hi hr
  change (∃x mid, (cond s ∧ s=mid) ∧ (∃y mid',body mid y mid' ∧ W mid' a t)) ∨
    (∃x mid, (¬cond s ∧ s=mid) ∧ (a=() ∧ mid=t)) at hr
  rcases hr with ⟨x,mid,⟨hc,rfl⟩,y,mid',hb,hw⟩|⟨x,mid,⟨hc,rfl⟩,ha,rfl⟩
  · exact ih _ _ _ (step _ _ _ hi hc hb) hw
  · exact ⟨hi,hc⟩

def LoopInv (edge:V→V→Prop) (u:V) (before now:State V) : Prop :=
  (∀v,before v→now v) ∧ now u ∧
  (∀v,now v→before v ∨ Reach edge u v) ∧
  (∀v,now v→¬before v→v≠u→∀w,edge v w→now w)
theorem summary_step (edge:V→V→Prop) (W:V→program (State V) Unit)
    (ih:∀u s a t,W u s a t→Summary edge u s t) :
    ∀u s a t,dfsF edge W u s a t→Summary edge u s t := by
  intro u s a t hr
  rcases hr with ⟨_,entered,he,hl⟩
  change entered=(fun v=>s v ∨ v=u) at he
  subst entered
  have hi:LoopInv edge u s (fun v=>s v ∨ v=u) := by
    refine ⟨fun v h=>Or.inl h,Or.inr rfl,?_,?_⟩
    · intro v hv;rcases hv with hv|rfl
      · exact Or.inl hv
      · exact Or.inr .refl
    · intro v hv hn hne;rcases hv with hv|hv
      · exact (hn hv).elim
      · exact (hne hv).elim
  have hloop := while_invariant (fun now=>∃v,edge u v ∧ ¬now v)
    (MonadLib.StateRelMonad.bind (get (fun now v=>edge u v ∧ ¬now v)) W) (LoopInv edge u s) (by
      intro now next a hn _ hr
      rcases hn with ⟨hext,hroot,hreach,hclosed⟩
      rcases hr with ⟨v,mid,⟨⟨hev,hnv⟩,rfl⟩,hw⟩
      rcases ih v now a next hw with ⟨hext',hv,hreach',hclosed',hneighbors⟩
      refine ⟨fun w h=>hext' w (hext w h),hext' u hroot,?_,?_⟩
      · intro w hw
        rcases hreach' w hw with hnow|hrv
        · exact hreach w hnow
        · exact Or.inr ((Relation.ReflTransGen.single hev).trans hrv)
      · intro w hw hns hne z hew
        by_cases hnow:now w
        · exact hext' z (hclosed w hnow hns hne z hew)
        · exact hclosed' w hw hnow z hew)
  have hend:=hloop _ _ _ hi hl
  rcases hend with ⟨⟨hext,hroot,hreach,hclosed⟩,hexit⟩
  have hn:∀w,edge u w→t w := by
    intro w hw;by_contra h;exact hexit ⟨w,hw,h⟩
  refine ⟨hext,hroot,hreach,?_,hn⟩
  intro v hv hns w hw
  by_cases he:v=u
  · exact hn w (he ▸ hw)
  · exact hclosed v hv hns he w hw

theorem dfs_summary (edge:V→V→Prop) (u:V) (s:State V) (a:Unit) (t:State V)
    (hr:dfs edge u s a t) : Summary edge u s t := by
  change ∃n:Nat,nat_iter n (dfsF edge) Sets.empty u s a t at hr
  rcases hr with ⟨n,hn⟩
  have h:∀n u s a t,nat_iter n (dfsF edge) Sets.empty u s a t→Summary edge u s t := by
    intro n;induction n with
    | zero => intro u s a t hf;exact hf.elim
    | succ n ih => exact summary_step edge _ ih
  exact h n u s a t hn

theorem dfs_reachable (edge:V→V→Prop) (u:V) (s:State V) (a:Unit) (t:State V)
    (he:∀v,¬s v) (hr:dfs edge u s a t) : ∀v,t v↔Reach edge u v := by
  rcases dfs_summary edge u s a t hr with ⟨_,hu,hreach,hclosed,_⟩
  intro v;constructor
  · intro hv;exact (hreach v hv).resolve_left (he v)
  · intro hv
    induction hv with
    | refl => exact hu
    | @tail b c hpath hedge ih => exact hclosed b ih (he b) c hedge
end QCPDFS
