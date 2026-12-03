import SimpleC.SL.LeanPrinterPrelude
import SumLib.ZRange
import Mathlib.Data.Finset.Card
set_option maxHeartbeats 1000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_lib
open AUXLib

def LockTrigger (ins:List (List Int)) (times:List Int) (i t:Int):Prop:=
  (1≤t ∧ t≤Zlength (Znth i ins [])) ∧ Znth (t-1) (Znth i ins []) 0≠0 ∧
  ((∃j u,(0≤j ∧ j<Zlength ins) ∧ (1≤u ∧ u<t) ∧ Znth j times 0=u ∧
      Znth (u-1) (Znth j ins []) 0=Znth (t-1) (Znth i ins []) 0) ∨
   (∃j,(0≤j ∧ j<Zlength ins) ∧ j≠i ∧ (Znth j times 0=0 ∨ t≤Znth j times 0) ∧
      Znth (t-1) (Znth j ins []) 0=Znth (t-1) (Znth i ins []) 0))
def Pre (_:Int) (_:List (List Int)):Prop:=True
def Spec (_:Int) (ins:List (List Int)) (out:List Int):Prop:=
  Zlength out=Zlength ins ∧ ∀i,0≤i ∧ i<Zlength ins →
  (Znth i out 0=0 ∧ ¬∃t,LockTrigger ins out i t) ∨
  (1≤Znth i out 0 ∧ LockTrigger ins out i (Znth i out 0) ∧ ∀t,1≤t ∧ t<Znth i out 0 → ¬LockTrigger ins out i t)
def lock_times_before (times:List Int) (t:Int):List Int:=times.map (fun u=>if u<t then u else 0)
def CellWasDead (ins:List (List Int)) (times:List Int) (upto cell:Int):Prop:=
  ∃i,(0≤i ∧ i<Zlength ins) ∧ (1≤Znth i times 0 ∧ Znth i times 0≤upto) ∧ Znth (Znth i times 0-1) (Znth i ins []) 0=cell
def LockTimesThrough (ins:List (List Int)) (times:List Int) (upto:Int):Prop:=
  Zlength times=Zlength ins ∧ ∀i,0≤i ∧ i<Zlength ins →
  (Znth i times 0=0 ∧ ∀t,1≤t ∧ t≤upto → ¬LockTrigger ins times i t) ∨
  ((1≤Znth i times 0 ∧ Znth i times 0≤upto) ∧ LockTrigger ins times i (Znth i times 0) ∧
    ∀t,1≤t ∧ t<Znth i times 0 → ¬LockTrigger ins times i t)
def DeadCellsThrough (ins:List (List Int)) (times:List Int) (k upto:Int) (dead:List Int):Prop:=
  Zlength dead=105 ∧ Znth 0 dead 0=0 ∧ ∀cell,1≤cell ∧ cell≤k →
  (0≤Znth cell dead 0 ∧ Znth cell dead 0≤1) ∧ (Znth cell dead 0=1 ↔ CellWasDead ins times upto cell)
def DeadCellsBefore (ins:List (List Int)) (times:List Int) (k t:Int) (dead:List Int):Prop:=
  DeadCellsThrough ins (lock_times_before times t) k (t-1) dead
def DirectLockScan (ins:List (List Int)) (times:List Int) (t scanned:Int):Prop:=
  let old:=lock_times_before times t
  LockTimesThrough ins old (t-1) ∧ Zlength times=Zlength ins ∧ ∀i,0≤i ∧ i<Zlength ins →
  let cell:=Znth (t-1) (Znth i ins []) 0
  (Znth i times 0=t ↔ i<scanned ∧ Znth i old 0=0 ∧ cell≠0 ∧ CellWasDead ins old (t-1) cell) ∧
  (Znth i times 0≠t → Znth i times 0=Znth i old 0)
def WriterAt (ins:List (List Int)) (old:List Int) (t cell i:Int):Prop:=
  Znth i old 0=0 ∧ cell≠0 ∧ Znth (t-1) (Znth i ins []) 0=cell ∧ ¬CellWasDead ins old (t-1) cell
noncomputable def writers (ins:List (List Int)) (old:List Int) (t scanned cell:Int):Finset Int:=by
  classical
  exact (SumLib.Zrange 0 scanned).toFinset.filter (WriterAt ins old t cell)
noncomputable def WriterCounts (ins:List (List Int)) (times:List Int) (t scanned k:Int) (counts:List Int):Prop:=
  let old:=lock_times_before times t
  Zlength counts=k+1 ∧ ∀cell,0≤cell ∧ cell≤k →
    Znth cell counts 0=((writers ins old t scanned cell).card:Int) ∧ (0≤Znth cell counts 0 ∧ Znth cell counts 0≤scanned)
def CellMarksPrefix (ins:List (List Int)) (times counts:List Int) (k t completed:Int) (dead:List Int):Prop:=
  let old:=lock_times_before times t
  Zlength dead=105 ∧ Znth 0 dead 0=0 ∧ ∀cell,1≤cell ∧ cell≤k →
    (0≤Znth cell dead 0 ∧ Znth cell dead 0≤1) ∧
    (Znth cell dead 0=1 ↔ CellWasDead ins old (t-1) cell ∨ (cell<completed ∧ 2≤Znth cell counts 0))
def CollisionClosurePrefix (ins:List (List Int)) (times counts:List Int) (t cell_cursor core_done:Int):Prop:=
  let old:=lock_times_before times t
  LockTimesThrough ins old (t-1) ∧ Zlength times=Zlength ins ∧ ∀i,0≤i ∧ i<Zlength ins →
    let cell:=Znth (t-1) (Znth i ins []) 0
    (Znth i times 0=t ↔ Znth i old 0=0 ∧ cell≠0 ∧ (CellWasDead ins old (t-1) cell ∨
      (2≤Znth cell counts 0 ∧ (cell<cell_cursor ∨ (cell=cell_cursor ∧ i<core_done))))) ∧
    (Znth i times 0≠t → Znth i times 0=Znth i old 0)

theorem before_length (times:List Int) (t:Int):Zlength (lock_times_before times t)=Zlength times := ListLib.Zlength_map _ _
theorem before_read (times:List Int) (t i:Int) (hi:0≤i ∧ i<Zlength times):
    Znth i (lock_times_before times t) 0=if Znth i times 0<t then Znth i times 0 else 0 := by
  have hh:=ListLib.Znth_map (fun u=>if u<t then u else 0) times i 0 0 hi
  exact hh
theorem locks_bound (ins:List (List Int)) (times:List Int) (upto i:Int)
    (hu:0≤upto) (h:LockTimesThrough ins times upto) (hi:0≤i ∧ i<Zlength ins):0≤Znth i times 0 ∧ Znth i times 0≤upto := by
  rcases h.2 i hi with ⟨he,_⟩|⟨hb,_⟩ <;> omega
theorem locks_zero (ins:List (List Int)) (times:List Int) (hl:Zlength times=Zlength ins)
    (hz:∀i,0≤i ∧ i<Zlength ins → Znth i times 0=0):LockTimesThrough ins times 0 := by
  refine ⟨hl,?_⟩;intro i hi;left;exact ⟨hz i hi,by intro t ht;omega⟩
theorem dead_zero (ins:List (List Int)) (times dead:List Int) (k:Int)
    (hl:Zlength dead=105) (hz:Znth 0 dead 0=0) (hd:∀cell,1≤cell ∧ cell≤k → Znth cell dead 0=0)
    (ht:∀i,0≤i ∧ i<Zlength ins → Znth i times 0=0):DeadCellsThrough ins times k 0 dead := by
  refine ⟨hl,hz,?_⟩;intro cell hc;rw[hd cell hc]
  refine ⟨by omega,⟨by omega,?_⟩⟩
  rintro ⟨i,hi,hb,he⟩;rw[ht i hi] at hb;omega

theorem before_successor (ins:List (List Int)) (times:List Int) (upto:Int)
    (hu:0≤upto) (h:LockTimesThrough ins times upto):lock_times_before times (upto+1)=times := by
  apply (ListLib.list_eq_ext _ _ 0).mpr
  refine ⟨before_length _ _,?_⟩
  intro i hi
  change 0≤i ∧ i<Zlength (lock_times_before times (upto+1)) at hi
  rw[before_length] at hi
  have hb:=locks_bound ins times upto i hu h (by rw[←h.1];exact hi)
  change Znth i (lock_times_before times (upto+1)) 0=Znth i times 0
  rw[before_read times (upto+1) i hi,if_pos (by omega)]

theorem direct_initial (ins:List (List Int)) (times:List Int) (upto:Int)
    (hu:0≤upto) (h:LockTimesThrough ins times upto):DirectLockScan ins times (upto+1) 0 := by
  have he:=before_successor ins times upto hu h
  unfold DirectLockScan
  rw[he,Int.add_sub_cancel]
  refine ⟨h,h.1,?_⟩
  intro i hi
  have hb:=locks_bound ins times upto i hu h hi
  exact ⟨⟨by omega,by rintro ⟨hc,_⟩;omega⟩,fun _=>rfl⟩

theorem before_replace_current (times:List Int) (t i:Int) (ht:0<t)
    (hi:0≤i ∧ i<Zlength times) (hold:Znth i times 0=0 ∨ Znth i times 0=t):
    lock_times_before (replace_Znth i t times) t=lock_times_before times t := by
  apply (ListLib.list_eq_ext _ _ 0).mpr
  refine ⟨?_,?_⟩
  · change Zlength (lock_times_before (replace_Znth i t times) t)=Zlength (lock_times_before times t)
    rw[before_length,before_length,Zlength_replace_Znth]
  · intro j hj
    change 0≤j ∧ j<Zlength (lock_times_before (replace_Znth i t times) t) at hj
    rw[before_length,Zlength_replace_Znth] at hj
    change Znth j (lock_times_before (replace_Znth i t times) t) 0=Znth j (lock_times_before times t) 0
    rw[before_read _ t j (by rw[Zlength_replace_Znth];exact hj),before_read times t j hj]
    by_cases he:j=i
    · subst j;rw[Znth_replace_Znth_Same 0 times i t hi,if_neg (lt_irrefl t)]
      rcases hold with hold|hold
      · rw[hold,if_pos ht]
      · rw[hold,if_neg (lt_irrefl t)]
    · rw[Znth_replace_Znth_Diff 0 times i j t hi hj (by omega)]

theorem masked_zero (x t:Int) (ht:0<t):(if x<t then x else 0)=0 ↔ x=0 ∨ t≤x := by
  split_ifs <;> omega
theorem masked_early (x t u:Int) (hu:1≤u ∧ u<t):(if x<t then x else 0)=u ↔ x=u := by
  split_ifs <;> omega
theorem masked_live (x t u:Int) (hu:1≤u ∧ u<t):
    ((if x<t then x else 0)=0 ∨ u≤(if x<t then x else 0)) ↔ (x=0 ∨ u≤x) := by
  split_ifs <;> omega
theorem before_early (times:List Int) (t i u:Int) (hi:0≤i ∧ i<Zlength times) (hu:1≤u ∧ u<t):
    Znth i (lock_times_before times t) 0=u ↔ Znth i times 0=u := by
  rw[before_read times t i hi];exact masked_early _ t u hu
theorem before_zero (times:List Int) (t i:Int) (hi:0≤i ∧ i<Zlength times) (ht:0<t):
    Znth i (lock_times_before times t) 0=0 ↔ Znth i times 0=0 ∨ t≤Znth i times 0 := by
  rw[before_read times t i hi];exact masked_zero _ t ht
theorem before_live (times:List Int) (t i u:Int) (hi:0≤i ∧ i<Zlength times) (hu:1≤u ∧ u<t):
    (Znth i (lock_times_before times t) 0=0 ∨ u≤Znth i (lock_times_before times t) 0) ↔
      (Znth i times 0=0 ∨ u≤Znth i times 0) := by
  rw[before_read times t i hi];exact masked_live _ t u hu

theorem trigger_before (ins:List (List Int)) (times:List Int) (i t u:Int)
    (hl:Zlength times=Zlength ins) (hu:1≤u ∧ u<t):
    LockTrigger ins (lock_times_before times t) i u ↔ LockTrigger ins times i u := by
  constructor
  · rintro ⟨hb,hcell,htrigger⟩
    refine ⟨hb,hcell,?_⟩
    rcases htrigger with ⟨j,v,hj,hv,he,hc⟩|⟨j,hj,hne,hlive,hc⟩
    · left;exact ⟨j,v,hj,hv,(before_early times t j v (by rw[hl];exact hj) (by omega)).mp he,hc⟩
    · right;exact ⟨j,hj,hne,(before_live times t j u (by rw[hl];exact hj) hu).mp hlive,hc⟩
  · rintro ⟨hb,hcell,htrigger⟩
    refine ⟨hb,hcell,?_⟩
    rcases htrigger with ⟨j,v,hj,hv,he,hc⟩|⟨j,hj,hne,hlive,hc⟩
    · left;exact ⟨j,v,hj,hv,(before_early times t j v (by rw[hl];exact hj) (by omega)).mpr he,hc⟩
    · right;exact ⟨j,hj,hne,(before_live times t j u (by rw[hl];exact hj) hu).mpr hlive,hc⟩

theorem dead_at_cycle (ins:List (List Int)) (times:List Int) (t cell:Int)
    (hl:Zlength times=Zlength ins) (ht:1≤t):
    CellWasDead ins times t cell ↔ CellWasDead ins (lock_times_before times t) (t-1) cell ∨
      ∃i,(0≤i ∧ i<Zlength ins) ∧ Znth i times 0=t ∧ Znth (t-1) (Znth i ins []) 0=cell := by
  constructor
  · rintro ⟨i,hi,hb,hc⟩
    by_cases he:Znth i times 0=t
    · right;exact ⟨i,hi,he,by simpa only[he] using hc⟩
    · left
      have hm:Znth i (lock_times_before times t) 0=Znth i times 0:=by
        rw[before_read times t i (by rw[hl];exact hi),if_pos (by omega)]
      exact ⟨i,hi,by rw[hm];omega,by rw[hm];exact hc⟩
  · rintro (⟨i,hi,hb,hc⟩|⟨i,hi,he,hc⟩)
    · have hm:Znth i times 0=Znth i (lock_times_before times t) 0:=
        (before_early times t i _ (by rw[hl];exact hi) (by omega)).mp rfl
      exact ⟨i,hi,by rw[hm];omega,by rw[hm];exact hc⟩
    · exact ⟨i,hi,by rw[he];omega,by rw[he];exact hc⟩

theorem direct_skip (ins:List (List Int)) (times:List Int) (t scanned:Int)
    (h:DirectLockScan ins times t scanned) (ht:1≤t) (hi:0≤scanned ∧ scanned<Zlength ins)
    (hskip:Znth scanned times 0≠0 ∨ Znth (t-1) (Znth scanned ins []) 0=0 ∨
      ¬CellWasDead ins (lock_times_before times t) (t-1) (Znth (t-1) (Znth scanned ins []) 0)):
    DirectLockScan ins times t (scanned+1) := by
  refine ⟨h.1,h.2.1,?_⟩;intro i hib
  obtain ⟨hiff,hstable⟩:=h.2.2 i hib
  refine ⟨⟨?_,?_⟩,hstable⟩
  · intro he;obtain ⟨his,hold,hc,hd⟩:=hiff.mp he;exact ⟨by omega,hold,hc,hd⟩
  · rintro ⟨his,hold,hc,hd⟩
    by_cases he:i=scanned
    · subst i
      have hnot:Znth scanned times 0≠t:=by intro hh;have hb:=(hiff.mp hh).1;omega
      have hzero:Znth scanned times 0=0:=(hstable hnot).trans hold
      rcases hskip with hn|hz|hdead
      · exact False.elim (hn hzero)
      · exact False.elim (hc hz)
      · exact False.elim (hdead hd)
    · exact hiff.mpr ⟨by omega,hold,hc,hd⟩

theorem direct_lock (ins:List (List Int)) (times:List Int) (t scanned:Int)
    (h:DirectLockScan ins times t scanned) (ht:1≤t) (hi:0≤scanned ∧ scanned<Zlength ins)
    (hz:Znth scanned times 0=0) (hc:Znth (t-1) (Znth scanned ins []) 0≠0)
    (hd:CellWasDead ins (lock_times_before times t) (t-1) (Znth (t-1) (Znth scanned ins []) 0)):
    DirectLockScan ins (replace_Znth scanned t times) t (scanned+1) := by
  have hib:0≤scanned ∧ scanned<Zlength times:=by rw[h.2.1];exact hi
  have hmask:=before_replace_current times t scanned (by omega) hib (Or.inl hz)
  unfold DirectLockScan
  rw[hmask,Zlength_replace_Znth]
  refine ⟨h.1,h.2.1,?_⟩;intro i hi'
  by_cases he:i=scanned
  · subst i;rw[Znth_replace_Znth_Same 0 times scanned t hib]
    have hold:Znth scanned (lock_times_before times t) 0=0:=
      (before_zero times t scanned hib (by omega)).mpr (Or.inl hz)
    exact ⟨⟨fun _=>⟨by omega,hold,hc,hd⟩,fun _=>rfl⟩,by intro hn;exact False.elim (hn rfl)⟩
  · rw[Znth_replace_Znth_Diff 0 times scanned i t hib (by rw[h.2.1];exact hi') (by omega)]
    obtain ⟨hiff,hstable⟩:=h.2.2 i hi'
    refine ⟨?_,hstable⟩
    constructor
    · intro hh;obtain ⟨his,ho,hc,hd⟩:=hiff.mp hh;exact ⟨by omega,ho,hc,hd⟩
    · rintro ⟨his,ho,hc,hd⟩;exact hiff.mpr ⟨by omega,ho,hc,hd⟩

theorem writers_mem (ins:List (List Int)) (old:List Int) (t n c i:Int):
    i∈writers ins old t n c ↔ (0≤i ∧ i<n) ∧ WriterAt ins old t c i := by
  classical
  simp only[writers,Finset.mem_filter,List.mem_toFinset,←SumLib.In_Zrange]

theorem writers_zero (ins:List (List Int)) (old:List Int) (t c:Int):writers ins old t 0 c=∅ := by
  apply Finset.eq_empty_iff_forall_not_mem.mpr
  intro i hi;have hb:=(writers_mem ins old t 0 c i).mp hi;omega

theorem writers_step_yes (ins:List (List Int)) (old:List Int) (t n c:Int)
    (hn:0≤n) (h:WriterAt ins old t c n):
    writers ins old t (n+1) c=insert n (writers ins old t n c) := by
  classical
  ext i
  rw[Finset.mem_insert,writers_mem,writers_mem]
  constructor
  · rintro ⟨hb,hw⟩
    by_cases he:i=n
    · exact Or.inl he
    · exact Or.inr ⟨by omega,hw⟩
  · rintro (rfl|⟨hb,hw⟩)
    · exact ⟨by omega,h⟩
    · exact ⟨by omega,hw⟩

theorem writers_step_no (ins:List (List Int)) (old:List Int) (t n c:Int)
    (h:¬WriterAt ins old t c n):writers ins old t (n+1) c=writers ins old t n c := by
  ext i;rw[writers_mem,writers_mem]
  constructor
  · rintro ⟨hb,hw⟩
    have he:i≠n:=by intro he;subst i;exact h hw
    exact ⟨by omega,hw⟩
  · rintro ⟨hb,hw⟩;exact ⟨by omega,hw⟩

theorem writers_card_step (ins:List (List Int)) (old:List Int) (t n c:Int)
    (hn:0≤n) (h:WriterAt ins old t c n):
    ((writers ins old t (n+1) c).card:Int)=(writers ins old t n c).card+1 := by
  classical
  rw[writers_step_yes ins old t n c hn h,Finset.card_insert_of_notMem]
  · omega
  · intro hh;have hb:=((writers_mem ins old t n c n).mp hh).1;omega

theorem counts_initial (ins:List (List Int)) (times counts:List Int) (t k:Int)
    (hl:Zlength counts=k+1) (hz:∀c,0≤c ∧ c≤k → Znth c counts 0=0):WriterCounts ins times t 0 k counts := by
  refine ⟨hl,?_⟩;intro c hc
  rw[hz c hc,writers_zero,Finset.card_empty]
  exact ⟨rfl,by omega⟩

theorem counts_step (ins:List (List Int)) (times counts:List Int) (t i k c:Int)
    (hi:0≤i) (hc:0≤c ∧ c≤k) (hw:WriterAt ins (lock_times_before times t) t c i)
    (h:WriterCounts ins times t i k counts):
    WriterCounts ins times t (i+1) k (replace_Znth c (Znth c counts 0+1) counts) := by
  refine ⟨by rw[Zlength_replace_Znth];exact h.1,?_⟩
  intro d hd
  obtain ⟨he,hb⟩:=h.2 d hd
  have hcb:0≤c ∧ c<Zlength counts:=by rw[h.1];omega
  by_cases heq:d=c
  · subst d;rw[Znth_replace_Znth_Same 0 counts c _ hcb,writers_card_step ins _ t i c hi hw]
    exact ⟨by omega,by omega⟩
  · rw[Znth_replace_Znth_Diff 0 counts c d _ hcb (by rw[h.1];omega) (by omega)]
    have hn:¬WriterAt ins (lock_times_before times t) t d i:=by
      intro hh;exact heq (hh.2.2.1.symm.trans hw.2.2.1)
    rw[writers_step_no ins _ t i d hn]
    exact ⟨he,by omega⟩

theorem counts_skip (ins:List (List Int)) (times counts:List Int) (t i k:Int)
    (hi:0≤i) (hn:∀c,¬WriterAt ins (lock_times_before times t) t c i)
    (h:WriterCounts ins times t i k counts):WriterCounts ins times t (i+1) k counts := by
  refine ⟨h.1,?_⟩;intro c hc
  obtain ⟨he,hb⟩:=h.2 c hc
  rw[writers_step_no ins _ t i c (hn c)]
  exact ⟨he,by omega⟩

theorem dead_false (ins:List (List Int)) (times dead:List Int) (k t c:Int)
    (h:DeadCellsBefore ins times k t dead) (hc:1≤c ∧ c≤k) (hz:Znth c dead 0=0):
    ¬CellWasDead ins (lock_times_before times t) (t-1) c := by
  intro hd;have he:=(h.2.2 c hc).2.mpr hd;omega
theorem dead_true (ins:List (List Int)) (times dead:List Int) (k t c:Int)
    (h:DeadCellsBefore ins times k t dead) (hc:1≤c ∧ c≤k) (hz:Znth c dead 0≠0):
    CellWasDead ins (lock_times_before times t) (t-1) c := by
  obtain ⟨hb,he⟩:=h.2.2 c hc;exact he.mp (by omega)

theorem dead_stable (ins:List (List Int)) (times dead:List Int) (k t i:Int)
    (ht:0<t) (hi:0≤i ∧ i<Zlength times) (hz:Znth i times 0=0 ∨ Znth i times 0=t)
    (h:DeadCellsBefore ins times k t dead):DeadCellsBefore ins (replace_Znth i t times) k t dead := by
  unfold DeadCellsBefore;rw[before_replace_current times t i ht hi hz];exact h
theorem counts_stable (ins:List (List Int)) (times counts:List Int) (k t i scanned:Int)
    (ht:0<t) (hi:0≤i ∧ i<Zlength times) (hz:Znth i times 0=0 ∨ Znth i times 0=t)
    (h:WriterCounts ins times t scanned k counts):WriterCounts ins (replace_Znth i t times) t scanned k counts := by
  unfold WriterCounts;rw[before_replace_current times t i ht hi hz];exact h
theorem marks_stable (ins:List (List Int)) (times counts dead:List Int) (k t i completed:Int)
    (ht:0<t) (hi:0≤i ∧ i<Zlength times) (hz:Znth i times 0=0 ∨ Znth i times 0=t)
    (h:CellMarksPrefix ins times counts k t completed dead):CellMarksPrefix ins (replace_Znth i t times) counts k t completed dead := by
  unfold CellMarksPrefix;rw[before_replace_current times t i ht hi hz];exact h

theorem marks_collision (ins:List (List Int)) (times counts dead:List Int) (k t c:Int)
    (hc:1≤c ∧ c≤k) (hk:k≤100) (hcount:2≤Znth c counts 0)
    (h:CellMarksPrefix ins times counts k t c dead):
    CellMarksPrefix ins times counts k t (c+1) (replace_Znth c 1 dead) := by
  have hcb:0≤c ∧ c<Zlength dead:=by rw[h.1];omega
  refine ⟨by rw[Zlength_replace_Znth];exact h.1,?_,?_⟩
  · rw[Znth_replace_Znth_Diff 0 dead c 0 1 hcb (by rw[h.1];omega) (by omega)];exact h.2.1
  · intro d hd
    obtain ⟨hb,he⟩:=h.2.2 d hd
    by_cases heq:d=c
    · subst d;rw[Znth_replace_Znth_Same 0 dead c 1 hcb]
      exact ⟨by omega,⟨fun _=>Or.inr ⟨by omega,hcount⟩,fun _=>rfl⟩⟩
    · rw[Znth_replace_Znth_Diff 0 dead c d 1 hcb (by rw[h.1];omega) (by omega)]
      refine ⟨hb,?_⟩;rw[he]
      constructor
      · rintro (hw|⟨hc',hn⟩)
        · exact Or.inl hw
        · exact Or.inr ⟨by omega,hn⟩
      · rintro (hw|⟨hc',hn⟩)
        · exact Or.inl hw
        · exact Or.inr ⟨by omega,hn⟩

theorem marks_no_collision (ins:List (List Int)) (times counts dead:List Int) (k t c:Int)
    (hcount:Znth c counts 0<2) (h:CellMarksPrefix ins times counts k t c dead):
    CellMarksPrefix ins times counts k t (c+1) dead := by
  refine ⟨h.1,h.2.1,?_⟩;intro d hd
  obtain ⟨hb,he⟩:=h.2.2 d hd
  refine ⟨hb,?_⟩;rw[he]
  constructor
  · rintro (hw|⟨hc,hn⟩)
    · exact Or.inl hw
    · exact Or.inr ⟨by omega,hn⟩
  · rintro (hw|⟨hc,hn⟩)
    · exact Or.inl hw
    · have hne:d≠c:=by intro hh;subst d;omega
      exact Or.inr ⟨by omega,hn⟩

theorem closure_match (ins:List (List Int)) (times counts:List Int) (t cursor i:Int)
    (ht:0<t) (hi:0≤i ∧ i<Zlength ins) (hz:Znth i times 0=0)
    (hc:Znth (t-1) (Znth i ins []) 0=cursor) (hn:cursor≠0) (hcount:2≤Znth cursor counts 0)
    (h:CollisionClosurePrefix ins times counts t cursor i):
    CollisionClosurePrefix ins (replace_Znth i t times) counts t cursor (i+1) := by
  have hib:0≤i ∧ i<Zlength times:=by rw[h.2.1];exact hi
  unfold CollisionClosurePrefix
  rw[before_replace_current times t i ht hib (Or.inl hz),Zlength_replace_Znth]
  refine ⟨h.1,h.2.1,?_⟩;intro q hq
  obtain ⟨he,hs⟩:=h.2.2 q hq
  by_cases hqi:q=i
  · subst q;rw[Znth_replace_Znth_Same 0 times i t hib]
    refine ⟨⟨?_,fun _=>rfl⟩,by intro hh;exact False.elim (hh rfl)⟩
    intro _
    refine ⟨(before_zero times t i hib ht).mpr (Or.inl hz),by rw[hc];exact hn,Or.inr ?_⟩
    rw[hc];exact ⟨hcount,Or.inr ⟨rfl,by omega⟩⟩
  · rw[Znth_replace_Znth_Diff 0 times i q t hib (by rw[h.2.1];exact hq) (by omega)]
    refine ⟨?_,hs⟩;rw[he]
    constructor
    · rintro ⟨ho,hc',hd|⟨hn',hl|⟨he',hi'⟩⟩⟩
      · exact ⟨ho,hc',Or.inl hd⟩
      · exact ⟨ho,hc',Or.inr ⟨hn',Or.inl hl⟩⟩
      · exact ⟨ho,hc',Or.inr ⟨hn',Or.inr ⟨he',by omega⟩⟩⟩
    · rintro ⟨ho,hc',hd|⟨hn',hl|⟨he',hi'⟩⟩⟩
      · exact ⟨ho,hc',Or.inl hd⟩
      · exact ⟨ho,hc',Or.inr ⟨hn',Or.inl hl⟩⟩
      · exact ⟨ho,hc',Or.inr ⟨hn',Or.inr ⟨he',by omega⟩⟩⟩

theorem closure_skip (ins:List (List Int)) (times counts:List Int) (t cursor i:Int)
    (hi:0≤i ∧ i<Zlength ins)
    (hskip:Znth i times 0≠0 ∨ Znth (t-1) (Znth i ins []) 0≠cursor)
    (h:CollisionClosurePrefix ins times counts t cursor i):
    CollisionClosurePrefix ins times counts t cursor (i+1) := by
  refine ⟨h.1,h.2.1,?_⟩;intro q hq
  obtain ⟨he,hs⟩:=h.2.2 q hq
  refine ⟨⟨?_,?_⟩,hs⟩
  · intro hh;obtain ⟨ho,hc,hd|⟨hn,hl|⟨he',hi'⟩⟩⟩:=he.mp hh
    · exact ⟨ho,hc,Or.inl hd⟩
    · exact ⟨ho,hc,Or.inr ⟨hn,Or.inl hl⟩⟩
    · exact ⟨ho,hc,Or.inr ⟨hn,Or.inr ⟨he',by omega⟩⟩⟩
  · rintro ⟨ho,hc,hd|⟨hn,hl|⟨he',hi'⟩⟩⟩
    · exact he.mpr ⟨ho,hc,Or.inl hd⟩
    · exact he.mpr ⟨ho,hc,Or.inr ⟨hn,Or.inl hl⟩⟩
    · by_cases hqi:q=i
      · subst q
        rcases hskip with hz|hne
        · by_cases ht:Znth i times 0=t
          · exact ht
          · exact False.elim (hz ((hs ht).trans ho))
        · exact False.elim (hne he')
      · exact he.mpr ⟨ho,hc,Or.inr ⟨hn,Or.inr ⟨he',by omega⟩⟩⟩

theorem closure_cell_complete (ins:List (List Int)) (times counts:List Int) (t c:Int)
    (h:CollisionClosurePrefix ins times counts t c (Zlength ins)):
    CollisionClosurePrefix ins times counts t (c+1) 0 := by
  refine ⟨h.1,h.2.1,?_⟩;intro q hq
  obtain ⟨he,hs⟩:=h.2.2 q hq
  refine ⟨?_,hs⟩;rw[he]
  constructor
  · rintro ⟨ho,hc,hd|⟨hn,hl|⟨he',hi'⟩⟩⟩
    · exact ⟨ho,hc,Or.inl hd⟩
    · exact ⟨ho,hc,Or.inr ⟨hn,Or.inl (by omega)⟩⟩
    · exact ⟨ho,hc,Or.inr ⟨hn,Or.inl (by omega)⟩⟩
  · rintro ⟨ho,hc,hd|⟨hn,hl|⟨he',hi'⟩⟩⟩
    · exact ⟨ho,hc,Or.inl hd⟩
    · exact ⟨ho,hc,Or.inr ⟨hn,by by_cases hh:Znth (t-1) (Znth q ins []) 0<c;exact Or.inl hh;exact Or.inr ⟨by omega,hq.2⟩⟩⟩
    · omega

theorem closure_no_collision (ins:List (List Int)) (times counts:List Int) (t c:Int)
    (hn:Znth c counts 0<2) (h:CollisionClosurePrefix ins times counts t c 0):
    CollisionClosurePrefix ins times counts t (c+1) 0 := by
  refine ⟨h.1,h.2.1,?_⟩;intro q hq
  obtain ⟨he,hs⟩:=h.2.2 q hq
  refine ⟨?_,hs⟩;rw[he]
  constructor
  · rintro ⟨ho,hc,hd|⟨hn',hl|⟨he',hi'⟩⟩⟩
    · exact ⟨ho,hc,Or.inl hd⟩
    · exact ⟨ho,hc,Or.inr ⟨hn',Or.inl (by omega)⟩⟩
    · omega
  · rintro ⟨ho,hc,hd|⟨hn',hl|⟨he',hi'⟩⟩⟩
    · exact ⟨ho,hc,Or.inl hd⟩
    · have hne:Znth (t-1) (Znth q ins []) 0≠c:=by intro hh;rw[hh] at hn';omega
      exact ⟨ho,hc,Or.inr ⟨hn',Or.inl (by omega)⟩⟩
    · omega

theorem scan_complete (ins:List (List Int)) (times counts dead:List Int) (t k:Int)
    (h:DirectLockScan ins times t (Zlength ins)) (hd:DeadCellsBefore ins times k t dead)
    (hcells:∀i,0≤i ∧ i<Zlength ins → 0≤Znth (t-1) (Znth i ins []) 0):
    CellMarksPrefix ins times counts k t 1 dead ∧ CollisionClosurePrefix ins times counts t 1 0 := by
  constructor
  · refine ⟨hd.1,hd.2.1,?_⟩;intro c hc
    obtain ⟨hb,he⟩:=hd.2.2 c hc
    refine ⟨hb,?_⟩;rw[he]
    exact ⟨Or.inl,by rintro (hh|⟨hb',_⟩);exact hh;omega⟩
  · refine ⟨h.1,h.2.1,?_⟩;intro i hi
    obtain ⟨he,hs⟩:=h.2.2 i hi
    refine ⟨?_,hs⟩;rw[he]
    constructor
    · rintro ⟨_,ho,hc,hd⟩;exact ⟨ho,hc,Or.inl hd⟩
    · rintro ⟨ho,hc,hd|⟨hn,hl|⟨he',hi'⟩⟩⟩
      · exact ⟨hi.2,ho,hc,hd⟩
      · have hb:=hcells i hi;omega
      · omega

theorem closure_bound (ins:List (List Int)) (times counts:List Int) (t c n i:Int)
    (ht:1≤t) (hi:0≤i ∧ i<Zlength ins) (h:CollisionClosurePrefix ins times counts t c n):
    0≤Znth i times 0 ∧ Znth i times 0≤t := by
  have hb:=locks_bound ins (lock_times_before times t) (t-1) i (by omega) h.1 hi
  by_cases he:Znth i times 0=t
  · omega
  · rw[(h.2.2 i hi).2 he];omega

theorem finset_other (s:Finset Int) (i:Int) (h:2≤s.card):∃j,j∈s ∧ j≠i := by
  classical
  by_contra hn
  have hsub:s⊆{i}:=by
    intro j hj;apply Finset.mem_singleton.mpr
    by_contra hne;exact hn ⟨j,hj,hne⟩
  have hc:=Finset.card_le_card hsub
  rw[Finset.card_singleton] at hc;omega

theorem finset_two (s:Finset Int) (i j:Int) (hi:i∈s) (hj:j∈s) (hne:i≠j):2≤s.card := by
  classical
  have hsub:({i,j}:Finset Int)⊆s:=by
    intro q hq;simp only[Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl|rfl <;>assumption
  have hc:=Finset.card_le_card hsub
  rw[Finset.card_pair hne] at hc;exact hc

theorem closure_finished (ins:List (List Int)) (times counts:List Int) (t cursor k i:Int)
    (hi:0≤i ∧ i<Zlength ins) (hcursor:k<cursor)
    (hc:Znth (t-1) (Znth i ins []) 0≤k)
    (h:CollisionClosurePrefix ins times counts t cursor 0):
    Znth i times 0=t ↔ Znth i (lock_times_before times t) 0=0 ∧ Znth (t-1) (Znth i ins []) 0≠0 ∧
      (CellWasDead ins (lock_times_before times t) (t-1) (Znth (t-1) (Znth i ins []) 0) ∨
        2≤Znth (Znth (t-1) (Znth i ins []) 0) counts 0) := by
  rw[(h.2.2 i hi).1]
  constructor
  · rintro ⟨ho,hc',hd|⟨hn,_⟩⟩
    · exact ⟨ho,hc',Or.inl hd⟩
    · exact ⟨ho,hc',Or.inr hn⟩
  · rintro ⟨ho,hc',hd|hn⟩
    · exact ⟨ho,hc',Or.inl hd⟩
    · exact ⟨ho,hc',Or.inr ⟨hn,Or.inl (by omega)⟩⟩

theorem cycle_dead (ins:List (List Int)) (times counts dead:List Int) (k t cursor:Int)
    (ht:1≤t) (hcursor:k<cursor)
    (hcounts:WriterCounts ins times t (Zlength ins) k counts)
    (hmarks:CellMarksPrefix ins times counts k t cursor dead)
    (h:CollisionClosurePrefix ins times counts t cursor 0):DeadCellsThrough ins times k t dead := by
  classical
  refine ⟨hmarks.1,hmarks.2.1,?_⟩;intro cell hc
  obtain ⟨hb,he⟩:=hmarks.2.2 cell hc
  refine ⟨hb,?_⟩
  rw[he,dead_at_cycle ins times t cell h.2.1 ht]
  constructor
  · rintro (hd|⟨hl,hn⟩)
    · exact Or.inl hd
    · obtain ⟨hcard,_⟩:=hcounts.2 cell (by omega)
      have hpos:0<(writers ins (lock_times_before times t) t (Zlength ins) cell).card:=by omega
      obtain ⟨i,hi⟩:=Finset.card_pos.mp hpos
      obtain ⟨hib,ho,hc',hr,hnd⟩:=(writers_mem ins _ t _ cell i).mp hi
      right;refine ⟨i,hib,?_,hr⟩
      apply (h.2.2 i hib).1.mpr
      rw[hr];exact ⟨ho,hc',Or.inr ⟨hn,Or.inl hl⟩⟩
  · rintro (hd|⟨i,hi,hit,hr⟩)
    · exact Or.inl hd
    · obtain ⟨ho,hc',hd|⟨hn,hl|⟨he',hi'⟩⟩⟩:=(h.2.2 i hi).1.mp hit
      · left;rw[hr] at hd;exact hd
      · right;rw[hr] at hn hl;exact ⟨hl,hn⟩
      · omega

theorem trigger_now (ins:List (List Int)) (times counts:List Int) (t cursor k i:Int)
    (ht:1≤t) (hi:0≤i ∧ i<Zlength ins) (hcursor:k<cursor)
    (hrows:∀q,0≤q ∧ q<Zlength ins → t≤Zlength (Znth q ins []))
    (hcells:∀q,0≤q ∧ q<Zlength ins → 0≤Znth (t-1) (Znth q ins []) 0 ∧ Znth (t-1) (Znth q ins []) 0≤k)
    (hcounts:WriterCounts ins times t (Zlength ins) k counts)
    (h:CollisionClosurePrefix ins times counts t cursor 0)
    (ho:Znth i (lock_times_before times t) 0=0):LockTrigger ins times i t ↔ Znth i times 0=t := by
  classical
  let cell:=Znth (t-1) (Znth i ins []) 0
  have hcell:0≤cell ∧ cell≤k:=hcells i hi
  have hdone:=closure_finished ins times counts t cursor k i hi hcursor hcell.2 h
  have hcard:Znth cell counts 0=((writers ins (lock_times_before times t) t (Zlength ins) cell).card:Int):=
    (hcounts.2 cell hcell).1
  constructor
  · rintro ⟨hbt,hn,htrig⟩
    apply hdone.mpr;refine ⟨ho,hn,?_⟩
    by_cases hd:CellWasDead ins (lock_times_before times t) (t-1) cell
    · exact Or.inl hd
    · right
      rcases htrig with ⟨q,u,hq,hu,hqu,hr⟩|⟨q,hq,hne,hlive,hr⟩
      · have hqo:Znth q (lock_times_before times t) 0=u:=
          (before_early times t q u (by rw[h.2.1];exact hq) hu).mpr hqu
        exact False.elim (hd ⟨q,hq,by rw[hqo];omega,by rw[hqo];exact hr⟩)
      · have hqo:Znth q (lock_times_before times t) 0=0:=
          (before_zero times t q (by rw[h.2.1];exact hq) (by omega)).mpr hlive
        have him:i∈writers ins (lock_times_before times t) t (Zlength ins) cell:=
          (writers_mem ins _ t _ cell i).mpr ⟨hi,ho,hn,rfl,hd⟩
        have hqm:q∈writers ins (lock_times_before times t) t (Zlength ins) cell:=
          (writers_mem ins _ t _ cell q).mpr ⟨hq,hqo,hn,hr,hd⟩
        have hb:=finset_two _ q i hqm him hne
        change 2≤Znth cell counts 0
        rw[hcard];omega
  · intro hit
    obtain ⟨_,hn,hcause⟩:=hdone.mp hit
    refine ⟨⟨ht,hrows i hi⟩,hn,?_⟩
    by_cases hd:CellWasDead ins (lock_times_before times t) (t-1) cell
    · obtain ⟨q,hq,hqb,hr⟩:=hd
      left
      exact ⟨q,Znth q (lock_times_before times t) 0,hq,by omega,
        (before_early times t q _ (by rw[h.2.1];exact hq) (by omega)).mp rfl,hr⟩
    · have hncount:2≤Znth cell counts 0:=by rcases hcause with hh|hh;exact False.elim (hd hh);exact hh
      have hncard:2≤(writers ins (lock_times_before times t) t (Zlength ins) cell).card:=by omega
      obtain ⟨q,hqm,hne⟩:=finset_other _ i hncard
      obtain ⟨hq,hqo,_,hr,_⟩:=(writers_mem ins _ t _ cell q).mp hqm
      right
      exact ⟨q,hq,hne,(before_zero times t q (by rw[h.2.1];exact hq) (by omega)).mp hqo,hr⟩

theorem cycle_complete (ins:List (List Int)) (times counts:List Int) (t cursor k:Int)
    (ht:1≤t) (hcursor:k<cursor)
    (hrows:∀q,0≤q ∧ q<Zlength ins → t≤Zlength (Znth q ins []))
    (hcells:∀q,0≤q ∧ q<Zlength ins → 0≤Znth (t-1) (Znth q ins []) 0 ∧ Znth (t-1) (Znth q ins []) 0≤k)
    (hcounts:WriterCounts ins times t (Zlength ins) k counts)
    (h:CollisionClosurePrefix ins times counts t cursor 0):LockTimesThrough ins times t := by
  refine ⟨h.2.1,?_⟩;intro i hi
  have hbefore:=fun u hu=>trigger_before ins times i t u h.2.1 hu
  obtain ⟨ho,hno⟩|⟨hb,htrig,hmin⟩:=h.1.2 i hi
  · have hnow:=trigger_now ins times counts t cursor k i ht hi hcursor hrows hcells hcounts h ho
    by_cases hit:Znth i times 0=t
    · right
      refine ⟨by omega,by rw[hit];exact hnow.mpr hit,?_⟩
      intro u hu hh
      exact hno u (by omega) ((hbefore u (by omega)).mpr hh)
    · left
      refine ⟨((h.2.2 i hi).2 hit).trans ho,?_⟩
      intro u hu hh
      by_cases hut:u=t
      · subst u;exact hit (hnow.mp hh)
      · exact hno u (by omega) ((hbefore u (by omega)).mpr hh)
  · have hit:Znth i times 0≠t:=by
      intro hh;have hz:=((h.2.2 i hi).1.mp hh).1;omega
    have he:=(h.2.2 i hi).2 hit
    right
    refine ⟨by rw[he];omega,?_,?_⟩
    · rw[he];exact (hbefore _ (by omega)).mp htrig
    · intro u hu hh
      apply hmin u (by rw[he] at hu;exact hu)
      exact (hbefore u (by rw[he] at hu;omega)).mpr hh

theorem final_spec (ins:List (List Int)) (times:List Int) (m k:Int)
    (hrows:∀i,0≤i ∧ i<Zlength ins → Zlength (Znth i ins [])=m)
    (h:LockTimesThrough ins times m):Spec k ins times := by
  refine ⟨h.1,?_⟩;intro i hi
  obtain ⟨hz,hno⟩|⟨hb,ht,hmin⟩:=h.2 i hi
  · left;refine ⟨hz,?_⟩;rintro ⟨t,ht⟩
    apply hno t _ ht
    have hb:=ht.1;rw[hrows i hi] at hb;exact hb
  · right;exact ⟨hb.1,ht,hmin⟩

theorem concat_read (rows:List (List Int)) (m i j:Int)
    (hi:0≤i ∧ i<Zlength rows)
    (hl:∀r,0≤r ∧ r<Zlength rows → Zlength (Znth r rows [])=m)
    (hj:0≤j ∧ j<m):Znth (i*m+j) rows.flatten 0=Znth j (Znth i rows []) 0 := by
  induction rows generalizing i with
  | nil => simp only[Zlength_nil] at hi;omega
  | cons row rows ih =>
    have hr:Zlength row=m:=by simpa only[Znth0_cons] using hl 0 (by rw[Zlength_cons];have hh:=Zlength_nonneg rows;omega)
    rw[List.flatten_cons]
    by_cases he:i=0
    · subst i;rw[Int.zero_mul,Int.zero_add,Znth0_cons]
      exact ListLib.app_Znth1 0 row rows.flatten j (by change 0≤j ∧ j<Zlength row;omega)
    · have him:1≤i:=by omega
      have hj0:=hj.1
      have hm0:0≤m:=by omega
      have hmul:m≤i*m:=by nlinarith
      rw[app_Znth2 0 row rows.flatten (i*m+j) (by omega)]
      rw[hr,show i*m+j-m=(i-1)*m+j by ring,Znth_cons [] i row rows (by omega)]
      apply ih (i-1) (by rw[Zlength_cons] at hi;omega) _
      intro r hb
      have hh:=hl (r+1) (by rw[Zlength_cons];omega)
      rw[Znth_cons [] (r+1) row rows (by omega),Int.add_sub_cancel] at hh
      exact hh

theorem row_cell_bounds (ins:List (List Int)) (n m k i j:Int)
    (hn:n=Zlength ins) (hi:0≤i ∧ i<n) (hj:0≤j ∧ j<m)
    (hl:∀r,0≤r ∧ r<n → Zlength (Znth r ins [])=m)
    (hb:∀q,0≤q ∧ q<n*m → 0≤Znth q ins.flatten 0 ∧ Znth q ins.flatten 0≤k):
    0≤Znth j (Znth i ins []) 0 ∧ Znth j (Znth i ins []) 0≤k := by
  have he:=concat_read ins m i j (by rw[←hn];exact hi) (by intro r hr;apply hl r;rw[hn];exact hr) hj
  have hh:=hb (i*m+j) (by constructor <;>nlinarith)
  rw[he] at hh;exact hh

theorem xrow_cell (xrows ins:List (List Int)) (n m i j:Int)
    (hrows:∀r,0≤r ∧ r<n → Zlength (Znth r xrows [])=105 ∧ sublist 0 m (Znth r xrows [])=Znth r ins [])
    (hi:0≤i ∧ i<n) (hj:0≤j ∧ j<m):Znth j (Znth i xrows []) 0=Znth j (Znth i ins []) 0 := by
  rw[←(hrows i hi).2]
  exact (ListLib.Znth_sublist0 0 j m (Znth i xrows []) hj).symm

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_lib
