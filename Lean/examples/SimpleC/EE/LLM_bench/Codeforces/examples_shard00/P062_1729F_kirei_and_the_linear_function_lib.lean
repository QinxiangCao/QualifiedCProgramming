import SimpleC.SL.LeanPrinterPrelude
import AUXLib.MonotonicList
import SumLib.ZRange
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_lib
open AUXLib
abbrev Triple:=(Int×Int)×Int
def ztriple_1 (q:Triple):Int:=q.1.1
def ztriple_2 (q:Triple):Int:=q.1.2
def ztriple_3 (q:Triple):Int:=q.2
def DecimalSub (s:List Int) (l r:Int):Int:=(sublist l (r+1) s).foldl (fun v c=>10*v+(c-48)) 0
def QueryPair (s:List Int) (w:Int) (q:Triple) (p:Int×Int):Prop:=
  1 ≤ p.1 ∧ p.1+w-1 ≤ Zlength s ∧ 1 ≤ p.2 ∧ p.2+w-1 ≤ Zlength s ∧ p.1≠p.2 ∧
  (DecimalSub s (p.1-1) (p.1+w-2)*DecimalSub s (q.1.1-1) (q.1.2-1)+DecimalSub s (p.2-1) (p.2+w-2))%9=q.2
def PairLexLe (p q:Int×Int):Prop:=p.1 < q.1 ∨ p.1=q.1 ∧ p.2 ≤ q.2
def Answer (s:List Int) (w:Int) (q:Triple) (p:Int×Int):Prop:=
  (p=(-1,-1) ∧ ∀c,¬QueryPair s w q c) ∨ (QueryPair s w q p ∧ ∀c,QueryPair s w q c → PairLexLe p c)
def Spec (w:Int) (s:List Int) (qs:List Triple) (out:List (Int×Int)):Prop:=Forall2 (Answer s w) qs out
def Pre (w:Int) (s:List Int) (_qs:List Triple):Prop:=(2 ≤ Zlength s ∧ Zlength s ≤ 200000) ∧ (1 ≤ w ∧ w < Zlength s) ∧ Forall (fun c=>48 ≤ c ∧ c ≤ 57) s
noncomputable def DigitPrefixValue (s:List Int) (i:Int):Int:=SumLib.sum (fun j:Int=>0 ≤ j ∧ j < i) (fun j=>Znth j s 48-48)
noncomputable def DigitPrefixSums (s pref:List Int) (done:Int):Prop:=∀j,0 ≤ j ∧ j ≤ done → Znth j pref 0=DigitPrefixValue s j
def pos_init_stage (done:Int):List (List (Option Int)):=
  (SumLib.Zrange 0 9).map (fun r=>if r < done then [some (-1),some (-1)] else [none,none])
def WindowStart (s:List Int) (w done residue x:Int):Prop:=
  (1 ≤ x ∧ x ≤ done) ∧ x+w-1 ≤ Zlength s ∧ DecimalSub s (x-1) (x+w-2)%9=residue
def FirstWindowStart (s:List Int) (w done residue first:Int):Prop:=
  (first = -1 ∧ ∀x,¬WindowStart s w done residue x) ∨
  (WindowStart s w done residue first ∧ ∀x,WindowStart s w done residue x → first ≤ x)
def SecondWindowStart (s:List Int) (w done residue first second:Int):Prop:=
  (second = -1 ∧ ∀x,WindowStart s w done residue x → x=first) ∨
  (WindowStart s w done residue second ∧ second≠first ∧ ∀x,WindowStart s w done residue x → x≠first → second ≤ x)
def PositionsPrefix (s:List Int) (w done:Int) (rows:List (List Int)):Prop:=∀residue,0 ≤ residue ∧ residue < 9 →
  FirstWindowStart s w done residue (Znth 0 (Znth residue rows []) (-1)) ∧
  SecondWindowStart s w done residue (Znth 0 (Znth residue rows []) (-1)) (Znth 1 (Znth residue rows []) (-1))
def PairFirstResidue (s:List Int) (w:Int) (p:Int×Int):Int:=DecimalSub s (p.1-1) (p.1+w-2)%9
def PrefixEligiblePair (s:List Int) (w:Int) (q:Triple) (done:Int) (p:Int×Int):Prop:=QueryPair s w q p ∧ 0 ≤ PairFirstResidue s w p ∧ PairFirstResidue s w p < done
def QueryBestPrefix (s:List Int) (w:Int) (q:Triple) (done b1 b2:Int):Prop:=
  (b1=1073741824 ∧ b2=1073741824 ∧ ∀p,¬PrefixEligiblePair s w q done p) ∨
  (PrefixEligiblePair s w q done (b1,b2) ∧ ∀p,PrefixEligiblePair s w q done p → PairLexLe (b1,b2) p)
def QueryOutputPrefix (w:Int) (s:List Int) (qs:List Triple) (done:Int) (out1 out2:List Int):Prop:=∃pairs,
  Spec w s (sublist 0 done qs) pairs ∧ Zlength pairs=done ∧ Zlength out1=done ∧ Zlength out2=done ∧
  ∀i,0 ≤ i ∧ i < done → Znth i out1 0=(Znth i pairs (0,0)).1 ∧ Znth i out2 0=(Znth i pairs (0,0)).2
def FlatPositionRows (flat:List Int):List (List Int):=(SumLib.Zrange 0 9).map (fun r=>[Znth (2*r) flat (-1),Znth (2*r+1) flat (-1)])
def FlatPositionsPrefix (s:List Int) (w done:Int) (flat:List Int):Prop:=PositionsPrefix s w done (FlatPositionRows flat)
def DigitSum (s:List Int):Int:=(s.map (fun c=>c-48)).foldr (·+·) 0

theorem decimal_fold_mod (s:List Int) (v:Int):s.foldl (fun v c=>10*v+(c-48)) v%9=(v+DigitSum s)%9 := by
  induction s generalizing v with
  | nil=>simp only[List.foldl_nil,DigitSum,List.map_nil,List.foldr_nil,Int.add_zero]
  | cons c cs ih=>
    change cs.foldl (fun v c=>10*v+(c-48)) (10*v+(c-48))%9=(v+(c-48+DigitSum cs))%9
    rw[ih]
    omega
theorem decimal_fold_nonnegative (s:List Int) (v:Int) (hv:0 ≤ v) (hs:Forall (fun c=>48 ≤ c) s):0 ≤ s.foldl (fun v c=>10*v+(c-48)) v := by
  induction s generalizing v with
  | nil=>exact hv
  | cons c cs ih=>
    have hc:=hs.mem List.mem_cons_self
    apply ih (10*v+(c-48)) (by omega)
    exact Forall.iff_forall_mem.mpr (fun x hx=>hs.mem (List.mem_cons_of_mem c hx))
theorem prefix_zero (s:List Int):DigitPrefixValue s 0=0:=SumLib.sum_Z_range_empty 0 0 _ (by omega)
theorem prefix_step (s:List Int) (i:Int) (hi:0 ≤ i):DigitPrefixValue s (i+1)=DigitPrefixValue s i+Znth i s 48-48 := by
  unfold DigitPrefixValue
  rw[SumLib.sum_Z_range_extend_right 0 i _ hi]
  ring
theorem prefix_initial (s:List Int) (k:Int):DigitPrefixSums s (repeat_Z (0:Int) k) 0 := by
  intro j hj
  have hj0:j=0:=by omega
  subst j
  rw[prefix_zero]
  exact Znth_repeat 0 k.toNat 0
theorem prefix_update (s pref:List Int) (i:Int) (hi:0 ≤ i) (hl:i+1 < Zlength pref) (hp:DigitPrefixSums s pref i):
    DigitPrefixSums s (replace_Znth (i+1) (Znth i pref 0+Znth i s 48-48) pref) (i+1) := by
  intro j hj
  by_cases he:j=i+1
  · subst j
    rw[Znth_replace_Znth_Same 0 pref (i+1) _ (by omega),hp i (by omega),prefix_step s i hi]
  · rw[Znth_replace_Znth_Diff 0 pref (i+1) j _ (by omega) (by omega) (by omega)]
    exact hp j (by omega)
theorem prefix_value_bounds (s:List Int) (i:Int) (hi:0 ≤ i ∧ i ≤ Zlength s) (hs:Forall (fun c=>48 ≤ c ∧ c ≤ 57) s):
    0 ≤ DigitPrefixValue s i ∧ DigitPrefixValue s i ≤ 9*i := by
  have hh:=SumLib.sum_Z_range_bounds 0 i (fun j=>Znth j s 48-48) 0 9 hi.1 (fun j hj=>by
    have hc:=(Forall_Znth _ 48 s).mp hs j (by omega)
    change 0 ≤ Znth j s 48-48 ∧ Znth j s 48-48 ≤ 9
    omega)
  unfold DigitPrefixValue
  simpa only[Int.sub_zero,mul_zero,mul_comm] using hh
theorem window_monotone (s:List Int) (w done residue x:Int) (h:WindowStart s w done residue x):WindowStart s w (done+1) residue x:=
  ⟨⟨h.1.1,by have hh:=h.1.2;omega⟩,h.2⟩
theorem window_step (s:List Int) (w done residue x:Int):WindowStart s w (done+1) residue x ↔ WindowStart s w done residue x ∨
    (x=done+1 ∧ 1 ≤ x ∧ x+w-1 ≤ Zlength s ∧ DecimalSub s (x-1) (x+w-2)%9=residue) := by
  constructor
  · intro h;have hb:=h.1;by_cases hx:x ≤ done
    · exact Or.inl ⟨⟨h.1.1,hx⟩,h.2⟩
    · exact Or.inr ⟨by omega,h.1.1,h.2⟩
  · rintro (h|⟨he,hx,hl,hr⟩)
    · exact window_monotone s w done residue x h
    · exact ⟨⟨hx,by omega⟩,hl,hr⟩
theorem first_negative (s:List Int) (w done residue first:Int) (h:FirstWindowStart s w done residue first) (hf:first < 0):∀x,¬WindowStart s w done residue x := by
  rcases h with h|h
  · exact h.2
  · have hh:=h.1.1.1;omega
theorem first_present (s:List Int) (w done residue first:Int) (h:FirstWindowStart s w done residue first) (hf:0 ≤ first):
    WindowStart s w done residue first ∧ ∀x,WindowStart s w done residue x → first ≤ x := by
  rcases h with h|h
  · omega
  · exact h
theorem second_negative (s:List Int) (w done residue first second:Int) (h:SecondWindowStart s w done residue first second) (hf:second < 0):
    ∀x,WindowStart s w done residue x → x=first := by
  rcases h with h|h
  · exact h.2
  · have hh:=h.1.1.1;omega
theorem second_present (s:List Int) (w done residue first second:Int) (h:SecondWindowStart s w done residue first second) (hf:0 ≤ second):
    WindowStart s w done residue second ∧ second≠first ∧ ∀x,WindowStart s w done residue x → x≠first → second ≤ x := by
  rcases h with h|h
  · omega
  · exact h
theorem first_preserve_present (s:List Int) (w done residue first:Int)
    (h:WindowStart s w done residue first ∧ ∀x,WindowStart s w done residue x → first ≤ x):FirstWindowStart s w (done+1) residue first := by
  right
  refine ⟨window_monotone s w done residue first h.1,?_⟩
  intro x hx
  rcases (window_step s w done residue x).mp hx with ho|hn
  · exact h.2 x ho
  · have hb:=h.1.1;omega
theorem second_preserve_present (s:List Int) (w done residue first second:Int)
    (h:WindowStart s w done residue second ∧ second≠first ∧ ∀x,WindowStart s w done residue x → x≠first → second ≤ x):SecondWindowStart s w (done+1) residue first second := by
  right
  refine ⟨window_monotone s w done residue second h.1,h.2.1,?_⟩
  intro x hx hne
  rcases (window_step s w done residue x).mp hx with ho|hn
  · exact h.2.2 x ho hne
  · have hb:=h.1.1;omega
theorem first_insert (s:List Int) (w done residue:Int)
    (ho:∀x,¬WindowStart s w done residue x) (hn:WindowStart s w (done+1) residue (done+1)):
    FirstWindowStart s w (done+1) residue (done+1) ∧ SecondWindowStart s w (done+1) residue (done+1) (-1) := by
  have hu:∀x,WindowStart s w (done+1) residue x → x=done+1:=by
    intro x hx
    rcases (window_step s w done residue x).mp hx with h|h
    · exact False.elim (ho x h)
    · exact h.1
  exact ⟨Or.inr ⟨hn,fun x hx=>by rw[hu x hx]⟩,Or.inl ⟨rfl,hu⟩⟩
theorem second_insert (s:List Int) (w done residue first:Int)
    (hf:WindowStart s w done residue first ∧ ∀x,WindowStart s w done residue x → first ≤ x)
    (ho:∀x,WindowStart s w done residue x → x=first) (hn:WindowStart s w (done+1) residue (done+1)):
    FirstWindowStart s w (done+1) residue first ∧ SecondWindowStart s w (done+1) residue first (done+1) := by
  refine ⟨first_preserve_present s w done residue first hf,Or.inr ⟨hn,?_,?_⟩⟩
  · have hh:=hf.1.1;omega
  · intro x hx hne
    rcases (window_step s w done residue x).mp hx with h|h
    · exact False.elim (hne (ho x h))
    · omega
theorem window_other (s:List Int) (w done residue other x:Int)
    (hn:DecimalSub s done (done+w-1)%9=other) (hne:residue≠other):
    WindowStart s w (done+1) residue x ↔ WindowStart s w done residue x := by
  constructor
  · intro hx
    rcases (window_step s w done residue x).mp hx with h|h
    · exact h
    · obtain ⟨rfl,hx,hl,hr⟩:=h
      have he1:done+1-1=done:=by omega
      have he2:done+1+w-2=done+w-1:=by omega
      rw[he1,he2,hn] at hr
      exact False.elim (hne hr.symm)
  · exact window_monotone s w done residue x
theorem first_other (s:List Int) (w done residue other first:Int)
    (hn:DecimalSub s done (done+w-1)%9=other) (hne:residue≠other)
    (h:FirstWindowStart s w done residue first):FirstWindowStart s w (done+1) residue first := by
  rcases h with h|h
  · exact Or.inl ⟨h.1,fun x hx=>h.2 x ((window_other s w done residue other x hn hne).mp hx)⟩
  · exact first_preserve_present s w done residue first h
theorem second_other (s:List Int) (w done residue other first second:Int)
    (hn:DecimalSub s done (done+w-1)%9=other) (hne:residue≠other)
    (h:SecondWindowStart s w done residue first second):SecondWindowStart s w (done+1) residue first second := by
  rcases h with h|h
  · exact Or.inl ⟨h.1,fun x hx=>h.2 x ((window_other s w done residue other x hn hne).mp hx)⟩
  · exact second_preserve_present s w done residue first second h
theorem flat_row (flat:List Int) (r:Int) (hr:0 ≤ r ∧ r < 9):
    Znth r (FlatPositionRows flat) []=[Znth (2*r) flat (-1),Znth (2*r+1) flat (-1)] := by
  have he:r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8:=by omega
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
theorem flat_slots (s:List Int) (w done:Int) (flat:List Int) (r:Int) (hr:0 ≤ r ∧ r < 9)
    (hp:FlatPositionsPrefix s w done flat):FirstWindowStart s w done r (Znth (2*r) flat (-1)) ∧
    SecondWindowStart s w done r (Znth (2*r) flat (-1)) (Znth (2*r+1) flat (-1)) := by
  have hh:=hp r hr
  rw[flat_row flat r hr] at hh
  exact hh
theorem flat_initial (s:List Int) (w:Int):FlatPositionsPrefix s w 0 (repeat_Z (-1:Int) 18) := by
  intro r hr
  rw[flat_row _ r hr]
  change FirstWindowStart s w 0 r (Znth (2*r) (repeat_Z (-1:Int) 18) (-1)) ∧ SecondWindowStart s w 0 r (Znth (2*r) (repeat_Z (-1:Int) 18) (-1)) (Znth (2*r+1) (repeat_Z (-1:Int) 18) (-1))
  have h1:Znth (2*r) (repeat_Z (-1:Int) 18) (-1) = -1:=Znth_repeat (-1) 18 (2*r)
  have h2:Znth (2*r+1) (repeat_Z (-1:Int) 18) (-1) = -1:=Znth_repeat (-1) 18 (2*r+1)
  rw[h1,h2]
  have hn:∀x,¬WindowStart s w 0 r x:=by intro x hx;have hb:=hx.1;omega
  exact ⟨Or.inl ⟨rfl,hn⟩,Or.inl ⟨rfl,fun x hx=>False.elim (hn x hx)⟩⟩
theorem digit_sum_interval (s:List Int) (lo hi:Int) (hb:0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ Zlength s):
    DigitSum (sublist lo hi s)=SumLib.sum (fun i:Int=>lo ≤ i ∧ i < hi) (fun i=>Znth i s 48-48) := by
  have he:=SumLib.list_sum_map_as_Z_range_sum 48 (fun c=>c-48) (sublist lo hi s)
  change DigitSum (sublist lo hi s)=_ at he
  have hlen:Zlength (sublist lo hi s)=hi-lo:=ListLib.Zlength_sublist lo hi s ⟨hb.1,hb.2.1⟩ hb.2.2
  rw[hlen] at he
  rw[he]
  have hshift:=SumLib.sum_Z_range_shift 0 (hi-lo) lo (fun i=>Znth i s 48-48)
  rw[show (0:Int)+lo=lo by omega,show hi-lo+lo=hi by omega] at hshift
  rw[hshift]
  apply SumLib.sum_Z_range_ext
  intro i hi'
  rw[Znth_sublist 48 lo i hi s hb.1 hi']
theorem prefix_difference (s:List Int) (lo hi:Int) (hb:0 ≤ lo ∧ lo ≤ hi):
    DigitPrefixValue s hi-DigitPrefixValue s lo=SumLib.sum (fun i:Int=>lo ≤ i ∧ i < hi) (fun i=>Znth i s 48-48) := by
  unfold DigitPrefixValue
  rw[SumLib.sum_Z_range_split 0 lo hi _ hb]
  omega
theorem prefix_difference_bounds (s pref:List Int) (n lo hi:Int) (hn:n=Zlength s) (hp:DigitPrefixSums s pref n)
    (hb:0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ n) (hs:Forall (fun c=>48 ≤ c ∧ c ≤ 57) s):
    0 ≤ Znth hi pref 0-Znth lo pref 0 ∧ Znth hi pref 0-Znth lo pref 0 ≤ 9*(hi-lo) := by
  rw[hp hi (by omega),hp lo (by omega),prefix_difference s lo hi ⟨hb.1,hb.2.1⟩]
  have hh:=SumLib.sum_Z_range_bounds lo hi (fun i=>Znth i s 48-48) 0 9 hb.2.1 (fun i hi'=>by
    have hc:=(Forall_Znth _ 48 s).mp hs i (by omega)
    change 0 ≤ Znth i s 48-48 ∧ Znth i s 48-48 ≤ 9;omega)
  simpa only[mul_zero,mul_comm] using hh
theorem decimal_prefix_mod (s pref:List Int) (n lo hi:Int) (hn:n=Zlength s) (hp:DigitPrefixSums s pref n)
    (hb:0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ n):DecimalSub s lo (hi-1)%9=(Znth hi pref 0-Znth lo pref 0)%9 := by
  unfold DecimalSub
  rw[Int.sub_add_cancel,decimal_fold_mod]
  rw[Int.zero_add,digit_sum_interval s lo hi (by omega)]
  rw[hp hi (by omega),hp lo (by omega),prefix_difference s lo hi ⟨hb.1,hb.2.1⟩]
theorem flat_of_slots (s:List Int) (w done:Int) (flat:List Int)
    (h:∀r,0 ≤ r ∧ r < 9 → FirstWindowStart s w done r (Znth (2*r) flat (-1)) ∧ SecondWindowStart s w done r (Znth (2*r) flat (-1)) (Znth (2*r+1) flat (-1))):
    FlatPositionsPrefix s w done flat := by
  intro r hr
  rw[flat_row flat r hr]
  exact h r hr
theorem flat_insert_first (s:List Int) (w done r:Int) (flat:List Int) (hl:Zlength flat=18) (hr:0 ≤ r ∧ r < 9)
    (hd:0 ≤ done) (hw:1 ≤ w ∧ done+w ≤ Zlength s)
    (hp:FlatPositionsPrefix s w done flat) (hneg:Znth (2*r) flat (-1) < 0)
    (hv:DecimalSub s done (done+w-1)%9=r):FlatPositionsPrefix s w (done+1) (replace_Znth (2*r) (done+1) flat) := by
  have hi:0 ≤ 2*r ∧ 2*r < Zlength flat:=by omega
  have hold:=flat_slots s w done flat r hr hp
  have hnone:=first_negative s w done r _ hold.1 hneg
  have hsecond:Znth (2*r+1) flat (-1) = -1:=by
    rcases hold.2 with h|h
    · exact h.1
    · exact False.elim (hnone _ h.1)
  have hn:WindowStart s w (done+1) r (done+1):=by
    refine ⟨by omega,by omega,?_⟩
    simpa only[Int.add_sub_cancel,show done+1+w-2=done+w-1 by ring] using hv
  apply flat_of_slots
  intro q hq
  have hq1:0 ≤ 2*q ∧ 2*q < Zlength flat:=by omega
  have hq2:0 ≤ 2*q+1 ∧ 2*q+1 < Zlength flat:=by omega
  rw[Znth_replace_Znth_Diff (-1) flat (2*r) (2*q+1) (done+1) hi hq2 (by omega)]
  by_cases he:q=r
  · subst q
    rw[Znth_replace_Znth_Same (-1) flat (2*r) (done+1) hi,hsecond]
    exact first_insert s w done r hnone hn
  · rw[Znth_replace_Znth_Diff (-1) flat (2*r) (2*q) (done+1) hi hq1 (by omega)]
    have hh:=flat_slots s w done flat q hq hp
    exact ⟨first_other s w done q r _ hv he hh.1,second_other s w done q r _ _ hv he hh.2⟩
theorem flat_insert_second (s:List Int) (w done r:Int) (flat:List Int) (hl:Zlength flat=18) (hr:0 ≤ r ∧ r < 9)
    (hd:0 ≤ done) (hw:1 ≤ w ∧ done+w ≤ Zlength s)
    (hp:FlatPositionsPrefix s w done flat) (hfirst:0 ≤ Znth (2*r) flat (-1)) (hneg:Znth (2*r+1) flat (-1) < 0)
    (hv:DecimalSub s done (done+w-1)%9=r):FlatPositionsPrefix s w (done+1) (replace_Znth (2*r+1) (done+1) flat) := by
  have hi:0 ≤ 2*r+1 ∧ 2*r+1 < Zlength flat:=by omega
  have hold:=flat_slots s w done flat r hr hp
  have hf:=first_present s w done r _ hold.1 hfirst
  have hnone:=second_negative s w done r _ _ hold.2 hneg
  have hn:WindowStart s w (done+1) r (done+1):=by
    refine ⟨by omega,by omega,?_⟩
    simpa only[Int.add_sub_cancel,show done+1+w-2=done+w-1 by ring] using hv
  apply flat_of_slots
  intro q hq
  have hq1:0 ≤ 2*q ∧ 2*q < Zlength flat:=by omega
  have hq2:0 ≤ 2*q+1 ∧ 2*q+1 < Zlength flat:=by omega
  rw[Znth_replace_Znth_Diff (-1) flat (2*r+1) (2*q) (done+1) hi hq1 (by omega)]
  by_cases he:q=r
  · subst q
    rw[Znth_replace_Znth_Same (-1) flat (2*r+1) (done+1) hi]
    exact second_insert s w done r _ hf hnone hn
  · rw[Znth_replace_Znth_Diff (-1) flat (2*r+1) (2*q+1) (done+1) hi hq2 (by omega)]
    have hh:=flat_slots s w done flat q hq hp
    exact ⟨first_other s w done q r _ hv he hh.1,second_other s w done q r _ _ hv he hh.2⟩
theorem flat_skip_full (s:List Int) (w done r:Int) (flat:List Int) (hr:0 ≤ r ∧ r < 9)
    (hp:FlatPositionsPrefix s w done flat) (hfirst:0 ≤ Znth (2*r) flat (-1)) (hsecond:0 ≤ Znth (2*r+1) flat (-1))
    (hv:DecimalSub s done (done+w-1)%9=r):FlatPositionsPrefix s w (done+1) flat := by
  apply flat_of_slots
  intro q hq
  have hh:=flat_slots s w done flat q hq hp
  by_cases he:q=r
  · subst q
    exact ⟨first_preserve_present s w done r _ (first_present s w done r _ hh.1 hfirst),
      second_preserve_present s w done r _ _ (second_present s w done r _ _ hh.2 hsecond)⟩
  · exact ⟨first_other s w done q r _ hv he hh.1,second_other s w done q r _ _ hv he hh.2⟩
theorem mod_linear (x v y:Int):(x*v+y)%9=(x%9*(v%9)+y%9)%9 := by
  simp only[Int.add_emod,Int.mul_emod,Int.emod_emod]
theorem pair_windows (s:List Int) (w:Int) (q:Triple) (p:Int×Int) (h:QueryPair s w q p):
    WindowStart s w (Zlength s-w+1) (PairFirstResidue s w p) p.1 ∧
    WindowStart s w (Zlength s-w+1)
      ((q.2-PairFirstResidue s w p*(DecimalSub s (q.1.1-1) (q.1.2-1)%9))%9) p.2 := by
  have hx:WindowStart s w (Zlength s-w+1) (PairFirstResidue s w p) p.1:=⟨⟨h.1,by have hh:=h.2.1;omega⟩,h.2.1,rfl⟩
  refine ⟨hx,⟨h.2.2.1,by have h2:=h.2.2.2.1;omega⟩,h.2.2.2.1,?_⟩
  have he:=h.2.2.2.2.2
  rw[mod_linear] at he
  unfold PairFirstResidue
  have hb:=Int.emod_nonneg (DecimalSub s (p.2-1) (p.2+w-2)) (by omega: (9:Int)≠0)
  have hb':=Int.emod_lt_of_pos (DecimalSub s (p.2-1) (p.2+w-2)) (by omega: (0:Int) < 9)
  omega
theorem pair_from_windows (s:List Int) (w:Int) (q:Triple) (a b x y:Int) (hk:0 ≤ q.2 ∧ q.2 < 9)
    (hx:WindowStart s w (Zlength s-w+1) a x) (hy:WindowStart s w (Zlength s-w+1) b y)
    (hne:x≠y) (hb:b=(q.2-a*(DecimalSub s (q.1.1-1) (q.1.2-1)%9))%9):QueryPair s w q (x,y) := by
  refine ⟨hx.1.1,hx.2.1,hy.1.1,hy.2.1,hne,?_⟩
  dsimp only
  rw[mod_linear,hx.2.2,hy.2.2,hb]
  omega
theorem pair_first_bounds (s:List Int) (w:Int) (p:Int×Int):0 ≤ PairFirstResidue s w p ∧ PairFirstResidue s w p < 9 :=
  ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ (by omega)⟩
theorem lex_refl (p:Int×Int):PairLexLe p p:=Or.inr ⟨rfl,le_refl _⟩
theorem lex_trans (p q r:Int×Int) (hp:PairLexLe p q) (hq:PairLexLe q r):PairLexLe p r := by
  unfold PairLexLe at *;omega
theorem lex_total (p q:Int×Int):PairLexLe p q ∨ PairLexLe q p := by
  unfold PairLexLe;omega
theorem candidate_minimum (s:List Int) (w:Int) (q:Triple) (a b x y first:Int)
    (hfirst:WindowStart s w (Zlength s-w+1) a x ∧ ∀z,WindowStart s w (Zlength s-w+1) a z → x ≤ z)
    (hsecond:(y=first ∧ (∀z,WindowStart s w (Zlength s-w+1) b z → y ≤ z)) ∨
      (x=first ∧ ∀z,WindowStart s w (Zlength s-w+1) b z → z≠first → y ≤ z))
    (hb:b=(q.2-a*(DecimalSub s (q.1.1-1) (q.1.2-1)%9))%9):
    ∀p,QueryPair s w q p → PairFirstResidue s w p=a → PairLexLe (x,y) p := by
  intro p hp ha
  obtain ⟨hpx,hpy⟩:=pair_windows s w q p hp
  rw[ha] at hpx hpy
  rw[←hb] at hpy
  have hle:=hfirst.2 p.1 hpx
  by_cases he:x=p.1
  · right
    refine ⟨he,?_⟩
    rcases hsecond with hsecond|hsecond
    · exact hsecond.2 p.2 hpy
    · apply hsecond.2 p.2 hpy
      have hne:=hp.2.2.2.2.1
      omega
  · left;omega
theorem no_first_pair (s:List Int) (w:Int) (q:Triple) (a first:Int)
    (h:FirstWindowStart s w (Zlength s-w+1) a first) (hf:first < 0):
    ∀p,QueryPair s w q p → PairFirstResidue s w p≠a := by
  intro p hp ha
  have hx:=(pair_windows s w q p hp).1
  rw[ha] at hx
  exact first_negative s w _ a first h hf p.1 hx
theorem no_second_class (s:List Int) (w:Int) (q:Triple) (a b first:Int)
    (h:FirstWindowStart s w (Zlength s-w+1) b first) (hf:first < 0)
    (hb:b=(q.2-a*(DecimalSub s (q.1.1-1) (q.1.2-1)%9))%9):
    ∀p,QueryPair s w q p → PairFirstResidue s w p≠a := by
  intro p hp ha
  have hy:=(pair_windows s w q p hp).2
  rw[ha,←hb] at hy
  exact first_negative s w _ b first h hf p.2 hy
theorem no_distinct_second (s:List Int) (w:Int) (q:Triple) (a b first second:Int)
    (ha:WindowStart s w (Zlength s-w+1) a first) (hb:WindowStart s w (Zlength s-w+1) b first)
    (hs:SecondWindowStart s w (Zlength s-w+1) b first second) (hneg:second < 0)
    (he:b=(q.2-a*(DecimalSub s (q.1.1-1) (q.1.2-1)%9))%9):
    ∀p,QueryPair s w q p → PairFirstResidue s w p≠a := by
  have hab:a=b:=ha.2.2.symm.trans hb.2.2
  intro p hp hr
  obtain ⟨hx,hy⟩:=pair_windows s w q p hp
  rw[hr] at hx hy
  rw[hab] at hx
  rw[←he] at hy
  have hu:=second_negative s w _ b first second hs hneg
  have h1:=hu p.1 hx
  have h2:=hu p.2 hy
  exact hp.2.2.2.2.1 (h1.trans h2.symm)
theorem eligible_monotone (s:List Int) (w:Int) (q:Triple) (done:Int) (p:Int×Int) (h:PrefixEligiblePair s w q done p):PrefixEligiblePair s w q (done+1) p :=
  ⟨h.1,h.2.1,by have hh:=h.2.2;omega⟩
theorem best_initial (s:List Int) (w:Int) (q:Triple):QueryBestPrefix s w q 0 1073741824 1073741824 := by
  left;refine ⟨rfl,rfl,?_⟩
  intro p hp;have hh:=hp.2;omega
theorem best_skip (s:List Int) (w:Int) (q:Triple) (done b1 b2:Int) (h:QueryBestPrefix s w q done b1 b2)
    (hn:∀p,QueryPair s w q p → PairFirstResidue s w p≠done):QueryBestPrefix s w q (done+1) b1 b2 := by
  have back:∀p,PrefixEligiblePair s w q (done+1) p → PrefixEligiblePair s w q done p:=by
    intro p hp
    have hne:=hn p hp.1
    exact ⟨hp.1,hp.2.1,by have hh:=hp.2.2;omega⟩
  rcases h with h|h
  · exact Or.inl ⟨h.1,h.2.1,fun p hp=>h.2.2 p (back p hp)⟩
  · exact Or.inr ⟨eligible_monotone s w q done (b1,b2) h.1,fun p hp=>h.2 p (back p hp)⟩
theorem best_take (s:List Int) (w:Int) (q:Triple) (done b1 b2 x y:Int) (hd:0 ≤ done)
    (h:QueryBestPrefix s w q done b1 b2) (hp:QueryPair s w q (x,y)) (hr:PairFirstResidue s w (x,y)=done)
    (hmin:∀p,QueryPair s w q p → PairFirstResidue s w p=done → PairLexLe (x,y) p)
    (hle:PairLexLe (x,y) (b1,b2)):QueryBestPrefix s w q (done+1) x y := by
  right
  refine ⟨⟨hp,by rw[hr];omega,by rw[hr];omega⟩,?_⟩
  intro p hnew
  by_cases he:PairFirstResidue s w p=done
  · exact hmin p hnew.1 he
  · have hold:PrefixEligiblePair s w q done p:=⟨hnew.1,hnew.2.1,by have hh:=hnew.2.2;omega⟩
    rcases h with h|h
    · exact False.elim (h.2.2 p hold)
    · exact lex_trans (x,y) (b1,b2) p hle (h.2 p hold)
theorem best_keep (s:List Int) (w:Int) (q:Triple) (done b1 b2 x y:Int)
    (h:QueryBestPrefix s w q done b1 b2) (hb:b1 < 1073741824)
    (hmin:∀p,QueryPair s w q p → PairFirstResidue s w p=done → PairLexLe (x,y) p)
    (hle:PairLexLe (b1,b2) (x,y)):QueryBestPrefix s w q (done+1) b1 b2 := by
  rcases h with h|h
  · omega
  · right
    refine ⟨eligible_monotone s w q done (b1,b2) h.1,?_⟩
    intro p hnew
    by_cases he:PairFirstResidue s w p=done
    · exact lex_trans (b1,b2) (x,y) p hle (hmin p hnew.1 he)
    · apply h.2 p
      exact ⟨hnew.1,hnew.2.1,by have hh:=hnew.2.2;omega⟩
theorem best_complete (s:List Int) (w:Int) (q:Triple) (b1 b2:Int) (h:QueryBestPrefix s w q 9 b1 b2):
    (b1=1073741824 ∧ b2=1073741824 ∧ Answer s w q (-1,-1)) ∨ Answer s w q (b1,b2) := by
  rcases h with h|h
  · left
    refine ⟨h.1,h.2.1,Or.inl ⟨rfl,?_⟩⟩
    intro p hp
    exact h.2.2 p ⟨hp,pair_first_bounds s w p⟩
  · right
    exact Or.inr ⟨h.1.1,fun p hp=>h.2 p ⟨hp,pair_first_bounds s w p⟩⟩

theorem rem_nonneg (x:Int) (hx:0 ≤ x):Z.rem x 9=x%9:=Int.tmod_eq_emod_of_nonneg hx

theorem rem_normalize (x:Int):
    (0 ≤ Z.rem x 9 → Z.rem x 9=x%9) ∧ (Z.rem x 9 < 0 → Z.rem x 9+9=x%9) := by
  have he:=@Int.tmod_eq_emod x 9
  have hlo:=Int.emod_nonneg x (by omega:(9:Int)≠0)
  have hhi:=Int.emod_lt_of_pos x (by omega:(0:Int) < 9)
  split at he <;> norm_num at he <;> constructor <;> intro h <;> simp only[Z.rem] at h ⊢ <;> omega

theorem flat_slots_zero (s:List Int) (w done:Int) (flat:List Int) (r:Int) (hr:0 ≤ r ∧ r < 9)
    (hl:Zlength flat=18) (hp:FlatPositionsPrefix s w done flat):
    FirstWindowStart s w done r (Znth (2*r) flat 0) ∧
    SecondWindowStart s w done r (Znth (2*r) flat 0) (Znth (2*r+1) flat 0) := by
  have h:=flat_slots s w done flat r hr hp
  rw[Znth_indep flat (2*r) (-1) 0 (by omega),Znth_indep flat (2*r+1) (-1) 0 (by omega)] at h
  exact h

theorem candidate_other (s:List Int) (w:Int) (q:Triple) (a b x y:Int)
    (hk:0 ≤ q.2 ∧ q.2 < 9) (ha:FirstWindowStart s w (Zlength s-w+1) a x)
    (hb:FirstWindowStart s w (Zlength s-w+1) b y) (hx:0 ≤ x) (hy:0 ≤ y) (hne:a≠b)
    (he:b=(q.2-a*(DecimalSub s (q.1.1-1) (q.1.2-1)%9))%9):
    QueryPair s w q (x,y) ∧ PairFirstResidue s w (x,y)=a ∧
    (∀p,QueryPair s w q p → PairFirstResidue s w p=a → PairLexLe (x,y) p) := by
  have h1:=first_present s w _ a x ha hx
  have h2:=first_present s w _ b y hb hy
  have hxy:x≠y:=by
    intro h;subst y
    exact hne (h1.1.2.2.symm.trans h2.1.2.2)
  exact ⟨pair_from_windows s w q a b x y hk h1.1 h2.1 hxy he,
    h1.1.2.2,candidate_minimum s w q a b x y y h1 (Or.inl ⟨rfl,h2.2⟩) he⟩

theorem candidate_same (s:List Int) (w:Int) (q:Triple) (a x y:Int)
    (hk:0 ≤ q.2 ∧ q.2 < 9) (ha:FirstWindowStart s w (Zlength s-w+1) a x)
    (hb:SecondWindowStart s w (Zlength s-w+1) a x y) (hx:0 ≤ x) (hy:0 ≤ y)
    (he:a=(q.2-a*(DecimalSub s (q.1.1-1) (q.1.2-1)%9))%9):
    QueryPair s w q (x,y) ∧ PairFirstResidue s w (x,y)=a ∧
    (∀p,QueryPair s w q p → PairFirstResidue s w p=a → PairLexLe (x,y) p) := by
  have h1:=first_present s w _ a x ha hx
  have h2:=second_present s w _ a x y hb hy
  exact ⟨pair_from_windows s w q a a x y hk h1.1 h2.1 (Ne.symm h2.2.1) he,
    h1.1.2.2,candidate_minimum s w q a a x y x h1 (Or.inr ⟨rfl,h2.2.2⟩) he⟩

theorem best_answer_none (s:List Int) (w:Int) (q:Triple) (b1 b2:Int)
    (hw:1 ≤ w) (hn:Zlength s ≤ 200000) (h:QueryBestPrefix s w q 9 b1 b2) (he:b1=1073741824):Answer s w q (-1,-1) := by
  rcases h with h|h
  · left;refine ⟨rfl,?_⟩
    intro p hp;exact h.2.2 p ⟨hp,pair_first_bounds s w p⟩
  · have hb:=h.1.1.2.1
    change b1+w-1 ≤ Zlength s at hb
    omega

theorem best_answer_found (s:List Int) (w:Int) (q:Triple) (b1 b2:Int)
    (h:QueryBestPrefix s w q 9 b1 b2) (he:b1≠1073741824):Answer s w q (b1,b2) := by
  rcases h with h|h
  · exact False.elim (he h.1)
  · exact Or.inr ⟨h.1.1,fun p hp=>h.2 p ⟨hp,pair_first_bounds s w p⟩⟩

theorem output_zero (s:List Int) (w:Int) (qs:List Triple):QueryOutputPrefix w s qs 0 [] [] := by
  refine ⟨[],?_,rfl,rfl,rfl,?_⟩
  · unfold Spec;rw[Zsublist_nil qs 0 0 (by omega)];exact .nil
  · intro i hi;omega

theorem read_append_left {A:Type} (d:A) (xs ys:List A) (i:Int) (hi:0 ≤ i ∧ i < Zlength xs):Znth i (xs++ys) d=Znth i xs d := by
  exact ListLib.app_Znth1 d xs ys i hi

theorem output_step (s:List Int) (w:Int) (qs:List Triple) (i x y:Int) (out1 out2:List Int) (d:Triple)
    (hi:0 ≤ i ∧ i < Zlength qs) (hp:QueryOutputPrefix w s qs i out1 out2)
    (ha:Answer s w (Znth i qs d) (x,y)):QueryOutputPrefix w s qs (i+1) (out1++[x]) (out2++[y]) := by
  obtain ⟨pairs,hsp,hl,h1,h2,hread⟩:=hp
  refine ⟨pairs++[(x,y)],?_,?_,?_,?_,?_⟩
  · unfold Spec at *
    rw[sublist_split 0 (i+1) i qs (by omega) (by omega),sublist_single d i qs hi]
    exact hsp.append (.cons ha .nil)
  · rw[Zlength_app,Zlength_cons,Zlength_nil,hl];rfl
  · rw[Zlength_app,Zlength_cons,Zlength_nil,h1];rfl
  · rw[Zlength_app,Zlength_cons,Zlength_nil,h2];rfl
  · intro j hj
    by_cases he:j=i
    · subst j
      rw[app_Znth2 0 out1 [x] i (by omega),app_Znth2 0 out2 [y] i (by omega),app_Znth2 (0,0) pairs [(x,y)] i (by omega),h1,h2,hl,Int.sub_self]
      exact ⟨rfl,rfl⟩
    · rw[read_append_left 0 out1 [x] j (by omega),read_append_left 0 out2 [y] j (by omega),read_append_left (0,0) pairs [(x,y)] j (by omega)]
      exact hread j (by omega)

theorem output_complete (s:List Int) (w:Int) (qs:List Triple) (out1 out2:List Int) (d:Int×Int)
    (hp:QueryOutputPrefix w s qs (Zlength qs) out1 out2):∃pairs,
    Spec w s qs pairs ∧ Zlength pairs=Zlength qs ∧ Zlength out1=Zlength qs ∧ Zlength out2=Zlength qs ∧
    ∀i,0 ≤ i ∧ i < Zlength qs → Znth i out1 0=(Znth i pairs d).1 ∧ Znth i out2 0=(Znth i pairs d).2 := by
  obtain ⟨pairs,hs,hl,h1,h2,hr⟩:=hp
  rw[sublist_self qs (Zlength qs) rfl] at hs
  refine ⟨pairs,hs,hl,h1,h2,?_⟩
  intro i hi
  rw[←Znth_indep pairs i (0,0) d (by omega)]
  exact hr i hi

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_lib
