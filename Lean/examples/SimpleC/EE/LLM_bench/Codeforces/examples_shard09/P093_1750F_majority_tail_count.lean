import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_criterion
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_sums
namespace CF09P093
open AUXLib

theorem gcb_cons0 (c:Int) (t:List Int) : gcb c (0::t)=gcb (c+1) t := by
  unfold gcb
  simp only [zpref,ite_true,List.drop_succ_cons]
  cases he:t.drop (zpref t) with
  | nil => rfl
  | cons x xs =>
    have hh:(zpref t+1:Int)+c=(zpref t:Int)+(c+1):=by omega
    simp only [Nat.cast_add,Nat.cast_one,hh]

theorem gcb_cons1 (c:Int) (t:List Int) : gcb c (1::t)=decide ((stop_len (1::t):Int)<c) := by
  simp only [gcb,zpref,if_neg (show (1:Int)≠0 by omega),List.drop_zero,Nat.cast_zero,Int.zero_add]

theorem cnt_gcb (d:Nat) (c:Int) : cnt (gcb c) d=1+Ssum (fun l => cntG l (c+((d-l:Nat):Int))) d := by
  induction d generalizing c with
  | zero => rw [cnt_zero]; rfl
  | succ d ih =>
    rw [cnt_succ,cnt_ext _ (gcb (c+1)) d (gcb_cons0 c),
      cnt_ext _ (fun s => decide ((stop_len (1::s):Int)<c)) d (gcb_cons1 c),←cntG_step,ih,ssum_succ]
    have he:Ssum (fun l => cntG l (c+((d+1-l:Nat):Int))) d=
        Ssum (fun l => cntG l (c+1+((d-l:Nat):Int))) d:=by
      apply ssum_ext
      intro l hl1 hld
      have hh:c+((d+1-l:Nat):Int)=c+1+((d-l:Nat):Int):=by omega
      rw [hh]
    simp only [Nat.sub_self,Nat.cast_zero,Int.add_zero]
    rw [he]
    omega

theorem cntG_zero (l:Nat) (c:Int) (hc:c≤0) : cntG l c=0 := by
  unfold cntG cnt
  have he:(all_strings l).filter (fun s => decide (s.getD 0 0=1) && decide ((stop_len s:Int)<c))=[]:=by
    apply List.filter_eq_nil_iff.mpr
    intro s hs
    simp only [decide_eq_false (show ¬((stop_len s:Int)<c) by omega),Bool.and_false,Bool.false_eq_true,not_false_eq_true]
  rw [he]
  rfl

theorem cntG_cntP (l:Nat) (c:Int) (hc:1≤c) : cntG l c=cntP l (c-1).toNat := by
  unfold cntG cnt cntP
  congr 2
  apply List.filter_congr
  intro s hs
  have hh:((stop_len s:Int)<c) ↔ stop_len s≤(c-1).toNat:=by omega
  simp only [hh]

theorem cntP_full (l t:Nat) (hl:1≤l) (ht:l≤t) : cntP l t=(2:Int)^(l-1) := by
  have he:(all_strings l).filter (fun s => decide (s.getD 0 0=1) && decide (stop_len s≤t))=
      (all_strings l).filter (fun s => decide (s.getD 0 0=1)):=by
    apply List.filter_congr
    intro s hs
    obtain ⟨hlen,hbin⟩:=(in_all_strings l s).mp hs
    have hh:=stop_len_le hbin
    rw [decide_eq_true (show stop_len s≤t by omega),Bool.and_true]
  unfold cntP
  rw [he]
  cases l with
  | zero => omega
  | succ n =>
    rw [head1_card]
    simp only [Nat.add_sub_cancel,Nat.cast_pow,Nat.cast_ofNat]

theorem ssum_pow (m:Nat) : Ssum (fun l => (2:Int)^(l-1)) m=(2:Int)^m-1 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [ssum_succ,ih,Nat.add_sub_cancel,pow_succ]; omega

theorem cntW_cnt (d j:Nat) (hj:1≤j) : cntW d j=cnt (gcb (-(j:Int))) d := by
  unfold cntW cnt
  congr 2
  apply List.filter_congr
  intro s hs
  exact criterion j s hj ((in_all_strings d s).mp hs).2
end CF09P093
