import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_fibers
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_shift
namespace CF09P093
open AUXLib

def Ssum (f:Nat → Int) (n:Nat) : Int := ((List.range' 1 n).map f).foldr (·+·) 0
def cnt (p:List Int → Bool) (n:Nat) : Int := ((all_strings n).filter p).length
def cntG (l:Nat) (c:Int) : Int := cnt (fun s => decide (s.getD 0 0=1) && decide ((stop_len s:Int)<c)) l

theorem ssum_succ (f:Nat → Int) (n:Nat) : Ssum f (n+1)=Ssum f n+f (n+1) := by
  unfold Ssum
  rw [←List.range'_append_1 (s:=1) (m:=n) (n:=1),List.map_append]
  change ones_count (((List.range' 1 n).map f)++((List.range' (1+n) 1).map f))=_
  rw [ones_count_app]
  simp only [List.range'_succ,List.range'_zero,List.map_cons,List.map_nil,ones_count,
    List.foldr_cons,List.foldr_nil,Int.add_zero,Nat.add_comm 1 n]

theorem ssum_ext (f g:Nat → Int) (n:Nat) (h:∀l:Nat,1≤l → l≤n → f l=g l) : Ssum f n=Ssum g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ssum_succ,ssum_succ,ih (fun l h1 h2 => h l h1 (by omega)),h (n+1) (by omega) (by omega)]

theorem ssum_plus (f g:Nat → Int) (n:Nat) : Ssum (fun l => f l+g l) n=Ssum f n+Ssum g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ssum_succ,ssum_succ,ssum_succ,ih]; omega

theorem ssum_trunc (f:Nat → Int) (m n:Nat) (hm:m≤n) (h:∀l:Nat,m<l → f l=0) : Ssum f n=Ssum f m := by
  induction n with
  | zero =>
    have he:m=0:=by omega
    subst m
    rfl
  | succ n ih =>
    by_cases he:m=n+1
    · rw [he]
    · rw [ssum_succ,h (n+1) (by omega),Int.add_zero,ih (by omega)]

theorem ssum_zero (n:Nat) : Ssum (fun _ => 0) n=0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ssum_succ,ih,Int.add_zero]

theorem cnt_succ (p:List Int → Bool) (n:Nat) : cnt p (n+1)=cnt (fun s => p (0::s)) n+cnt (fun s => p (1::s)) n := by
  simp only [cnt,all_strings_succ,filter_flat_binary_length,Nat.cast_add]

theorem cnt_zero (p:List Int → Bool) : cnt p 0=if p [] then 1 else 0 := by
  change (([[]].filter p).length:Int)=_
  cases hp:p [] <;> simp only [List.filter_cons,List.filter_nil,hp,Bool.false_eq_true,↓reduceIte,
    List.length_cons,List.length_nil,Nat.cast_add,Nat.cast_zero,Nat.cast_one,Int.zero_add]

theorem cnt_ext (p q:List Int → Bool) (n:Nat) (h:∀s,p s=q s) : cnt p n=cnt q n := by
  unfold cnt
  congr 1
  exact congrArg List.length (List.filter_congr (fun s _ => h s))

theorem cntG_step (d:Nat) (c:Int) : cntG (d+1) c=cnt (fun s => decide ((stop_len (1::s):Int)<c)) d := by
  rw [cntG,cnt_succ]
  simp only [List.getD_cons_zero,decide_eq_false (show (0:Int)≠1 by omega),decide_false,decide_true,Bool.false_and,Bool.true_and]
  change (↑((all_strings d).filter (fun _ => false)).length:Int)+_= _
  simp only [List.filter_false,List.length_nil,Nat.cast_zero,Int.zero_add]

theorem all_strings_card (n:Nat) : (all_strings n).length=2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [all_strings_succ]
    have hpair:∀l:List (List Int),(l.flatMap (fun s => [0::s,1::s])).length=2*l.length:=by
      intro l
      induction l with
      | nil => rfl
      | cons x xs ih => simp only [List.flatMap_cons,List.length_append,List.length_cons,List.length_nil] at *; omega
    rw [hpair,ih,pow_succ]
    omega

theorem head1_card (n:Nat) : ((all_strings (n+1)).filter (fun s => decide (s.getD 0 0=1))).length=2^n := by
  rw [all_strings_succ,filter_flat_binary_length]
  simp only [List.getD_cons_zero,decide_eq_false (show (0:Int)≠1 by omega),decide_false,decide_true,List.filter_false,List.filter_true,
    List.length_nil,Nat.zero_add,all_strings_card]
end CF09P093
