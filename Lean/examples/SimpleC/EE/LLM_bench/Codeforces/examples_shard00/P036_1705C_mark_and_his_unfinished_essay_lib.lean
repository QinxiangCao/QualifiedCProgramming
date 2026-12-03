import SimpleC.SL.LeanPrinterPrelude
import AUXLib.MonotonicList
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_lib
open AUXLib

def CopyPasteStep (current : List Int) (op : Int×Int) : List Int := current++sublist (op.1-1) op.2 current
def CopyPasteStates (s : List Int) (ops : List (Int×Int)) (states : List (List Int)) : Prop :=
  Zlength states=Zlength ops+1 ∧ Znth 0 states []=s ∧ ∀ i,0≤i ∧ i<Zlength ops →
    (1≤(Znth i ops (0,0)).1 ∧ (Znth i ops (0,0)).1≤(Znth i ops (0,0)).2) ∧
    (Znth i ops (0,0)).2≤Zlength (Znth i states []) ∧ Znth (i+1) states []=CopyPasteStep (Znth i states []) (Znth i ops (0,0))
def Pre (s : List Int) (ops : List (Int×Int)) (queries : List Int) : Prop :=
  (1≤Zlength s ∧ Zlength s≤200000) ∧ (1≤Zlength ops ∧ Zlength ops≤40) ∧
  (1≤Zlength queries ∧ Zlength queries≤10000) ∧ Forall (fun c=>97≤c ∧ c≤122) s ∧
  ∃ states,CopyPasteStates s ops states ∧ Forall (fun k=>1≤k ∧ k≤Zlength (Znth (Zlength ops) states [])) queries
def Spec (s : List Int) (ops : List (Int×Int)) (queries out : List Int) : Prop :=
  Forall2 (fun query answer=>answer=Znth (query-1) (ops.foldl CopyPasteStep s) 0) queries out
def StateLengthsPrefix (states : List (List Int)) (upto : Int) (lengths : List Int) : Prop :=
  Zlength lengths=upto ∧ ∀ i,0≤i ∧ i<upto → Znth i lengths 0=Zlength (Znth i states [])
def BacktrackedPosition (states : List (List Int)) (query i k : Int) : Prop :=
  (-1≤i ∧ i<Zlength states-1) ∧ (1≤query ∧ query≤Zlength (Znth (Zlength states-1) states [])) ∧
  (1≤k ∧ k≤Zlength (Znth (i+1) states [])) ∧ Znth (k-1) (Znth (i+1) states []) 0=Znth (query-1) (Znth (Zlength states-1) states []) 0
def AnswerPrefix (s : List Int) (ops : List (Int×Int)) (queries : List Int) (upto : Int) (out : List Int) : Prop :=
  (0≤upto ∧ upto≤Zlength queries) ∧ Zlength out=upto ∧ ∀ i,0≤i ∧ i<upto → Znth i out 0=Znth (Znth i queries 0-1) (ops.foldl CopyPasteStep s) 0
def FinalCharacter (s : List Int) (ops : List (Int×Int)) (query answer : Int) : Prop := answer=Znth (query-1) (ops.foldl CopyPasteStep s) 0

theorem nth_app_left (l1 l2 : List Int) (d j : Int) (hj : 0≤j ∧ j<Zlength l1) : Znth j (l1++l2) d=Znth j l1 d := ListLib.app_Znth1 d l1 l2 j hj
theorem nth_app_last (l : List Int) (d x : Int) : Znth (Zlength l) (l++[x]) d=x := by
  have he : Znth (Zlength l) (l++[x]) d=Znth (Zlength l-Zlength l) [x] d := ListLib.app_Znth2 d l [x] _ (by rfl)
  rw [he,Int.sub_self];rfl

theorem states_prefix_fold (s : List Int) (ops : List (Int×Int)) (states : List (List Int)) (i : Int)
    (hs : CopyPasteStates s ops states) (hi : 0≤i ∧ i≤Zlength ops) :
    Znth i states []=(sublist 0 i ops).foldl CopyPasteStep s := by
  have hnat : ((i.toNat:Nat):Int)=i := by omega
  suffices h : ∀ n : Nat,(n:Int)≤Zlength ops → Znth n states []=(sublist 0 n ops).foldl CopyPasteStep s by
    have he := h i.toNat (by omega);rw [hnat] at he;exact he
  intro n
  induction n with
  | zero => intro hn;exact hs.2.1
  | succ n ih =>
    intro hn
    have hn' : 0≤(n:Int) ∧ (n:Int)<Zlength ops := by omega
    have he := (hs.2.2 n hn').2.2
    have hncast : ((n+1:Nat):Int)=(n:Int)+1 := by omega
    rw [hncast,he,ih (by omega)]
    rw [sublist_split 0 ((n:Int)+1) n ops (by omega) (by omega),sublist_single (0,0) n ops hn',List.foldl_append]
    rfl

theorem states_final_fold (s : List Int) (ops : List (Int×Int)) (states : List (List Int))
    (hs : CopyPasteStates s ops states) : Znth (Zlength ops) states []=ops.foldl CopyPasteStep s := by
  rw [states_prefix_fold s ops states (Zlength ops) hs (by have:=Zlength_nonneg ops;omega),sublist_self ops _ rfl]

theorem states_length_nat (s : List Int) (ops : List (Int×Int)) (states : List (List Int))
    (hs : CopyPasteStates s ops states) (n : Nat) (hn : (n:Int)≤Zlength ops) :
    Zlength (Znth n states [])≤Zlength s*(2:Int)^n := by
  induction n with
  | zero => change Zlength (Znth 0 states [])≤Zlength s*1;rw [hs.2.1];omega
  | succ n ih =>
    have ih := ih (by omega)
    obtain ⟨hl,hr,he⟩ := hs.2.2 n (by omega)
    have hncast : ((n+1:Nat):Int)=(n:Int)+1 := by omega
    rw [hncast,he]
    unfold CopyPasteStep
    rw [Zlength_app]
    have hlen : Zlength (sublist ((Znth n ops (0,0)).1-1) (Znth n ops (0,0)).2 (Znth n states []))=(Znth n ops (0,0)).2-((Znth n ops (0,0)).1-1) := ListLib.Zlength_sublist _ _ _ (by omega) hr
    rw [hlen,pow_succ]
    nlinarith

theorem states_length_pow (s : List Int) (ops : List (Int×Int)) (states : List (List Int)) (i : Int)
    (hs : CopyPasteStates s ops states) (hi : 0≤i ∧ i≤Zlength ops) : Zlength (Znth i states [])≤Zlength s*Z.pow 2 i := by
  cases i with
  | negSucc n => omega
  | ofNat n => exact states_length_nat s ops states hs n hi.2

theorem states_final_bound (s : List Int) (ops : List (Int×Int)) (states : List (List Int))
    (htext : Zlength s≤200000) (hops : Zlength ops≤40) (hs : CopyPasteStates s ops states) :
    Zlength (Znth (Zlength ops) states [])≤219902325555200000 := by
  have hnat : ((ops.length:Nat):Int)=Zlength ops := rfl
  have h := states_length_nat s ops states hs ops.length (by rw [hnat])
  rw [hnat] at h
  have hp : (2:Int)^ops.length≤(2:Int)^40 := pow_le_pow_right₀ (by omega) (by change (ops.length:Int)≤40 at hops;omega)
  have hz := Zlength_nonneg s
  norm_num at hp
  nlinarith

theorem query_bound (s : List Int) (ops : List (Int×Int)) (qs : List Int) (states : List (List Int)) (z : Int)
    (hp : Pre s ops qs) (hs : CopyPasteStates s ops states) (hz : 0≤z ∧ z<Zlength qs) :
    1≤Znth z qs 0 ∧ Znth z qs 0≤Zlength (Znth (Zlength ops) states []) := by
  obtain ⟨old,hold,hq⟩ := hp.2.2.2.2
  have hb := (Forall_Znth _ 0 qs).mp hq z hz
  rw [states_final_fold _ _ _ hold] at hb
  rw [states_final_fold _ _ _ hs]
  exact hb

theorem backtrack_start (s : List Int) (ops : List (Int×Int)) (qs : List Int) (states : List (List Int)) (z : Int)
    (hp : Pre s ops qs) (hs : CopyPasteStates s ops states) (hz : 0≤z ∧ z<Zlength qs) :
    BacktrackedPosition states (Znth z qs 0) (Zlength ops-1) (Znth z qs 0) ∧
    (1≤Znth z qs 0 ∧ Znth z qs 0≤219902325555200000) := by
  have hb := query_bound s ops qs states z hp hs hz
  have hm := states_final_bound s ops states hp.1.2 hp.2.1.2 hs
  have hl := hs.1
  constructor
  · unfold BacktrackedPosition
    rw [hl,show Zlength ops+1-1=Zlength ops by omega,show Zlength ops-1+1=Zlength ops by omega]
    refine ⟨by have:=Zlength_nonneg ops;omega,hb,hb,rfl⟩
  · omega

theorem backtrack_finish (s : List Int) (ops : List (Int×Int)) (states : List (List Int)) (query i k : Int)
    (hs : CopyPasteStates s ops states) (hb : BacktrackedPosition states query i k) (hi : i<0) :
    (1≤k ∧ k≤Zlength s) ∧ FinalCharacter s ops query (Znth (k-1) s 0) := by
  obtain ⟨hi',hq,hk,he⟩ := hb
  have hie : i=-1 := by omega
  rw [hie] at hk he
  change 1≤k ∧ k≤Zlength (Znth 0 states []) at hk
  change Znth (k-1) (Znth 0 states []) 0=Znth (query-1) (Znth (Zlength states-1) states []) 0 at he
  rw [hs.2.1] at hk he
  rw [hs.1,show Zlength ops+1-1=Zlength ops by omega,states_final_fold s ops states hs] at he
  exact ⟨hk,he⟩

theorem backtrack_left (s : List Int) (ops : List (Int×Int)) (states : List (List Int)) (query i k : Int)
    (hs : CopyPasteStates s ops states) (hb : BacktrackedPosition states query i k)
    (hi : 0≤i ∧ i<Zlength ops) (hk : k≤Zlength (Znth i states [])) : BacktrackedPosition states query (i-1) k := by
  obtain ⟨hl,hr,he⟩ := hs.2.2 i hi
  obtain ⟨hi',hq,hkold,hc⟩ := hb
  unfold BacktrackedPosition
  rw [show i-1+1=i by omega]
  refine ⟨by omega,hq,by omega,?_⟩
  rw [he] at hc
  unfold CopyPasteStep at hc
  rw [nth_app_left _ _ 0 (k-1) (by omega)] at hc
  exact hc

theorem backtrack_right (s : List Int) (ops : List (Int×Int)) (states : List (List Int)) (query i k : Int)
    (hs : CopyPasteStates s ops states) (hb : BacktrackedPosition states query i k)
    (hi : 0≤i ∧ i<Zlength ops) (hk : Zlength (Znth i states [])<k) :
    BacktrackedPosition states query (i-1) ((Znth i ops (0,0)).1+k-Zlength (Znth i states [])-1) := by
  obtain ⟨hl,hr,he⟩ := hs.2.2 i hi
  obtain ⟨hi',hq,hkold,hc⟩ := hb
  rw [he] at hkold hc
  unfold CopyPasteStep at hkold hc
  rw [Zlength_app] at hkold
  have hlen : Zlength (sublist ((Znth i ops (0,0)).1-1) (Znth i ops (0,0)).2 (Znth i states []))=(Znth i ops (0,0)).2-((Znth i ops (0,0)).1-1) := ListLib.Zlength_sublist _ _ _ (by omega) hr
  rw [hlen] at hkold
  unfold BacktrackedPosition
  rw [show i-1+1=i by omega]
  refine ⟨by omega,hq,by omega,?_⟩
  have hread : Znth (k-1) (Znth i states []++sublist ((Znth i ops (0,0)).1-1) (Znth i ops (0,0)).2 (Znth i states [])) 0=
      Znth (k-1-Zlength (Znth i states [])) (sublist ((Znth i ops (0,0)).1-1) (Znth i ops (0,0)).2 (Znth i states [])) 0 := ListLib.app_Znth2 _ _ _ _ (by change Zlength (Znth i states [])≤k-1;omega)
  rw [hread,Znth_sublist 0 _ _ _ _ (by omega) (by omega)] at hc
  rw [show k-1-Zlength (Znth i states [])+((Znth i ops (0,0)).1-1)=(Znth i ops (0,0)).1+k-Zlength (Znth i states [])-1-1 by omega] at hc
  exact hc

theorem states_length_upper_pow (s : List Int) (ops : List (Int×Int)) (states : List (List Int)) (i : Int)
    (hs : CopyPasteStates s ops states) (ht : Zlength s≤200000) (hi : 0≤i ∧ i≤Zlength ops) :
    Zlength (Znth i states [])≤200000*Z.pow 2 i := by
  have h := states_length_pow s ops states i hs hi
  have hp : 0≤Z.pow 2 i := by
    cases i with
    | negSucc n => omega
    | ofNat n => exact pow_nonneg (by omega) n
  nlinarith

theorem lengths_prefix_snoc (states : List (List Int)) (i : Int) (before : List Int) (len : Int)
    (hi : 0≤i) (hs : StateLengthsPrefix states i before) (hlen : len=Zlength (Znth i states [])) :
    StateLengthsPrefix states (i+1) (before++[len]) := by
  obtain ⟨hl,he⟩ := hs
  refine ⟨?_,?_⟩
  · rw [Zlength_app,Zlength_cons,Zlength_nil,hl];omega
  · intro j hj
    by_cases hjlt : j<i
    · rw [nth_app_left _ _ _ _ (by omega)];exact he j (by omega)
    · have hji : j=i := by omega
      rw [hji,←hl,nth_app_last,hl]
      exact hlen

theorem answers_prefix_snoc (s : List Int) (ops : List (Int×Int)) (queries : List Int) (z : Int) (out : List Int) (answer : Int)
    (hp : AnswerPrefix s ops queries z out) (hz : 0≤z ∧ z<Zlength queries)
    (ha : FinalCharacter s ops (Znth z queries 0) answer) : AnswerPrefix s ops queries (z+1) (out++[answer]) := by
  obtain ⟨hbound,hlen,hnth⟩ := hp
  refine ⟨by omega,?_,?_⟩
  · rw [Zlength_app,Zlength_cons,Zlength_nil,hlen];omega
  · intro j hj
    by_cases hjlt : j<z
    · rw [nth_app_left _ _ _ _ (by omega)];exact hnth j (by omega)
    · have hji : j=z := by omega
      rw [hji,←hlen,nth_app_last,hlen]
      exact ha

theorem answers_prefix_complete (s : List Int) (ops : List (Int×Int)) (queries out : List Int)
    (hp : AnswerPrefix s ops queries (Zlength queries) out) : Spec s ops queries out := by
  obtain ⟨hb,hlen,hnth⟩ := hp
  apply (Forall2_nth_iff Int Int _ queries out 0 0).mpr
  refine ⟨?_,?_⟩
  · change (out.length:Int)=(queries.length:Int) at hlen
    omega
  · intro n hn
    have h := hnth n (by change 0≤(n:Int) ∧ (n:Int)<(queries.length:Int);omega)
    exact h

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_lib
