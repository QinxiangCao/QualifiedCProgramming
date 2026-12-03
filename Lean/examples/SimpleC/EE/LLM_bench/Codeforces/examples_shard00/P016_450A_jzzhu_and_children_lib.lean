import SimpleC.SL.LeanPrinterPrelude
import AUXLib.MonotonicList
import SumLib.ZRange
set_option maxHeartbeats 1000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P016_450A_jzzhu_and_children_lib
open AUXLib

def OneCandyTurn (m : Int) (before after : List (Int×Int)) : Prop :=
  ∃ child need rest, before=(child,need)::rest ∧ ((need≤m ∧ after=rest) ∨ (need>m ∧ after=rest++[(child,need-m)]))
def CandyQueueTrace (m : Int) (initial : List (Int×Int)) (states : List (List (Int×Int))) : Prop :=
  2≤Zlength states ∧ Znth 0 states []=initial ∧ Znth (Zlength states-1) states []=[] ∧
  ∀ k, 0≤k ∧ k<Zlength states-1 → OneCandyTurn m (Znth k states []) (Znth (k+1) states [])
def Pre (m : Int) (wants : List Int) : Prop :=
  (1≤Zlength wants ∧ Zlength wants≤100) ∧ (1≤m ∧ m≤100) ∧ Forall (fun need => 1≤need ∧ need≤100) wants
def Spec (m : Int) (wants : List Int) (out : Int) : Prop :=
  ∃ states need rest, CandyQueueTrace m ((SumLib.Zrange 1 (Zlength wants+1)).zip wants) states ∧
    Znth (Zlength states-2) states []=(out,need)::rest
def CandyTurns (m need : Int) : Int := Z.div (need+m-1) m
def LastMaxPrefix (m : Int) (wants : List Int) (processed best answer : Int) : Prop :=
  (0≤processed ∧ processed≤Zlength wants) ∧
  ((processed=0 ∧ best=0 ∧ answer=1) ∨
   (0<processed ∧ (1≤answer ∧ answer≤processed) ∧ best=CandyTurns m (Znth (answer-1) wants 0) ∧
    (∀ j, 0≤j ∧ j<processed → CandyTurns m (Znth j wants 0)≤best) ∧
    (∀ j, answer≤j ∧ j<processed → CandyTurns m (Znth j wants 0)<best)))

theorem last_max_update_ge (m : Int) (wants : List Int) (i best answer current : Int)
    (hi : 0≤i ∧ i<Zlength wants) (hp : LastMaxPrefix m wants i best answer)
    (hc : current=CandyTurns m (Znth i wants 0)) (hge : best≤current) :
    LastMaxPrefix m wants (i+1) current (i+1) := by
  refine ⟨by omega,Or.inr ⟨by omega,by omega,?_,?_,?_⟩⟩
  · rw [show i+1-1=i by omega];exact hc
  · intro j hj
    rcases hp.2 with hz|hp
    · have hi0 := hz.1
      have he : j=i := by omega
      rw [he,←hc]
    · by_cases he : j=i
      · subst j;omega
      · have hh := hp.2.2.2.1 j (by omega);omega
  · intro j hj;omega

theorem last_max_update_lt (m : Int) (wants : List Int) (i best answer current : Int)
    (hc0 : 0≤current) (hi : 0≤i ∧ i<Zlength wants) (hp : LastMaxPrefix m wants i best answer)
    (hc : current=CandyTurns m (Znth i wants 0)) (hlt : current<best) :
    LastMaxPrefix m wants (i+1) best answer := by
  rcases hp.2 with hz|hp
  · have hz' := hz.2.1;omega
  · obtain ⟨hip,ha,hb,hm,hl⟩ := hp
    refine ⟨by omega,Or.inr ⟨by omega,by omega,hb,?_,?_⟩⟩
    · intro j hj
      by_cases he : j=i
      · subst j;omega
      · exact hm j (by omega)
    · intro j hj
      by_cases he : j=i
      · subst j;omega
      · exact hl j (by omega)

theorem candy_turns_formula (m need : Int) (hm : 0<m) : CandyTurns m need=(need-1)/m+1 := by
  unfold CandyTurns Z.div
  rw [Int.fdiv_eq_ediv_of_nonneg _ hm.le]
  rw [show need+m-1=1*m+(need-1) by ring,Int.mul_add_ediv_right _ _ (by omega)]
  omega

theorem candy_turns_pos (m need : Int) (hm : 0<m) (hn : 0<need) : 1≤CandyTurns m need := by
  rw [candy_turns_formula m need hm]
  have := Int.ediv_nonneg (show 0≤need-1 by omega) hm.le
  omega

theorem candy_turns_small (m need : Int) (hm : 0<m) (hn : 0<need ∧ need≤m) : CandyTurns m need=1 := by
  rw [candy_turns_formula m need hm,Int.ediv_eq_zero_of_lt (by omega) (by omega),Int.zero_add]

theorem candy_turns_sub (m need : Int) (hm : 0<m) (hn : m<need) : CandyTurns m (need-m)=CandyTurns m need-1 := by
  rw [candy_turns_formula m need hm]
  unfold CandyTurns Z.div
  rw [show need-m+m-1=need-1 by omega,Int.fdiv_eq_ediv_of_nonneg _ hm.le]
  omega

theorem candy_trace_cons (m : Int) (before after : List (Int×Int)) (states : List (List (Int×Int)))
    (answer need : Int) (rest : List (Int×Int)) (ht : OneCandyTurn m before after)
    (hs : CandyQueueTrace m after states) (hlast : Znth (Zlength states-2) states []=(answer,need)::rest) :
    CandyQueueTrace m before (before::states) ∧ Znth (Zlength (before::states)-2) (before::states) []=(answer,need)::rest := by
  obtain ⟨hlen,hfirst,hend,hsteps⟩ := hs
  have hl : Zlength (before::states)=Zlength states+1 := by rw [Zlength_cons]
  constructor
  · refine ⟨by omega,rfl,?_,?_⟩
    · rw [hl,Znth_cons [] _ _ _ (by omega),show Zlength states+1-1-1=Zlength states-1 by omega];exact hend
    · intro k hk
      by_cases he : k=0
      · subst k;change OneCandyTurn m before (Znth 0 states []);rw [hfirst];exact ht
      · rw [Znth_cons [] k before states (by omega),Znth_cons [] (k+1) before states (by omega),show k+1-1=k by omega]
        have hh := hsteps (k-1) (by omega)
        rw [show k-1+1=k by omega] at hh
        exact hh
  · rw [hl,Znth_cons [] _ _ _ (by omega),show Zlength states+1-2-1=Zlength states-2 by omega];exact hlast

def candy_measure (q : List (Int×Int)) : Nat := (q.map (fun p => p.2.toNat)).foldr (·+·) 0

theorem candy_measure_append (xs ys : List (Int×Int)) : candy_measure (xs++ys)=candy_measure xs+candy_measure ys := by
  induction xs with
  | nil => change candy_measure ys=0+candy_measure ys;omega
  | cons x xs ih => change x.2.toNat+candy_measure (xs++ys)=x.2.toNat+candy_measure xs+candy_measure ys;rw [ih];omega

theorem candy_measure_tail_lt (child need : Int) (tail : List (Int×Int)) (hn : 0<need) : candy_measure tail<candy_measure ((child,need)::tail) := by
  change candy_measure tail<need.toNat+candy_measure tail
  omega

theorem candy_measure_rotate_lt (m child need : Int) (tail : List (Int×Int)) (hm : 0<m) (hn : m<need) :
    candy_measure (tail++[(child,need-m)])<candy_measure ((child,need)::tail) := by
  rw [candy_measure_append]
  change candy_measure tail+((need-m).toNat+0)<need.toNat+candy_measure tail
  omega

theorem candy_trace_from_last_max (m : Int) (q : List (Int×Int)) (answer best : Int)
    (hm : 0<m) (hp : ∀ p, p∈q → 0<p.2)
    (hmax : ∃ pref chosen suffix, q=pref++(answer,chosen)::suffix ∧ CandyTurns m chosen=best ∧
      (∀ p, p∈pref → CandyTurns m p.2≤best) ∧ (∀ p, p∈suffix → CandyTurns m p.2<best)) :
    ∃ states need rest, CandyQueueTrace m q states ∧ Znth (Zlength states-2) states []=(answer,need)::rest := by
  have hstrong : ∀ fuel : Nat, ∀ q answer best,
      candy_measure q≤fuel → (∀ p, p∈q → 0<p.2) →
      (∃ pref chosen suffix, q=pref++(answer,chosen)::suffix ∧ CandyTurns m chosen=best ∧
       (∀ p, p∈pref → CandyTurns m p.2≤best) ∧ (∀ p, p∈suffix → CandyTurns m p.2<best)) →
      ∃ states need rest, CandyQueueTrace m q states ∧ Znth (Zlength states-2) states []=(answer,need)::rest := by
    intro fuel
    induction fuel using Nat.strong_induction_on with
    | h fuel ih =>
      intro q answer best hsize hpos hmax
      obtain ⟨pref,chosen,suffix,rfl,hchosen,hpref,hsuffix⟩ := hmax
      cases pref with
      | nil =>
        have hcpos : 0<chosen := hpos (answer,chosen) List.mem_cons_self
        have hspos : ∀ p, p∈suffix → 0<p.2 := fun p hp => hpos p (List.mem_cons_of_mem _ hp)
        by_cases hsmall : chosen≤m
        · have hbest : best=1 := hchosen.symm.trans (candy_turns_small m chosen hm ⟨hcpos,hsmall⟩)
          have hs_empty : suffix=[] := by
            cases suffix with
            | nil => rfl
            | cons x xs =>
              have hb := hsuffix x List.mem_cons_self
              have hpositive := candy_turns_pos m x.2 hm (hspos x List.mem_cons_self)
              omega
          subst suffix
          refine ⟨[[(answer,chosen)],[]],chosen,[],?_,rfl⟩
          refine ⟨by change (2:Int)≤2;omega,rfl,rfl,?_⟩
          intro k hk
          change 0≤k ∧ k<1 at hk
          have he : k=0 := by omega
          subst k
          exact ⟨answer,chosen,[],rfl,Or.inl ⟨hsmall,rfl⟩⟩
        · let after := suffix++[(answer,chosen-m)]
          have hlt : candy_measure after<fuel := by
            exact Nat.lt_of_lt_of_le (candy_measure_rotate_lt m answer chosen suffix hm (by omega)) hsize
          have hafter : ∀ p, p∈after → 0<p.2 := by
            intro p hp
            rcases List.mem_append.mp hp with hp|hp
            · exact hspos p hp
            · have he : p=(answer,chosen-m) := List.mem_singleton.mp hp
              subst p;dsimp only;omega
          have hmax' : ∃ pref chosen' suffix', after=pref++(answer,chosen')::suffix' ∧ CandyTurns m chosen'=best-1 ∧
              (∀ p, p∈pref → CandyTurns m p.2≤best-1) ∧ (∀ p, p∈suffix' → CandyTurns m p.2<best-1) := by
            refine ⟨suffix,chosen-m,[],rfl,?_,?_,?_⟩
            · rw [candy_turns_sub m chosen hm (by omega),hchosen]
            · intro p hp;have hh := hsuffix p hp;omega
            · intro p hp;cases hp
          obtain ⟨states,need,rest,htrace,hlast⟩ := ih (candy_measure after) hlt after answer (best-1) (Nat.le_refl _) hafter hmax'
          refine ⟨((answer,chosen)::suffix)::states,need,rest,?_⟩
          exact candy_trace_cons m _ after states answer need rest ⟨answer,chosen,suffix,rfl,Or.inr ⟨by omega,rfl⟩⟩ htrace hlast
      | cons head pref =>
        rcases head with ⟨child,need⟩
        let tail := pref++(answer,chosen)::suffix
        have hn : 0<need := hpos (child,need) List.mem_cons_self
        have htpos : ∀ p, p∈tail → 0<p.2 := fun p hp => hpos p (List.mem_cons_of_mem _ hp)
        have hturn := hpref (child,need) List.mem_cons_self
        have hpreft : ∀ p, p∈pref → CandyTurns m p.2≤best := fun p hp => hpref p (List.mem_cons_of_mem _ hp)
        by_cases hsmall : need≤m
        · have hlt : candy_measure tail<fuel := Nat.lt_of_lt_of_le (candy_measure_tail_lt child need tail hn) hsize
          obtain ⟨states,finalneed,rest,htrace,hlast⟩ := ih (candy_measure tail) hlt tail answer best (Nat.le_refl _) htpos ⟨pref,chosen,suffix,rfl,hchosen,hpreft,hsuffix⟩
          refine ⟨((child,need)::tail)::states,finalneed,rest,?_⟩
          exact candy_trace_cons m _ tail states answer finalneed rest ⟨child,need,tail,rfl,Or.inl ⟨hsmall,rfl⟩⟩ htrace hlast
        · let after := tail++[(child,need-m)]
          have hlt : candy_measure after<fuel := Nat.lt_of_lt_of_le (candy_measure_rotate_lt m child need tail hm (by omega)) hsize
          have hafter : ∀ p, p∈after → 0<p.2 := by
            intro p hp
            rcases List.mem_append.mp hp with hp|hp
            · exact htpos p hp
            · have he : p=(child,need-m) := List.mem_singleton.mp hp
              subst p;dsimp only;omega
          have hlastturn : CandyTurns m (need-m)<best := by
            rw [candy_turns_sub m need hm (by omega)]
            change CandyTurns m need≤best at hturn
            omega
          have hmax' : ∃ pref' chosen' suffix', after=pref'++(answer,chosen')::suffix' ∧ CandyTurns m chosen'=best ∧
              (∀ p, p∈pref' → CandyTurns m p.2≤best) ∧ (∀ p, p∈suffix' → CandyTurns m p.2<best) := by
            refine ⟨pref,chosen,suffix++[(child,need-m)],?_,hchosen,hpreft,?_⟩
            · dsimp only [after,tail];rw [List.append_assoc];rfl
            · intro p hp
              rcases List.mem_append.mp hp with hp|hp
              · exact hsuffix p hp
              · have he : p=(child,need-m) := List.mem_singleton.mp hp
                subst p;exact hlastturn
          obtain ⟨states,finalneed,rest,htrace,hlast⟩ := ih (candy_measure after) hlt after answer best (Nat.le_refl _) hafter hmax'
          refine ⟨((child,need)::tail)::states,finalneed,rest,?_⟩
          exact candy_trace_cons m _ after states answer finalneed rest ⟨child,need,tail,rfl,Or.inr ⟨by omega,rfl⟩⟩ htrace hlast
  exact hstrong (candy_measure q) q answer best (Nat.le_refl _) hp hmax

theorem range_length (low : Int) (n : Nat) : Zlength (SumLib.Zrange_aux low n)=n := by
  induction n generalizing low with
  | zero => rfl
  | succ n ih => simp only [SumLib.Zrange_aux,Zlength_cons,ih,Int.natCast_add,Int.natCast_one]
theorem range_nth (n : Nat) (low i : Int) (hi : 0≤i ∧ i<n) : Znth i (SumLib.Zrange_aux low n) 0=low+i := by
  induction n generalizing low i with
  | zero => omega
  | succ n ih =>
    rw [SumLib.Zrange_aux]
    by_cases hz : i=0
    · subst i;rw [Znth0_cons,Int.add_zero]
    · rw [Znth_cons 0 i low (SumLib.Zrange_aux (low+1) n) (by omega),ih (low+1) (i-1) (by omega)]
      omega

def initial_queue (wants : List Int) : List (Int×Int) := (SumLib.Zrange 1 (Zlength wants+1)).zip wants

theorem initial_queue_length (wants : List Int) : Zlength (initial_queue wants)=Zlength wants := by
  have hr : Zlength (SumLib.Zrange 1 (Zlength wants+1))=Zlength wants := by
    unfold SumLib.Zrange
    rw [range_length]
    have := Zlength_nonneg wants
    omega
  have he : Zlength (initial_queue wants)=min (Zlength (SumLib.Zrange 1 (Zlength wants+1))) (Zlength wants) := ListLib.Zlength_combine _ _
  rw [he,hr,Int.min_self]

theorem initial_queue_nth (wants : List Int) (j : Int) (hj : 0≤j ∧ j<Zlength wants) :
    Znth j (initial_queue wants) (0,0)=(j+1,Znth j wants 0) := by
  have hr : Zlength (SumLib.Zrange 1 (Zlength wants+1))=Zlength wants := by
    unfold SumLib.Zrange;rw [range_length];omega
  have he : Znth j (initial_queue wants) (0,0)=(Znth j (SumLib.Zrange 1 (Zlength wants+1)) 0,Znth j wants 0) :=
    ListLib.Znth_combine j _ _ 0 0 (by change 0≤j ∧ j<Zlength (SumLib.Zrange 1 (Zlength wants+1));omega) hj
  rw [he]
  unfold SumLib.Zrange
  rw [range_nth _ 1 j (by omega),Int.add_comm 1 j]

theorem candy_last_argmax_spec (m : Int) (wants : List Int) (best answer : Int)
    (hm : 0<m) (hlen : 0<Zlength wants)
    (hpositive : ∀ j, 0≤j ∧ j<Zlength wants → 0<Znth j wants 0)
    (hmax : LastMaxPrefix m wants (Zlength wants) best answer) : Spec m wants answer := by
  have hmax' : (1≤answer ∧ answer≤Zlength wants) ∧ best=CandyTurns m (Znth (answer-1) wants 0) ∧
      (∀ j, 0≤j ∧ j<Zlength wants → CandyTurns m (Znth j wants 0)≤best) ∧
      (∀ j, answer≤j ∧ j<Zlength wants → CandyTurns m (Znth j wants 0)<best) := by
    rcases hmax.2 with hz|hp
    · have := hz.1;omega
    · exact hp.2
  obtain ⟨ha,hbest,hall,hlater⟩ := hmax'
  let queue := initial_queue wants
  have hqlen : Zlength queue=Zlength wants := initial_queue_length wants
  have hqpositive : Forall (fun p : Int×Int => 0<p.2) queue := by
    apply (Forall_Znth _ (0,0) queue).mpr
    intro j hj
    change 0<(Znth j (initial_queue wants) (0,0)).2
    rw [initial_queue_nth wants j (by omega)]
    exact hpositive j (by omega)
  apply candy_trace_from_last_max m queue answer best hm (Forall.iff_forall_mem.mp hqpositive)
  let pref := sublist 0 (answer-1) queue
  let suffix := sublist answer (Zlength queue) queue
  have hsplit : queue=pref++(answer,Znth (answer-1) wants 0)::suffix := by
    calc
      queue=sublist 0 (Zlength queue) queue := (sublist_self queue _ rfl).symm
      _ = sublist 0 (answer-1) queue++sublist (answer-1) (Zlength queue) queue := sublist_split _ _ _ _ (by omega) (by omega)
      _ = pref++(answer,Znth (answer-1) wants 0)::suffix := by
        rw [sublist_split (answer-1) (Zlength queue) answer queue (by omega) (by omega)]
        have hsingle : sublist (answer-1) answer queue=[Znth (answer-1) queue (0,0)] := by
          have h := sublist_single (0,0) (answer-1) queue (by omega)
          rw [show answer-1+1=answer by omega] at h
          exact h
        rw [hsingle]
        change pref++([Znth (answer-1) (initial_queue wants) (0,0)]++suffix)=_
        rw [initial_queue_nth wants (answer-1) (by omega),show answer-1+1=answer by omega]
        rfl
  have hpreflen : Zlength pref=answer-1 := ListLib.Zlength_sublist0 _ _ (by change 0≤answer-1 ∧ answer-1≤Zlength queue;omega)
  have hsuffixlen : Zlength suffix=Zlength queue-answer := ListLib.Zlength_sublist _ _ _ (by change 0≤answer ∧ answer≤Zlength queue;omega) (by rfl)
  have hpref : Forall (fun p : Int×Int => CandyTurns m p.2≤best) pref := by
    apply (Forall_Znth _ (0,0) pref).mpr
    intro j hj
    have he : Znth j pref (0,0)=Znth j queue (0,0) := ListLib.Znth_sublist0 (0,0) j (answer-1) queue (by omega)
    rw [he]
    change CandyTurns m (Znth j (initial_queue wants) (0,0)).2≤best
    rw [initial_queue_nth wants j (by omega)]
    exact hall j (by omega)
  have hsuffix : Forall (fun p : Int×Int => CandyTurns m p.2<best) suffix := by
    apply (Forall_Znth _ (0,0) suffix).mpr
    intro j hj
    have he : Znth j suffix (0,0)=Znth (j+answer) queue (0,0) := Znth_sublist (0,0) answer j (Zlength queue) queue (by omega) (by omega)
    rw [he]
    change CandyTurns m (Znth (j+answer) (initial_queue wants) (0,0)).2<best
    rw [initial_queue_nth wants (j+answer) (by omega)]
    exact hlater (j+answer) (by omega)
  exact ⟨pref,Znth (answer-1) wants 0,suffix,hsplit,hbest.symm,Forall.iff_forall_mem.mp hpref,Forall.iff_forall_mem.mp hsuffix⟩

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P016_450A_jzzhu_and_children_lib
