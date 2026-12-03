import SimpleC.SL.LeanPrinterPrelude
import SumLib.ZRange
import Mathlib.Tactic.IntervalCases
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P046_1082C_multi_subject_competition_lib
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_lib
open AUXLib
open scoped BigOperators
noncomputable local instance (P:Prop) : Decidable P:=Classical.propDecidable P
namespace Wood
export SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P044_545C_woodcutters_lib (slice_read slice_length slice_snoc append_read append_last)
end Wood
namespace Basket
export SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P013_1725B_basketball_together_lib (IndexIso permutation_iso interval_sum_lower)
end Basket
namespace Fishing
export SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_lib (range_finset_sum)
end Fishing

def LetterCount (letter:Int) (word:List Int) : Int:=Zlength (word.filter (fun x=>letter==x))
def TotalLength (words:List (List Int)) : Int:=sum (words.map Zlength)
def WordScore (letter:Int) (word:List Int) : Int:=2*LetterCount letter word-Zlength word
def ScoreBlock (words:List (List Int)) (letter:Int) : List Int:=words.map (WordScore letter)
noncomputable def Selected (words:List (List Int)) (chosen:Int→Prop) : Finset Int:=(Finset.Ico 0 (Zlength words)).filter chosen
noncomputable def InterestingForLetter (words:List (List Int)) (letter:Int) (chosen:Int→Prop) : Prop:=
  (∀i,chosen i→ 0≤i ∧ i<Zlength words) ∧
  2*(∑i∈Selected words chosen,LetterCount letter (Znth i words [])) > ∑i∈Selected words chosen,Zlength (Znth i words [])
noncomputable def InterestingWordSelection (words:List (List Int)) (chosen:Int→Prop) : Prop:=
  (∀i,chosen i→ 0≤i ∧ i<Zlength words) ∧
  ∃letter,97≤letter ∧ letter≤101 ∧
    2*(∑i∈Selected words chosen,LetterCount letter (Znth i words [])) > ∑i∈Selected words chosen,Zlength (Znth i words [])
def Pre (words:List (List Int)) : Prop := (1≤Zlength words ∧ Zlength words≤200000) ∧
  Forall (fun w=>0<Zlength w ∧ Forall (fun c=>97≤c ∧ c≤101) w) words
noncomputable def Spec (words:List (List Int)) (out:Int) : Prop :=
  (out=0 ∧ ∀chosen,¬InterestingWordSelection words chosen) ∨
  ((∃chosen,InterestingWordSelection words chosen ∧ ((Selected words chosen).card:Int)=out) ∧
    ∀chosen,InterestingWordSelection words chosen→ ((Selected words chosen).card:Int)≤out)
noncomputable def LetterBest (words:List (List Int)) (letter best:Int) : Prop :=
  (best=0 ∧ ∀chosen,¬InterestingForLetter words letter chosen) ∨
  ((∃chosen,InterestingForLetter words letter chosen ∧ ((Selected words chosen).card:Int)=best) ∧
    ∀chosen,InterestingForLetter words letter chosen→ ((Selected words chosen).card:Int)≤best)
def CountPrefixState (word:List Int) (scanned:Int) (counts:List Int) : Prop :=
  Zlength counts=5 ∧ (0≤scanned ∧ scanned≤Zlength word) ∧
  ∀d,0≤d ∧ d<5→ Znth d counts 0=LetterCount (97+d) (sublist 0 scanned word)
def ScoreBuildState (words:List (List Int)) (done:Int) (mem:List (Option Int)) : Prop :=
  Zlength mem=5*Zlength words ∧ ∀d k,0≤d ∧ d<5→0≤k ∧ k<Zlength words→
    (k<done→ Znth (d*Zlength words+k) mem none=some (WordScore (97+d) (Znth k words []))) ∧
    (done≤k→ Znth (d*Zlength words+k) mem none=none)
def ScoreRowState (words:List (List Int)) (row letters:Int) (mem:List (Option Int)) : Prop :=
  Zlength mem=5*Zlength words ∧ ∀d k,0≤d ∧ d<5→0≤k ∧ k<Zlength words→
    (k<row→ Znth (d*Zlength words+k) mem none=some (WordScore (97+d) (Znth k words []))) ∧
    (k=row ∧ d<letters→ Znth (d*Zlength words+k) mem none=some (WordScore (97+d) (Znth k words []))) ∧
    (row<k ∨ (k=row ∧ letters≤d)→ Znth (d*Zlength words+k) mem none=none)
def ScoreTable (words:List (List Int)) (scores:List Int) : Prop :=
  Zlength scores=5*Zlength words ∧ ∀d,0≤d ∧ d<5→
    sublist (d*Zlength words) ((d+1)*Zlength words) scores=ScoreBlock words (97+d)
def PreparedScoreTable (words:List (List Int)) (processed:Int) (scores:List Int) : Prop :=
  Zlength scores=5*Zlength words ∧ ∀d,0≤d ∧ d<5→
    let block:=sublist (d*Zlength words) ((d+1)*Zlength words) scores
    (d<processed→ (ScoreBlock words (97+d)).Perm block ∧ decreasing block) ∧
    (processed≤d→ block=ScoreBlock words (97+d))
def PositivePrefixState (block:List Int) (take acc:Int) : Prop :=
  (0≤take ∧ take≤Zlength block) ∧ acc=sum (sublist 0 take block) ∧
  ∀k,0≤k ∧ k<take→ 0<sum (sublist 0 (k+1) block)
noncomputable def AnswerState (words:List (List Int)) (processed answer:Int) : Prop :=
  (0≤processed ∧ processed≤5) ∧ (0≤answer ∧ answer≤Zlength words) ∧
  (∀d,0≤d ∧ d<processed→ ∃best,LetterBest words (97+d) best ∧ best≤answer) ∧
  (answer=0 ∨ ∃d,(0≤d ∧ d<processed) ∧ LetterBest words (97+d) answer)

theorem count_bounds (letter:Int) (word:List Int) : 0≤LetterCount letter word ∧ LetterCount letter word≤Zlength word := by
  have hh:=List.length_filter_le (fun x=>letter==x) word
  change 0≤((word.filter (fun x=>letter==x)).length:Int) ∧ ((word.filter (fun x=>letter==x)).length:Int)≤(word.length:Int)
  omega

theorem total_length_nonneg (words:List (List Int)) : 0≤TotalLength words := by
  induction words with
  | nil => exact le_refl _
  | cons w ws ih =>
    change 0≤Zlength w+TotalLength ws
    have hh:=Zlength_nonneg w
    omega

theorem total_length_row (words:List (List Int)) (i:Int) (hi:0≤i ∧ i<Zlength words) : Zlength (Znth i words [])≤TotalLength words := by
  induction words generalizing i with
  | nil => change 0≤i ∧ i<0 at hi;omega
  | cons w ws ih =>
    change Zlength (Znth i (w::ws) [])≤Zlength w+TotalLength ws
    by_cases hz:i=0
    · subst i;rw[Znth0_cons];have hh:=total_length_nonneg ws;omega
    · rw[Znth_cons [] i w ws (by omega)]
      have hh:=ih (i-1) (by rw[Zlength_cons] at hi;omega)
      have hn:=Zlength_nonneg w
      omega

theorem score_bounds (letter:Int) (word:List Int) : -Zlength word≤WordScore letter word ∧ WordScore letter word≤Zlength word := by
  have hh:=count_bounds letter word
  unfold WordScore
  omega

theorem count_append (letter:Int) (p q:List Int) : LetterCount letter (p++q)=LetterCount letter p+LetterCount letter q := by
  unfold LetterCount
  rw[List.filter_append,Zlength_app]

theorem count_single (letter x:Int) : LetterCount letter [x]=if letter=x then 1 else 0 := by
  unfold LetterCount
  by_cases he:letter=x
  · subst x
    simp only[BEq.rfl,List.filter_cons_of_pos,List.filter_nil,Zlength_cons,Zlength_nil,Int.zero_add,ite_true]
  · have hb:(letter==x)=false:=beq_eq_false_iff_ne.mpr he
    rw[List.filter_cons_of_neg (by rw[hb];decide),List.filter_nil,if_neg he]
    rfl

theorem count_initial (word:List Int) : CountPrefixState word 0 [0,0,0,0,0] := by
  refine ⟨rfl,⟨le_refl _,Zlength_nonneg word⟩,?_⟩
  intro d hd
  have hz:sublist 0 0 word=[]:=by unfold sublist; rfl
  rw[hz]
  obtain ⟨hd0,hd5⟩:=hd
  interval_cases d <;> rfl

theorem count_step (word:List Int) (scanned:Int) (counts:List Int) (hs:0≤scanned ∧ scanned<Zlength word)
    (hc:CountPrefixState word scanned counts) (hchar:97≤Znth scanned word 0 ∧ Znth scanned word 0≤101) :
    CountPrefixState word (scanned+1) (replace_Znth (Znth scanned word 0-97) (Znth (Znth scanned word 0-97) counts 0+1) counts) := by
  rcases hc with ⟨hlen,hscan,hvalues⟩
  have hd:0≤Znth scanned word 0-97 ∧ Znth scanned word 0-97<Zlength counts:=by omega
  refine ⟨by rw[Zlength_replace_Znth];exact hlen,⟨by omega,by omega⟩,?_⟩
  intro d hd'
  rw[Wood.slice_snoc word 0 scanned hs,count_append,count_single]
  by_cases he:d=Znth scanned word 0-97
  · subst d
    rw[Znth_replace_Znth_Same 0 counts _ _ hd,hvalues _ (by omega),if_pos (by omega)]
  · rw[Znth_replace_Znth_Diff 0 counts _ d _ hd (by omega) (by omega),hvalues d hd',if_neg (by omega),Int.add_zero]

theorem selected_bounds (words:List (List Int)) (chosen:Int→Prop) (i:Int) (hi:i∈Selected words chosen) : 0≤i ∧ i<Zlength words :=
  Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1

theorem selected_self (words:List (List Int)) (s:Finset Int) (hb:∀i,i∈s→0≤i ∧ i<Zlength words) : Selected words (fun i=>i∈s)=s := by
  ext i
  simp only[Selected,Finset.mem_filter,Finset.mem_Ico]
  exact ⟨fun h=>h.2,fun h=>⟨hb i h,h⟩⟩

theorem score_length (words:List (List Int)) (letter:Int) : Zlength (ScoreBlock words letter)=Zlength words := by
  change ((words.map _).length:Int)=(words.length:Int)
  rw[List.length_map]

theorem score_read (words:List (List Int)) (letter i:Int) (hi:0≤i ∧ i<Zlength words) :
    Znth i (ScoreBlock words letter) 0=WordScore letter (Znth i words []) := by
  exact ListLib.Znth_map _ _ i [] 0 hi

theorem interesting_score (words:List (List Int)) (letter:Int) (chosen:Int→Prop) :
    InterestingForLetter words letter chosen ↔ (∀i,chosen i→0≤i ∧ i<Zlength words) ∧
      0<∑i∈Selected words chosen,Znth i (ScoreBlock words letter) 0 := by
  have he:(∑i∈Selected words chosen,Znth i (ScoreBlock words letter) 0)=
    2*(∑i∈Selected words chosen,LetterCount letter (Znth i words []))-(∑i∈Selected words chosen,Zlength (Znth i words [])) := by
    calc
      _=∑i∈Selected words chosen,(2*LetterCount letter (Znth i words [])-Zlength (Znth i words [])):=by
        apply Finset.sum_congr rfl
        intro i hi
        exact score_read words letter i (selected_bounds words chosen i hi)
      _=_:=by rw[Finset.sum_sub_distrib,Finset.mul_sum]
  rw[he]
  unfold InterestingForLetter
  constructor <;> intro h <;> exact ⟨h.1,by omega⟩

theorem selection_transport (p q:List Int) (hp:p.Perm q) (s:Finset Int) (hs:∀i,i∈s→0≤i ∧ i<Zlength p) :
    ∃t:Finset Int,(∀i,i∈t→0≤i ∧ i<Zlength q) ∧ t.card=s.card ∧
      (∑i∈t,Znth i q 0)=∑i∈s,Znth i p 0 := by
  obtain ⟨f,g,hlen,hf,hg⟩:=Basket.permutation_iso p q hp
  have hinj:Set.InjOn f (s:Set Int) := by
    intro i hi j hj he
    have h1:=(hf i (hs i hi)).2.1
    have h2:=(hf j (hs j hj)).2.1
    rw[he] at h1
    exact h1.symm.trans h2
  refine ⟨s.image f,?_,Finset.card_image_iff.mpr hinj,?_⟩
  · intro j hj
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hj
    exact (hf i (hs i hi)).1
  · rw[Finset.sum_image hinj]
    apply Finset.sum_congr rfl
    intro i hi
    exact (hf i (hs i hi)).2.2

theorem prefix_sum (p:List Int) (k:Int) (hk:0≤k ∧ k≤Zlength p) :
    sum (sublist 0 k p)=∑i∈Finset.Ico 0 k,Znth i p 0 := by
  rw[SumLib.list_sum_sublist_as_Z_range_sum p 0 k (by omega) (by omega),Fishing.range_finset_sum]

theorem subset_card_bound (p:List Int) (s:Finset Int) (hs:∀i,i∈s→0≤i ∧ i<Zlength p) : (s.card:Int)≤Zlength p := by
  have hh:=Finset.card_le_card (show s⊆Finset.Ico 0 (Zlength p) from fun i hi=>Finset.mem_Ico.mpr (hs i hi))
  rw[Int.card_Ico] at hh
  have hn:=Zlength_nonneg p
  omega

theorem sorted_topk (p:List Int) (hd:decreasing p) (s:Finset Int) (hs:∀i,i∈s→0≤i ∧ i<Zlength p) :
    (∑i∈s,Znth i p 0)≤sum (sublist 0 (s.card:Int) p) := by
  have hmono:mono_noninc p:=(mono_noninc_iff_decreasing p).mpr hd
  have hh:=Basket.interval_sum_lower s (fun i=> -Znth i p 0) 0 (Zlength p) hs (by
    intro i j hi hij hj
    by_cases he:i=j
    · rw[he]
    · have hh:=hmono i j (by omega) (by omega) (by omega)
      dsimp only
      omega)
  rw[Int.zero_add,Finset.sum_neg_distrib,Finset.sum_neg_distrib] at hh
  rw[prefix_sum p s.card ⟨by omega,subset_card_bound p s hs⟩]
  omega

theorem prefix_step (p:List Int) (k:Int) (hk:0≤k ∧ k<Zlength p) :
    sum (sublist 0 (k+1) p)=sum (sublist 0 k p)+Znth k p 0 := by
  rw[Wood.slice_snoc p 0 k hk]
  rw[sum_app]
  change _+(_+0)=_+_
  omega

theorem nonpositive_tail (p:List Int) (k j:Int) (hd:decreasing p) (hk:0≤k ∧ k<Zlength p)
    (hj:k+1≤j ∧ j≤Zlength p) (hstop:sum (sublist 0 (k+1) p)≤0) : sum (sublist 0 j p)≤0 := by
  have hmono:mono_noninc p:=(mono_noninc_iff_decreasing p).mpr hd
  have hvalue:Znth k p 0≤0 := by
    have hh:=SumLib.sum_Z_range_lower_bound 0 (k+1) (fun i=>Znth i p 0) (Znth k p 0) (by omega) (by
      intro i hi
      by_cases he:i=k
      · rw[he]
      · exact hmono i k (by omega) (by omega) (by omega))
    rw[←SumLib.list_sum_sublist_as_Z_range_sum p 0 (k+1) (by omega) (by omega)] at hh
    nlinarith[hh]
  have htail:=SumLib.sum_Z_range_upper_bound (k+1) j (fun i=>Znth i p 0) 0 hj.1 (by
    intro i hi
    have hh:=hmono k i (by omega) (by omega) (by omega)
    dsimp only
    omega)
  rw[SumLib.list_sum_sublist_as_Z_range_sum p 0 j (by omega) (by omega),SumLib.sum_Z_range_split 0 (k+1) j _ (by omega)]
  rw[SumLib.list_sum_sublist_as_Z_range_sum p 0 (k+1) (by omega) (by omega)] at hstop
  omega

theorem positive_subset_bound (p:List Int) (k acc:Int) (hd:decreasing p) (hp:PositivePrefixState p k acc)
    (hend:k=Zlength p ∨ (k<Zlength p ∧ acc+Znth k p 0≤0))
    (s:Finset Int) (hs:∀i,i∈s→0≤i ∧ i<Zlength p) (hpos:0<∑i∈s,Znth i p 0) : (s.card:Int)≤k := by
  have hb:=subset_card_bound p s hs
  rcases hend with he|⟨hk,hstop⟩
  · omega
  · by_contra hnot
    have htop:=sorted_topk p hd s hs
    have he:sum (sublist 0 (k+1) p)≤0 := by
      rw[prefix_step p k ⟨hp.1.1,hk⟩,←hp.2.1]
      exact hstop
    have hh:=nonpositive_tail p k s.card hd ⟨hp.1.1,hk⟩ (by omega) he
    omega

theorem letter_best (words:List (List Int)) (letter:Int) (block:List Int) (k acc:Int)
    (hperm:(ScoreBlock words letter).Perm block) (hd:decreasing block) (hp:PositivePrefixState block k acc)
    (hend:k=Zlength block ∨ (k<Zlength block ∧ acc+Znth k block 0≤0)) : LetterBest words letter k := by
  have hk:=hp.1
  have hlen:Zlength block=Zlength words := by
    have hh:=hperm.length_eq
    have he:=score_length words letter
    change ((ScoreBlock words letter).length:Int)=Zlength words at he
    change (block.length:Int)=Zlength words
    rw[←hh]
    exact he
  have upper:∀chosen,InterestingForLetter words letter chosen→ ((Selected words chosen).card:Int)≤k := by
    intro chosen hi
    have hh:=(interesting_score words letter chosen).mp hi
    obtain ⟨t,ht,hcard,hsum⟩:=selection_transport (ScoreBlock words letter) block hperm (Selected words chosen) (by
      intro i hi
      rw[score_length]
      exact selected_bounds words chosen i hi)
    have hle:=positive_subset_bound block k acc hd hp hend t ht (by rw[hsum];exact hh.2)
    rw[hcard] at hle
    exact hle
  by_cases hz:k=0
  · left
    refine ⟨hz,?_⟩
    intro chosen hi
    have hh:=upper chosen hi
    have he:(Selected words chosen).card=0:=by omega
    have hs:=Finset.card_eq_zero.mp he
    have hpos:=((interesting_score words letter chosen).mp hi).2
    rw[hs,Finset.sum_empty] at hpos
    omega
  · right
    refine ⟨?_,upper⟩
    let t:Finset Int:=Finset.Ico 0 k
    have ht:∀i,i∈t→0≤i ∧ i<Zlength block := by
      intro i hi
      have hh:=Finset.mem_Ico.mp hi
      omega
    obtain ⟨s,hs,hcard,hsum⟩:=selection_transport block (ScoreBlock words letter) hperm.symm t ht
    have hs':∀i,i∈s→0≤i ∧ i<Zlength words := by
      intro i hi
      have hh:=hs i hi
      rw[score_length] at hh
      exact hh
    refine ⟨fun i=>i∈s,?_,?_⟩
    · apply (interesting_score words letter (fun i=>i∈s)).mpr
      refine ⟨hs',?_⟩
      rw[selected_self words s hs',hsum,←prefix_sum block k hp.1]
      have hh:=hp.2.2 (k-1) (by omega)
      rw[Int.sub_add_cancel] at hh
      exact hh
    · rw[selected_self words s hs',hcard]
      dsimp only[t]
      rw[Int.card_Ico]
      omega

theorem best_bounds (words:List (List Int)) (letter best:Int) (hb:LetterBest words letter best) : 0≤best ∧ best≤Zlength words := by
  rcases hb with ⟨he,hn⟩|⟨⟨chosen,hv,he⟩,hu⟩
  · have hn:=Zlength_nonneg words
    omega
  · have hh:=Finset.card_le_card (Finset.filter_subset (s:=Finset.Ico 0 (Zlength words)) chosen)
    rw[Int.card_Ico] at hh
    have hn:=Zlength_nonneg words
    change (((Finset.Ico 0 (Zlength words)).filter chosen).card:Int)=best at he
    omega

theorem answer_initial (words:List (List Int)) : AnswerState words 0 0 := by
  refine ⟨⟨le_refl _,by omega⟩,⟨le_refl _,Zlength_nonneg words⟩,?_,Or.inl rfl⟩
  intro d hd
  omega

theorem answer_step (words:List (List Int)) (d answer best:Int) (hd:0≤d ∧ d<5)
    (hs:AnswerState words d answer) (hb:LetterBest words (97+d) best) : AnswerState words (d+1) (max answer best) := by
  have hbounds:=hs.2.1
  have hbest:=best_bounds words (97+d) best hb
  refine ⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩,?_,?_⟩
  · intro c hc
    by_cases he:c=d
    · subst c
      exact ⟨best,hb,le_max_right _ _⟩
    · obtain ⟨v,hv,hvle⟩:=hs.2.2.1 c (by omega)
      exact ⟨v,hv,hvle.trans (le_max_left _ _)⟩
  · by_cases he:answer≤best
    · right
      exact ⟨d,⟨hd.1,by omega⟩,by rw[max_eq_right he];exact hb⟩
    · rw[max_eq_left (by omega)]
      rcases hs.2.2.2 with hz|⟨c,hc,hb⟩
      · exact Or.inl hz
      · exact Or.inr ⟨c,⟨hc.1,by omega⟩,hb⟩

theorem answer_final (words:List (List Int)) (answer:Int) (hs:AnswerState words 5 answer) : Spec words answer := by
  have upper:∀chosen,InterestingWordSelection words chosen→ ((Selected words chosen).card:Int)≤answer := by
    intro chosen ⟨hbound,letter,hl,hu,hscore⟩
    obtain ⟨best,hbest,hbestle⟩:=hs.2.2.1 (letter-97) (by omega)
    rw[show 97+(letter-97)=letter by omega] at hbest
    have hv:InterestingForLetter words letter chosen:=⟨hbound,hscore⟩
    rcases hbest with ⟨hz,hn⟩|⟨hex,hmax⟩
    · exact False.elim (hn chosen hv)
    · exact (hmax chosen hv).trans hbestle
  rcases hs.2.2.2 with hz|⟨d,hd,hbest⟩
  · left
    refine ⟨hz,?_⟩
    intro chosen hv
    have hu:=upper chosen hv
    have he:(Selected words chosen).card=0:=by omega
    have hempty:=Finset.card_eq_zero.mp he
    obtain ⟨_,letter,_,_,hscore⟩:=hv
    rw[hempty,Finset.sum_empty,Finset.sum_empty] at hscore
    omega
  · rcases hbest with ⟨hz,hn⟩|⟨⟨chosen,hv,he⟩,hmax⟩
    · left
      refine ⟨hz,?_⟩
      intro chosen hv
      have hu:=upper chosen hv
      have hc:(Selected words chosen).card=0:=by omega
      have hempty:=Finset.card_eq_zero.mp hc
      obtain ⟨_,letter,_,_,hscore⟩:=hv
      rw[hempty,Finset.sum_empty,Finset.sum_empty] at hscore
      omega
    · exact Or.inr ⟨⟨chosen,⟨hv.1,97+d,by omega,by omega,hv.2⟩,he⟩,upper⟩

theorem prefix_initial (p:List Int) : PositivePrefixState p 0 0 := by
  refine ⟨⟨le_refl _,Zlength_nonneg p⟩,rfl,?_⟩
  intro k hk
  omega

theorem prefix_advance (p:List Int) (k acc:Int) (hk:k<Zlength p) (hp:PositivePrefixState p k acc)
    (hpos:0<acc+Znth k p 0) : PositivePrefixState p (k+1) (acc+Znth k p 0) := by
  have hb:=hp.1
  have hacc:=hp.2.1
  have he:=prefix_step p k ⟨hb.1,hk⟩
  refine ⟨⟨by omega,by omega⟩,by omega,?_⟩
  intro j hj
  by_cases hjk:j=k
  · subst j
    rw[he,←hp.2.1]
    exact hpos
  · exact hp.2.2 j (by omega)

theorem count_state_bound (word:List Int) (scanned d:Int) (counts:List Int)
    (hc:CountPrefixState word scanned counts) (hd:0≤d ∧ d<5) : 0≤Znth d counts 0 ∧ Znth d counts 0≤scanned := by
  have hh:=count_bounds (97+d) (sublist 0 scanned word)
  rw[Wood.slice_length word scanned hc.2.1] at hh
  rw[hc.2.2 d hd]
  exact hh

theorem count_finished (word:List Int) (counts:List Int) (hc:CountPrefixState word (Zlength word) counts)
    (d:Int) (hd:0≤d ∧ d<5) : 2*Znth d counts 0-Zlength word=WordScore (97+d) word := by
  have hh:=hc.2.2 d hd
  rw[sublist_self word (Zlength word) rfl] at hh
  unfold WordScore
  rw[hh]

theorem build_initial (words:List (List Int)) : ScoreBuildState words 0 (repeat_Z (none:Option Int) (5*Zlength words)) := by
  have hn:=Zlength_nonneg words
  refine ⟨?_,?_⟩
  · change ((List.replicate (5*Zlength words).toNat (none:Option Int)).length:Int)=5*Zlength words
    rw[List.length_replicate,Int.toNat_of_nonneg (by omega)]
  · intro d k hd hk
    refine ⟨fun h=>by omega,?_⟩
    intro h
    exact Znth_repeat none _ _

theorem row_start (words:List (List Int)) (row:Int) (mem:List (Option Int)) (hs:ScoreBuildState words row mem) : ScoreRowState words row 0 mem := by
  refine ⟨hs.1,?_⟩
  intro d k hd hk
  have hh:=hs.2 d k hd hk
  exact ⟨hh.1,fun h=>by omega,fun h=>hh.2 (by omega)⟩

theorem flat_index (n d k:Int) (hn:0<n) (hd:0≤d ∧ d<5) (hk:0≤k ∧ k<n) : 0≤d*n+k ∧ d*n+k<5*n := by
  have h1:=mul_nonneg hd.1 (le_of_lt hn)
  have h2:=mul_nonneg (show 0≤4-d by omega) (le_of_lt hn)
  constructor <;> nlinarith

theorem flat_injective (n d k c r:Int) (hn:0<n) (hk:0≤k ∧ k<n) (hr:0≤r ∧ r<n)
    (he:d*n+k=c*n+r) : d=c ∧ k=r := by
  have hemod:=congrArg (fun z=>z%n) he
  simp only[Int.add_emod,Int.mul_emod,Int.emod_self,Int.mul_zero,Int.zero_emod,Int.zero_add,
    Int.emod_eq_of_lt hk.1 hk.2,Int.emod_eq_of_lt hr.1 hr.2] at hemod
  refine ⟨?_,hemod⟩
  have hp:(d-c)*n=0:=by nlinarith
  rcases mul_eq_zero.mp hp with h|h <;> omega

theorem row_step (words:List (List Int)) (row c:Int) (mem:List (Option Int))
    (hr:0≤row ∧ row<Zlength words) (hc:0≤c ∧ c<5) (hs:ScoreRowState words row c mem) :
    ScoreRowState words row (c+1)
      (replace_Znth (c*Zlength words+row) (some (WordScore (97+c) (Znth row words []))) mem) := by
  have hn:0<Zlength words:=by omega
  have htarget:0≤c*Zlength words+row ∧ c*Zlength words+row<Zlength mem:=by rw[hs.1];exact flat_index _ c row hn hc hr
  refine ⟨by rw[Zlength_replace_Znth];exact hs.1,?_⟩
  intro d k hd hk
  have hidx:0≤d*Zlength words+k ∧ d*Zlength words+k<Zlength mem:=by rw[hs.1];exact flat_index _ d k hn hd hk
  have hh:=hs.2 d k hd hk
  by_cases he:d*Zlength words+k=c*Zlength words+row
  · obtain ⟨rfl,rfl⟩:=flat_injective _ d k c row hn hk hr he
    rw[Znth_replace_Znth_Same none mem _ _ htarget]
    exact ⟨fun h=>by omega,fun h=>rfl,fun h=>by omega⟩
  · rw[Znth_replace_Znth_Diff none mem _ _ _ htarget hidx (Ne.symm he)]
    refine ⟨hh.1,?_,?_⟩
    · intro ⟨hkr,hdc⟩
      have hdc':d<c:=by
        by_contra hnot
        have hd':d=c:=by omega
        subst d;subst k
        exact he rfl
      exact hh.2.1 ⟨hkr,hdc'⟩
    · intro h
      apply hh.2.2
      rcases h with h|⟨h1,h2⟩
      · exact Or.inl h
      · exact Or.inr ⟨h1,by omega⟩

theorem row_finish (words:List (List Int)) (row:Int) (mem:List (Option Int)) (hs:ScoreRowState words row 5 mem) : ScoreBuildState words (row+1) mem := by
  refine ⟨hs.1,?_⟩
  intro d k hd hk
  have hh:=hs.2 d k hd hk
  refine ⟨?_,?_⟩
  · intro h
    by_cases he:k=row
    · exact hh.2.1 ⟨he,hd.2⟩
    · exact hh.1 (by omega)
  · intro h
    exact hh.2.2 (Or.inl (by omega))

theorem flat_decompose (n p:Int) (hn:0<n) (hp:0≤p ∧ p<5*n) :
    (0≤p/n ∧ p/n<5) ∧ (0≤p%n ∧ p%n<n) ∧ p=(p/n)*n+p%n := by
  have hmod:=Int.emod_nonneg p (by omega:n≠0)
  have hmodlt:=Int.emod_lt_of_pos p hn
  have he:=Int.ediv_add_emod p n
  have hdiv:=Int.ediv_nonneg hp.1 (le_of_lt hn)
  refine ⟨⟨hdiv,?_⟩,⟨hmod,hmodlt⟩,by nlinarith[he]⟩
  by_contra hbad
  have hh:=mul_le_mul_of_nonneg_right (show 5≤p/n by omega) (le_of_lt hn)
  nlinarith[he]

theorem mixed_complete (words:List (List Int)) (mem:List (Option Int)) (hn:0<Zlength words)
    (hs:ScoreBuildState words (Zlength words) mem) : ∃scores:List Int,mem=scores.map some ∧ ScoreTable words scores := by
  have hmemlen:=hs.1
  let scores:=mem.map (fun x=>x.getD 0)
  have hlen:Zlength scores=5*Zlength words := by
    change ((mem.map _).length:Int)=5*Zlength words
    rw[List.length_map]
    exact hs.1
  have hread:∀p,0≤p ∧ p<Zlength mem→ Znth p scores 0=(Znth p mem none).getD 0 := by
    intro p hp
    exact ListLib.Znth_map _ _ p none 0 hp
  have hsome:∀p,0≤p ∧ p<Zlength mem→ ∃v,Znth p mem none=some v := by
    intro p hp
    have hd:=flat_decompose (Zlength words) p hn (by rw[hs.1] at hp;exact hp)
    have hh:=(hs.2 (p/Zlength words) (p%Zlength words) hd.1 hd.2.1).1 hd.2.1.2
    rw[←hd.2.2] at hh
    exact ⟨_,hh⟩
  refine ⟨scores,?_,hlen,?_⟩
  · apply (ListLib.list_eq_ext mem (scores.map some) none).mpr
    refine ⟨?_,?_⟩
    · change (mem.length:Int)=((scores.map some).length:Int)
      dsimp only[scores]
      rw[List.length_map,List.length_map]
    · intro i hi
      have hi':0≤i ∧ i<Zlength mem:=hi
      have hm:Znth i (scores.map some) none=some (Znth i scores 0):=ListLib.Znth_map _ _ i 0 none (by change 0≤i ∧ i<Zlength scores;omega)
      change Znth i mem none=Znth i (scores.map some) none
      obtain ⟨v,hv⟩:=hsome i hi'
      rw[hm,hread i hi',hv]
      rfl
  · intro d hd
    apply (ListLib.list_eq_ext _ _ 0).mpr
    have hb:0≤d*Zlength words ∧ (d+1)*Zlength words≤Zlength scores := by
      have h1:=mul_nonneg hd.1 (le_of_lt hn)
      have h2:=mul_nonneg (show 0≤4-d by omega) (le_of_lt hn)
      rw[hlen]
      constructor <;> nlinarith
    have hsl:Zlength (sublist (d*Zlength words) ((d+1)*Zlength words) scores)=Zlength words := by
      have hh:=ListLib.Zlength_sublist (d*Zlength words) ((d+1)*Zlength words) scores ⟨hb.1,by nlinarith⟩ hb.2
      change Zlength _=_ at hh
      nlinarith[hh]
    refine ⟨by change Zlength _=Zlength _;rw[hsl,score_length],?_⟩
    intro k hk
    change 0≤k ∧ k<Zlength (sublist (d*Zlength words) ((d+1)*Zlength words) scores) at hk
    rw[hsl] at hk
    change Znth k (sublist (d*Zlength words) ((d+1)*Zlength words) scores) 0=Znth k (ScoreBlock words (97+d)) 0
    rw[Znth_sublist 0 _ k _ scores hb.1 (by constructor <;> nlinarith),Int.add_comm k,score_read words (97+d) k hk]
    have hi:0≤d*Zlength words+k ∧ d*Zlength words+k<Zlength mem:=by rw[hs.1];exact flat_index _ d k hn hd hk
    rw[hread _ hi,(hs.2 d k hd hk).1 hk.2]
    rfl

theorem table_prepared (words:List (List Int)) (scores:List Int) (hs:ScoreTable words scores) : PreparedScoreTable words 0 scores := by
  refine ⟨hs.1,?_⟩
  intro d hd
  exact ⟨fun h=>by omega,fun _=>hs.2 d hd⟩

theorem total_length_finset (words:List (List Int)) : TotalLength words=∑i∈Finset.Ico 0 (Zlength words),Zlength (Znth i words []) := by
  have he:Zlength (words.map Zlength)=Zlength words:=by change ((words.map _).length:Int)=(words.length:Int);rw[List.length_map]
  unfold TotalLength
  rw[SumLib.list_sum_as_Z_range_sum,Fishing.range_finset_sum,he]
  apply Finset.sum_congr rfl
  intro i hi
  exact ListLib.Znth_map _ _ i [] 0 (Finset.mem_Ico.mp hi)

theorem selected_score_upper (words:List (List Int)) (letter:Int) (s:Finset Int)
    (hs:∀i,i∈s→0≤i ∧ i<Zlength words) : (∑i∈s,Znth i (ScoreBlock words letter) 0)≤TotalLength words := by
  calc
    _≤∑i∈s,Zlength (Znth i words []):=by
      apply Finset.sum_le_sum
      intro i hi
      rw[score_read words letter i (hs i hi)]
      exact (score_bounds letter _).2
    _≤TotalLength words:=by
      rw[total_length_finset]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro i hi;exact Finset.mem_Ico.mpr (hs i hi)
      · intro i hi hnot;exact Zlength_nonneg _

theorem sorted_prefix_upper (words:List (List Int)) (letter:Int) (block:List Int) (k:Int)
    (hp:(ScoreBlock words letter).Perm block) (hk:0≤k ∧ k≤Zlength block) : sum (sublist 0 k block)≤TotalLength words := by
  obtain ⟨s,hs,hcard,he⟩:=selection_transport block (ScoreBlock words letter) hp.symm (Finset.Ico 0 k) (by
    intro i hi
    have hh:=Finset.mem_Ico.mp hi
    omega)
  rw[prefix_sum block k hk,←he]
  apply selected_score_upper
  intro i hi
  have hh:=hs i hi
  rw[score_length] at hh
  exact hh

theorem prepared_block (words:List (List Int)) (scores:List Int) (done d:Int)
    (hs:PreparedScoreTable words done scores) (hd:0≤d ∧ d<5) :
    (ScoreBlock words (97+d)).Perm (sublist (d*Zlength words) ((d+1)*Zlength words) scores) := by
  by_cases hlt:d<done
  · exact ((hs.2 d hd).1 hlt).1
  · rw[(hs.2 d hd).2 (by omega)]

theorem prepared_bounds (words:List (List Int)) (scores:List Int) (done:Int) (hn:0<Zlength words)
    (hs:PreparedScoreTable words done scores) (ht:TotalLength words≤200000) :
    ∀p,0≤p ∧ p<5*Zlength words→ -200000≤Znth p scores 0 ∧ Znth p scores 0≤200000 := by
  intro p hp
  obtain ⟨hd,hk,he⟩:=flat_decompose (Zlength words) p hn hp
  let d:=p/Zlength words
  let k:=p%Zlength words
  change 0≤d ∧ d<5 at hd
  change 0≤k ∧ k<Zlength words at hk
  have hb:=prepared_block words scores done d hs hd
  have hlen:Zlength (sublist (d*Zlength words) ((d+1)*Zlength words) scores)=Zlength words := by
    have hh:=hb.length_eq
    have hl:=score_length words (97+d)
    change ((ScoreBlock words (97+d)).length:Int)=Zlength words at hl
    change ((sublist _ _ scores).length:Int)=Zlength words
    rw[←hh]
    exact hl
  have hbound:=SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P013_1725B_basketball_together_lib.permutation_bounds
    (ScoreBlock words (97+d)) (sublist (d*Zlength words) ((d+1)*Zlength words) scores) (-200000) 200000 hb (by
      intro i hi
      rw[score_length] at hi
      rw[score_read words (97+d) i hi]
      have h1:=score_bounds (97+d) (Znth i words [])
      have h2:=total_length_row words i hi
      omega) k (by rw[hlen];exact hk)
  rw[Znth_sublist 0 _ k _ scores (mul_nonneg hd.1 (le_of_lt hn)) (by constructor <;> nlinarith),Int.add_comm k] at hbound
  rw[←he] at hbound
  exact hbound

theorem middle_slice (before block after:List Int) (n c:Int) (hn:0≤n)
    (hb:Zlength before=c*n) (hblock:Zlength block=n) :
    sublist (c*n) ((c+1)*n) (before++(block++after))=block := by
  rw[sublist_split_app_r (c*n) ((c+1)*n) (c*n) before (block++after) hb ⟨le_refl _,by nlinarith⟩]
  rw[Int.sub_self,show (c+1)*n-c*n=n by ring,←hblock,sublist_app_exact1]

theorem other_slice (before block sorted after:List Int) (n c d:Int) (hn:0<n) (hd:0≤d) (hne:d≠c)
    (hb:Zlength before=c*n) (hblock:Zlength block=n) (hsorted:Zlength sorted=n) :
    sublist (d*n) ((d+1)*n) (before++(sorted++after))=
    sublist (d*n) ((d+1)*n) (before++(block++after)) := by
  have hlo:0≤d*n:=mul_nonneg hd (le_of_lt hn)
  have horder:d*n≤(d+1)*n:=by nlinarith
  by_cases hdc:d<c
  · have hhi:(d+1)*n≤Zlength before := by
      rw[hb]
      exact mul_le_mul_of_nonneg_right (by omega) (le_of_lt hn)
    have he1:sublist (d*n) ((d+1)*n) (before++(sorted++after))=sublist (d*n) ((d+1)*n) before:=
      ListLib.sublist_split_app_l _ _ _ _ ⟨hlo,horder⟩ hhi
    have he2:sublist (d*n) ((d+1)*n) (before++(block++after))=sublist (d*n) ((d+1)*n) before:=
      ListLib.sublist_split_app_l _ _ _ _ ⟨hlo,horder⟩ hhi
    exact he1.trans he2.symm
  · have hhi:(c+1)*n≤d*n:=mul_le_mul_of_nonneg_right (by omega) (le_of_lt hn)
    rw[←List.append_assoc,←List.append_assoc]
    rw[sublist_split_app_r (d*n) ((d+1)*n) ((c+1)*n) (before++sorted) after
      (by rw[Zlength_app,hb,hsorted];ring) ⟨hhi,horder⟩]
    rw[sublist_split_app_r (d*n) ((d+1)*n) ((c+1)*n) (before++block) after
      (by rw[Zlength_app,hb,hblock];ring) ⟨hhi,horder⟩]

theorem prepared_sort (words:List (List Int)) (before block sorted after:List Int) (c:Int)
    (hn:0<Zlength words) (hc:0≤c ∧ c<5) (hb:Zlength before=c*Zlength words)
    (hblock:Zlength block=Zlength words) (hsorted:Zlength sorted=Zlength words)
    (hprep:PreparedScoreTable words c (before++(block++after)))
    (hp:block.Perm sorted) (hd:decreasing sorted) :
    PreparedScoreTable words (c+1) (before++(sorted++after)) ∧
    decreasing (sublist (c*Zlength words) ((c+1)*Zlength words) (before++(sorted++after))) := by
  have hold:=middle_slice before block after (Zlength words) c (le_of_lt hn) hb hblock
  have hnew:=middle_slice before sorted after (Zlength words) c (le_of_lt hn) hb hsorted
  refine ⟨⟨?_,?_⟩,by rw[hnew];exact hd⟩
  · have hh:=hprep.1
    rw[Zlength_app,Zlength_app] at hh ⊢
    omega
  · intro d hd'
    dsimp only
    by_cases he:d=c
    · subst d
      rw[hnew]
      have hcblock:ScoreBlock words (97+c)=block:=by
        rw[←hold]
        exact ((hprep.2 c hc).2 (le_refl _)).symm
      refine ⟨fun _=>⟨?_,hd⟩,fun h=>by omega⟩
      rw[hcblock]
      exact hp
    · rw[other_slice before block sorted after _ c d hn hd'.1 he hb hblock hsorted]
      have hh:=hprep.2 d hd'
      exact ⟨fun h=>hh.1 (by omega),fun h=>hh.2 (by omega)⟩

theorem triple_split (scores:List Int) (n c:Int) (hn:0<n) (hc:0≤c ∧ c<5) (hlen:Zlength scores=5*n) :
    scores=sublist 0 (c*n) scores++(sublist (c*n) ((c+1)*n) scores++sublist ((c+1)*n) (5*n) scores) ∧
    Zlength (sublist 0 (c*n) scores)=c*n ∧
    Zlength (sublist (c*n) ((c+1)*n) scores)=n ∧
    Zlength (sublist ((c+1)*n) (5*n) scores)=(4-c)*n := by
  have h1:0≤c*n:=mul_nonneg hc.1 (le_of_lt hn)
  have h2:c*n≤(c+1)*n:=by nlinarith
  have h3:(c+1)*n≤5*n:=mul_le_mul_of_nonneg_right (by omega) (le_of_lt hn)
  refine ⟨?_,?_,?_,?_⟩
  · have ho:=sublist_split 0 (5*n) (c*n) scores ⟨le_refl _,h1⟩ ⟨by omega,by omega⟩
    have hi:=sublist_split (c*n) (5*n) ((c+1)*n) scores ⟨h1,h2⟩ ⟨h3,by omega⟩
    rw[sublist_self scores (5*n) hlen.symm,hi] at ho
    exact ho
  · have hh:Zlength (sublist 0 (c*n) scores)=c*n-0 :=
      ListLib.Zlength_sublist 0 (c*n) scores ⟨le_refl _,h1⟩ (by change c*n≤Zlength scores;omega)
    omega
  · have hh:Zlength (sublist (c*n) ((c+1)*n) scores)=(c+1)*n-c*n :=
      ListLib.Zlength_sublist (c*n) ((c+1)*n) scores ⟨h1,h2⟩ (by change (c+1)*n≤Zlength scores;omega)
    nlinarith[hh]
  · have hh:Zlength (sublist ((c+1)*n) (5*n) scores)=5*n-(c+1)*n :=
      ListLib.Zlength_sublist ((c+1)*n) (5*n) scores ⟨by omega,h3⟩ (by change 5*n≤Zlength scores;omega)
    nlinarith[hh]

theorem block_info (words:List (List Int)) (scores:List Int) (done c:Int) (hc:0≤c ∧ c<5)
    (hs:PreparedScoreTable words done scores) :
    (ScoreBlock words (97+c)).Perm (sublist (c*Zlength words) ((c+1)*Zlength words) scores) ∧
    Zlength (sublist (c*Zlength words) ((c+1)*Zlength words) scores)=Zlength words ∧
    ∀k,0≤k ∧ k<Zlength words→ Znth k (sublist (c*Zlength words) ((c+1)*Zlength words) scores) 0=Znth (c*Zlength words+k) scores 0 := by
  have hp:=prepared_block words scores done c hs hc
  refine ⟨hp,?_,?_⟩
  · have hh:=hp.length_eq
    have he:=score_length words (97+c)
    change ((ScoreBlock words (97+c)).length:Int)=Zlength words at he
    change ((sublist _ _ scores).length:Int)=Zlength words
    rw[←hh]
    exact he
  · intro k hk
    rw[Znth_sublist 0 _ k _ scores (mul_nonneg hc.1 (Zlength_nonneg words)) (by constructor <;> nlinarith),Int.add_comm k]

theorem sublist_suffix (a b:List Int) : sublist (Zlength a) (Zlength a+Zlength b) (a++b)=b := by
  rw[sublist_split_app_r (Zlength a) (Zlength a+Zlength b) (Zlength a) a b rfl
    ⟨le_refl _,by have hh:=Zlength_nonneg b;omega⟩,Int.sub_self,show Zlength a+Zlength b-Zlength a=Zlength b by omega]
  exact sublist_self b (Zlength b) rfl

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_lib
