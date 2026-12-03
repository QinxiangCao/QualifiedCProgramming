import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.array2_ext_lib
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P044_545C_woodcutters_lib
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P025_1207B_square_filling_lib
open AUXLib
noncomputable local instance (P:Prop) : Decidable P := Classical.propDecidable P

def Cell (matrix:List (List Int)) (i j:Int) : Int := Znth j (Znth i matrix []) 0

def Covers (p:Int×Int) (i j:Int) : Prop := (i=p.1 ∨ i=p.1+1) ∧ (j=p.2 ∨ j=p.2+1)

def LegalOperation (n m:Int) (p:Int×Int) : Prop := 0≤p.1 ∧ p.1+1<n ∧ 0≤p.2 ∧ p.2+1<m

def Reconstructs (n m:Int) (matrix:List (List Int)) (ops:List (Int×Int)) : Prop :=
  (∀p,p∈ops→ LegalOperation n m p) ∧
  ∀i j,(0≤i ∧ i<n ∧ 0≤j ∧ j<m)→
    Cell matrix i j = if ∃p,p∈ops ∧ Covers p i j then 1 else 0

noncomputable def Spec (n m:Int) (matrix:List (List Int)) (result:Option (List (Int×Int))) : Prop :=
  match result with
  | some ops => Reconstructs n m matrix ops
  | none => ¬∃ops,Reconstructs n m matrix ops

def GoodBlock (n m:Int) (matrix:List (List Int)) (p:Int×Int) : Prop :=
  LegalOperation n m p ∧ Cell matrix p.1 p.2=1 ∧ Cell matrix (p.1+1) p.2=1 ∧
    Cell matrix p.1 (p.2+1)=1 ∧ Cell matrix (p.1+1) (p.2+1)=1

def Before (p:Int×Int) (i j:Int) : Prop := p.1<i ∨ (p.1=i ∧ p.2<j)

def ScanOperations (n m:Int) (matrix:List (List Int)) (i j:Int) (ops:List (Int×Int)) : Prop :=
  ops.Nodup ∧ ∀p,p∈ops↔ GoodBlock n m matrix p ∧ Before p i j

noncomputable def Painted (ops:List (Int×Int)) (i j:Int) : Int := if ∃p,p∈ops ∧ Covers p i j then 1 else 0
noncomputable def made_state (ops:List (Int×Int)) : List Int :=
  List.ofFn (fun k:Fin 2500=>Painted ops ((k.val:Int)/50) ((k.val:Int)%50))
noncomputable def staged_ops (ops:List (Int×Int)) : List (Option Int) :=
  List.ofFn (fun k:Fin 5000=>if (k.val:Int)<2*Zlength ops then
    some (if (k.val:Int)%2=0 then (Znth ((k.val:Int)/2) ops (0,0)).1+1 else (Znth ((k.val:Int)/2) ops (0,0)).2+1) else none)

def CheckedPrefix (n m:Int) (matrix:List (List Int)) (ops:List (Int×Int)) (i j:Int) : Prop :=
  ∀r c,(0≤r ∧ r<n ∧ 0≤c ∧ c<m)→ Before (r,c) i j→Cell matrix r c=Painted ops r c

theorem scan_initial (n m:Int) (matrix:List (List Int)) : ScanOperations n m matrix 0 0 [] := by
  refine ⟨List.nodup_nil,?_⟩
  intro p
  constructor
  · intro h;cases h
  · intro ⟨hg,hb⟩
    have h:=hg.1
    unfold LegalOperation at h
    rcases hb with hb|⟨he,hb⟩ <;> omega

theorem good_covers_one (n m:Int) (matrix:List (List Int)) (p:Int×Int)
    (hg:GoodBlock n m matrix p) (i j:Int) (hc:Covers p i j) : Cell matrix i j=1 := by
  rcases hc with ⟨hi,hj⟩
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
  · exact hg.2.1
  · exact hg.2.2.2.1
  · exact hg.2.2.1
  · exact hg.2.2.2.2

theorem covers_bounded (n m:Int) (p:Int×Int) (hl:LegalOperation n m p) (i j:Int) (hc:Covers p i j) :
    0≤i ∧ i<n ∧ 0≤j ∧ j<m := by
  unfold LegalOperation at hl
  rcases hc with ⟨hi,hj⟩
  rcases hi with hi|hi <;> rcases hj with hj|hj <;> omega

theorem reconstructed_good (n m:Int) (matrix:List (List Int)) (ops:List (Int×Int))
    (hr:Reconstructs n m matrix ops) (p:Int×Int) (hp:p∈ops) : GoodBlock n m matrix p := by
  have hl:=hr.1 p hp
  have hh:∀i j,Covers p i j→Cell matrix i j=1 := by
    intro i j hc
    rw[hr.2 i j (covers_bounded n m p hl i j hc),if_pos ⟨p,hp,hc⟩]
  exact ⟨hl,hh _ _ ⟨Or.inl rfl,Or.inl rfl⟩,hh _ _ ⟨Or.inr rfl,Or.inl rfl⟩,
    hh _ _ ⟨Or.inl rfl,Or.inr rfl⟩,hh _ _ ⟨Or.inr rfl,Or.inr rfl⟩⟩

theorem scan_step_keep (n m:Int) (matrix:List (List Int)) (i j:Int) (ops:List (Int×Int))
    (hs:ScanOperations n m matrix i j ops) (hbad:¬GoodBlock n m matrix (i,j)) :
    ScanOperations n m matrix i (j+1) ops := by
  refine ⟨hs.1,?_⟩
  intro p
  rw[hs.2 p]
  constructor
  · intro ⟨hg,hb⟩
    refine ⟨hg,?_⟩
    rcases hb with hb|hb
    · exact Or.inl hb
    · exact Or.inr ⟨hb.1,by omega⟩
  · intro ⟨hg,hb⟩
    refine ⟨hg,?_⟩
    rcases hb with hb|hb
    · exact Or.inl hb
    · right
      refine ⟨hb.1,?_⟩
      by_contra hn
      have hp:p=(i,j) := Prod.ext hb.1 (by omega)
      rw[hp] at hg
      exact hbad hg

theorem scan_step_add (n m:Int) (matrix:List (List Int)) (i j:Int) (ops:List (Int×Int))
    (hs:ScanOperations n m matrix i j ops) (hg:GoodBlock n m matrix (i,j)) :
    ScanOperations n m matrix i (j+1) (ops++[(i,j)]) := by
  have hn:(i,j)∉ops := by
    intro hm
    have hh:Before (i,j) i j := (hs.2 (i,j)).mp hm |>.2
    rcases hh with hh|hh <;> dsimp only at hh <;> omega
  refine ⟨?_,?_⟩
  · rw[List.nodup_append]
    refine ⟨hs.1,by simp only[List.nodup_cons,List.not_mem_nil,List.nodup_nil,not_false_eq_true,and_true],?_⟩
    intro a ha b hb
    have he:b=(i,j) := List.mem_singleton.mp hb
    subst b
    intro he
    rw[he] at ha
    exact hn ha
  · intro p
    rw[List.mem_append,List.mem_singleton,hs.2 p]
    constructor
    · intro hm
      rcases hm with ⟨hp,hb⟩|rfl
      · refine ⟨hp,?_⟩
        rcases hb with hb|hb
        · exact Or.inl hb
        · exact Or.inr ⟨hb.1,by omega⟩
      · exact ⟨hg,Or.inr ⟨rfl,by omega⟩⟩
    · intro ⟨hp,hb⟩
      by_cases he:p=(i,j)
      · exact Or.inr he
      · left
        refine ⟨hp,?_⟩
        rcases hb with hb|hb
        · exact Or.inl hb
        · exact Or.inr ⟨hb.1,by
            have hne:p.2≠j := by intro h;exact he (Prod.ext hb.1 h)
            omega⟩

theorem scan_next_row (n m:Int) (matrix:List (List Int)) (i:Int) (ops:List (Int×Int))
    (hs:ScanOperations n m matrix i (m-1) ops) : ScanOperations n m matrix (i+1) 0 ops := by
  refine ⟨hs.1,?_⟩
  intro p
  rw[hs.2 p]
  constructor
  · intro ⟨hg,hb⟩
    refine ⟨hg,Or.inl ?_⟩
    rcases hb with hb|hb <;> omega
  · intro ⟨hg,hb⟩
    have hl:=hg.1
    unfold LegalOperation at hl
    rcases hb with hb|hb
    · refine ⟨hg,?_⟩
      by_cases hi:p.1=i
      · exact Or.inr ⟨hi,by omega⟩
      · exact Or.inl (by omega)
    · omega

theorem checked_initial (n m:Int) (matrix:List (List Int)) (ops:List (Int×Int)) : CheckedPrefix n m matrix ops 0 0 := by
  intro r c hb hprev
  rcases hprev with h|h <;> dsimp only at h <;> omega

theorem checked_step (n m:Int) (matrix:List (List Int)) (ops:List (Int×Int)) (i j:Int)
    (hs:CheckedPrefix n m matrix ops i j) (he:Cell matrix i j=Painted ops i j) :
    CheckedPrefix n m matrix ops i (j+1) := by
  intro r c hb hprev
  rcases hprev with hr|⟨hr,hc⟩
  · exact hs r c hb (Or.inl hr)
  · dsimp only at hr hc
    by_cases hc':c<j
    · exact hs r c hb (Or.inr ⟨hr,hc'⟩)
    · have hc'':c=j := by omega
      rw[hr,hc'']
      exact he

theorem checked_next_row (n m:Int) (matrix:List (List Int)) (ops:List (Int×Int)) (i:Int)
    (hs:CheckedPrefix n m matrix ops i m) : CheckedPrefix n m matrix ops (i+1) 0 := by
  intro r c hb hprev
  rcases hprev with hr|⟨hr,hc⟩
  · dsimp only at hr
    by_cases hr':r<i
    · exact hs r c hb (Or.inl hr')
    · exact hs r c hb (Or.inr ⟨by omega,hb.2.2.2⟩)
  · dsimp only at hc
    omega

theorem checked_complete (n m:Int) (matrix:List (List Int)) (ops:List (Int×Int))
    (hs:ScanOperations n m matrix (n-1) 0 ops) (hc:CheckedPrefix n m matrix ops n 0) : Spec n m matrix (some ops) := by
  refine ⟨fun p hp=>((hs.2 p).mp hp).1.1,?_⟩
  intro i j hb
  exact hc i j hb (Or.inl hb.2.1)

theorem scan_all (n m:Int) (matrix:List (List Int)) (ops:List (Int×Int))
    (hs:ScanOperations n m matrix (n-1) 0 ops) (p:Int×Int) (hg:GoodBlock n m matrix p) : p∈ops := by
  apply (hs.2 p).mpr
  exact ⟨hg,Or.inl (by have h:=hg.1;unfold LegalOperation at h;omega)⟩

theorem mismatch_impossible (n m:Int) (matrix:List (List Int)) (ops:List (Int×Int))
    (hs:ScanOperations n m matrix (n-1) 0 ops) (i j:Int) (hb:0≤i ∧ i<n ∧ 0≤j ∧ j<m)
    (hne:Cell matrix i j≠Painted ops i j) : Spec n m matrix none := by
  intro ⟨other,hr⟩
  have he:=hr.2 i j hb
  apply hne
  unfold Painted
  by_cases hp:∃p,p∈ops ∧ Covers p i j
  · rw[if_pos hp]
    obtain ⟨p,hp,hcover⟩:=hp
    exact good_covers_one n m matrix p ((hs.2 p).mp hp).1 i j hcover
  · rw[if_neg hp]
    rw[he]
    apply if_neg
    intro ⟨p,hp',hcover⟩
    exact hp ⟨p,scan_all n m matrix ops hs p (reconstructed_good n m matrix other hr p hp'),hcover⟩

theorem ofFn_read {α:Type} (n:Nat) (f:Fin n→α) (d:α) (i:Int) (hi:0≤i ∧ i<n) :
    Znth i (List.ofFn f) d=f ⟨i.toNat,by omega⟩ := by
  unfold Znth
  rw[List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by rw[List.length_ofFn];omega),List.getElem_ofFn,Option.getD_some]

theorem made_length (ops:List (Int×Int)) : Zlength (made_state ops)=2500 := by
  change ((List.ofFn _).length:Int)=2500
  rw[List.length_ofFn]
  rfl

theorem made_read (ops:List (Int×Int)) (k:Int) (hk:0≤k ∧ k<2500) :
    Znth k (made_state ops) 0=Painted ops (k/50) (k%50) := by
  unfold made_state
  rw[ofFn_read 2500 _ 0 k hk]
  dsimp only
  rw[Int.toNat_of_nonneg hk.1]

theorem made_cell (ops:List (Int×Int)) (i j:Int) (hi:0≤i ∧ i<50) (hj:0≤j ∧ j<50) :
    Znth (i*50+j) (made_state ops) 0=Painted ops i j := by
  rw[made_read ops (i*50+j) (by omega)]
  congr 1 <;> omega

theorem painted_nil (i j:Int) : Painted [] i j=0 := by
  unfold Painted
  rw[if_neg]
  intro ⟨p,hp,_⟩
  cases hp

theorem painted_add (ops:List (Int×Int)) (p:Int×Int) (i j:Int) :
    Painted (ops++[p]) i j=if Covers p i j then 1 else Painted ops i j := by
  unfold Painted
  by_cases hc:Covers p i j
  · rw[if_pos hc,if_pos ⟨p,List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl)),hc⟩]
  · rw[if_neg hc]
    have he:(∃q,q∈ops++[p] ∧ Covers q i j)↔ ∃q,q∈ops ∧ Covers q i j := by
      constructor
      · intro ⟨q,hq,hcover⟩
        rcases List.mem_append.mp hq with hq|hq
        · exact ⟨q,hq,hcover⟩
        · have he:=List.mem_singleton.mp hq
          subst q
          exact False.elim (hc hcover)
      · intro ⟨q,hq,hcover⟩
        exact ⟨q,List.mem_append.mpr (Or.inl hq),hcover⟩
    simp only[he]

theorem list_eq_by_reads {α:Type} (a b:List α) (d:α)
    (h:Zlength a=Zlength b ∧ ∀i,0≤i ∧ i<Zlength a→Znth i a d=Znth i b d) : a=b :=
  (ListLib.list_eq_ext a b d).mpr h

theorem made_nil : made_state []=List.replicate 2500 (0:Int) := by
  apply list_eq_by_reads _ _ 0
  refine ⟨?_,?_⟩
  · rw[made_length]
    change (2500:Int)=((List.replicate 2500 (0:Int)).length:Int)
    rw[List.length_replicate]
    rfl
  · intro k hk
    rw[made_length] at hk
    rw[made_read [] k hk,painted_nil]
    exact (Znth_repeat 0 2500 k).symm

theorem replace_read {α:Type} (xs:List α) (a b:Int) (v d:α)
    (ha:0≤a ∧ a<Zlength xs) (hb:0≤b ∧ b<Zlength xs) :
    Znth b (replace_Znth a v xs) d=if b=a then v else Znth b xs d := by
  by_cases he:b=a
  · subst b
    rw[Znth_replace_Znth_Same d xs a v ha,if_pos rfl]
  · rw[Znth_replace_Znth_Diff d xs a b v ha hb (Ne.symm he),if_neg he]

theorem made_add (ops:List (Int×Int)) (i j:Int) (hi:0≤i ∧ i<49) (hj:0≤j ∧ j<49) :
    made_state (ops++[(i,j)])=
      replace_Znth ((i+1)*50+(j+1)) 1 (replace_Znth (i*50+(j+1)) 1
        (replace_Znth ((i+1)*50+j) 1 (replace_Znth (i*50+j) 1 (made_state ops)))) := by
  apply list_eq_by_reads _ _ 0
  have hlen:=made_length ops
  refine ⟨?_,?_⟩
  · rw[made_length,Zlength_replace_Znth,Zlength_replace_Znth,Zlength_replace_Znth,Zlength_replace_Znth,hlen]
  · intro k hk
    rw[made_length] at hk
    have h1:Zlength (replace_Znth (i*50+j) 1 (made_state ops))=2500 := by rw[Zlength_replace_Znth,hlen]
    have h2:Zlength (replace_Znth ((i+1)*50+j) 1 (replace_Znth (i*50+j) 1 (made_state ops)))=2500 := by rw[Zlength_replace_Znth,h1]
    have h3:Zlength (replace_Znth (i*50+(j+1)) 1 (replace_Znth ((i+1)*50+j) 1 (replace_Znth (i*50+j) 1 (made_state ops))))=2500 := by rw[Zlength_replace_Znth,h2]
    rw[replace_read _ _ k _ _ (by omega) (by omega),replace_read _ _ k _ _ (by omega) (by omega),replace_read _ _ k _ _ (by omega) (by omega),replace_read _ _ k _ _ (by omega) (by omega),made_read _ k hk,made_read _ k hk,painted_add]
    unfold Covers
    dsimp only
    split_ifs <;> omega

namespace Wood
export SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P044_545C_woodcutters_lib (append_read append_last)
end Wood

theorem staged_length (ops:List (Int×Int)) : Zlength (staged_ops ops)=5000 := by
  change ((List.ofFn _).length:Int)=5000
  rw[List.length_ofFn]
  rfl

theorem staged_read (ops:List (Int×Int)) (k:Int) (hk:0≤k ∧ k<5000) :
    Znth k (staged_ops ops) none=if k<2*Zlength ops then
      some (if k%2=0 then (Znth (k/2) ops (0,0)).1+1 else (Znth (k/2) ops (0,0)).2+1) else none := by
  unfold staged_ops
  rw[ofFn_read 5000 _ none k hk]
  dsimp only
  rw[Int.toNat_of_nonneg hk.1]

theorem staged_nil : staged_ops []=List.replicate 5000 (none:Option Int) := by
  apply list_eq_by_reads _ _ none
  refine ⟨?_,?_⟩
  · rw[staged_length]
    change (5000:Int)=((List.replicate 5000 (none:Option Int)).length:Int)
    rw[List.length_replicate]
    rfl
  · intro k hk
    rw[staged_length] at hk
    rw[staged_read [] k hk,show Zlength ([]:List (Int×Int))=0 by rfl,if_neg (by omega)]
    exact (Znth_repeat none 5000 k).symm

theorem staged_pair (ops:List (Int×Int)) (i:Int) (hi:0≤i ∧ i<Zlength ops) (hlen:Zlength ops≤2500) :
    Znth (2*i) (staged_ops ops) none=some ((Znth i ops (0,0)).1+1) ∧
    Znth (2*i+1) (staged_ops ops) none=some ((Znth i ops (0,0)).2+1) := by
  rw[staged_read ops (2*i) (by omega),staged_read ops (2*i+1) (by omega)]
  rw[if_pos (by omega),if_pos (by omega),if_pos (by omega),if_neg (by omega),show 2*i/2=i by omega,show (2*i+1)/2=i by omega]
  exact ⟨rfl,rfl⟩

theorem staged_add (ops:List (Int×Int)) (p:Int×Int) (hlen:Zlength ops<2500) :
    staged_ops (ops++[p])=replace_Znth (2*Zlength ops+1) (some (p.2+1))
      (replace_Znth (2*Zlength ops) (some (p.1+1)) (staged_ops ops)) := by
  have hn:=Zlength_nonneg ops
  have hlen':Zlength (ops++[p])=Zlength ops+1 := by rw[Zlength_app];rfl
  apply list_eq_by_reads _ _ none
  refine ⟨?_,?_⟩
  · rw[staged_length,Zlength_replace_Znth,Zlength_replace_Znth,staged_length]
  · intro k hk
    rw[staged_length] at hk
    have h0:=staged_length ops
    have h1:Zlength (replace_Znth (2*Zlength ops) (some (p.1+1)) (staged_ops ops))=5000 := by rw[Zlength_replace_Znth,h0]
    rw[replace_read _ _ k _ _ (by omega) (by omega),replace_read _ _ k _ _ (by omega) (by omega),staged_read _ k hk,staged_read _ k hk,hlen']
    by_cases hlow:k<2*Zlength ops
    · simp only[if_neg (show k≠2*Zlength ops+1 by omega),if_neg (show k≠2*Zlength ops by omega),if_pos hlow,if_pos (show k<2*(Zlength ops+1) by omega)]
      rw[Wood.append_read ops [p] (0,0) (k/2) (by omega)]
    · by_cases he:k=2*Zlength ops
      · subst k
        rw[if_pos (show 2*Zlength ops<2*(Zlength ops+1) by omega),if_pos (show (2*Zlength ops)%2=0 by omega),show 2*Zlength ops/2=Zlength ops by omega,Wood.append_last]
        rw[if_neg (show 2*Zlength ops≠2*Zlength ops+1 by omega),if_pos rfl]
      · by_cases he':k=2*Zlength ops+1
        · subst k
          rw[if_pos (show 2*Zlength ops+1<2*(Zlength ops+1) by omega),if_neg (show ¬(2*Zlength ops+1)%2=0 by omega),show (2*Zlength ops+1)/2=Zlength ops by omega,Wood.append_last,if_pos rfl]
        · rw[if_neg (show ¬k<2*(Zlength ops+1) by omega),if_neg he',if_neg he,if_neg hlow]

open SimpleC.EE.LLM_bench.Codeforces.Array2

theorem mixed_read_restore (mem:List (List (Option Int))) (i j v:Int) (d:List (Option Int))
    (hi:0≤i ∧ i<Zlength mem) (hc:Znth j (Znth i mem []) none=some v) :
    mixed_val (Znth i mem d) j=v ∧
    replace_mixed_row i (replace_Znth j (some (mixed_val (Znth i mem d) j)) (Znth i mem d)) mem=mem := by
  rw[Znth_indep mem i d [] hi]
  have hv:mixed_val (Znth i mem []) j=v := by unfold mixed_val;rw[hc];rfl
  refine ⟨hv,?_⟩
  rw[hv,←hc,replace_Znth_Znth]
  unfold replace_mixed_row
  exact replace_Znth_Znth _ _ _

theorem scan_capacity (n m i j count:Int) (hn:2≤n ∧ n≤50) (hm:2≤m ∧ m≤50)
    (hi:0≤i ∧ i<n-1) (hj:0≤j ∧ j<m-1) (hc:0≤count ∧ count≤i*(m-1)+j) :
    count<2500 ∧ 0≤2*count ∧ 2*count+1<5000 := by
  have hp:=mul_nonneg (show 0≤48-i by omega) (show 0≤m-1 by omega)
  have hu:count≤2400 := by nlinarith
  omega

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P025_1207B_square_filling_lib
