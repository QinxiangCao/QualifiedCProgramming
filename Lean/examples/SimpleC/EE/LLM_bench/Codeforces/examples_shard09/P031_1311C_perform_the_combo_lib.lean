import SimpleC.SL.LeanPrinterPrelude
import SumLib.ZRect
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_lib
open AUXLib
noncomputable local instance (P : Prop) : Decidable P := Classical.propDecidable P

theorem count_as_sum (low high : Int) (P : Int → Prop) :
    SumLib.sum (fun i => (low≤i ∧ i<high) ∧ P i) (fun _ => 1) =
    SumLib.sum (fun i => low≤i ∧ i<high) (fun i => if P i then 1 else 0) := by
  classical
  simp only [SumLib.sum,SumLib.enum,SumLib.finite_Z_range',SumLib.finite_Z_range]
  generalize SumLib.Zrange low high=xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : P x
    · simp only [List.filter_cons,h,decide_true,↓reduceIte,List.foldr_cons,ih]
    · simp only [List.filter_cons,h,decide_false,Bool.false_eq_true,↓reduceIte,List.foldr_cons,ih,Int.zero_add]

noncomputable def Count (x : Int) (xs : List Int) : Int :=
  SumLib.sum (fun i:Int=>(0≤i ∧ i<Zlength xs) ∧ Znth i xs 0=x) (fun _=>1)
noncomputable def Spec (s tries out : List Int) : Prop := Zlength out=26 ∧ ∀ c,97≤c ∧ c≤122 →
  Znth (c-97) out 0=Count c s+sum (tries.map (fun p=>Count c (sublist 0 p s)))
noncomputable def DifferencePrefix (tries : List Int) (n i : Int) (diff : List Int) : Prop :=
  Zlength diff=n+1 ∧ Znth 0 diff 0=i ∧ ∀ k,1≤k ∧ k≤n → Znth k diff 0= -Count k (sublist 0 i tries)
noncomputable def DifferenceReady (tries : List Int) (n : Int) (diff : List Int) : Prop :=
  Zlength diff=n+1 ∧ Znth 0 diff 0=Zlength tries+1 ∧ ∀ k,1≤k ∧ k≤n → Znth k diff 0= -Count k tries
noncomputable def PartialSpec (s tries : List Int) (done : Int) (out : List Int) : Prop :=
  Zlength out=26 ∧ ∀ c,97≤c ∧ c≤122 → Znth (c-97) out 0=Count c (sublist 0 done s)+sum (tries.map (fun p=>Count c (sublist 0 (min p done) s)))

theorem sublist_nil_generic (xs : List Int) : sublist 0 0 xs=[] := rfl
theorem count_sum (x : Int) (xs : List Int) : Count x xs=SumLib.sum (fun i:Int=>0≤i ∧ i<Zlength xs) (fun i=>if Znth i xs 0=x then 1 else 0) := by
  unfold Count
  rw[count_as_sum]
  apply SumLib.sum_Z_range_ext
  intro i hi
  by_cases h : Znth i xs 0=x <;> simp only[h,↓reduceIte]
theorem count_nil (x : Int) : Count x []=0 := by
  rw[count_sum,Zlength_nil,SumLib.sum_Z_range_empty 0 0 _ (by omega)]
theorem count_prefix (x : Int) (xs : List Int) (i : Int) (hi : 0≤i ∧ i≤Zlength xs) :
    Count x (sublist 0 i xs)=SumLib.sum (fun j:Int=>0≤j ∧ j<i) (fun j=>if Znth j xs 0=x then 1 else 0) := by
  have hl : Zlength (sublist 0 i xs)=i := ListLib.Zlength_sublist0 i xs hi
  rw[count_sum,hl]
  apply SumLib.sum_Z_range_ext
  intro j hj
  have he : Znth j (sublist 0 i xs) 0=Znth j xs 0 := ListLib.Znth_sublist0 0 j i xs hj
  rw[he]
theorem count_step (x : Int) (xs : List Int) (i : Int) (hi : 0≤i ∧ i<Zlength xs) :
    Count x (sublist 0 (i+1) xs)=Count x (sublist 0 i xs)+if Znth i xs 0=x then 1 else 0 := by
  rw[count_prefix x xs (i+1) (by omega),count_prefix x xs i (by omega),SumLib.sum_Z_range_extend_right 0 i _ hi.1]
theorem count_bounds (x : Int) (xs : List Int) : 0≤Count x xs ∧ Count x xs≤Zlength xs := by
  rw[count_sum]
  have h:=SumLib.sum_Z_range_bounds 0 (Zlength xs) (fun i=>if Znth i xs 0=x then 1 else 0) 0 1 (Zlength_nonneg xs) (by
    intro i hi;by_cases he : Znth i xs 0=x <;> simp only[he,↓reduceIte] <;> omega)
  simpa only[Int.sub_zero,Int.mul_zero,Int.mul_one] using h
theorem difference_zero (tries : List Int) (n : Int) (hn : 0≤n) :
    DifferencePrefix tries n 0 (List.replicate (n+1).toNat 0) := by
  refine ⟨?_,?_,?_⟩
  · change ((List.replicate (n+1).toNat (0:Int)).length:Int)=n+1
    rw[List.length_replicate,Int.toNat_of_nonneg (by omega)]
  · exact Znth_repeat 0 (n+1).toNat 0
  · intro k hk
    rw[Znth_repeat 0 (n+1).toNat k,sublist_nil_generic,count_nil]
    rfl

theorem difference_step (tries diff : List Int) (n i : Int) (hi : 0≤i ∧ i<Zlength tries)
    (hp : 1≤Znth i tries 0 ∧ Znth i tries 0<n) (h : DifferencePrefix tries n i diff) :
    DifferencePrefix tries n (i+1)
      (replace_Znth (Znth i tries 0) (Znth (Znth i tries 0) (replace_Znth 0 (Znth 0 diff 0+1) diff) 0-1)
        (replace_Znth 0 (Znth 0 diff 0+1) diff)) := by
  let ds:=replace_Znth 0 (Znth 0 diff 0+1) diff
  have hl : Zlength ds=n+1 := (Zlength_replace_Znth diff _ _).trans h.1
  have hd0 : Znth 0 ds 0=i+1 := by dsimp[ds];rw[Znth_replace_Znth_Same 0 diff 0 _ (by rw[h.1];omega),h.2.1]
  have hdk : ∀ k,1≤k ∧ k≤n → Znth k ds 0= -Count k (sublist 0 i tries) := by
    intro k hk;dsimp[ds]
    rw[Znth_replace_Znth_Diff 0 diff 0 k _ (by rw[h.1];omega) (by rw[h.1];omega) (by omega)]
    exact h.2.2 k hk
  change DifferencePrefix tries n (i+1) (replace_Znth (Znth i tries 0) (Znth (Znth i tries 0) ds 0-1) ds)
  refine ⟨(Zlength_replace_Znth ds _ _).trans hl,?_,?_⟩
  · rw[Znth_replace_Znth_Diff 0 ds (Znth i tries 0) 0 _ (by rw[hl];omega) (by rw[hl];omega) (by omega)]
    exact hd0
  · intro k hk
    by_cases he : k=Znth i tries 0
    · subst k
      rw[Znth_replace_Znth_Same 0 ds _ _ (by rw[hl];omega),hdk _ (by omega),count_step _ tries i hi,if_pos rfl]
      omega
    · rw[Znth_replace_Znth_Diff 0 ds (Znth i tries 0) k _ (by rw[hl];omega) (by rw[hl];omega) (Ne.symm he),hdk k hk,count_step k tries i hi,if_neg (Ne.symm he),Int.add_zero]

theorem difference_ready (tries diff : List Int) (n : Int) (hn : 0≤n) (h : DifferencePrefix tries n (Zlength tries) diff) :
    DifferenceReady tries n (replace_Znth 0 (Znth 0 diff 0+1) diff) := by
  refine ⟨(Zlength_replace_Znth diff _ _).trans h.1,?_,?_⟩
  · rw[Znth_replace_Znth_Same 0 diff 0 _ (by rw[h.1];omega),h.2.1]
  · intro k hk
    rw[Znth_replace_Znth_Diff 0 diff 0 k _ (by rw[h.1];omega) (by rw[h.1];omega) (by omega),h.2.2 k hk,sublist_self tries (Zlength tries) rfl]

theorem indicator_range (p j : Int) (hp : 1≤p) (hj : 0≤j) :
    SumLib.sum (fun k:Int=>1≤k ∧ k<j+1) (fun k=>if p=k then 1 else 0)=if p≤j then 1 else 0 := by
  by_cases he : p≤j
  · rw[if_pos he,SumLib.sum_Z_range_split 1 p (j+1) _ (by omega),SumLib.sum_Z_range_cons p (j+1) _ (by omega),if_pos rfl]
    have h1 : SumLib.sum (fun k:Int=>1≤k ∧ k<p) (fun k=>if p=k then 1 else 0)=0 := by
      apply SumLib.sum_Z_range_eq_zero;intro k hk;rw[if_neg (by omega)]
    have h2 : SumLib.sum (fun k:Int=>p+1≤k ∧ k<j+1) (fun k=>if p=k then 1 else 0)=0 := by
      apply SumLib.sum_Z_range_eq_zero;intro k hk;rw[if_neg (by omega)]
    rw[h1,h2]
    rfl
  · rw[if_neg he]
    apply SumLib.sum_Z_range_eq_zero;intro k hk;rw[if_neg (by omega)]

theorem count_prefix_sum (tries : List Int) (j : Int) (hj : 0≤j)
    (hp : ∀ i,0≤i ∧ i<Zlength tries → 1≤Znth i tries 0) :
    SumLib.sum (fun k:Int=>1≤k ∧ k<j+1) (fun k=>Count k tries)=
    SumLib.sum (fun i:Int=>0≤i ∧ i<Zlength tries) (fun i=>if Znth i tries 0≤j then 1 else 0) := by
  have he : (fun k=>Count k tries)=(fun k=>SumLib.sum (fun i:Int=>0≤i ∧ i<Zlength tries) (fun i=>if Znth i tries 0=k then 1 else 0)) := funext (fun k=>count_sum k tries)
  rw[he,SumLib.sum_Z_rect_swap]
  apply SumLib.sum_Z_range_ext
  intro i hi
  exact indicator_range (Znth i tries 0) j (hp i hi) hj

theorem coverage_formula (tries diff : List Int) (n j : Int) (h : DifferenceReady tries n diff) (hj : 0≤j ∧ j<n) :
    sum (sublist 0 (j+1) diff)=Zlength tries+1-SumLib.sum (fun k:Int=>1≤k ∧ k<j+1) (fun k=>Count k tries) := by
  have hsingle : SumLib.sum (fun k:Int=>0≤k ∧ k<1) (fun k=>Znth k diff 0)=Znth 0 diff 0 := by
    simpa only[Int.zero_add] using SumLib.sum_Z_range_single 0 (fun k=>Znth k diff 0)
  rw[SumLib.list_sum_sublist_as_Z_range_sum diff 0 (j+1) (by omega) (by rw[h.1];omega),
    SumLib.sum_Z_range_split 0 1 (j+1) _ (by omega),hsingle,h.2.1]
  have he : SumLib.sum (fun k:Int=>1≤k ∧ k<j+1) (fun k=>Znth k diff 0)=SumLib.sum (fun k:Int=>1≤k ∧ k<j+1) (fun k=> -Count k tries) := by
    apply SumLib.sum_Z_range_ext;intro k hk;exact h.2.2 k (by omega)
  rw[he,SumLib.sum_opp]
  ring

theorem indicator_partition (tries : List Int) (j : Int) :
    SumLib.sum (fun i:Int=>0≤i ∧ i<Zlength tries) (fun i=>if Znth i tries 0≤j then 1 else 0)+
      SumLib.sum (fun i:Int=>0≤i ∧ i<Zlength tries) (fun i=>if j<Znth i tries 0 then 1 else 0)=Zlength tries := by
  rw[←SumLib.sum_add]
  have he : SumLib.sum (fun i:Int=>0≤i ∧ i<Zlength tries) (fun i=>(if Znth i tries 0≤j then 1 else 0)+(if j<Znth i tries 0 then 1 else 0))=
      SumLib.sum (fun i:Int=>0≤i ∧ i<Zlength tries) (fun _=>1) := by
    apply SumLib.sum_Z_range_ext
    intro i hi
    by_cases hh : Znth i tries 0≤j
    · rw[if_pos hh,if_neg (by omega)];rfl
    · rw[if_neg hh,if_pos (by omega)];rfl
  rw[he,SumLib.sum_Z_range_const _ _ _ (Zlength_nonneg tries),Int.sub_zero,Int.mul_one]

theorem coverage_step (tries diff : List Int) (n j cover : Int) (h : DifferenceReady tries n diff) (hj : 0≤j ∧ j<n)
    (hp : ∀ i,0≤i ∧ i<Zlength tries → 1≤Znth i tries 0) (hc : cover=sum (sublist 0 j diff)) :
    cover+Znth j diff 0=sum (sublist 0 (j+1) diff) ∧ (0≤cover+Znth j diff 0 ∧ cover+Znth j diff 0≤Zlength tries+1) := by
  have hlen:=h.1
  have he : sum (sublist 0 (j+1) diff)=sum (sublist 0 j diff)+Znth j diff 0 := by
    rw[SumLib.list_sum_sublist_as_Z_range_sum diff 0 (j+1) (by omega) (by omega),
      SumLib.list_sum_sublist_as_Z_range_sum diff 0 j (by omega) (by omega),SumLib.sum_Z_range_extend_right 0 j _ hj.1]
  have hf:=coverage_formula tries diff n j h hj
  rw[count_prefix_sum tries j hj.1 hp] at hf
  have hb:=SumLib.sum_Z_range_bounds 0 (Zlength tries) (fun i=>if Znth i tries 0≤j then 1 else 0) 0 1 (Zlength_nonneg tries) (by
    intro i hi;by_cases ht : Znth i tries 0≤j <;> simp only[ht,↓reduceIte] <;> omega)
  simp only[Int.sub_zero,Int.mul_zero,Int.mul_one] at hb
  omega

theorem fold_min_step (s tries : List Int) (j c : Int) (hj : 0≤j ∧ j<Zlength s) :
    sum (tries.map (fun p=>Count c (sublist 0 (min p (j+1)) s)))=
    sum (tries.map (fun p=>Count c (sublist 0 (min p j) s)))+
    (if Znth j s 0=c then 1 else 0)*SumLib.sum (fun i:Int=>0≤i ∧ i<Zlength tries) (fun i=>if j<Znth i tries 0 then 1 else 0) := by
  rw[SumLib.list_sum_map_as_Z_range_sum 0,SumLib.list_sum_map_as_Z_range_sum 0,
    ←SumLib.sum_Z_range_factor_l,←SumLib.sum_Z_range_add]
  apply SumLib.sum_Z_range_ext
  intro i hi
  by_cases hp : j<Znth i tries 0
  · rw[min_eq_right (by omega),min_eq_right (by omega),if_pos hp,Int.mul_one,count_step c s j hj]
  · rw[min_eq_left (by omega),min_eq_left (by omega),if_neg hp,Int.mul_zero,Int.add_zero]

theorem partial_step (s tries diff out : List Int) (n j cover : Int)
    (hr : DifferenceReady tries n diff) (hj : 0≤j ∧ j<n) (hn : n=Zlength s)
    (hp : ∀ i,0≤i ∧ i<Zlength tries → 1≤Znth i tries 0) (hchar : 97≤Znth j s 0 ∧ Znth j s 0≤122)
    (hc : cover=sum (sublist 0 (j+1) diff)) (h : PartialSpec s tries j out) :
    PartialSpec s tries (j+1) (replace_Znth (Znth j s 0-97) (Znth (Znth j s 0-97) out 0+cover) out) := by
  refine ⟨(Zlength_replace_Znth out _ _).trans h.1,?_⟩
  intro c hchar'
  have hold:=h.2 c hchar'
  have hcount:=count_step c s j (by omega)
  have hfold:=fold_min_step s tries j c (by omega)
  have hf:=coverage_formula tries diff n j hr hj
  rw[count_prefix_sum tries j hj.1 hp] at hf
  have ht:=indicator_partition tries j
  have hcoverage : cover=1+SumLib.sum (fun i:Int=>0≤i ∧ i<Zlength tries) (fun i=>if j<Znth i tries 0 then 1 else 0) := by omega
  by_cases he : Znth j s 0=c
  · rw[hcount,hfold,if_pos he,Int.one_mul,he,Znth_replace_Znth_Same 0 out (c-97) _ (by rw[h.1];omega)]
    omega
  · rw[Znth_replace_Znth_Diff 0 out (Znth j s 0-97) (c-97) _ (by rw[h.1];omega) (by rw[h.1];omega) (by omega),hcount,hfold,if_neg he,Int.zero_mul,Int.add_zero,Int.add_zero]
    exact hold

theorem partial_zero (s tries : List Int) (hp : ∀ i,0≤i ∧ i<Zlength tries → 1≤Znth i tries 0) :
    PartialSpec s tries 0 (List.replicate 26 0) := by
  refine ⟨by change ((List.replicate 26 (0:Int)).length:Int)=26;rw[List.length_replicate];rfl,?_⟩
  intro c hc
  rw[Znth_repeat 0 26 (c-97),sublist_nil_generic,count_nil,Int.zero_add,SumLib.list_sum_map_as_Z_range_sum 0]
  symm;apply SumLib.sum_Z_range_eq_zero
  intro i hi
  have ht:=hp i hi
  rw[min_eq_right (by omega),sublist_nil_generic,count_nil]

theorem partial_complete (s tries out : List Int) (hp : ∀ i,0≤i ∧ i<Zlength tries → Znth i tries 0<Zlength s)
    (h : PartialSpec s tries (Zlength s) out) : Spec s tries out := by
  refine ⟨h.1,?_⟩
  intro c hc
  have hh:=h.2 c hc
  rw[sublist_self s (Zlength s) rfl] at hh
  rw[hh]
  congr 1
  rw[SumLib.list_sum_map_as_Z_range_sum 0,SumLib.list_sum_map_as_Z_range_sum 0]
  apply SumLib.sum_Z_range_ext
  intro i hi
  rw[min_eq_left (by have ht:=hp i hi;omega)]


theorem difference_bounds (tries diff : List Int) (n i : Int) (hi : 0≤i ∧ i≤Zlength tries)
    (h : DifferencePrefix tries n i diff) : ∀ k,0≤k ∧ k<n+1 → -i≤Znth k diff 0 ∧ Znth k diff 0≤i := by
  intro k hk
  by_cases he : k=0
  · subst k;rw[h.2.1];omega
  · rw[h.2.2 k (by omega)]
    have hb:=count_bounds k (sublist 0 i tries)
    have hl : Zlength (sublist 0 i tries)=i := ListLib.Zlength_sublist0 i tries hi
    rw[hl] at hb
    omega

theorem ready_bounds (tries diff : List Int) (n : Int) (h : DifferenceReady tries n diff) :
    ∀ k,0≤k ∧ k<n+1 → -Zlength tries≤Znth k diff 0 ∧ Znth k diff 0≤Zlength tries+1 := by
  intro k hk
  have hl:=Zlength_nonneg tries
  by_cases he : k=0
  · subst k;rw[h.2.1];omega
  · rw[h.2.2 k (by omega)]
    have hb:=count_bounds k tries
    omega

theorem output_step_bounds (out : List Int) (j m idx cover : Int) (hl : Zlength out=26)
    (hi : 0≤idx ∧ idx<26) (hm : 0≤m) (hc : 0≤cover ∧ cover≤m+1)
    (h : ∀ k,0≤k ∧ k<26 → 0≤Znth k out 0 ∧ Znth k out 0≤j*(m+1)) :
    ∀ k,0≤k ∧ k<26 →
    0≤Znth k (replace_Znth idx (Znth idx out 0+cover) out) 0 ∧ Znth k (replace_Znth idx (Znth idx out 0+cover) out) 0≤(j+1)*(m+1) := by
  intro k hk
  by_cases he : k=idx
  · subst k
    rw[Znth_replace_Znth_Same 0 out idx _ (by rw[hl];exact hi)]
    have hb:=h idx hi
    constructor <;> nlinarith
  · rw[Znth_replace_Znth_Diff 0 out idx k _ (by rw[hl];exact hi) (by rw[hl];exact hk) (Ne.symm he)]
    have hb:=h k hk
    constructor <;> nlinarith

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_lib
