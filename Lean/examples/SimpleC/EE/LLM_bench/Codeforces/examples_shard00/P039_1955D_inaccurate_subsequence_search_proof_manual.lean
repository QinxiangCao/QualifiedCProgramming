import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_goal
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_lib
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩



set_option maxRecDepth 4000
set_option linter.unusedVariables false


private theorem read_bounds (xs table:List Int) (ht:FrequencyTable xs table) (hl:Zlength xs≤200000) :
    ∀v,0≤v ∧ v<1000001→ 0≤Znth v table 0 ∧ Znth v table 0≤200000 := by
  intro v hv
  have hh:=table_entry_bounds xs table v ht hv
  omega

private theorem write_bounds (table:List Int) (v new lo hi:Int) (hlen:Zlength table=1000001)
    (hv:0≤v ∧ v<1000001) (hn:lo≤new ∧ new≤hi)
    (hb:∀q,0≤q ∧ q<1000001→lo≤Znth q table 0 ∧ Znth q table 0≤hi) :
    ∀q,0≤q ∧ q<1000001→lo≤Znth q (replace_Znth v new table) 0 ∧ Znth q (replace_Znth v new table) 0≤hi := by
  intro q hq
  by_cases he:q=v
  · subst q
    rw[Znth_replace_Znth_Same 0 table v new (by omega)]
    exact hn
  · rw[Znth_replace_Znth_Diff 0 table v q new (by omega) (by omega) (Ne.symm he)]
    exact hb q hq

private theorem minimum_bounds (a b lo hi:Int) (ha:lo≤a ∧ a≤hi) (hb:lo≤b ∧ b≤hi) : lo≤z_min a b ∧ z_min a b≤hi :=
  ⟨le_min ha.1 hb.1,le_trans (min_le_left a b) ha.2⟩

private theorem score_write (need have_table:List Int) (score v new r1 r2:Int)
    (hlen:Zlength have_table=1000001) (hv:0≤v ∧ v<1000001) (hs:TableMatchScore need have_table score)
    (h1:r1=z_min (Znth v have_table 0) (Znth v need 0))
    (h2:r2=z_min (Znth v (replace_Znth v new have_table) 0) (Znth v need 0)) :
    TableMatchScore need (replace_Znth v new have_table) (score-r1+r2) := by
  rw[Znth_replace_Znth_Same 0 have_table v new (by omega)] at h2
  rw[h1,h2]
  unfold z_min
  rw[min_comm (Znth v have_table 0),min_comm new]
  exact table_score_update need have_table score v new hlen hv hs

private theorem score_bounds (b w need have_table:List Int) (score:Int)
    (hn:FrequencyTable b need) (hh:FrequencyTable w have_table) (hs:TableMatchScore need have_table score)
    (hw:Forall (fun x=>0≤x ∧ x<1000001) w) : 0≤score ∧ score≤Zlength w := by
  rw[table_intersection b w need have_table score hn hh hs]
  exact intersection_bounds b w hw

private theorem window_test (b values need have_table:List Int) (lo hi k score:Int)
    (hl:0≤lo ∧ lo≤hi) (hh:hi≤Zlength values) (hlen:hi-lo=Zlength b)
    (hb:∀i,0≤i ∧ i<Zlength b→1≤Znth i b 0 ∧ Znth i b 0≤1000000)
    (hn:FrequencyTable b need) (hw:FrequencyTable (sublist lo hi values) have_table)
    (hs:TableMatchScore need have_table score) : GoodWindow b (sublist lo hi values) k ↔ k≤score := by
  have hb':Forall (fun x=>0≤x ∧ x<1000001) b := by
    apply (Forall_Znth (fun x=>0≤x ∧ x<1000001) 0 b).mpr
    intro i hi'
    have hx:=hb i hi'
    omega
  rw[good_window_iff b _ k (by rw[slice_length values lo hi hl hh];exact hlen) hb']
  rw[table_intersection b _ need have_table score hn hw hs]

private noncomputable def canonical_minimum_return_wit_1 : Prop :=
(
forall (a : Int) (b : Int) ,
forall (PreH1 : (a < b)) ,
  TT && emp 
|--
  “ (a = (z_min (a) (b))) ”
  &&  emp
) ∨
(
forall (a : Int) (b : Int) ,
forall (PreH1 : (a < b)) ,
  TT && emp 
|--
  “ (a = (z_min (a) (b))) ”
  &&  emp
)

theorem proof_of_minimum_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_goal.minimum_return_wit_1 := by
  change canonical_minimum_return_wit_1
  unfold canonical_minimum_return_wit_1
  right
  intro a b H1
  intro state hh
  exact ⟨(min_eq_left (le_of_lt H1)).symm,hh.2⟩

private noncomputable def canonical_minimum_return_wit_2 : Prop :=
(
forall (a : Int) (b : Int) ,
forall (PreH1 : (a >= b)) ,
  TT && emp 
|--
  “ (b = (z_min (a) (b))) ”
  &&  emp
) ∨
(
forall (a : Int) (b : Int) ,
forall (PreH1 : (a >= b)) ,
  TT && emp 
|--
  “ (b = (z_min (a) (b))) ”
  &&  emp
)

theorem proof_of_minimum_return_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_goal.minimum_return_wit_2 := by
  change canonical_minimum_return_wit_2
  unfold canonical_minimum_return_wit_2
  right
  intro a b H1
  intro state hh
  exact ⟨(min_eq_right H1).symm,hh.2⟩

private noncomputable def canonical_solver_safety_wit_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (i : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Int) (b_data)))) (PreH4 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 200000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (m = ((@Zlength Int) (b_data)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : (FrequencyTable ((@sublist Int) ((0 : Int)) (i) (b_data)) need_data)) ,
  (naive_C_Rules.IntArray.full ( &( "need" ) ) 1000001 need_data)
  ** (naive_C_Rules.IntArray.full b m b_data)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.full ( &( "have" ) ) 1000001 ((@repeat_Z Int) ((0 : Int)) (1000001)))
|--
  “ (((Znth (Znth i b_data (0 : Int)) need_data (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (Znth i b_data (0 : Int)) need_data (0 : Int)) + 1)) ”
) ∨
(
forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (i : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Int) (b_data)))) (PreH4 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 200000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (m = ((@Zlength Int) (b_data)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : (FrequencyTable ((@sublist Int) ((0 : Int)) (i) (b_data)) need_data)) ,
  (naive_C_Rules.IntArray.full ( &( "need" ) ) 1000001 need_data)
  ** (naive_C_Rules.IntArray.full b m b_data)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.full ( &( "have" ) ) 1000001 ((@repeat_Z Int) ((0 : Int)) (1000001)))
|--
  “ (((Znth (Znth i b_data (0 : Int)) need_data (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (Znth i b_data (0 : Int)) need_data (0 : Int)) + 1)) ”
)

theorem proof_of_solver_safety_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_goal.solver_safety_wit_2 := by
  change canonical_solver_safety_wit_2
  unfold canonical_solver_safety_wit_2
  right
  intro values b_data a n b m k need_data i H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12
  have hv:=H7 i (by omega)
  have hh:=table_entry_bounds _ need_data (Znth i b_data 0) H12 (by omega)
  have hl:=slice_length b_data 0 i (by omega) (by omega)
  intro state hs
  constructor <;> change _≤_ <;> norm_num only[INT_MAX,INT_MIN] <;> omega

private noncomputable def canonical_solver_safety_wit_9 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) ,
forall (PreH1 : (retval = (z_min ((Znth (Znth i values (0 : Int)) have_data (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH2 : (i < m)) (PreH3 : (1 <= k)) (PreH4 : (k <= ((@Zlength Int) (b_data)))) (PreH5 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 200000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (m = ((@Zlength Int) (b_data)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= m)) (PreH13 : ((0 : Int) <= matched)) (PreH14 : (matched <= i)) (PreH15 : (answer = (0 : Int))) (PreH16 : (FrequencyTable b_data need_data)) (PreH17 : (FrequencyTable ((@sublist Int) ((0 : Int)) (i) (values)) have_data)) (PreH18 : (TableMatchScore need_data have_data matched)) ,
  (naive_C_Rules.IntArray.full ( &( "need" ) ) 1000001 need_data)
  ** (naive_C_Rules.IntArray.full ( &( "have" ) ) 1000001 have_data)
  ** (naive_C_Rules.IntArray.full a n values)
  ** ((( &( "v" ) )) # Int |-> ((Znth i values (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "matched" ) )) # Int |-> (matched))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (naive_C_Rules.IntArray.full b m b_data)
|--
  “ ((matched - retval) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (matched - retval)) ”
) ∨
(
forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) ,
forall (PreH1 : (retval = (z_min ((Znth (Znth i values (0 : Int)) have_data (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH2 : (i < m)) (PreH3 : (1 <= k)) (PreH4 : (k <= ((@Zlength Int) (b_data)))) (PreH5 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 200000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (m = ((@Zlength Int) (b_data)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= m)) (PreH13 : ((0 : Int) <= matched)) (PreH14 : (matched <= i)) (PreH15 : (answer = (0 : Int))) (PreH16 : (FrequencyTable b_data need_data)) (PreH17 : (FrequencyTable ((@sublist Int) ((0 : Int)) (i) (values)) have_data)) (PreH18 : (TableMatchScore need_data have_data matched)) ,
  (naive_C_Rules.IntArray.full ( &( "need" ) ) 1000001 need_data)
  ** (naive_C_Rules.IntArray.full ( &( "have" ) ) 1000001 have_data)
  ** (naive_C_Rules.IntArray.full a n values)
  ** ((( &( "v" ) )) # Int |-> ((Znth i values (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "matched" ) )) # Int |-> (matched))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (naive_C_Rules.IntArray.full b m b_data)
|--
  “ ((matched - retval) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (matched - retval)) ”
)

theorem proof_of_solver_safety_wit_9 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_goal.solver_safety_wit_9 := by
  change canonical_solver_safety_wit_9
  unfold canonical_solver_safety_wit_9
  right
  intro values b_data a n b m k need_data have_data i matched answer retval H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18
  have hn:=read_bounds b_data need_data H16 (by omega)
  have hl:=slice_length values (0) i (by omega) (by omega)
  have hhave:=read_bounds (sublist (0) i values) have_data H17 (by omega)
  have hvi0:0≤Znth i values 0 ∧ Znth i values 0<1000001:=by have hv:=H7 i (by omega);omega
  have hni:=hn _ hvi0
  have hhi:=hhave _ hvi0
  have hp:=write_bounds have_data (Znth i values 0) (Znth (Znth i values 0) have_data 0+1) (-1) 200001 H17.1 hvi0 (by omega) (fun q hq=>by have hb:=hhave q hq;omega)
  have hpi:=hp _ hvi0
  have hr1 : -2≤retval ∧ retval≤200002 := by
    rw[H1]
    apply minimum_bounds <;> omega
  intro state hh
  constructor <;> change _≤_ <;> norm_num only[INT_MAX,INT_MIN] <;> omega

private noncomputable def canonical_solver_safety_wit_10 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) ,
forall (PreH1 : (retval = (z_min ((Znth (Znth i values (0 : Int)) have_data (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH2 : (i < m)) (PreH3 : (1 <= k)) (PreH4 : (k <= ((@Zlength Int) (b_data)))) (PreH5 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 200000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (m = ((@Zlength Int) (b_data)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= m)) (PreH13 : ((0 : Int) <= matched)) (PreH14 : (matched <= i)) (PreH15 : (answer = (0 : Int))) (PreH16 : (FrequencyTable b_data need_data)) (PreH17 : (FrequencyTable ((@sublist Int) ((0 : Int)) (i) (values)) have_data)) (PreH18 : (TableMatchScore need_data have_data matched)) ,
  (naive_C_Rules.IntArray.full ( &( "have" ) ) 1000001 have_data)
  ** (naive_C_Rules.IntArray.full ( &( "need" ) ) 1000001 need_data)
  ** (naive_C_Rules.IntArray.full a n values)
  ** ((( &( "v" ) )) # Int |-> ((Znth i values (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "matched" ) )) # Int |-> ((matched - retval)))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (naive_C_Rules.IntArray.full b m b_data)
|--
  “ (((Znth (Znth i values (0 : Int)) have_data (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (Znth i values (0 : Int)) have_data (0 : Int)) + 1)) ”
) ∨
(
forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) ,
forall (PreH1 : (retval = (z_min ((Znth (Znth i values (0 : Int)) have_data (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH2 : (i < m)) (PreH3 : (1 <= k)) (PreH4 : (k <= ((@Zlength Int) (b_data)))) (PreH5 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 200000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (m = ((@Zlength Int) (b_data)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= m)) (PreH13 : ((0 : Int) <= matched)) (PreH14 : (matched <= i)) (PreH15 : (answer = (0 : Int))) (PreH16 : (FrequencyTable b_data need_data)) (PreH17 : (FrequencyTable ((@sublist Int) ((0 : Int)) (i) (values)) have_data)) (PreH18 : (TableMatchScore need_data have_data matched)) ,
  (naive_C_Rules.IntArray.full ( &( "have" ) ) 1000001 have_data)
  ** (naive_C_Rules.IntArray.full ( &( "need" ) ) 1000001 need_data)
  ** (naive_C_Rules.IntArray.full a n values)
  ** ((( &( "v" ) )) # Int |-> ((Znth i values (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "matched" ) )) # Int |-> ((matched - retval)))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (naive_C_Rules.IntArray.full b m b_data)
|--
  “ (((Znth (Znth i values (0 : Int)) have_data (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (Znth i values (0 : Int)) have_data (0 : Int)) + 1)) ”
)

theorem proof_of_solver_safety_wit_10 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_goal.solver_safety_wit_10 := by
  change canonical_solver_safety_wit_10
  unfold canonical_solver_safety_wit_10
  right
  intro values b_data a n b m k need_data have_data i matched answer retval H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18
  have hn:=read_bounds b_data need_data H16 (by omega)
  have hl:=slice_length values (0) i (by omega) (by omega)
  have hhave:=read_bounds (sublist (0) i values) have_data H17 (by omega)
  have hvi0:0≤Znth i values 0 ∧ Znth i values 0<1000001:=by have hv:=H7 i (by omega);omega
  have hni:=hn _ hvi0
  have hhi:=hhave _ hvi0
  have hp:=write_bounds have_data (Znth i values 0) (Znth (Znth i values 0) have_data 0+1) (-1) 200001 H17.1 hvi0 (by omega) (fun q hq=>by have hb:=hhave q hq;omega)
  have hpi:=hp _ hvi0
  have hr1 : -2≤retval ∧ retval≤200002 := by
    rw[H1]
    apply minimum_bounds <;> omega
  intro state hh
  constructor <;> change _≤_ <;> norm_num only[INT_MAX,INT_MIN] <;> omega

private noncomputable def canonical_solver_safety_wit_12 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (z_min ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) have_data (0 : Int)) + 1)) (have_data)) (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH2 : (retval = (z_min ((Znth (Znth i values (0 : Int)) have_data (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH3 : (i < m)) (PreH4 : (1 <= k)) (PreH5 : (k <= ((@Zlength Int) (b_data)))) (PreH6 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (values)) <= 200000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH10 : (n = ((@Zlength Int) (values)))) (PreH11 : (m = ((@Zlength Int) (b_data)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= m)) (PreH14 : ((0 : Int) <= matched)) (PreH15 : (matched <= i)) (PreH16 : (answer = (0 : Int))) (PreH17 : (FrequencyTable b_data need_data)) (PreH18 : (FrequencyTable ((@sublist Int) ((0 : Int)) (i) (values)) have_data)) (PreH19 : (TableMatchScore need_data have_data matched)) ,
  (naive_C_Rules.IntArray.full ( &( "need" ) ) 1000001 need_data)
  ** (naive_C_Rules.IntArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) have_data (0 : Int)) + 1)) (have_data)))
  ** (naive_C_Rules.IntArray.full a n values)
  ** ((( &( "v" ) )) # Int |-> ((Znth i values (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "matched" ) )) # Int |-> ((matched - retval)))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (naive_C_Rules.IntArray.full b m b_data)
|--
  “ (((matched - retval) + retval_2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((matched - retval) + retval_2)) ”
) ∨
(
forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (z_min ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) have_data (0 : Int)) + 1)) (have_data)) (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH2 : (retval = (z_min ((Znth (Znth i values (0 : Int)) have_data (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH3 : (i < m)) (PreH4 : (1 <= k)) (PreH5 : (k <= ((@Zlength Int) (b_data)))) (PreH6 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (values)) <= 200000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH10 : (n = ((@Zlength Int) (values)))) (PreH11 : (m = ((@Zlength Int) (b_data)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= m)) (PreH14 : ((0 : Int) <= matched)) (PreH15 : (matched <= i)) (PreH16 : (answer = (0 : Int))) (PreH17 : (FrequencyTable b_data need_data)) (PreH18 : (FrequencyTable ((@sublist Int) ((0 : Int)) (i) (values)) have_data)) (PreH19 : (TableMatchScore need_data have_data matched)) ,
  (naive_C_Rules.IntArray.full ( &( "need" ) ) 1000001 need_data)
  ** (naive_C_Rules.IntArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) have_data (0 : Int)) + 1)) (have_data)))
  ** (naive_C_Rules.IntArray.full a n values)
  ** ((( &( "v" ) )) # Int |-> ((Znth i values (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "matched" ) )) # Int |-> ((matched - retval)))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (naive_C_Rules.IntArray.full b m b_data)
|--
  “ (((matched - retval) + retval_2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((matched - retval) + retval_2)) ”
)

theorem proof_of_solver_safety_wit_12 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_goal.solver_safety_wit_12 := by
  change canonical_solver_safety_wit_12
  unfold canonical_solver_safety_wit_12
  right
  intro values b_data a n b m k need_data have_data i matched answer retval retval_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19
  have hn:=read_bounds b_data need_data H17 (by omega)
  have hl:=slice_length values (0) i (by omega) (by omega)
  have hhave:=read_bounds (sublist (0) i values) have_data H18 (by omega)
  have hvi0:0≤Znth i values 0 ∧ Znth i values 0<1000001:=by have hv:=H8 i (by omega);omega
  have hni:=hn _ hvi0
  have hhi:=hhave _ hvi0
  have hp:=write_bounds have_data (Znth i values 0) (Znth (Znth i values 0) have_data 0+1) (-1) 200001 H18.1 hvi0 (by omega) (fun q hq=>by have hb:=hhave q hq;omega)
  have hpi:=hp _ hvi0
  have hr1 : -2≤retval_2 ∧ retval_2≤200002 := by
    rw[H1]
    apply minimum_bounds <;> omega
  have hr2 : -2≤retval ∧ retval≤200002 := by
    rw[H2]
    apply minimum_bounds <;> omega
  intro state hh
  constructor <;> change _≤_ <;> norm_num only[INT_MAX,INT_MIN] <;> omega

private noncomputable def canonical_solver_safety_wit_18 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) ,
forall (PreH1 : (retval = (z_min ((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH2 : (i < n)) (PreH3 : (1 <= k)) (PreH4 : (k <= ((@Zlength Int) (b_data)))) (PreH5 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 200000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (m = ((@Zlength Int) (b_data)))) (PreH11 : (m <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= matched)) (PreH14 : (matched <= m)) (PreH15 : ((0 : Int) <= answer)) (PreH16 : (answer <= ((i - m) + 1))) (PreH17 : (FrequencyTable b_data need_data)) (PreH18 : (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data)) (PreH19 : (TableMatchScore need_data have_data matched)) (PreH20 : (CountedGoodWindows k values b_data ((i - m) + 1) answer)) ,
  (naive_C_Rules.IntArray.full ( &( "need" ) ) 1000001 need_data)
  ** (naive_C_Rules.IntArray.full ( &( "have" ) ) 1000001 have_data)
  ** (naive_C_Rules.IntArray.full a n values)
  ** ((( &( "v" ) )) # Int |-> ((Znth (i - m) values (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "matched" ) )) # Int |-> (matched))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (naive_C_Rules.IntArray.full b m b_data)
|--
  “ ((matched - retval) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (matched - retval)) ”
) ∨
(
forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) ,
forall (PreH1 : (retval = (z_min ((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH2 : (i < n)) (PreH3 : (1 <= k)) (PreH4 : (k <= ((@Zlength Int) (b_data)))) (PreH5 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 200000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (m = ((@Zlength Int) (b_data)))) (PreH11 : (m <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= matched)) (PreH14 : (matched <= m)) (PreH15 : ((0 : Int) <= answer)) (PreH16 : (answer <= ((i - m) + 1))) (PreH17 : (FrequencyTable b_data need_data)) (PreH18 : (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data)) (PreH19 : (TableMatchScore need_data have_data matched)) (PreH20 : (CountedGoodWindows k values b_data ((i - m) + 1) answer)) ,
  (naive_C_Rules.IntArray.full ( &( "need" ) ) 1000001 need_data)
  ** (naive_C_Rules.IntArray.full ( &( "have" ) ) 1000001 have_data)
  ** (naive_C_Rules.IntArray.full a n values)
  ** ((( &( "v" ) )) # Int |-> ((Znth (i - m) values (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "matched" ) )) # Int |-> (matched))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (naive_C_Rules.IntArray.full b m b_data)
|--
  “ ((matched - retval) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (matched - retval)) ”
)

theorem proof_of_solver_safety_wit_18 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_goal.solver_safety_wit_18 := by
  change canonical_solver_safety_wit_18
  unfold canonical_solver_safety_wit_18
  right
  intro values b_data a n b m k need_data have_data i matched answer retval H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20
  have hn:=read_bounds b_data need_data H17 (by omega)
  have hl:=slice_length values (i-m) i (by omega) (by omega)
  have hhave:=read_bounds (sublist (i-m) i values) have_data H18 (by omega)
  have hvi0:0≤Znth i values 0 ∧ Znth i values 0<1000001:=by have hv:=H7 i (by omega);omega
  have hni:=hn _ hvi0
  have hhi:=hhave _ hvi0
  have hvl0:0≤Znth (i-m) values 0 ∧ Znth (i-m) values 0<1000001:=by have hv:=H7 (i-m) (by omega);omega
  have hnl:=hn _ hvl0
  have hhl:=hhave _ hvl0
  have hp:=write_bounds have_data (Znth (i-m) values 0) (Znth (Znth (i-m) values 0) have_data 0-1) (-1) 200001 H18.1 hvl0 (by omega) (fun q hq=>by have hb:=hhave q hq;omega)
  have hpi:=hp _ hvi0
  have hpl:=hp _ hvl0
  have hp2:=write_bounds (replace_Znth (Znth (i-m) values 0) (Znth (Znth (i-m) values 0) have_data 0-1) have_data) (Znth i values 0) (Znth (Znth i values 0) (replace_Znth (Znth (i-m) values 0) (Znth (Znth (i-m) values 0) have_data 0-1) have_data) 0+1) (-2) 200002 (by rw[Zlength_replace_Znth];exact H18.1) hvi0 (by omega) (fun q hq=>by have hb:=hp q hq;omega)
  have hp2i:=hp2 _ hvi0
  have hr1 : -2≤retval ∧ retval≤200002 := by
    rw[H1]
    apply minimum_bounds <;> omega
  intro state hh
  constructor <;> change _≤_ <;> norm_num only[INT_MAX,INT_MIN] <;> omega

private noncomputable def canonical_solver_safety_wit_19 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) ,
forall (PreH1 : (retval = (z_min ((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH2 : (i < n)) (PreH3 : (1 <= k)) (PreH4 : (k <= ((@Zlength Int) (b_data)))) (PreH5 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 200000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (m = ((@Zlength Int) (b_data)))) (PreH11 : (m <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= matched)) (PreH14 : (matched <= m)) (PreH15 : ((0 : Int) <= answer)) (PreH16 : (answer <= ((i - m) + 1))) (PreH17 : (FrequencyTable b_data need_data)) (PreH18 : (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data)) (PreH19 : (TableMatchScore need_data have_data matched)) (PreH20 : (CountedGoodWindows k values b_data ((i - m) + 1) answer)) ,
  (naive_C_Rules.IntArray.full ( &( "have" ) ) 1000001 have_data)
  ** (naive_C_Rules.IntArray.full ( &( "need" ) ) 1000001 need_data)
  ** (naive_C_Rules.IntArray.full a n values)
  ** ((( &( "v" ) )) # Int |-> ((Znth (i - m) values (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "matched" ) )) # Int |-> ((matched - retval)))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (naive_C_Rules.IntArray.full b m b_data)
|--
  “ (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) ”
) ∨
(
forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) ,
forall (PreH1 : (retval = (z_min ((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH2 : (i < n)) (PreH3 : (1 <= k)) (PreH4 : (k <= ((@Zlength Int) (b_data)))) (PreH5 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 200000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (m = ((@Zlength Int) (b_data)))) (PreH11 : (m <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= matched)) (PreH14 : (matched <= m)) (PreH15 : ((0 : Int) <= answer)) (PreH16 : (answer <= ((i - m) + 1))) (PreH17 : (FrequencyTable b_data need_data)) (PreH18 : (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data)) (PreH19 : (TableMatchScore need_data have_data matched)) (PreH20 : (CountedGoodWindows k values b_data ((i - m) + 1) answer)) ,
  (naive_C_Rules.IntArray.full ( &( "have" ) ) 1000001 have_data)
  ** (naive_C_Rules.IntArray.full ( &( "need" ) ) 1000001 need_data)
  ** (naive_C_Rules.IntArray.full a n values)
  ** ((( &( "v" ) )) # Int |-> ((Znth (i - m) values (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "matched" ) )) # Int |-> ((matched - retval)))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (naive_C_Rules.IntArray.full b m b_data)
|--
  “ (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) ”
)

theorem proof_of_solver_safety_wit_19 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_goal.solver_safety_wit_19 := by
  change canonical_solver_safety_wit_19
  unfold canonical_solver_safety_wit_19
  right
  intro values b_data a n b m k need_data have_data i matched answer retval H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20
  have hn:=read_bounds b_data need_data H17 (by omega)
  have hl:=slice_length values (i-m) i (by omega) (by omega)
  have hhave:=read_bounds (sublist (i-m) i values) have_data H18 (by omega)
  have hvi0:0≤Znth i values 0 ∧ Znth i values 0<1000001:=by have hv:=H7 i (by omega);omega
  have hni:=hn _ hvi0
  have hhi:=hhave _ hvi0
  have hvl0:0≤Znth (i-m) values 0 ∧ Znth (i-m) values 0<1000001:=by have hv:=H7 (i-m) (by omega);omega
  have hnl:=hn _ hvl0
  have hhl:=hhave _ hvl0
  have hp:=write_bounds have_data (Znth (i-m) values 0) (Znth (Znth (i-m) values 0) have_data 0-1) (-1) 200001 H18.1 hvl0 (by omega) (fun q hq=>by have hb:=hhave q hq;omega)
  have hpi:=hp _ hvi0
  have hpl:=hp _ hvl0
  have hp2:=write_bounds (replace_Znth (Znth (i-m) values 0) (Znth (Znth (i-m) values 0) have_data 0-1) have_data) (Znth i values 0) (Znth (Znth i values 0) (replace_Znth (Znth (i-m) values 0) (Znth (Znth (i-m) values 0) have_data 0-1) have_data) 0+1) (-2) 200002 (by rw[Zlength_replace_Znth];exact H18.1) hvi0 (by omega) (fun q hq=>by have hb:=hp q hq;omega)
  have hp2i:=hp2 _ hvi0
  have hr1 : -2≤retval ∧ retval≤200002 := by
    rw[H1]
    apply minimum_bounds <;> omega
  intro state hh
  constructor <;> change _≤_ <;> norm_num only[INT_MAX,INT_MIN] <;> omega

private noncomputable def canonical_solver_safety_wit_21 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (z_min ((Znth (Znth (i - m) values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH2 : (retval = (z_min ((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH3 : (i < n)) (PreH4 : (1 <= k)) (PreH5 : (k <= ((@Zlength Int) (b_data)))) (PreH6 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (values)) <= 200000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH10 : (n = ((@Zlength Int) (values)))) (PreH11 : (m = ((@Zlength Int) (b_data)))) (PreH12 : (m <= i)) (PreH13 : (i <= n)) (PreH14 : ((0 : Int) <= matched)) (PreH15 : (matched <= m)) (PreH16 : ((0 : Int) <= answer)) (PreH17 : (answer <= ((i - m) + 1))) (PreH18 : (FrequencyTable b_data need_data)) (PreH19 : (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data)) (PreH20 : (TableMatchScore need_data have_data matched)) (PreH21 : (CountedGoodWindows k values b_data ((i - m) + 1) answer)) ,
  (naive_C_Rules.IntArray.full ( &( "need" ) ) 1000001 need_data)
  ** (naive_C_Rules.IntArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)))
  ** (naive_C_Rules.IntArray.full a n values)
  ** ((( &( "v" ) )) # Int |-> ((Znth (i - m) values (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "matched" ) )) # Int |-> ((matched - retval)))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (naive_C_Rules.IntArray.full b m b_data)
|--
  “ (((matched - retval) + retval_2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((matched - retval) + retval_2)) ”
) ∨
(
forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (z_min ((Znth (Znth (i - m) values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH2 : (retval = (z_min ((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH3 : (i < n)) (PreH4 : (1 <= k)) (PreH5 : (k <= ((@Zlength Int) (b_data)))) (PreH6 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (values)) <= 200000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH10 : (n = ((@Zlength Int) (values)))) (PreH11 : (m = ((@Zlength Int) (b_data)))) (PreH12 : (m <= i)) (PreH13 : (i <= n)) (PreH14 : ((0 : Int) <= matched)) (PreH15 : (matched <= m)) (PreH16 : ((0 : Int) <= answer)) (PreH17 : (answer <= ((i - m) + 1))) (PreH18 : (FrequencyTable b_data need_data)) (PreH19 : (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data)) (PreH20 : (TableMatchScore need_data have_data matched)) (PreH21 : (CountedGoodWindows k values b_data ((i - m) + 1) answer)) ,
  (naive_C_Rules.IntArray.full ( &( "need" ) ) 1000001 need_data)
  ** (naive_C_Rules.IntArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)))
  ** (naive_C_Rules.IntArray.full a n values)
  ** ((( &( "v" ) )) # Int |-> ((Znth (i - m) values (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "matched" ) )) # Int |-> ((matched - retval)))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (naive_C_Rules.IntArray.full b m b_data)
|--
  “ (((matched - retval) + retval_2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((matched - retval) + retval_2)) ”
)

theorem proof_of_solver_safety_wit_21 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_goal.solver_safety_wit_21 := by
  change canonical_solver_safety_wit_21
  unfold canonical_solver_safety_wit_21
  right
  intro values b_data a n b m k need_data have_data i matched answer retval retval_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21
  have hn:=read_bounds b_data need_data H18 (by omega)
  have hl:=slice_length values (i-m) i (by omega) (by omega)
  have hhave:=read_bounds (sublist (i-m) i values) have_data H19 (by omega)
  have hvi0:0≤Znth i values 0 ∧ Znth i values 0<1000001:=by have hv:=H8 i (by omega);omega
  have hni:=hn _ hvi0
  have hhi:=hhave _ hvi0
  have hvl0:0≤Znth (i-m) values 0 ∧ Znth (i-m) values 0<1000001:=by have hv:=H8 (i-m) (by omega);omega
  have hnl:=hn _ hvl0
  have hhl:=hhave _ hvl0
  have hp:=write_bounds have_data (Znth (i-m) values 0) (Znth (Znth (i-m) values 0) have_data 0-1) (-1) 200001 H19.1 hvl0 (by omega) (fun q hq=>by have hb:=hhave q hq;omega)
  have hpi:=hp _ hvi0
  have hpl:=hp _ hvl0
  have hp2:=write_bounds (replace_Znth (Znth (i-m) values 0) (Znth (Znth (i-m) values 0) have_data 0-1) have_data) (Znth i values 0) (Znth (Znth i values 0) (replace_Znth (Znth (i-m) values 0) (Znth (Znth (i-m) values 0) have_data 0-1) have_data) 0+1) (-2) 200002 (by rw[Zlength_replace_Znth];exact H19.1) hvi0 (by omega) (fun q hq=>by have hb:=hp q hq;omega)
  have hp2i:=hp2 _ hvi0
  have hr1 : -2≤retval_2 ∧ retval_2≤200002 := by
    rw[H1]
    apply minimum_bounds <;> omega
  have hr2 : -2≤retval ∧ retval≤200002 := by
    rw[H2]
    apply minimum_bounds <;> omega
  intro state hh
  constructor <;> change _≤_ <;> norm_num only[INT_MAX,INT_MIN] <;> omega

private noncomputable def canonical_solver_safety_wit_22 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 = (z_min ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH2 : (retval_2 = (z_min ((Znth (Znth (i - m) values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH3 : (retval = (z_min ((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH4 : (i < n)) (PreH5 : (1 <= k)) (PreH6 : (k <= ((@Zlength Int) (b_data)))) (PreH7 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH8 : (((@Zlength Int) (values)) <= 200000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH11 : (n = ((@Zlength Int) (values)))) (PreH12 : (m = ((@Zlength Int) (b_data)))) (PreH13 : (m <= i)) (PreH14 : (i <= n)) (PreH15 : ((0 : Int) <= matched)) (PreH16 : (matched <= m)) (PreH17 : ((0 : Int) <= answer)) (PreH18 : (answer <= ((i - m) + 1))) (PreH19 : (FrequencyTable b_data need_data)) (PreH20 : (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data)) (PreH21 : (TableMatchScore need_data have_data matched)) (PreH22 : (CountedGoodWindows k values b_data ((i - m) + 1) answer)) ,
  (naive_C_Rules.IntArray.full ( &( "need" ) ) 1000001 need_data)
  ** (naive_C_Rules.IntArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)))
  ** (naive_C_Rules.IntArray.full a n values)
  ** ((( &( "v" ) )) # Int |-> ((Znth i values (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "matched" ) )) # Int |-> (((matched - retval) + retval_2)))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (naive_C_Rules.IntArray.full b m b_data)
|--
  “ ((((matched - retval) + retval_2) - retval_3) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((matched - retval) + retval_2) - retval_3)) ”
) ∨
(
forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 = (z_min ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH2 : (retval_2 = (z_min ((Znth (Znth (i - m) values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH3 : (retval = (z_min ((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH4 : (i < n)) (PreH5 : (1 <= k)) (PreH6 : (k <= ((@Zlength Int) (b_data)))) (PreH7 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH8 : (((@Zlength Int) (values)) <= 200000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH11 : (n = ((@Zlength Int) (values)))) (PreH12 : (m = ((@Zlength Int) (b_data)))) (PreH13 : (m <= i)) (PreH14 : (i <= n)) (PreH15 : ((0 : Int) <= matched)) (PreH16 : (matched <= m)) (PreH17 : ((0 : Int) <= answer)) (PreH18 : (answer <= ((i - m) + 1))) (PreH19 : (FrequencyTable b_data need_data)) (PreH20 : (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data)) (PreH21 : (TableMatchScore need_data have_data matched)) (PreH22 : (CountedGoodWindows k values b_data ((i - m) + 1) answer)) ,
  (naive_C_Rules.IntArray.full ( &( "need" ) ) 1000001 need_data)
  ** (naive_C_Rules.IntArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)))
  ** (naive_C_Rules.IntArray.full a n values)
  ** ((( &( "v" ) )) # Int |-> ((Znth i values (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "matched" ) )) # Int |-> (((matched - retval) + retval_2)))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (naive_C_Rules.IntArray.full b m b_data)
|--
  “ ((((matched - retval) + retval_2) - retval_3) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((matched - retval) + retval_2) - retval_3)) ”
)

theorem proof_of_solver_safety_wit_22 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_goal.solver_safety_wit_22 := by
  change canonical_solver_safety_wit_22
  unfold canonical_solver_safety_wit_22
  right
  intro values b_data a n b m k need_data have_data i matched answer retval retval_2 retval_3 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22
  have hn:=read_bounds b_data need_data H19 (by omega)
  have hl:=slice_length values (i-m) i (by omega) (by omega)
  have hhave:=read_bounds (sublist (i-m) i values) have_data H20 (by omega)
  have hvi0:0≤Znth i values 0 ∧ Znth i values 0<1000001:=by have hv:=H9 i (by omega);omega
  have hni:=hn _ hvi0
  have hhi:=hhave _ hvi0
  have hvl0:0≤Znth (i-m) values 0 ∧ Znth (i-m) values 0<1000001:=by have hv:=H9 (i-m) (by omega);omega
  have hnl:=hn _ hvl0
  have hhl:=hhave _ hvl0
  have hp:=write_bounds have_data (Znth (i-m) values 0) (Znth (Znth (i-m) values 0) have_data 0-1) (-1) 200001 H20.1 hvl0 (by omega) (fun q hq=>by have hb:=hhave q hq;omega)
  have hpi:=hp _ hvi0
  have hpl:=hp _ hvl0
  have hp2:=write_bounds (replace_Znth (Znth (i-m) values 0) (Znth (Znth (i-m) values 0) have_data 0-1) have_data) (Znth i values 0) (Znth (Znth i values 0) (replace_Znth (Znth (i-m) values 0) (Znth (Znth (i-m) values 0) have_data 0-1) have_data) 0+1) (-2) 200002 (by rw[Zlength_replace_Znth];exact H20.1) hvi0 (by omega) (fun q hq=>by have hb:=hp q hq;omega)
  have hp2i:=hp2 _ hvi0
  have hr1 : -2≤retval_3 ∧ retval_3≤200002 := by
    rw[H1]
    apply minimum_bounds <;> omega
  have hr2 : -2≤retval_2 ∧ retval_2≤200002 := by
    rw[H2]
    apply minimum_bounds <;> omega
  have hr3 : -2≤retval ∧ retval≤200002 := by
    rw[H3]
    apply minimum_bounds <;> omega
  intro state hh
  constructor <;> change _≤_ <;> norm_num only[INT_MAX,INT_MIN] <;> omega

private noncomputable def canonical_solver_safety_wit_23 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 = (z_min ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH2 : (retval_2 = (z_min ((Znth (Znth (i - m) values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH3 : (retval = (z_min ((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH4 : (i < n)) (PreH5 : (1 <= k)) (PreH6 : (k <= ((@Zlength Int) (b_data)))) (PreH7 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH8 : (((@Zlength Int) (values)) <= 200000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH11 : (n = ((@Zlength Int) (values)))) (PreH12 : (m = ((@Zlength Int) (b_data)))) (PreH13 : (m <= i)) (PreH14 : (i <= n)) (PreH15 : ((0 : Int) <= matched)) (PreH16 : (matched <= m)) (PreH17 : ((0 : Int) <= answer)) (PreH18 : (answer <= ((i - m) + 1))) (PreH19 : (FrequencyTable b_data need_data)) (PreH20 : (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data)) (PreH21 : (TableMatchScore need_data have_data matched)) (PreH22 : (CountedGoodWindows k values b_data ((i - m) + 1) answer)) ,
  (naive_C_Rules.IntArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)))
  ** (naive_C_Rules.IntArray.full ( &( "need" ) ) 1000001 need_data)
  ** (naive_C_Rules.IntArray.full a n values)
  ** ((( &( "v" ) )) # Int |-> ((Znth i values (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "matched" ) )) # Int |-> ((((matched - retval) + retval_2) - retval_3)))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (naive_C_Rules.IntArray.full b m b_data)
|--
  “ (((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int)) + 1)) ”
) ∨
(
forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 = (z_min ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH2 : (retval_2 = (z_min ((Znth (Znth (i - m) values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH3 : (retval = (z_min ((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH4 : (i < n)) (PreH5 : (1 <= k)) (PreH6 : (k <= ((@Zlength Int) (b_data)))) (PreH7 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH8 : (((@Zlength Int) (values)) <= 200000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH11 : (n = ((@Zlength Int) (values)))) (PreH12 : (m = ((@Zlength Int) (b_data)))) (PreH13 : (m <= i)) (PreH14 : (i <= n)) (PreH15 : ((0 : Int) <= matched)) (PreH16 : (matched <= m)) (PreH17 : ((0 : Int) <= answer)) (PreH18 : (answer <= ((i - m) + 1))) (PreH19 : (FrequencyTable b_data need_data)) (PreH20 : (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data)) (PreH21 : (TableMatchScore need_data have_data matched)) (PreH22 : (CountedGoodWindows k values b_data ((i - m) + 1) answer)) ,
  (naive_C_Rules.IntArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)))
  ** (naive_C_Rules.IntArray.full ( &( "need" ) ) 1000001 need_data)
  ** (naive_C_Rules.IntArray.full a n values)
  ** ((( &( "v" ) )) # Int |-> ((Znth i values (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "matched" ) )) # Int |-> ((((matched - retval) + retval_2) - retval_3)))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (naive_C_Rules.IntArray.full b m b_data)
|--
  “ (((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int)) + 1)) ”
)

theorem proof_of_solver_safety_wit_23 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_goal.solver_safety_wit_23 := by
  change canonical_solver_safety_wit_23
  unfold canonical_solver_safety_wit_23
  right
  intro values b_data a n b m k need_data have_data i matched answer retval retval_2 retval_3 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22
  have hn:=read_bounds b_data need_data H19 (by omega)
  have hl:=slice_length values (i-m) i (by omega) (by omega)
  have hhave:=read_bounds (sublist (i-m) i values) have_data H20 (by omega)
  have hvi0:0≤Znth i values 0 ∧ Znth i values 0<1000001:=by have hv:=H9 i (by omega);omega
  have hni:=hn _ hvi0
  have hhi:=hhave _ hvi0
  have hvl0:0≤Znth (i-m) values 0 ∧ Znth (i-m) values 0<1000001:=by have hv:=H9 (i-m) (by omega);omega
  have hnl:=hn _ hvl0
  have hhl:=hhave _ hvl0
  have hp:=write_bounds have_data (Znth (i-m) values 0) (Znth (Znth (i-m) values 0) have_data 0-1) (-1) 200001 H20.1 hvl0 (by omega) (fun q hq=>by have hb:=hhave q hq;omega)
  have hpi:=hp _ hvi0
  have hpl:=hp _ hvl0
  have hp2:=write_bounds (replace_Znth (Znth (i-m) values 0) (Znth (Znth (i-m) values 0) have_data 0-1) have_data) (Znth i values 0) (Znth (Znth i values 0) (replace_Znth (Znth (i-m) values 0) (Znth (Znth (i-m) values 0) have_data 0-1) have_data) 0+1) (-2) 200002 (by rw[Zlength_replace_Znth];exact H20.1) hvi0 (by omega) (fun q hq=>by have hb:=hp q hq;omega)
  have hp2i:=hp2 _ hvi0
  have hr1 : -2≤retval_3 ∧ retval_3≤200002 := by
    rw[H1]
    apply minimum_bounds <;> omega
  have hr2 : -2≤retval_2 ∧ retval_2≤200002 := by
    rw[H2]
    apply minimum_bounds <;> omega
  have hr3 : -2≤retval ∧ retval≤200002 := by
    rw[H3]
    apply minimum_bounds <;> omega
  intro state hh
  constructor <;> change _≤_ <;> norm_num only[INT_MAX,INT_MIN] <;> omega

private noncomputable def canonical_solver_safety_wit_25 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (retval_4 = (z_min ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int)) + 1)) (((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)))) (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH2 : (retval_3 = (z_min ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH3 : (retval_2 = (z_min ((Znth (Znth (i - m) values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH4 : (retval = (z_min ((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH5 : (i < n)) (PreH6 : (1 <= k)) (PreH7 : (k <= ((@Zlength Int) (b_data)))) (PreH8 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH9 : (((@Zlength Int) (values)) <= 200000)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH12 : (n = ((@Zlength Int) (values)))) (PreH13 : (m = ((@Zlength Int) (b_data)))) (PreH14 : (m <= i)) (PreH15 : (i <= n)) (PreH16 : ((0 : Int) <= matched)) (PreH17 : (matched <= m)) (PreH18 : ((0 : Int) <= answer)) (PreH19 : (answer <= ((i - m) + 1))) (PreH20 : (FrequencyTable b_data need_data)) (PreH21 : (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data)) (PreH22 : (TableMatchScore need_data have_data matched)) (PreH23 : (CountedGoodWindows k values b_data ((i - m) + 1) answer)) ,
  (naive_C_Rules.IntArray.full ( &( "need" ) ) 1000001 need_data)
  ** (naive_C_Rules.IntArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int)) + 1)) (((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)))))
  ** (naive_C_Rules.IntArray.full a n values)
  ** ((( &( "v" ) )) # Int |-> ((Znth i values (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "matched" ) )) # Int |-> ((((matched - retval) + retval_2) - retval_3)))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (naive_C_Rules.IntArray.full b m b_data)
|--
  “ (((((matched - retval) + retval_2) - retval_3) + retval_4) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((((matched - retval) + retval_2) - retval_3) + retval_4)) ”
) ∨
(
forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (retval_4 = (z_min ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int)) + 1)) (((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)))) (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH2 : (retval_3 = (z_min ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH3 : (retval_2 = (z_min ((Znth (Znth (i - m) values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH4 : (retval = (z_min ((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH5 : (i < n)) (PreH6 : (1 <= k)) (PreH7 : (k <= ((@Zlength Int) (b_data)))) (PreH8 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH9 : (((@Zlength Int) (values)) <= 200000)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH12 : (n = ((@Zlength Int) (values)))) (PreH13 : (m = ((@Zlength Int) (b_data)))) (PreH14 : (m <= i)) (PreH15 : (i <= n)) (PreH16 : ((0 : Int) <= matched)) (PreH17 : (matched <= m)) (PreH18 : ((0 : Int) <= answer)) (PreH19 : (answer <= ((i - m) + 1))) (PreH20 : (FrequencyTable b_data need_data)) (PreH21 : (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data)) (PreH22 : (TableMatchScore need_data have_data matched)) (PreH23 : (CountedGoodWindows k values b_data ((i - m) + 1) answer)) ,
  (naive_C_Rules.IntArray.full ( &( "need" ) ) 1000001 need_data)
  ** (naive_C_Rules.IntArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int)) + 1)) (((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)))))
  ** (naive_C_Rules.IntArray.full a n values)
  ** ((( &( "v" ) )) # Int |-> ((Znth i values (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "matched" ) )) # Int |-> ((((matched - retval) + retval_2) - retval_3)))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (naive_C_Rules.IntArray.full b m b_data)
|--
  “ (((((matched - retval) + retval_2) - retval_3) + retval_4) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((((matched - retval) + retval_2) - retval_3) + retval_4)) ”
)

theorem proof_of_solver_safety_wit_25 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_goal.solver_safety_wit_25 := by
  change canonical_solver_safety_wit_25
  unfold canonical_solver_safety_wit_25
  right
  intro values b_data a n b m k need_data have_data i matched answer retval retval_2 retval_3 retval_4 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23
  have hn:=read_bounds b_data need_data H20 (by omega)
  have hl:=slice_length values (i-m) i (by omega) (by omega)
  have hhave:=read_bounds (sublist (i-m) i values) have_data H21 (by omega)
  have hvi0:0≤Znth i values 0 ∧ Znth i values 0<1000001:=by have hv:=H10 i (by omega);omega
  have hni:=hn _ hvi0
  have hhi:=hhave _ hvi0
  have hvl0:0≤Znth (i-m) values 0 ∧ Znth (i-m) values 0<1000001:=by have hv:=H10 (i-m) (by omega);omega
  have hnl:=hn _ hvl0
  have hhl:=hhave _ hvl0
  have hp:=write_bounds have_data (Znth (i-m) values 0) (Znth (Znth (i-m) values 0) have_data 0-1) (-1) 200001 H21.1 hvl0 (by omega) (fun q hq=>by have hb:=hhave q hq;omega)
  have hpi:=hp _ hvi0
  have hpl:=hp _ hvl0
  have hp2:=write_bounds (replace_Znth (Znth (i-m) values 0) (Znth (Znth (i-m) values 0) have_data 0-1) have_data) (Znth i values 0) (Znth (Znth i values 0) (replace_Znth (Znth (i-m) values 0) (Znth (Znth (i-m) values 0) have_data 0-1) have_data) 0+1) (-2) 200002 (by rw[Zlength_replace_Znth];exact H21.1) hvi0 (by omega) (fun q hq=>by have hb:=hp q hq;omega)
  have hp2i:=hp2 _ hvi0
  have hr1 : -2≤retval_4 ∧ retval_4≤200002 := by
    rw[H1]
    apply minimum_bounds <;> omega
  have hr2 : -2≤retval_3 ∧ retval_3≤200002 := by
    rw[H2]
    apply minimum_bounds <;> omega
  have hr3 : -2≤retval_2 ∧ retval_2≤200002 := by
    rw[H3]
    apply minimum_bounds <;> omega
  have hr4 : -2≤retval ∧ retval≤200002 := by
    rw[H4]
    apply minimum_bounds <;> omega
  intro state hh
  constructor <;> change _≤_ <;> norm_num only[INT_MAX,INT_MIN] <;> omega

private noncomputable def canonical_solver_entail_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) ,
forall (PreH1 : (1 <= k)) (PreH2 : (k <= ((@Zlength Int) (b_data)))) (PreH3 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH4 : (((@Zlength Int) (values)) <= 200000)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth i b_data (0 : Int))) ∧ ((Znth i b_data (0 : Int)) <= 1000000)))) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : (m = ((@Zlength Int) (b_data)))) ,
  (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.full b m b_data)
  ** (naive_C_Rules.IntArray.full ( &( "need" ) ) 1000001 ((@repeat_Z Int) ((0 : Int)) (1000001)))
  ** (naive_C_Rules.IntArray.full ( &( "have" ) ) 1000001 ((@repeat_Z Int) ((0 : Int)) (1000001)))
|--
  EX need_data : (List Int),
  “ (1 <= k) ” &&
  “ (k <= ((@Zlength Int) (b_data))) ” &&
  “ (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (m = ((@Zlength Int) (b_data))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (FrequencyTable ((@sublist Int) ((0 : Int)) ((0 : Int)) (b_data)) need_data) ”
  &&  (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.full b m b_data)
  ** (naive_C_Rules.IntArray.full ( &( "need" ) ) 1000001 need_data)
  ** (naive_C_Rules.IntArray.full ( &( "have" ) ) 1000001 ((@repeat_Z Int) ((0 : Int)) (1000001)))
) ∨
(
forall (values : (List Int)) (b_data : (List Int)) (n : Int) (m : Int) (k : Int) ,
forall (PreH1 : (1 <= k)) (PreH2 : (k <= ((@Zlength Int) (b_data)))) (PreH3 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH4 : (((@Zlength Int) (values)) <= 200000)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth i b_data (0 : Int))) ∧ ((Znth i b_data (0 : Int)) <= 1000000)))) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : (m = ((@Zlength Int) (b_data)))) ,
  TT && emp 
|--
  “ (FrequencyTable ((@sublist Int) ((0 : Int)) ((0 : Int)) (b_data)) ((@repeat_Z Int) ((0 : Int)) (1000001))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_goal.solver_entail_wit_1 := by
  change canonical_solver_entail_wit_1
  unfold canonical_solver_entail_wit_1
  right
  intro values b_data n m k H1 H2 H3 H4 H5 H6 H7 H8
  intro state hh
  exact ⟨frequency_empty b_data,hh.2⟩

private noncomputable def canonical_solver_entail_wit_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (i : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Int) (b_data)))) (PreH4 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 200000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (m = ((@Zlength Int) (b_data)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : (FrequencyTable ((@sublist Int) ((0 : Int)) (i) (b_data)) need_data)) ,
  (naive_C_Rules.IntArray.full ( &( "need" ) ) 1000001 ((@replace_Znth Int) ((Znth i b_data (0 : Int))) (((Znth (Znth i b_data (0 : Int)) need_data (0 : Int)) + 1)) (need_data)))
  ** (naive_C_Rules.IntArray.full b m b_data)
  ** (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.full ( &( "have" ) ) 1000001 ((@repeat_Z Int) ((0 : Int)) (1000001)))
|--
  EX need_data_2 : (List Int),
  “ (1 <= k) ” &&
  “ (k <= ((@Zlength Int) (b_data))) ” &&
  “ (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (m = ((@Zlength Int) (b_data))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= m) ” &&
  “ (FrequencyTable ((@sublist Int) ((0 : Int)) ((i + 1)) (b_data)) need_data_2) ”
  &&  (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.full b m b_data)
  ** (naive_C_Rules.IntArray.full ( &( "need" ) ) 1000001 need_data_2)
  ** (naive_C_Rules.IntArray.full ( &( "have" ) ) 1000001 ((@repeat_Z Int) ((0 : Int)) (1000001)))
) ∨
(
forall (values : (List Int)) (b_data : (List Int)) (n : Int) (m : Int) (k : Int) (need_data : (List Int)) (i : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Int) (b_data)))) (PreH4 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 200000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (m = ((@Zlength Int) (b_data)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : (FrequencyTable ((@sublist Int) ((0 : Int)) (i) (b_data)) need_data)) ,
  TT && emp 
|--
  “ (FrequencyTable ((@sublist Int) ((0 : Int)) ((i + 1)) (b_data)) ((@replace_Znth Int) ((Znth i b_data (0 : Int))) (((Znth (Znth i b_data (0 : Int)) need_data (0 : Int)) + 1)) (need_data))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_goal.solver_entail_wit_2 := by
  change canonical_solver_entail_wit_2
  unfold canonical_solver_entail_wit_2
  right
  intro values b_data n m k need_data i H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12
  have hv:=H7 i (by omega)
  intro state hh
  exact ⟨frequency_prefix_step b_data need_data i (by omega) (by omega) H12,hh.2⟩

private noncomputable def canonical_solver_entail_wit_3 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (i : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Int) (b_data)))) (PreH4 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 200000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (m = ((@Zlength Int) (b_data)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : (FrequencyTable ((@sublist Int) ((0 : Int)) (i) (b_data)) need_data)) ,
  (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.full b m b_data)
  ** (naive_C_Rules.IntArray.full ( &( "need" ) ) 1000001 need_data)
  ** (naive_C_Rules.IntArray.full ( &( "have" ) ) 1000001 ((@repeat_Z Int) ((0 : Int)) (1000001)))
|--
  EX need_data_2 : (List Int), EX have_data : (List Int),
  “ (1 <= k) ” &&
  “ (k <= ((@Zlength Int) (b_data))) ” &&
  “ (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (m = ((@Zlength Int) (b_data))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= m) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) = (0 : Int)) ” &&
  “ (FrequencyTable b_data need_data_2) ” &&
  “ (FrequencyTable ((@sublist Int) ((0 : Int)) ((0 : Int)) (values)) have_data) ” &&
  “ (TableMatchScore need_data_2 have_data (0 : Int)) ”
  &&  (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.full b m b_data)
  ** (naive_C_Rules.IntArray.full ( &( "need" ) ) 1000001 need_data_2)
  ** (naive_C_Rules.IntArray.full ( &( "have" ) ) 1000001 have_data)
) ∨
(
forall (values : (List Int)) (b_data : (List Int)) (n : Int) (m : Int) (k : Int) (need_data : (List Int)) (i : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Int) (b_data)))) (PreH4 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 200000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (m = ((@Zlength Int) (b_data)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : (FrequencyTable ((@sublist Int) ((0 : Int)) (i) (b_data)) need_data)) ,
  TT && emp 
|--
  “ (TableMatchScore need_data ((@repeat_Z Int) ((0 : Int)) (1000001)) (0 : Int)) ” &&
  “ (FrequencyTable ((@sublist Int) ((0 : Int)) ((0 : Int)) (values)) ((@repeat_Z Int) ((0 : Int)) (1000001))) ” &&
  “ (FrequencyTable b_data need_data) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_goal.solver_entail_wit_3 := by
  change canonical_solver_entail_wit_3
  unfold canonical_solver_entail_wit_3
  right
  intro values b_data n m k need_data i H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12
  have hi:i=Zlength b_data:=by omega
  rw[sublist_self b_data i hi] at H12
  intro state hh
  exact ⟨match_zero b_data need_data H12,frequency_empty values,H12,hh.2⟩

private noncomputable def canonical_solver_entail_wit_4 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (z_min ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) have_data (0 : Int)) + 1)) (have_data)) (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH2 : (retval = (z_min ((Znth (Znth i values (0 : Int)) have_data (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH3 : (i < m)) (PreH4 : (1 <= k)) (PreH5 : (k <= ((@Zlength Int) (b_data)))) (PreH6 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (values)) <= 200000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH10 : (n = ((@Zlength Int) (values)))) (PreH11 : (m = ((@Zlength Int) (b_data)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= m)) (PreH14 : ((0 : Int) <= matched)) (PreH15 : (matched <= i)) (PreH16 : (answer = (0 : Int))) (PreH17 : (FrequencyTable b_data need_data)) (PreH18 : (FrequencyTable ((@sublist Int) ((0 : Int)) (i) (values)) have_data)) (PreH19 : (TableMatchScore need_data have_data matched)) ,
  (naive_C_Rules.IntArray.full ( &( "need" ) ) 1000001 need_data)
  ** (naive_C_Rules.IntArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) have_data (0 : Int)) + 1)) (have_data)))
  ** (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.full b m b_data)
|--
  EX need_data_2 : (List Int), EX have_data_2 : (List Int),
  “ (1 <= k) ” &&
  “ (k <= ((@Zlength Int) (b_data))) ” &&
  “ (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (m = ((@Zlength Int) (b_data))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= m) ” &&
  “ ((0 : Int) <= ((matched - retval) + retval_2)) ” &&
  “ (((matched - retval) + retval_2) <= (i + 1)) ” &&
  “ (answer = (0 : Int)) ” &&
  “ (FrequencyTable b_data need_data_2) ” &&
  “ (FrequencyTable ((@sublist Int) ((0 : Int)) ((i + 1)) (values)) have_data_2) ” &&
  “ (TableMatchScore need_data_2 have_data_2 ((matched - retval) + retval_2)) ”
  &&  (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.full b m b_data)
  ** (naive_C_Rules.IntArray.full ( &( "need" ) ) 1000001 need_data_2)
  ** (naive_C_Rules.IntArray.full ( &( "have" ) ) 1000001 have_data_2)
) ∨
(
forall (values : (List Int)) (b_data : (List Int)) (n : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (z_min ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) have_data (0 : Int)) + 1)) (have_data)) (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH2 : (retval = (z_min ((Znth (Znth i values (0 : Int)) have_data (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH3 : (i < m)) (PreH4 : (1 <= k)) (PreH5 : (k <= ((@Zlength Int) (b_data)))) (PreH6 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (values)) <= 200000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH10 : (n = ((@Zlength Int) (values)))) (PreH11 : (m = ((@Zlength Int) (b_data)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= m)) (PreH14 : ((0 : Int) <= matched)) (PreH15 : (matched <= i)) (PreH16 : (answer = (0 : Int))) (PreH17 : (FrequencyTable b_data need_data)) (PreH18 : (FrequencyTable ((@sublist Int) ((0 : Int)) (i) (values)) have_data)) (PreH19 : (TableMatchScore need_data have_data matched)) ,
  TT && emp 
|--
  “ (TableMatchScore need_data ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) have_data (0 : Int)) + 1)) (have_data)) ((matched - retval) + retval_2)) ” &&
  “ (FrequencyTable ((@sublist Int) ((0 : Int)) ((i + 1)) (values)) ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) have_data (0 : Int)) + 1)) (have_data))) ” &&
  “ (((matched - retval) + retval_2) <= (i + 1)) ” &&
  “ ((0 : Int) <= ((matched - retval) + retval_2)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_goal.solver_entail_wit_4 := by
  change canonical_solver_entail_wit_4
  unfold canonical_solver_entail_wit_4
  right
  intro values b_data n m k need_data have_data i matched answer retval retval_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19
  have hv:=H8 i (by omega)
  have hf:=frequency_prefix_step values have_data i (by omega) (by omega) H18
  have hs:=score_write need_data have_data matched (Znth i values 0) (Znth (Znth i values 0) have_data 0+1) retval retval_2 H18.1 (by omega) H19 H2 H1
  have hb:=score_bounds b_data _ need_data _ _ H17 hf hs (slice_bounds values 0 (i+1) (by omega) (by omega) H8)
  have hl:=slice_length values 0 (i+1) (by omega) (by omega)
  intro state hh
  exact ⟨hs,hf,by change _≤_;omega,hb.1,hh.2⟩

private noncomputable def canonical_solver_entail_wit_5_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) ,
forall (PreH1 : (matched >= k)) (PreH2 : (i >= m)) (PreH3 : (1 <= k)) (PreH4 : (k <= ((@Zlength Int) (b_data)))) (PreH5 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 200000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (m = ((@Zlength Int) (b_data)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= m)) (PreH13 : ((0 : Int) <= matched)) (PreH14 : (matched <= i)) (PreH15 : (answer = (0 : Int))) (PreH16 : (FrequencyTable b_data need_data)) (PreH17 : (FrequencyTable ((@sublist Int) ((0 : Int)) (i) (values)) have_data)) (PreH18 : (TableMatchScore need_data have_data matched)) ,
  (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.full b m b_data)
  ** (naive_C_Rules.IntArray.full ( &( "need" ) ) 1000001 need_data)
  ** (naive_C_Rules.IntArray.full ( &( "have" ) ) 1000001 have_data)
|--
  EX need_data_2 : (List Int), EX have_data_2 : (List Int),
  “ (1 <= k) ” &&
  “ (k <= ((@Zlength Int) (b_data))) ” &&
  “ (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (m = ((@Zlength Int) (b_data))) ” &&
  “ (m <= m) ” &&
  “ (m <= n) ” &&
  “ ((0 : Int) <= matched) ” &&
  “ (matched <= m) ” &&
  “ ((0 : Int) <= (answer + 1)) ” &&
  “ ((answer + 1) <= ((m - m) + 1)) ” &&
  “ (FrequencyTable b_data need_data_2) ” &&
  “ (FrequencyTable ((@sublist Int) ((m - m)) (m) (values)) have_data_2) ” &&
  “ (TableMatchScore need_data_2 have_data_2 matched) ” &&
  “ (CountedGoodWindows k values b_data ((m - m) + 1) (answer + 1)) ”
  &&  (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.full b m b_data)
  ** (naive_C_Rules.IntArray.full ( &( "need" ) ) 1000001 need_data_2)
  ** (naive_C_Rules.IntArray.full ( &( "have" ) ) 1000001 have_data_2)
) ∨
(
forall (values : (List Int)) (b_data : (List Int)) (n : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) ,
forall (PreH1 : (matched >= k)) (PreH2 : (i >= m)) (PreH3 : (1 <= k)) (PreH4 : (k <= ((@Zlength Int) (b_data)))) (PreH5 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 200000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (m = ((@Zlength Int) (b_data)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= m)) (PreH13 : ((0 : Int) <= matched)) (PreH14 : (matched <= i)) (PreH15 : (answer = (0 : Int))) (PreH16 : (FrequencyTable b_data need_data)) (PreH17 : (FrequencyTable ((@sublist Int) ((0 : Int)) (i) (values)) have_data)) (PreH18 : (TableMatchScore need_data have_data matched)) ,
  TT && emp 
|--
  “ (CountedGoodWindows k values b_data ((m - m) + 1) ((0 : Int) + 1)) ” &&
  “ (FrequencyTable ((@sublist Int) ((m - m)) (m) (values)) have_data) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_5_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_goal.solver_entail_wit_5_1 := by
  change canonical_solver_entail_wit_5_1
  unfold canonical_solver_entail_wit_5_1
  right
  intro values b_data n m k need_data have_data i matched answer H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18
  have hi:i=m:=by omega
  subst i
  have ht:=window_test b_data values need_data have_data 0 m k matched (by omega) (by omega) (by omega) H8 H16 H17 H18
  have hc:=counted_step k values b_data 0 0 (le_refl _) (counted_zero k values b_data)
  simp only[Int.zero_add] at hc
  rw[←H10,Int.zero_add] at hc
  rw[if_pos (ht.mpr H1)] at hc
  simp only[Int.sub_self]
  intro state hh
  exact ⟨hc,H17,hh.2⟩

private noncomputable def canonical_solver_entail_wit_5_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) ,
forall (PreH1 : (matched < k)) (PreH2 : (i >= m)) (PreH3 : (1 <= k)) (PreH4 : (k <= ((@Zlength Int) (b_data)))) (PreH5 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 200000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (m = ((@Zlength Int) (b_data)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= m)) (PreH13 : ((0 : Int) <= matched)) (PreH14 : (matched <= i)) (PreH15 : (answer = (0 : Int))) (PreH16 : (FrequencyTable b_data need_data)) (PreH17 : (FrequencyTable ((@sublist Int) ((0 : Int)) (i) (values)) have_data)) (PreH18 : (TableMatchScore need_data have_data matched)) ,
  (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.full b m b_data)
  ** (naive_C_Rules.IntArray.full ( &( "need" ) ) 1000001 need_data)
  ** (naive_C_Rules.IntArray.full ( &( "have" ) ) 1000001 have_data)
|--
  EX need_data_2 : (List Int), EX have_data_2 : (List Int),
  “ (1 <= k) ” &&
  “ (k <= ((@Zlength Int) (b_data))) ” &&
  “ (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (m = ((@Zlength Int) (b_data))) ” &&
  “ (m <= m) ” &&
  “ (m <= n) ” &&
  “ ((0 : Int) <= matched) ” &&
  “ (matched <= m) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= ((m - m) + 1)) ” &&
  “ (FrequencyTable b_data need_data_2) ” &&
  “ (FrequencyTable ((@sublist Int) ((m - m)) (m) (values)) have_data_2) ” &&
  “ (TableMatchScore need_data_2 have_data_2 matched) ” &&
  “ (CountedGoodWindows k values b_data ((m - m) + 1) answer) ”
  &&  (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.full b m b_data)
  ** (naive_C_Rules.IntArray.full ( &( "need" ) ) 1000001 need_data_2)
  ** (naive_C_Rules.IntArray.full ( &( "have" ) ) 1000001 have_data_2)
) ∨
(
forall (values : (List Int)) (b_data : (List Int)) (n : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) ,
forall (PreH1 : (matched < k)) (PreH2 : (i >= m)) (PreH3 : (1 <= k)) (PreH4 : (k <= ((@Zlength Int) (b_data)))) (PreH5 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 200000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (m = ((@Zlength Int) (b_data)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= m)) (PreH13 : ((0 : Int) <= matched)) (PreH14 : (matched <= i)) (PreH15 : (answer = (0 : Int))) (PreH16 : (FrequencyTable b_data need_data)) (PreH17 : (FrequencyTable ((@sublist Int) ((0 : Int)) (i) (values)) have_data)) (PreH18 : (TableMatchScore need_data have_data matched)) ,
  TT && emp 
|--
  “ (CountedGoodWindows k values b_data ((m - m) + 1) (0 : Int)) ” &&
  “ (FrequencyTable ((@sublist Int) ((m - m)) (m) (values)) have_data) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_5_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_goal.solver_entail_wit_5_2 := by
  change canonical_solver_entail_wit_5_2
  unfold canonical_solver_entail_wit_5_2
  right
  intro values b_data n m k need_data have_data i matched answer H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18
  have hi:i=m:=by omega
  subst i
  have ht:=window_test b_data values need_data have_data 0 m k matched (by omega) (by omega) (by omega) H8 H16 H17 H18
  have hc:=counted_step k values b_data 0 0 (le_refl _) (counted_zero k values b_data)
  simp only[Int.zero_add] at hc
  rw[←H10,Int.zero_add] at hc
  rw[if_neg (fun h=>by have hh:=ht.mp h;omega)] at hc
  simp only[Int.sub_self]
  intro state hh
  exact ⟨hc,H17,hh.2⟩

private noncomputable def canonical_solver_entail_wit_6_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (((((matched - retval) + retval_2) - retval_3) + retval_4) >= k)) (PreH2 : (retval_4 = (z_min ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int)) + 1)) (((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)))) (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH3 : (retval_3 = (z_min ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH4 : (retval_2 = (z_min ((Znth (Znth (i - m) values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH5 : (retval = (z_min ((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH6 : (i < n)) (PreH7 : (1 <= k)) (PreH8 : (k <= ((@Zlength Int) (b_data)))) (PreH9 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (values)) <= 200000)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH13 : (n = ((@Zlength Int) (values)))) (PreH14 : (m = ((@Zlength Int) (b_data)))) (PreH15 : (m <= i)) (PreH16 : (i <= n)) (PreH17 : ((0 : Int) <= matched)) (PreH18 : (matched <= m)) (PreH19 : ((0 : Int) <= answer)) (PreH20 : (answer <= ((i - m) + 1))) (PreH21 : (FrequencyTable b_data need_data)) (PreH22 : (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data)) (PreH23 : (TableMatchScore need_data have_data matched)) (PreH24 : (CountedGoodWindows k values b_data ((i - m) + 1) answer)) ,
  (naive_C_Rules.IntArray.full ( &( "need" ) ) 1000001 need_data)
  ** (naive_C_Rules.IntArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int)) + 1)) (((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)))))
  ** (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.full b m b_data)
|--
  EX need_data_2 : (List Int), EX have_data_2 : (List Int),
  “ (1 <= k) ” &&
  “ (k <= ((@Zlength Int) (b_data))) ” &&
  “ (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (m = ((@Zlength Int) (b_data))) ” &&
  “ (m <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= ((((matched - retval) + retval_2) - retval_3) + retval_4)) ” &&
  “ (((((matched - retval) + retval_2) - retval_3) + retval_4) <= m) ” &&
  “ ((0 : Int) <= (answer + 1)) ” &&
  “ ((answer + 1) <= (((i + 1) - m) + 1)) ” &&
  “ (FrequencyTable b_data need_data_2) ” &&
  “ (FrequencyTable ((@sublist Int) (((i + 1) - m)) ((i + 1)) (values)) have_data_2) ” &&
  “ (TableMatchScore need_data_2 have_data_2 ((((matched - retval) + retval_2) - retval_3) + retval_4)) ” &&
  “ (CountedGoodWindows k values b_data (((i + 1) - m) + 1) (answer + 1)) ”
  &&  (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.full b m b_data)
  ** (naive_C_Rules.IntArray.full ( &( "need" ) ) 1000001 need_data_2)
  ** (naive_C_Rules.IntArray.full ( &( "have" ) ) 1000001 have_data_2)
) ∨
(
forall (values : (List Int)) (b_data : (List Int)) (n : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (((((matched - retval) + retval_2) - retval_3) + retval_4) >= k)) (PreH2 : (retval_4 = (z_min ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int)) + 1)) (((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)))) (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH3 : (retval_3 = (z_min ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH4 : (retval_2 = (z_min ((Znth (Znth (i - m) values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH5 : (retval = (z_min ((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH6 : (i < n)) (PreH7 : (1 <= k)) (PreH8 : (k <= ((@Zlength Int) (b_data)))) (PreH9 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (values)) <= 200000)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH13 : (n = ((@Zlength Int) (values)))) (PreH14 : (m = ((@Zlength Int) (b_data)))) (PreH15 : (m <= i)) (PreH16 : (i <= n)) (PreH17 : ((0 : Int) <= matched)) (PreH18 : (matched <= m)) (PreH19 : ((0 : Int) <= answer)) (PreH20 : (answer <= ((i - m) + 1))) (PreH21 : (FrequencyTable b_data need_data)) (PreH22 : (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data)) (PreH23 : (TableMatchScore need_data have_data matched)) (PreH24 : (CountedGoodWindows k values b_data ((i - m) + 1) answer)) ,
  TT && emp 
|--
  “ (CountedGoodWindows k values b_data (((i + 1) - m) + 1) (answer + 1)) ” &&
  “ (TableMatchScore need_data ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int)) + 1)) (((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)))) ((((matched - retval) + retval_2) - retval_3) + retval_4)) ” &&
  “ (FrequencyTable ((@sublist Int) (((i + 1) - m)) ((i + 1)) (values)) ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int)) + 1)) (((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data))))) ” &&
  “ (((((matched - retval) + retval_2) - retval_3) + retval_4) <= m) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_6_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_goal.solver_entail_wit_6_1 := by
  change canonical_solver_entail_wit_6_1
  unfold canonical_solver_entail_wit_6_1
  right
  intro values b_data n m k need_data have_data i matched answer retval retval_2 retval_3 retval_4 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24
  have hvl:0≤Znth (i-m) values 0 ∧ Znth (i-m) values 0<1000001:=by have hv:=H11 (i-m) (by omega);omega
  have hvi:0≤Znth i values 0 ∧ Znth i values 0<1000001:=by have hv:=H11 i (by omega);omega
  let popped:=replace_Znth (Znth (i-m) values 0) (Znth (Znth (i-m) values 0) have_data 0-1) have_data
  have hs1:=score_write need_data have_data matched (Znth (i-m) values 0) (Znth (Znth (i-m) values 0) have_data 0-1) retval retval_2 H22.1 hvl H23 H5 H4
  have hp:Zlength popped=1000001:=by dsimp only[popped];rw[Zlength_replace_Znth];exact H22.1
  have hs2:=score_write need_data popped (matched-retval+retval_2) (Znth i values 0) (Znth (Znth i values 0) popped 0+1) retval_3 retval_4 hp hvi hs1 H3 H2
  have hf:=window_slide values have_data (i-m) i (by omega) (by omega) hvl hvi H22
  rw[show i-m+1=i+1-m by omega] at hf
  have hb:=score_bounds b_data _ need_data _ _ H21 hf hs2 (slice_bounds values (i+1-m) (i+1) (by omega) (by omega) H11)
  have hl:=slice_length values (i+1-m) (i+1) (by omega) (by omega)
  have ht:=window_test b_data values need_data _ (i+1-m) (i+1) k _ (by omega) (by omega) (by omega) H12 H21 hf hs2
  have hc:=counted_step k values b_data (i-m+1) answer (by omega) H24
  rw[←H14,show i-m+1=i+1-m by omega,show i+1-m+m=i+1 by omega] at hc
  rw[if_pos (ht.mpr H1)] at hc
  intro state hh
  exact ⟨hc,hs2,hf,by change _≤_;omega,hh.2⟩

private noncomputable def canonical_solver_entail_wit_6_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (((((matched - retval) + retval_2) - retval_3) + retval_4) < k)) (PreH2 : (retval_4 = (z_min ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int)) + 1)) (((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)))) (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH3 : (retval_3 = (z_min ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH4 : (retval_2 = (z_min ((Znth (Znth (i - m) values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH5 : (retval = (z_min ((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH6 : (i < n)) (PreH7 : (1 <= k)) (PreH8 : (k <= ((@Zlength Int) (b_data)))) (PreH9 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (values)) <= 200000)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH13 : (n = ((@Zlength Int) (values)))) (PreH14 : (m = ((@Zlength Int) (b_data)))) (PreH15 : (m <= i)) (PreH16 : (i <= n)) (PreH17 : ((0 : Int) <= matched)) (PreH18 : (matched <= m)) (PreH19 : ((0 : Int) <= answer)) (PreH20 : (answer <= ((i - m) + 1))) (PreH21 : (FrequencyTable b_data need_data)) (PreH22 : (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data)) (PreH23 : (TableMatchScore need_data have_data matched)) (PreH24 : (CountedGoodWindows k values b_data ((i - m) + 1) answer)) ,
  (naive_C_Rules.IntArray.full ( &( "need" ) ) 1000001 need_data)
  ** (naive_C_Rules.IntArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int)) + 1)) (((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)))))
  ** (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.full b m b_data)
|--
  EX need_data_2 : (List Int), EX have_data_2 : (List Int),
  “ (1 <= k) ” &&
  “ (k <= ((@Zlength Int) (b_data))) ” &&
  “ (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (m = ((@Zlength Int) (b_data))) ” &&
  “ (m <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= ((((matched - retval) + retval_2) - retval_3) + retval_4)) ” &&
  “ (((((matched - retval) + retval_2) - retval_3) + retval_4) <= m) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= (((i + 1) - m) + 1)) ” &&
  “ (FrequencyTable b_data need_data_2) ” &&
  “ (FrequencyTable ((@sublist Int) (((i + 1) - m)) ((i + 1)) (values)) have_data_2) ” &&
  “ (TableMatchScore need_data_2 have_data_2 ((((matched - retval) + retval_2) - retval_3) + retval_4)) ” &&
  “ (CountedGoodWindows k values b_data (((i + 1) - m) + 1) answer) ”
  &&  (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.full b m b_data)
  ** (naive_C_Rules.IntArray.full ( &( "need" ) ) 1000001 need_data_2)
  ** (naive_C_Rules.IntArray.full ( &( "have" ) ) 1000001 have_data_2)
) ∨
(
forall (values : (List Int)) (b_data : (List Int)) (n : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (((((matched - retval) + retval_2) - retval_3) + retval_4) < k)) (PreH2 : (retval_4 = (z_min ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int)) + 1)) (((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)))) (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH3 : (retval_3 = (z_min ((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth i values (0 : Int)) need_data (0 : Int)))))) (PreH4 : (retval_2 = (z_min ((Znth (Znth (i - m) values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH5 : (retval = (z_min ((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int))) ((Znth (Znth (i - m) values (0 : Int)) need_data (0 : Int)))))) (PreH6 : (i < n)) (PreH7 : (1 <= k)) (PreH8 : (k <= ((@Zlength Int) (b_data)))) (PreH9 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (values)) <= 200000)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH13 : (n = ((@Zlength Int) (values)))) (PreH14 : (m = ((@Zlength Int) (b_data)))) (PreH15 : (m <= i)) (PreH16 : (i <= n)) (PreH17 : ((0 : Int) <= matched)) (PreH18 : (matched <= m)) (PreH19 : ((0 : Int) <= answer)) (PreH20 : (answer <= ((i - m) + 1))) (PreH21 : (FrequencyTable b_data need_data)) (PreH22 : (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data)) (PreH23 : (TableMatchScore need_data have_data matched)) (PreH24 : (CountedGoodWindows k values b_data ((i - m) + 1) answer)) ,
  TT && emp 
|--
  “ (CountedGoodWindows k values b_data (((i + 1) - m) + 1) answer) ” &&
  “ (TableMatchScore need_data ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int)) + 1)) (((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)))) ((((matched - retval) + retval_2) - retval_3) + retval_4)) ” &&
  “ (FrequencyTable ((@sublist Int) (((i + 1) - m)) ((i + 1)) (values)) ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) ((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data)) (0 : Int)) + 1)) (((@replace_Znth Int) ((Znth (i - m) values (0 : Int))) (((Znth (Znth (i - m) values (0 : Int)) have_data (0 : Int)) - 1)) (have_data))))) ” &&
  “ ((0 : Int) <= ((((matched - retval) + retval_2) - retval_3) + retval_4)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_6_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_goal.solver_entail_wit_6_2 := by
  change canonical_solver_entail_wit_6_2
  unfold canonical_solver_entail_wit_6_2
  right
  intro values b_data n m k need_data have_data i matched answer retval retval_2 retval_3 retval_4 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24
  have hvl:0≤Znth (i-m) values 0 ∧ Znth (i-m) values 0<1000001:=by have hv:=H11 (i-m) (by omega);omega
  have hvi:0≤Znth i values 0 ∧ Znth i values 0<1000001:=by have hv:=H11 i (by omega);omega
  let popped:=replace_Znth (Znth (i-m) values 0) (Znth (Znth (i-m) values 0) have_data 0-1) have_data
  have hs1:=score_write need_data have_data matched (Znth (i-m) values 0) (Znth (Znth (i-m) values 0) have_data 0-1) retval retval_2 H22.1 hvl H23 H5 H4
  have hp:Zlength popped=1000001:=by dsimp only[popped];rw[Zlength_replace_Znth];exact H22.1
  have hs2:=score_write need_data popped (matched-retval+retval_2) (Znth i values 0) (Znth (Znth i values 0) popped 0+1) retval_3 retval_4 hp hvi hs1 H3 H2
  have hf:=window_slide values have_data (i-m) i (by omega) (by omega) hvl hvi H22
  rw[show i-m+1=i+1-m by omega] at hf
  have hb:=score_bounds b_data _ need_data _ _ H21 hf hs2 (slice_bounds values (i+1-m) (i+1) (by omega) (by omega) H11)
  have hl:=slice_length values (i+1-m) (i+1) (by omega) (by omega)
  have ht:=window_test b_data values need_data _ (i+1-m) (i+1) k _ (by omega) (by omega) (by omega) H12 H21 hf hs2
  have hc:=counted_step k values b_data (i-m+1) answer (by omega) H24
  rw[←H14,show i-m+1=i+1-m by omega,show i+1-m+m=i+1 by omega] at hc
  rw[if_neg (fun h=>by have hx:=ht.mp h;omega),Int.add_zero] at hc
  intro state hh
  exact ⟨hc,hs2,hf,by change _≤_;omega,hh.2⟩

private noncomputable def canonical_solver_entail_wit_7 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Int) (b_data)))) (PreH4 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 200000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (m = ((@Zlength Int) (b_data)))) (PreH10 : (m <= i)) (PreH11 : (i <= n)) (PreH12 : ((0 : Int) <= matched)) (PreH13 : (matched <= m)) (PreH14 : ((0 : Int) <= answer)) (PreH15 : (answer <= ((i - m) + 1))) (PreH16 : (FrequencyTable b_data need_data)) (PreH17 : (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data)) (PreH18 : (TableMatchScore need_data have_data matched)) (PreH19 : (CountedGoodWindows k values b_data ((i - m) + 1) answer)) ,
  (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.full b m b_data)
  ** (naive_C_Rules.IntArray.full ( &( "need" ) ) 1000001 need_data)
  ** (naive_C_Rules.IntArray.full ( &( "have" ) ) 1000001 have_data)
|--
  EX need_data_2 : (List Int), EX original_have : (List Int), EX have_data_2 : (List Int),
  “ (1 <= k) ” &&
  “ (k <= ((@Zlength Int) (b_data))) ” &&
  “ (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (m = ((@Zlength Int) (b_data))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= matched) ” &&
  “ (matched <= m) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= ((n - m) + 1)) ” &&
  “ (FrequencyTable b_data need_data_2) ” &&
  “ (FrequencyTable ((@sublist Int) ((n - m)) (n) (values)) original_have) ” &&
  “ (ClearedByPrefix original_have values (0 : Int) have_data_2) ” &&
  “ (TableMatchScore need_data_2 original_have matched) ” &&
  “ (CountedGoodWindows k values b_data ((n - m) + 1) answer) ”
  &&  (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.full b m b_data)
  ** (naive_C_Rules.IntArray.full ( &( "need" ) ) 1000001 need_data_2)
  ** (naive_C_Rules.IntArray.full ( &( "have" ) ) 1000001 have_data_2)
) ∨
(
forall (values : (List Int)) (b_data : (List Int)) (n : Int) (m : Int) (k : Int) (need_data : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Int) (b_data)))) (PreH4 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 200000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (m = ((@Zlength Int) (b_data)))) (PreH10 : (m <= i)) (PreH11 : (i <= n)) (PreH12 : ((0 : Int) <= matched)) (PreH13 : (matched <= m)) (PreH14 : ((0 : Int) <= answer)) (PreH15 : (answer <= ((i - m) + 1))) (PreH16 : (FrequencyTable b_data need_data)) (PreH17 : (FrequencyTable ((@sublist Int) ((i - m)) (i) (values)) have_data)) (PreH18 : (TableMatchScore need_data have_data matched)) (PreH19 : (CountedGoodWindows k values b_data ((i - m) + 1) answer)) ,
  TT && emp 
|--
  EX original_have : (List Int),
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= ((@Zlength Int) (values))) ” &&
  “ (answer <= ((((@Zlength Int) (values)) - ((@Zlength Int) (b_data))) + 1)) ” &&
  “ (FrequencyTable ((@sublist Int) ((((@Zlength Int) (values)) - ((@Zlength Int) (b_data)))) (((@Zlength Int) (values))) (values)) original_have) ” &&
  “ (ClearedByPrefix original_have values (0 : Int) have_data) ” &&
  “ (TableMatchScore need_data original_have matched) ” &&
  “ (CountedGoodWindows k values b_data ((((@Zlength Int) (values)) - ((@Zlength Int) (b_data))) + 1) answer) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_7 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_goal.solver_entail_wit_7 := by
  change canonical_solver_entail_wit_7
  unfold canonical_solver_entail_wit_7
  right
  intro values b_data n m k need_data have_data i matched answer H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19
  have hi:i=Zlength values:=by omega
  rw[hi,H9] at H17 H19
  intro state hh
  exact ⟨have_data,le_refl (0:Int),by change 0≤Zlength values;omega,by change answer≤_;omega,H17,cleared_initial have_data values H17.1,H18,H19,hh.2⟩

private noncomputable def canonical_solver_entail_wit_8 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (original_have : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Int) (b_data)))) (PreH4 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 200000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (m = ((@Zlength Int) (b_data)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((0 : Int) <= matched)) (PreH13 : (matched <= m)) (PreH14 : ((0 : Int) <= answer)) (PreH15 : (answer <= ((n - m) + 1))) (PreH16 : (FrequencyTable b_data need_data)) (PreH17 : (FrequencyTable ((@sublist Int) ((n - m)) (n) (values)) original_have)) (PreH18 : (ClearedByPrefix original_have values i have_data)) (PreH19 : (TableMatchScore need_data original_have matched)) (PreH20 : (CountedGoodWindows k values b_data ((n - m) + 1) answer)) ,
  (naive_C_Rules.IntArray.full ( &( "have" ) ) 1000001 ((@replace_Znth Int) ((Znth i values (0 : Int))) ((0 : Int)) (have_data)))
  ** (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.full b m b_data)
  ** (naive_C_Rules.IntArray.full ( &( "need" ) ) 1000001 need_data)
|--
  EX need_data_2 : (List Int), EX original_have_2 : (List Int), EX have_data_2 : (List Int),
  “ (1 <= k) ” &&
  “ (k <= ((@Zlength Int) (b_data))) ” &&
  “ (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (m = ((@Zlength Int) (b_data))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= matched) ” &&
  “ (matched <= m) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= ((n - m) + 1)) ” &&
  “ (FrequencyTable b_data need_data_2) ” &&
  “ (FrequencyTable ((@sublist Int) ((n - m)) (n) (values)) original_have_2) ” &&
  “ (ClearedByPrefix original_have_2 values (i + 1) have_data_2) ” &&
  “ (TableMatchScore need_data_2 original_have_2 matched) ” &&
  “ (CountedGoodWindows k values b_data ((n - m) + 1) answer) ”
  &&  (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.full b m b_data)
  ** (naive_C_Rules.IntArray.full ( &( "need" ) ) 1000001 need_data_2)
  ** (naive_C_Rules.IntArray.full ( &( "have" ) ) 1000001 have_data_2)
) ∨
(
forall (values : (List Int)) (b_data : (List Int)) (n : Int) (m : Int) (k : Int) (need_data : (List Int)) (original_have : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Int) (b_data)))) (PreH4 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 200000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (m = ((@Zlength Int) (b_data)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((0 : Int) <= matched)) (PreH13 : (matched <= m)) (PreH14 : ((0 : Int) <= answer)) (PreH15 : (answer <= ((n - m) + 1))) (PreH16 : (FrequencyTable b_data need_data)) (PreH17 : (FrequencyTable ((@sublist Int) ((n - m)) (n) (values)) original_have)) (PreH18 : (ClearedByPrefix original_have values i have_data)) (PreH19 : (TableMatchScore need_data original_have matched)) (PreH20 : (CountedGoodWindows k values b_data ((n - m) + 1) answer)) ,
  TT && emp 
|--
  EX original_have_2 : (List Int),
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= ((@Zlength Int) (values))) ” &&
  “ (FrequencyTable ((@sublist Int) ((((@Zlength Int) (values)) - ((@Zlength Int) (b_data)))) (((@Zlength Int) (values))) (values)) original_have_2) ” &&
  “ (ClearedByPrefix original_have_2 values (i + 1) ((@replace_Znth Int) ((Znth i values (0 : Int))) ((0 : Int)) (have_data))) ” &&
  “ (TableMatchScore need_data original_have_2 matched) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_8 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_goal.solver_entail_wit_8 := by
  change canonical_solver_entail_wit_8
  unfold canonical_solver_entail_wit_8
  right
  intro values b_data n m k need_data original_have have_data i matched answer H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20
  have hc:=cleared_step original_have values have_data i (by omega) (fun j hj=>by have hb:=H6 j hj;omega) H18
  rw[H8,H9] at H17
  intro state hh
  exact ⟨original_have,by change 0≤i+1;omega,by change i+1≤Zlength values;omega,H17,hc,H19,hh.2⟩

private noncomputable def canonical_solver_entail_wit_9 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (need_data : (List Int)) (original_have : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Int) (b_data)))) (PreH4 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 200000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (m = ((@Zlength Int) (b_data)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((0 : Int) <= matched)) (PreH13 : (matched <= m)) (PreH14 : ((0 : Int) <= answer)) (PreH15 : (answer <= ((n - m) + 1))) (PreH16 : (FrequencyTable b_data need_data)) (PreH17 : (FrequencyTable ((@sublist Int) ((n - m)) (n) (values)) original_have)) (PreH18 : (ClearedByPrefix original_have values i have_data)) (PreH19 : (TableMatchScore need_data original_have matched)) (PreH20 : (CountedGoodWindows k values b_data ((n - m) + 1) answer)) ,
  (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.full b m b_data)
  ** (naive_C_Rules.IntArray.full ( &( "need" ) ) 1000001 need_data)
  ** (naive_C_Rules.IntArray.full ( &( "have" ) ) 1000001 have_data)
|--
  EX original_need : (List Int), EX need_data_2 : (List Int),
  “ (1 <= k) ” &&
  “ (k <= ((@Zlength Int) (b_data))) ” &&
  “ (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (m = ((@Zlength Int) (b_data))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= m) ” &&
  “ ((0 : Int) <= matched) ” &&
  “ (matched <= m) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= ((n - m) + 1)) ” &&
  “ (FrequencyTable b_data original_need) ” &&
  “ (ClearedByPrefix original_need b_data (0 : Int) need_data_2) ” &&
  “ (CountedGoodWindows k values b_data ((n - m) + 1) answer) ”
  &&  (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.full b m b_data)
  ** (naive_C_Rules.IntArray.full ( &( "need" ) ) 1000001 need_data_2)
  ** (naive_C_Rules.IntArray.full ( &( "have" ) ) 1000001 ((@repeat_Z Int) ((0 : Int)) (1000001)))
) ∨
(
forall (values : (List Int)) (b_data : (List Int)) (n : Int) (m : Int) (k : Int) (need_data : (List Int)) (original_have : (List Int)) (have_data : (List Int)) (i : Int) (matched : Int) (answer : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Int) (b_data)))) (PreH4 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 200000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (m = ((@Zlength Int) (b_data)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((0 : Int) <= matched)) (PreH13 : (matched <= m)) (PreH14 : ((0 : Int) <= answer)) (PreH15 : (answer <= ((n - m) + 1))) (PreH16 : (FrequencyTable b_data need_data)) (PreH17 : (FrequencyTable ((@sublist Int) ((n - m)) (n) (values)) original_have)) (PreH18 : (ClearedByPrefix original_have values i have_data)) (PreH19 : (TableMatchScore need_data original_have matched)) (PreH20 : (CountedGoodWindows k values b_data ((n - m) + 1) answer)) ,
  TT && emp 
|--
  EX original_need : (List Int),
  “ (have_data = ((@repeat_Z Int) ((0 : Int)) (1000001))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= ((@Zlength Int) (b_data))) ” &&
  “ (FrequencyTable b_data original_need) ” &&
  “ (ClearedByPrefix original_need b_data (0 : Int) need_data) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_9 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_goal.solver_entail_wit_9 := by
  change canonical_solver_entail_wit_9
  unfold canonical_solver_entail_wit_9
  right
  intro values b_data n m k need_data original_have have_data i matched answer H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20
  have hi:i=Zlength values:=by omega
  rw[hi] at H18
  have he:=cleared_complete original_have (sublist (n-m) n values) values have_data H17 (fun x hx=>slice_mem values (n-m) n x hx) H18
  intro state hh
  exact ⟨need_data,he,le_refl (0:Int),by change 0≤Zlength b_data;omega,H16,cleared_initial need_data b_data H16.1,hh.2⟩

private noncomputable def canonical_solver_entail_wit_10 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (original_need : (List Int)) (need_data : (List Int)) (i : Int) (matched : Int) (answer : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Int) (b_data)))) (PreH4 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 200000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (m = ((@Zlength Int) (b_data)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : ((0 : Int) <= matched)) (PreH13 : (matched <= m)) (PreH14 : ((0 : Int) <= answer)) (PreH15 : (answer <= ((n - m) + 1))) (PreH16 : (FrequencyTable b_data original_need)) (PreH17 : (ClearedByPrefix original_need b_data i need_data)) (PreH18 : (CountedGoodWindows k values b_data ((n - m) + 1) answer)) ,
  (naive_C_Rules.IntArray.full ( &( "need" ) ) 1000001 ((@replace_Znth Int) ((Znth i b_data (0 : Int))) ((0 : Int)) (need_data)))
  ** (naive_C_Rules.IntArray.full b m b_data)
  ** (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.full ( &( "have" ) ) 1000001 ((@repeat_Z Int) ((0 : Int)) (1000001)))
|--
  EX original_need_2 : (List Int), EX need_data_2 : (List Int),
  “ (1 <= k) ” &&
  “ (k <= ((@Zlength Int) (b_data))) ” &&
  “ (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (m = ((@Zlength Int) (b_data))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= m) ” &&
  “ ((0 : Int) <= matched) ” &&
  “ (matched <= m) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= ((n - m) + 1)) ” &&
  “ (FrequencyTable b_data original_need_2) ” &&
  “ (ClearedByPrefix original_need_2 b_data (i + 1) need_data_2) ” &&
  “ (CountedGoodWindows k values b_data ((n - m) + 1) answer) ”
  &&  (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.full b m b_data)
  ** (naive_C_Rules.IntArray.full ( &( "need" ) ) 1000001 need_data_2)
  ** (naive_C_Rules.IntArray.full ( &( "have" ) ) 1000001 ((@repeat_Z Int) ((0 : Int)) (1000001)))
) ∨
(
forall (values : (List Int)) (b_data : (List Int)) (n : Int) (m : Int) (k : Int) (original_need : (List Int)) (need_data : (List Int)) (i : Int) (matched : Int) (answer : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Int) (b_data)))) (PreH4 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 200000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (m = ((@Zlength Int) (b_data)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : ((0 : Int) <= matched)) (PreH13 : (matched <= m)) (PreH14 : ((0 : Int) <= answer)) (PreH15 : (answer <= ((n - m) + 1))) (PreH16 : (FrequencyTable b_data original_need)) (PreH17 : (ClearedByPrefix original_need b_data i need_data)) (PreH18 : (CountedGoodWindows k values b_data ((n - m) + 1) answer)) ,
  TT && emp 
|--
  EX original_need_2 : (List Int),
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= ((@Zlength Int) (b_data))) ” &&
  “ (FrequencyTable b_data original_need_2) ” &&
  “ (ClearedByPrefix original_need_2 b_data (i + 1) ((@replace_Znth Int) ((Znth i b_data (0 : Int))) ((0 : Int)) (need_data))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_10 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_goal.solver_entail_wit_10 := by
  change canonical_solver_entail_wit_10
  unfold canonical_solver_entail_wit_10
  right
  intro values b_data n m k original_need need_data i matched answer H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18
  have hc:=cleared_step original_need b_data need_data i (by omega) (fun j hj=>by have hb:=H7 j hj;omega) H17
  intro state hh
  exact ⟨original_need,by change 0≤i+1;omega,by change i+1≤Zlength b_data;omega,H16,hc,hh.2⟩

private noncomputable def canonical_solver_return_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (b_data : (List Int)) (a : Int) (n : Int) (b : Int) (m : Int) (k : Int) (original_need : (List Int)) (need_data : (List Int)) (i : Int) (matched : Int) (answer : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Int) (b_data)))) (PreH4 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 200000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (m = ((@Zlength Int) (b_data)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : ((0 : Int) <= matched)) (PreH13 : (matched <= m)) (PreH14 : ((0 : Int) <= answer)) (PreH15 : (answer <= ((n - m) + 1))) (PreH16 : (FrequencyTable b_data original_need)) (PreH17 : (ClearedByPrefix original_need b_data i need_data)) (PreH18 : (CountedGoodWindows k values b_data ((n - m) + 1) answer)) ,
  (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.full b m b_data)
  ** (naive_C_Rules.IntArray.full ( &( "need" ) ) 1000001 need_data)
  ** (naive_C_Rules.IntArray.full ( &( "have" ) ) 1000001 ((@repeat_Z Int) ((0 : Int)) (1000001)))
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_lib.Spec  k values b_data answer) ”
  &&  (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.full b m b_data)
  ** (naive_C_Rules.IntArray.full ( &( "need" ) ) 1000001 ((@repeat_Z Int) ((0 : Int)) (1000001)))
  ** (naive_C_Rules.IntArray.full ( &( "have" ) ) 1000001 ((@repeat_Z Int) ((0 : Int)) (1000001)))
) ∨
(
forall (values : (List Int)) (b_data : (List Int)) (n : Int) (m : Int) (k : Int) (original_need : (List Int)) (need_data : (List Int)) (i : Int) (matched : Int) (answer : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Int) (b_data)))) (PreH4 : (((@Zlength Int) (b_data)) <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 200000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (values)))) -> ((1 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth j b_data (0 : Int))) ∧ ((Znth j b_data (0 : Int)) <= 1000000)))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (m = ((@Zlength Int) (b_data)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : ((0 : Int) <= matched)) (PreH13 : (matched <= m)) (PreH14 : ((0 : Int) <= answer)) (PreH15 : (answer <= ((n - m) + 1))) (PreH16 : (FrequencyTable b_data original_need)) (PreH17 : (ClearedByPrefix original_need b_data i need_data)) (PreH18 : (CountedGoodWindows k values b_data ((n - m) + 1) answer)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_lib.Spec  k values b_data answer) ” &&
  “ (need_data = ((@repeat_Z Int) ((0 : Int)) (1000001))) ”
  &&  emp
)

theorem proof_of_solver_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_goal.solver_return_wit_1 := by
  change canonical_solver_return_wit_1
  unfold canonical_solver_return_wit_1
  right
  intro values b_data n m k original_need need_data i matched answer H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18
  have hi:i=Zlength b_data:=by omega
  rw[hi] at H17
  have he:=cleared_complete original_need b_data b_data need_data H16 (fun _ h=>h) H17
  rw[H8,H9] at H18
  intro state hh
  exact ⟨counted_spec k values b_data answer H18,he,hh.2⟩

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_proof_manual
