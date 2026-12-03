import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_goal
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_proof_manual
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_lib
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩



set_option maxRecDepth 4000
set_option linter.unusedVariables false



set_option maxHeartbeats 800000
set_option maxErrors 1000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
private noncomputable abbrev Row (x i : Int) (values : List Int) :=
  naive_C_Rules.Int64Array2.row_store 2 x i values
private noncomputable abbrev Rows (x lo hi : Int) (values : List (List Int)) :=
  naive_C_Rules.store_array_rec Row x lo hi values

private theorem rows_split (x lo mid hi : Int) (left right : List (List Int))
    (hlen:Zlength left=mid-lo) :
    Rows x lo hi (left++right) |-- Rows x lo mid left ** Rows x mid hi right := by
  induction left generalizing lo with
  | nil =>
    have he:mid=lo:=by simp only[Zlength_nil] at hlen;omega
    subst mid
    change Rows x lo hi right |-- (“ (lo=lo) ” && “ (([]:List (List Int))=[]) ” && emp) ** Rows x lo hi right
    pureIntros
    solve
    | cancel
    | split_pure_spatial
      · cancel
      · split_pures <;> dump_pre_spatial <;> first | assumption | rfl | trivial
  | cons v left ih =>
    have ht:Zlength left=mid-(lo+1):=by simp only[Zlength_cons] at hlen;omega
    change Row x lo v ** Rows x (lo+1) hi (left++right) |-- (Row x lo v ** Rows x (lo+1) mid left) ** Rows x mid hi right
    sep_apply (ih (lo+1) ht)
    cancel

private theorem rows_merge (x lo mid hi : Int) (left right : List (List Int))
    (hlen:Zlength left=mid-lo) :
    Rows x lo mid left ** Rows x mid hi right |-- Rows x lo hi (left++right) := by
  induction left generalizing lo with
  | nil =>
    have he:mid=lo:=by simp only[Zlength_nil] at hlen;omega
    subst mid
    change (“ (lo=lo) ” && “ (([]:List (List Int))=[]) ” && emp) ** Rows x lo hi right |-- Rows x lo hi right
    pureIntros
    solve
    | cancel
    | split_pure_spatial
      · cancel
      · split_pures <;> dump_pre_spatial <;> first | assumption | rfl | trivial
  | cons v left ih =>
    have ht:Zlength left=mid-(lo+1):=by simp only[Zlength_cons] at hlen;omega
    change (Row x lo v ** Rows x (lo+1) mid left) ** Rows x mid hi right |-- Row x lo v ** Rows x (lo+1) hi (left++right)
    sep_apply (ih (lo+1) ht)
    cancel

private theorem rows_rebase (x lo hi shift : Int) (values : List (List Int)) :
    Rows x lo hi values=Rows (x+shift*16) (lo-shift) (hi-shift) values := by
  induction values generalizing lo with
  | nil =>
    funext heap
    apply propext
    change (lo=hi ∧ ([]:List (List Int))=[] ∧ emp heap) ↔ (lo-shift=hi-shift ∧ ([]:List (List Int))=[] ∧ emp heap)
    constructor <;> rintro ⟨h,hr⟩ <;> exact ⟨by omega,hr⟩
  | cons row rows ih =>
    change (Row x lo row ** Rows x (lo+1) hi rows)=(Row (x+shift*16) (lo-shift) row ** Rows (x+shift*16) (lo-shift+1) (hi-shift) rows)
    have he:Row x lo row=Row (x+shift*16) (lo-shift) row:=by
      change naive_C_Rules.Int64Array.full (x+lo*2*8) 2 row=naive_C_Rules.Int64Array.full (x+shift*16+(lo-shift)*2*8) 2 row
      have haddr:x+lo*2*8=x+shift*16+(lo-shift)*2*8:=by omega
      rw[haddr]
    rw[he,ih]
    have he':lo+1-shift=lo-shift+1:=by omega
    rw[he']


private theorem row_normalize (x i : Int) (row : List Int) : Row x i row=naive_C_Rules.Int64Array.full (x+i*16) 2 row := by
  change naive_C_Rules.Int64Array.full (x+i*2*8) 2 row=_
  rw[show x+i*2*8=x+i*16 by omega]

private theorem row_two_split (p : Int) (row : List Int) (hlen:Zlength row=2) :
    naive_C_Rules.Int64Array.full p 2 row |--
      naive_C_Rules.store_int64 p (Znth 0 row 0) ** naive_C_Rules.store_int64 (p+8) (Znth 1 row 0) := by
  cases row with
  | nil => simp only[Zlength_nil] at hlen;omega
  | cons a tail =>
    cases tail with
    | nil => simp only[Zlength_cons,Zlength_nil] at hlen;omega
    | cons b tail =>
      have ht:tail=[]:=by
        apply List.eq_nil_of_length_eq_zero
        have he:Zlength tail=0:=by simp only[Zlength_cons] at hlen;omega
        change (tail.length:Int)=0 at he
        omega
      subst tail
      change naive_C_Rules.store_int64 (p+0*8) a ** (naive_C_Rules.store_int64 (p+1*8) b ** (“ ((0:Int)+1+1=2) ” && “ (([]:List Int)=[]) ” && emp)) |--
        naive_C_Rules.store_int64 p a ** naive_C_Rules.store_int64 (p+8) b
      simp only[Int.zero_mul,Int.add_zero,Int.one_mul]
      pureIntros
      solve
      | cancel
      | split_pure_spatial
        · cancel
        · split_pures <;> dump_pre_spatial <;> first | assumption | rfl | trivial

private theorem row_two_merge (p : Int) (row : List Int) (hlen:Zlength row=2) :
    naive_C_Rules.store_int64 p (Znth 0 row 0) ** naive_C_Rules.store_int64 (p+8) (Znth 1 row 0) |-- naive_C_Rules.Int64Array.full p 2 row := by
  cases row with
  | nil => simp only[Zlength_nil] at hlen;omega
  | cons a tail =>
    cases tail with
    | nil => simp only[Zlength_cons,Zlength_nil] at hlen;omega
    | cons b tail =>
      have ht:tail=[]:=by
        apply List.eq_nil_of_length_eq_zero
        have he:Zlength tail=0:=by simp only[Zlength_cons] at hlen;omega
        change (tail.length:Int)=0 at he
        omega
      subst tail
      change naive_C_Rules.store_int64 p a ** naive_C_Rules.store_int64 (p+8) b |--
        naive_C_Rules.store_int64 (p+0*8) a ** (naive_C_Rules.store_int64 (p+1*8) b ** (“ ((0:Int)+1+1=2) ” && “ (([]:List Int)=[]) ” && emp))
      simp only[Int.zero_mul,Int.add_zero,Int.one_mul]
      pureIntros
      solve
      | cancel
      | split_pure_spatial
        · cancel
        · split_pures <;> dump_pre_spatial <;> first | assumption | rfl | trivial

private theorem rows_decompose (rows : List (List Int)) (bit n : Int) (hlen:Zlength rows=n) (hb:0 ≤ bit ∧ bit < n) :
    rows=sublist 0 bit rows++Znth bit rows []::sublist (bit+1) n rows := by
  have he:=sublist_split 0 n bit rows ⟨by omega,hb.1⟩ (by omega)
  rw[sublist_self rows n hlen.symm] at he
  rw[sublist_split bit n (bit+1) rows (by omega) (by omega),sublist_single [] bit rows (by omega),List.cons_append,List.nil_append] at he
  exact he

theorem cost_row_split (x bit : Int) (costs : List (List Int)) (hlen:Zlength costs=30)
    (hb:0 ≤ bit ∧ bit < 30) (hr:Zlength (Znth bit costs [])=2) :
    naive_C_Rules.Int64Array2.full x 30 2 costs |--
      naive_C_Rules.Int64Array2.full x bit 2 (sublist 0 bit costs) **
      naive_C_Rules.store_int64 (x+bit*16) (Znth 0 (Znth bit costs []) 0) **
      naive_C_Rules.store_int64 (x+bit*16+8) (Znth 1 (Znth bit costs []) 0) **
      naive_C_Rules.Int64Array2.full (x+(bit+1)*16) (30-bit-1) 2 (sublist (bit+1) 30 costs) := by
  change Rows x 0 30 costs |-- Rows x 0 bit (sublist 0 bit costs) ** _ ** _ ** Rows (x+(bit+1)*16) 0 (30-bit-1) _
  have he:=rows_decompose costs bit 30 hlen hb
  conv_lhs => rw[he]
  have hp:Zlength (sublist 0 bit costs)=bit-0:=ListLib.Zlength_sublist 0 bit costs (by omega) (show bit ≤ Zlength costs by omega)
  sep_apply (rows_split x 0 bit 30 (sublist 0 bit costs) (Znth bit costs []::sublist (bit+1) 30 costs) hp)
  change Rows x 0 bit (sublist 0 bit costs) ** (Row x bit (Znth bit costs []) ** Rows x (bit+1) 30 (sublist (bit+1) 30 costs)) |-- _
  rw[row_normalize,rows_rebase x (bit+1) 30 (bit+1),Int.sub_self,show 30-(bit+1)=30-bit-1 by omega]
  sep_apply (row_two_split (x+bit*16) (Znth bit costs []) hr)
  cancel

theorem cost_row_merge (x bit : Int) (costs : List (List Int)) (hlen:Zlength costs=30)
    (hb:0 ≤ bit ∧ bit < 30) (hr:Zlength (Znth bit costs [])=2) :
    naive_C_Rules.Int64Array2.full x bit 2 (sublist 0 bit costs) **
      naive_C_Rules.store_int64 (x+bit*16) (Znth 0 (Znth bit costs []) 0) **
      naive_C_Rules.store_int64 (x+bit*16+8) (Znth 1 (Znth bit costs []) 0) **
      naive_C_Rules.Int64Array2.full (x+(bit+1)*16) (30-bit-1) 2 (sublist (bit+1) 30 costs) |--
    naive_C_Rules.Int64Array2.full x 30 2 costs := by
  change Rows x 0 bit (sublist 0 bit costs) ** _ ** _ ** Rows (x+(bit+1)*16) 0 (30-bit-1) _ |-- Rows x 0 30 costs
  have hbase:=rows_rebase x (bit+1) 30 (bit+1) (sublist (bit+1) 30 costs)
  rw[Int.sub_self,show 30-(bit+1)=30-bit-1 by omega] at hbase
  rw[←hbase]
  sep_apply (row_two_merge (x+bit*16) (Znth bit costs []) hr)
  rw[←row_normalize]
  have he:=rows_decompose costs bit 30 hlen hb
  conv_rhs => rw[he]
  have hp:Zlength (sublist 0 bit costs)=bit-0:=ListLib.Zlength_sublist 0 bit costs (by omega) (show bit ≤ Zlength costs by omega)
  sep_apply_right (rows_merge x 0 bit 30 (sublist 0 bit costs) (Znth bit costs []::sublist (bit+1) 30 costs) hp)
  change _ |-- Rows x 0 bit (sublist 0 bit costs) ** (Row x bit (Znth bit costs []) ** Rows x (bit+1) 30 (sublist (bit+1) 30 costs))
  cancel


private noncomputable abbrev URow (x i : Int) := naive_C_Rules.Int64Array2.undef_row_store 2 x i
private noncomputable abbrev URows (x lo hi : Int) (count : Nat) := naive_C_Rules.store_undef_array_rec URow x lo hi count

private theorem urows_rebase (x lo hi shift : Int) (count : Nat) :
    URows x lo hi count=URows (x+shift*16) (lo-shift) (hi-shift) count := by
  induction count generalizing lo with
  | zero =>
    funext heap;apply propext
    change (lo=hi ∧ emp heap) ↔ (lo-shift=hi-shift ∧ emp heap)
    constructor <;> rintro ⟨h,hr⟩ <;> exact ⟨by omega,hr⟩
  | succ count ih =>
    change (URow x lo ** URows x (lo+1) hi count)=(URow (x+shift*16) (lo-shift) ** URows (x+shift*16) (lo-shift+1) (hi-shift) count)
    have he:URow x lo=URow (x+shift*16) (lo-shift):=by
      change naive_C_Rules.Int64Array.undef_full (x+lo*2*8) 2=naive_C_Rules.Int64Array.undef_full (x+shift*16+(lo-shift)*2*8) 2
      rw[show x+lo*2*8=x+shift*16+(lo-shift)*2*8 by omega]
    rw[he,ih,show lo+1-shift=lo-shift+1 by omega]

theorem cost_undef_head (x n : Int) (hn:0 < n) :
    naive_C_Rules.Int64Array2.undef_full x n 2 |--
      naive_C_Rules.undef_store_int64 x ** naive_C_Rules.undef_store_int64 (x+8) **
        naive_C_Rules.Int64Array2.undef_full (x+16) (n-1) 2 := by
  have he:n.toNat=(n-1).toNat+1:=by omega
  change URows x 0 n n.toNat |-- _
  rw[he]
  change URow x 0 ** URows x 1 n (n-1).toNat |-- _
  rw[urows_rebase x 1 n 1]
  change naive_C_Rules.Int64Array.undef_full (x+0*2*8) 2 ** URows (x+1*16) (1-1) (n-1) (n-1).toNat |-- _
  simp only[Int.zero_mul,Int.add_zero,Int.one_mul,Int.sub_self]
  change (naive_C_Rules.undef_store_int64 (x+0*8) ** (naive_C_Rules.undef_store_int64 (x+1*8) ** (“ ((0:Int)+1+1=2) ” && emp))) ** _ |-- _
  simp only[Int.zero_mul,Int.add_zero,Int.one_mul]
  pureIntros
  solve
  | cancel
  | split_pure_spatial
    · cancel
    · split_pures <;> dump_pre_spatial <;> first | assumption | rfl | trivial

theorem cost_full_empty (x : Int) : emp |-- naive_C_Rules.Int64Array2.full x 0 2 [] := by
  change emp |-- “ ((0:Int)=0) ” && “ (([]:List (List Int))=[]) ” && emp
  pureIntros
  solve
  | cancel
  | split_pure_spatial
    · cancel
    · split_pures <;> dump_pre_spatial <;> first | assumption | rfl | trivial

theorem cost_undef_empty (x : Int) : naive_C_Rules.Int64Array2.undef_full x 0 2 |-- emp := by
  change (“ ((0:Int)=0) ” && emp) |-- emp
  pureIntros
  solve
  | cancel
  | split_pure_spatial
    · cancel
    · split_pures <;> dump_pre_spatial <;> first | assumption | rfl | trivial

theorem cost_full_snoc (x n : Int) (rows : List (List Int)) (row : List Int) (hlen:Zlength rows=n) :
    naive_C_Rules.Int64Array2.full x n 2 rows ** naive_C_Rules.Int64Array.full (x+n*16) 2 row |--
      naive_C_Rules.Int64Array2.full x (n+1) 2 (rows++[row]) := by
  change Rows x 0 n rows ** naive_C_Rules.Int64Array.full (x+n*16) 2 row |-- Rows x 0 (n+1) (rows++[row])
  rw[←row_normalize]
  sep_apply_right (rows_merge x 0 n (n+1) rows [row] (by omega))
  change _ |-- Rows x 0 n rows ** (Row x n row ** (“ (n+1=n+1) ” && “ (([]:List (List Int))=[]) ” && emp))
  pureIntros
  solve
  | cancel
  | split_pure_spatial
    · cancel
    · split_pures <;> dump_pre_spatial <;> first | assumption | rfl | trivial


theorem cost_full_zero_eq (x : Int) : naive_C_Rules.Int64Array2.full x 0 2 []=naive_C_Rules.emp := by
  funext heap
  apply propext
  change ((0:Int)=0 ∧ ([]:List (List Int))=[] ∧ naive_C_Rules.emp heap) ↔ naive_C_Rules.emp heap
  exact ⟨fun h=>h.2.2,fun h=>⟨rfl,rfl,h⟩⟩

private theorem cell_default (costs : List (List Int)) (bit choice : Int) (d : List Int)
    (hl:Zlength costs=30) (hb:0 ≤ bit ∧ bit < 30) : CostAt costs bit choice=Znth choice (Znth bit costs d) 0 := by
  unfold CostAt
  rw[Znth_indep costs bit [] d (by rw[hl];exact hb)]

private noncomputable def canonical_solve_safety_wit_9 : Prop :=
(
forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (scratch : (List (Option Int))) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (current_costs : (List (List Int))) (i : Int) (zeros : Int) (ones : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i  <  r)) (PreH2 : ((0 : Int) <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : ((0 : Int) <= bit)) (PreH8 : (bit  <  30)) (PreH9 : ((0 : Int) <= capacity)) (PreH10 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH11 : (((@Zlength Int) (before)) = n_total)) (PreH12 : (((@Zlength (Option Int)) (scratch)) = n_total)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH14 : ((0 : Int) <= zeros)) (PreH15 : ((0 : Int) <= ones)) (PreH16 : ((zeros + ones) = (i - l))) (PreH17 : (zeros <= n_total)) (PreH18 : (ones <= n_total)) (PreH19 : (SolveCountPrefix before cost_before current_costs l i bit zeros ones)) (PreH20 : (CostBound current_costs (capacity + ((i - l) * (i - l))))) (PreH21 : ((Z.land (Z.shiftr (Znth i before (0 : Int)) bit) 1) ≠ (0 : Int))) ,
  (naive_C_Rules.IntArray.full a_p n_total before)
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "bit" ) )) # Int |-> (bit))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "zeros" ) )) # Int64 |-> (zeros))
  ** ((( &( "ones" ) )) # Int64 |-> (ones))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (naive_C_Rules.IntArray.mixed_full tmp_p n_total scratch)
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) bit 2 ((@sublist (List Int)) ((0 : Int)) (bit) (current_costs)))
  ** ((((( &( "cost" ) ) + (bit * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) (Znth bit current_costs __default) (0 : Int))))
  ** ((((( &( "cost" ) ) + (bit * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> ((Znth 1 (Znth bit current_costs __default) (0 : Int))))
  ** (naive_C_Rules.Int64Array2.full (( &( "cost" ) ) + ((bit + 1) * (sizeof(INT64) * 2))) ((30 - bit) - 1) 2 ((@sublist (List Int)) ((bit + 1)) (30) (current_costs)))
|--
  “ (((Znth 1 (Znth bit current_costs __default) (0 : Int)) + zeros) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth 1 (Znth bit current_costs __default) (0 : Int)) + zeros)) ”
) ∨
(
forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (scratch : (List (Option Int))) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (current_costs : (List (List Int))) (i : Int) (zeros : Int) (ones : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i  <  r)) (PreH2 : ((0 : Int) <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : ((0 : Int) <= bit)) (PreH8 : (bit  <  30)) (PreH9 : ((0 : Int) <= capacity)) (PreH10 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH11 : (((@Zlength Int) (before)) = n_total)) (PreH12 : (((@Zlength (Option Int)) (scratch)) = n_total)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH14 : ((0 : Int) <= zeros)) (PreH15 : ((0 : Int) <= ones)) (PreH16 : ((zeros + ones) = (i - l))) (PreH17 : (zeros <= n_total)) (PreH18 : (ones <= n_total)) (PreH19 : (SolveCountPrefix before cost_before current_costs l i bit zeros ones)) (PreH20 : (CostBound current_costs (capacity + ((i - l) * (i - l))))) (PreH21 : ((Z.land (Z.shiftr (Znth i before (0 : Int)) bit) 1) ≠ (0 : Int))) ,
  (naive_C_Rules.IntArray.full a_p n_total before)
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "bit" ) )) # Int |-> (bit))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "zeros" ) )) # Int64 |-> (zeros))
  ** ((( &( "ones" ) )) # Int64 |-> (ones))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (naive_C_Rules.IntArray.mixed_full tmp_p n_total scratch)
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) bit 2 ((@sublist (List Int)) ((0 : Int)) (bit) (current_costs)))
  ** ((((( &( "cost" ) ) + (bit * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) (Znth bit current_costs __default) (0 : Int))))
  ** ((((( &( "cost" ) ) + (bit * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> ((Znth 1 (Znth bit current_costs __default) (0 : Int))))
  ** (naive_C_Rules.Int64Array2.full (( &( "cost" ) ) + ((bit + 1) * (sizeof(INT64) * 2))) ((30 - bit) - 1) 2 ((@sublist (List Int)) ((bit + 1)) (30) (current_costs)))
|--
  “ (((Znth 1 (Znth bit current_costs __default) (0 : Int)) + zeros) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth 1 (Znth bit current_costs __default) (0 : Int)) + zeros)) ”
)

theorem proof_of_solve_safety_wit_9 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_goal.solve_safety_wit_9 := by
  change canonical_solve_safety_wit_9
  unfold canonical_solve_safety_wit_9
  right
  intro n_total a_p tmp_p capacity before scratch cost_before l r bit current_costs i zeros ones __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21
  have hv:=H20.2.2 bit 1 ⟨H7,H8⟩ (by omega)
  rw[cell_default current_costs bit 1 __default H20.2.1 ⟨H7,H8⟩] at hv
  have hbudget:=counting_budget capacity bit (r-l) (i-l) zeros H7 (by omega) (by omega)
  have hp0 : (((Znth 1 (Znth bit current_costs __default) (0 : Int)) + zeros) <= 9223372036854775807) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp1 : ((-9223372036854775808) <= ((Znth 1 (Znth bit current_costs __default) (0 : Int)) + zeros)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨hp0,hp1⟩

private noncomputable def canonical_solve_safety_wit_13 : Prop :=
(
forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (scratch : (List (Option Int))) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (current_costs : (List (List Int))) (i : Int) (zeros : Int) (ones : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i  <  r)) (PreH2 : ((0 : Int) <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : ((0 : Int) <= bit)) (PreH8 : (bit  <  30)) (PreH9 : ((0 : Int) <= capacity)) (PreH10 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH11 : (((@Zlength Int) (before)) = n_total)) (PreH12 : (((@Zlength (Option Int)) (scratch)) = n_total)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH14 : ((0 : Int) <= zeros)) (PreH15 : ((0 : Int) <= ones)) (PreH16 : ((zeros + ones) = (i - l))) (PreH17 : (zeros <= n_total)) (PreH18 : (ones <= n_total)) (PreH19 : (SolveCountPrefix before cost_before current_costs l i bit zeros ones)) (PreH20 : (CostBound current_costs (capacity + ((i - l) * (i - l))))) (PreH21 : ((Z.land (Z.shiftr (Znth i before (0 : Int)) bit) 1) = (0 : Int))) ,
  (naive_C_Rules.IntArray.full a_p n_total before)
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "bit" ) )) # Int |-> (bit))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "zeros" ) )) # Int64 |-> (zeros))
  ** ((( &( "ones" ) )) # Int64 |-> (ones))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (naive_C_Rules.IntArray.mixed_full tmp_p n_total scratch)
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) bit 2 ((@sublist (List Int)) ((0 : Int)) (bit) (current_costs)))
  ** ((((( &( "cost" ) ) + (bit * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) (Znth bit current_costs __default) (0 : Int))))
  ** ((((( &( "cost" ) ) + (bit * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> ((Znth 1 (Znth bit current_costs __default) (0 : Int))))
  ** (naive_C_Rules.Int64Array2.full (( &( "cost" ) ) + ((bit + 1) * (sizeof(INT64) * 2))) ((30 - bit) - 1) 2 ((@sublist (List Int)) ((bit + 1)) (30) (current_costs)))
|--
  “ (((Znth (0 : Int) (Znth bit current_costs __default) (0 : Int)) + ones) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (0 : Int) (Znth bit current_costs __default) (0 : Int)) + ones)) ”
) ∨
(
forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (scratch : (List (Option Int))) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (current_costs : (List (List Int))) (i : Int) (zeros : Int) (ones : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i  <  r)) (PreH2 : ((0 : Int) <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : ((0 : Int) <= bit)) (PreH8 : (bit  <  30)) (PreH9 : ((0 : Int) <= capacity)) (PreH10 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH11 : (((@Zlength Int) (before)) = n_total)) (PreH12 : (((@Zlength (Option Int)) (scratch)) = n_total)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH14 : ((0 : Int) <= zeros)) (PreH15 : ((0 : Int) <= ones)) (PreH16 : ((zeros + ones) = (i - l))) (PreH17 : (zeros <= n_total)) (PreH18 : (ones <= n_total)) (PreH19 : (SolveCountPrefix before cost_before current_costs l i bit zeros ones)) (PreH20 : (CostBound current_costs (capacity + ((i - l) * (i - l))))) (PreH21 : ((Z.land (Z.shiftr (Znth i before (0 : Int)) bit) 1) = (0 : Int))) ,
  (naive_C_Rules.IntArray.full a_p n_total before)
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "bit" ) )) # Int |-> (bit))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "zeros" ) )) # Int64 |-> (zeros))
  ** ((( &( "ones" ) )) # Int64 |-> (ones))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (naive_C_Rules.IntArray.mixed_full tmp_p n_total scratch)
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) bit 2 ((@sublist (List Int)) ((0 : Int)) (bit) (current_costs)))
  ** ((((( &( "cost" ) ) + (bit * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) (Znth bit current_costs __default) (0 : Int))))
  ** ((((( &( "cost" ) ) + (bit * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> ((Znth 1 (Znth bit current_costs __default) (0 : Int))))
  ** (naive_C_Rules.Int64Array2.full (( &( "cost" ) ) + ((bit + 1) * (sizeof(INT64) * 2))) ((30 - bit) - 1) 2 ((@sublist (List Int)) ((bit + 1)) (30) (current_costs)))
|--
  “ (((Znth (0 : Int) (Znth bit current_costs __default) (0 : Int)) + ones) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (0 : Int) (Znth bit current_costs __default) (0 : Int)) + ones)) ”
)

theorem proof_of_solve_safety_wit_13 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_goal.solve_safety_wit_13 := by
  change canonical_solve_safety_wit_13
  unfold canonical_solve_safety_wit_13
  right
  intro n_total a_p tmp_p capacity before scratch cost_before l r bit current_costs i zeros ones __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21
  have hv:=H20.2.2 bit 0 ⟨H7,H8⟩ (by omega)
  rw[cell_default current_costs bit 0 __default H20.2.1 ⟨H7,H8⟩] at hv
  have hbudget:=counting_budget capacity bit (r-l) (i-l) ones H7 (by omega) (by omega)
  have hp0 : (((Znth (0 : Int) (Znth bit current_costs __default) (0 : Int)) + ones) <= 9223372036854775807) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp1 : ((-9223372036854775808) <= ((Znth (0 : Int) (Znth bit current_costs __default) (0 : Int)) + ones)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨hp0,hp1⟩

private noncomputable def canonical_solve_entail_wit_1 : Prop :=
(
forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (scratch : (List (Option Int))) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((r - l) > 1)) (PreH2 : (bit >= (0 : Int))) (PreH3 : ((0 : Int) <= l)) (PreH4 : (l <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : ((-1) <= bit)) (PreH8 : (bit  <  30)) (PreH9 : (((@Zlength Int) (before)) = n_total)) (PreH10 : (((@Zlength (Option Int)) (scratch)) = n_total)) (PreH11 : (((@Zlength (List Int)) (cost_before)) = 30)) (PreH12 : ((0 : Int) <= capacity)) (PreH13 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH14 : (CostBound cost_before capacity)) (PreH15 : forall (b : Int), ((((0 : Int) <= b) ∧ (b  <  30)) -> (((((@Zlength Int) ((Znth b cost_before __default))) = 2) ∧ ((0 : Int) <= (Znth (0 : Int) (Znth b cost_before __default) (0 : Int)))) ∧ ((0 : Int) <= (Znth 1 (Znth b cost_before __default) (0 : Int)))))) (PreH16 : forall (i : Int), ((((0 : Int) <= i) ∧ (i  <  n_total)) -> (((0 : Int) <= (Znth i before (0 : Int))) ∧ ((Znth i before (0 : Int)) <= 1000000000)))) ,
  ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (naive_C_Rules.IntArray.full a_p n_total before)
  ** (naive_C_Rules.IntArray.mixed_full tmp_p n_total scratch)
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) 30 2 cost_before)
|--
  EX current_costs : (List (List Int)),
  “ ((0 : Int) <= l) ” &&
  “ (l <= l) ” &&
  “ (l <= r) ” &&
  “ (r <= n_total) ” &&
  “ (n_total <= 300000) ” &&
  “ ((0 : Int) <= bit) ” &&
  “ (bit  <  30) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807) ” &&
  “ (((@Zlength Int) (before)) = n_total) ” &&
  “ (((@Zlength (Option Int)) (scratch)) = n_total) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ (((0 : Int) + (0 : Int)) = (l - l)) ” &&
  “ ((0 : Int) <= n_total) ” &&
  “ ((0 : Int) <= n_total) ” &&
  “ (SolveCountPrefix before cost_before current_costs l l bit (0 : Int) (0 : Int)) ” &&
  “ (CostBound current_costs (capacity + ((l - l) * (l - l)))) ”
  &&  ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (naive_C_Rules.IntArray.full a_p n_total before)
  ** (naive_C_Rules.IntArray.mixed_full tmp_p n_total scratch)
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) bit 2 ((@sublist (List Int)) ((0 : Int)) (bit) (current_costs)))
  ** ((((( &( "cost" ) ) + (bit * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) (Znth bit current_costs __default) (0 : Int))))
  ** ((((( &( "cost" ) ) + (bit * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> ((Znth 1 (Znth bit current_costs __default) (0 : Int))))
  ** (naive_C_Rules.Int64Array2.full (( &( "cost" ) ) + ((bit + 1) * (sizeof(INT64) * 2))) ((30 - bit) - 1) 2 ((@sublist (List Int)) ((bit + 1)) (30) (current_costs)))
) ∨
(
forall (n_total : Int) (capacity : Int) (before : (List Int)) (scratch : (List (Option Int))) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((r - l) > 1)) (PreH2 : (bit >= (0 : Int))) (PreH3 : ((0 : Int) <= l)) (PreH4 : (l <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : ((-1) <= bit)) (PreH8 : (bit  <  30)) (PreH9 : (((@Zlength Int) (before)) = n_total)) (PreH10 : (((@Zlength (Option Int)) (scratch)) = n_total)) (PreH11 : (((@Zlength (List Int)) (cost_before)) = 30)) (PreH12 : ((0 : Int) <= capacity)) (PreH13 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH14 : (CostBound cost_before capacity)) (PreH15 : forall (b : Int), ((((0 : Int) <= b) ∧ (b  <  30)) -> (((((@Zlength Int) ((Znth b cost_before __default))) = 2) ∧ ((0 : Int) <= (Znth (0 : Int) (Znth b cost_before __default) (0 : Int)))) ∧ ((0 : Int) <= (Znth 1 (Znth b cost_before __default) (0 : Int)))))) (PreH16 : forall (i : Int), ((((0 : Int) <= i) ∧ (i  <  n_total)) -> (((0 : Int) <= (Znth i before (0 : Int))) ∧ ((Znth i before (0 : Int)) <= 1000000000)))) ,
  (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) 30 2 cost_before)
|--
  EX current_costs : (List (List Int)),
  “ ((0 : Int) <= l) ” &&
  “ (l <= l) ” &&
  “ (l <= r) ” &&
  “ (r <= n_total) ” &&
  “ (n_total <= 300000) ” &&
  “ ((0 : Int) <= bit) ” &&
  “ (bit  <  30) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807) ” &&
  “ (((@Zlength Int) (before)) = n_total) ” &&
  “ (((@Zlength (Option Int)) (scratch)) = n_total) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ (((0 : Int) + (0 : Int)) = (l - l)) ” &&
  “ ((0 : Int) <= n_total) ” &&
  “ ((0 : Int) <= n_total) ” &&
  “ (SolveCountPrefix before cost_before current_costs l l bit (0 : Int) (0 : Int)) ” &&
  “ (CostBound current_costs (capacity + ((l - l) * (l - l)))) ”
  &&  (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) bit 2 ((@sublist (List Int)) ((0 : Int)) (bit) (current_costs)))
  ** ((((( &( "cost" ) ) + (bit * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) (Znth bit current_costs __default) (0 : Int))))
  ** ((((( &( "cost" ) ) + (bit * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> ((Znth 1 (Znth bit current_costs __default) (0 : Int))))
  ** (naive_C_Rules.Int64Array2.full (( &( "cost" ) ) + ((bit + 1) * (sizeof(INT64) * 2))) ((30 - bit) - 1) 2 ((@sublist (List Int)) ((bit + 1)) (30) (current_costs)))
)

theorem proof_of_solve_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_goal.solve_entail_wit_1 := by
  change canonical_solve_entail_wit_1
  unfold canonical_solve_entail_wit_1
  right
  intro n_total capacity before scratch cost_before l r bit __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16
  have hrows:∀ b,0 ≤ b ∧ b < 30  →  Zlength (Znth b cost_before [])=2:=by
    intro b hb
    rw[Znth_indep cost_before b [] __default (by rw[H11];exact hb)]
    exact (H15 b hb).1.1
  have hprefix:=solve_count_empty before cost_before l bit H11 hrows
  have hsp:
    (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) 30 2 cost_before)
    |-- (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) bit 2 ((@sublist (List Int)) ((0 : Int)) (bit) ((cost_before))))
  ** ((((( &( "cost" ) ) + (bit * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) (Znth bit (cost_before) __default) (0 : Int))))
  ** ((((( &( "cost" ) ) + (bit * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> ((Znth 1 (Znth bit (cost_before) __default) (0 : Int))))
  ** (naive_C_Rules.Int64Array2.full (( &( "cost" ) ) + ((bit + 1) * (sizeof(INT64) * 2))) ((30 - bit) - 1) 2 ((@sublist (List Int)) ((bit + 1)) (30) ((cost_before)))) := by
    rw[Znth_indep cost_before bit __default [] (by rw[H11];omega)]
    simpa only[Int.zero_mul,Int.add_zero,Int.one_mul] using cost_row_split ( &( "cost" ) ) bit cost_before H11 (by omega) (hrows bit (by omega))
  have hp0 : ((0 : Int) <= l) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp1 : (l <= l) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp2 : (l <= r) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp3 : (r <= n_total) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp4 : (n_total <= 300000) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp5 : ((0 : Int) <= bit) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp6 : (bit  <  30) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp7 : ((0 : Int) <= capacity) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp8 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp9 : (((@Zlength Int) (before)) = n_total) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp10 : (((@Zlength (Option Int)) (scratch)) = n_total) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp12 : ((0 : Int) <= (0 : Int)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp13 : ((0 : Int) <= (0 : Int)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp14 : (((0 : Int) + (0 : Int)) = (l - l)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp15 : ((0 : Int) <= n_total) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp16 : ((0 : Int) <= n_total) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp17 : (SolveCountPrefix before cost_before (cost_before) l l bit (0 : Int) (0 : Int)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp18 : (CostBound (cost_before) (capacity + ((l - l) * (l - l)))) := by
    simpa only[Int.sub_self,Int.zero_mul,Int.add_zero] using H14
  intro heap hh
  exact ⟨cost_before,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hsp heap hh⟩

private noncomputable def canonical_solve_entail_wit_2_1 : Prop :=
(
forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (scratch : (List (Option Int))) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (current_costs : (List (List Int))) (i : Int) (zeros : Int) (ones : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i  <  r)) (PreH2 : ((0 : Int) <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : ((0 : Int) <= bit)) (PreH8 : (bit  <  30)) (PreH9 : ((0 : Int) <= capacity)) (PreH10 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH11 : (((@Zlength Int) (before)) = n_total)) (PreH12 : (((@Zlength (Option Int)) (scratch)) = n_total)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH14 : ((0 : Int) <= zeros)) (PreH15 : ((0 : Int) <= ones)) (PreH16 : ((zeros + ones) = (i - l))) (PreH17 : (zeros <= n_total)) (PreH18 : (ones <= n_total)) (PreH19 : (SolveCountPrefix before cost_before current_costs l i bit zeros ones)) (PreH20 : (CostBound current_costs (capacity + ((i - l) * (i - l))))) (PreH21 : ((Z.land (Z.shiftr (Znth i before (0 : Int)) bit) 1) ≠ (0 : Int))) ,
  (naive_C_Rules.IntArray.full a_p n_total before)
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (naive_C_Rules.IntArray.mixed_full tmp_p n_total scratch)
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) bit 2 ((@sublist (List Int)) ((0 : Int)) (bit) (current_costs)))
  ** ((((( &( "cost" ) ) + (bit * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) (Znth bit current_costs __default) (0 : Int))))
  ** ((((( &( "cost" ) ) + (bit * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> (((Znth 1 (Znth bit current_costs __default) (0 : Int)) + zeros)))
  ** (naive_C_Rules.Int64Array2.full (( &( "cost" ) ) + ((bit + 1) * (sizeof(INT64) * 2))) ((30 - bit) - 1) 2 ((@sublist (List Int)) ((bit + 1)) (30) (current_costs)))
|--
  EX current_costs_2 : (List (List Int)),
  “ ((0 : Int) <= l) ” &&
  “ (l <= (i + 1)) ” &&
  “ ((i + 1) <= r) ” &&
  “ (r <= n_total) ” &&
  “ (n_total <= 300000) ” &&
  “ ((0 : Int) <= bit) ” &&
  “ (bit  <  30) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807) ” &&
  “ (((@Zlength Int) (before)) = n_total) ” &&
  “ (((@Zlength (Option Int)) (scratch)) = n_total) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= zeros) ” &&
  “ ((0 : Int) <= (ones + 1)) ” &&
  “ ((zeros + (ones + 1)) = ((i + 1) - l)) ” &&
  “ (zeros <= n_total) ” &&
  “ ((ones + 1) <= n_total) ” &&
  “ (SolveCountPrefix before cost_before current_costs_2 l (i + 1) bit zeros (ones + 1)) ” &&
  “ (CostBound current_costs_2 (capacity + (((i + 1) - l) * ((i + 1) - l)))) ”
  &&  ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (naive_C_Rules.IntArray.full a_p n_total before)
  ** (naive_C_Rules.IntArray.mixed_full tmp_p n_total scratch)
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) bit 2 ((@sublist (List Int)) ((0 : Int)) (bit) (current_costs_2)))
  ** ((((( &( "cost" ) ) + (bit * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) (Znth bit current_costs_2 __default) (0 : Int))))
  ** ((((( &( "cost" ) ) + (bit * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> ((Znth 1 (Znth bit current_costs_2 __default) (0 : Int))))
  ** (naive_C_Rules.Int64Array2.full (( &( "cost" ) ) + ((bit + 1) * (sizeof(INT64) * 2))) ((30 - bit) - 1) 2 ((@sublist (List Int)) ((bit + 1)) (30) (current_costs_2)))
) ∨
(
forall (n_total : Int) (capacity : Int) (before : (List Int)) (scratch : (List (Option Int))) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (current_costs : (List (List Int))) (i : Int) (zeros : Int) (ones : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i  <  r)) (PreH2 : ((0 : Int) <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : ((0 : Int) <= bit)) (PreH8 : (bit  <  30)) (PreH9 : ((0 : Int) <= capacity)) (PreH10 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH11 : (((@Zlength Int) (before)) = n_total)) (PreH12 : (((@Zlength (Option Int)) (scratch)) = n_total)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH14 : ((0 : Int) <= zeros)) (PreH15 : ((0 : Int) <= ones)) (PreH16 : ((zeros + ones) = (i - l))) (PreH17 : (zeros <= n_total)) (PreH18 : (ones <= n_total)) (PreH19 : (SolveCountPrefix before cost_before current_costs l i bit zeros ones)) (PreH20 : (CostBound current_costs (capacity + ((i - l) * (i - l))))) (PreH21 : ((Z.land (Z.shiftr (Znth i before (0 : Int)) bit) 1) ≠ (0 : Int))) ,
  TT && emp 
|--
  “ (CostBound current_costs (capacity + (((i + 1) - l) * ((i + 1) - l)))) ” &&
  “ (SolveCountPrefix before cost_before current_costs l (i + 1) bit zeros (ones + 1)) ” &&
  “ (((Znth 1 (Znth bit current_costs __default) (0 : Int)) + zeros) = (Znth 1 (Znth bit current_costs __default) (0 : Int))) ”
  &&  emp
)

theorem proof_of_solve_entail_wit_2_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_goal.solve_entail_wit_2_1 := by
  change canonical_solve_entail_wit_2_1
  unfold canonical_solve_entail_wit_2_1
  left
  intro n_total a_p tmp_p capacity before scratch cost_before l r bit current_costs i zeros ones __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21
  let updated:=replace_Znth bit (replace_Znth 1 (CostAt current_costs bit 1+zeros) (Znth bit current_costs [])) current_costs
  have hlen:=H19.2.2.2.1
  have hrow:=(H19.2.2.2.2.1 bit ⟨H7,H8⟩).2
  have hbit:BitAt (Znth i before 0) bit=1:=by
    rcases bit_binary (Znth i before 0) bit with h|h
    · exact False.elim (H21 h)
    · exact h
  have hprefix:=solve_count_step before cost_before current_costs l i bit zeros ones 1 ⟨H2,H3⟩ (by omega) ⟨H7,H8⟩ (by omega) hbit H19
  norm_num only[Int.reduceEq,ite_true,ite_false,Int.add_zero] at hprefix
  have hbound:=cost_bound_update current_costs bit 1 zeros (capacity+(i-l)*(i-l)) (capacity+(i+1-l)*(i+1-l)) H20 ⟨H7,H8⟩ (by omega) hrow (by omega) (by nlinarith only[H2,H3,H14,H15,H16])
  have hsp:
    (naive_C_Rules.IntArray.full a_p n_total before)
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (naive_C_Rules.IntArray.mixed_full tmp_p n_total scratch)
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) bit 2 ((@sublist (List Int)) ((0 : Int)) (bit) (current_costs)))
  ** ((((( &( "cost" ) ) + (bit * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) (Znth bit current_costs __default) (0 : Int))))
  ** ((((( &( "cost" ) ) + (bit * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> (((Znth 1 (Znth bit current_costs __default) (0 : Int)) + zeros)))
  ** (naive_C_Rules.Int64Array2.full (( &( "cost" ) ) + ((bit + 1) * (sizeof(INT64) * 2))) ((30 - bit) - 1) 2 ((@sublist (List Int)) ((bit + 1)) (30) (current_costs)))
    |-- ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (naive_C_Rules.IntArray.full a_p n_total before)
  ** (naive_C_Rules.IntArray.mixed_full tmp_p n_total scratch)
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) bit 2 ((@sublist (List Int)) ((0 : Int)) (bit) ((updated))))
  ** ((((( &( "cost" ) ) + (bit * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) (Znth bit (updated) __default) (0 : Int))))
  ** ((((( &( "cost" ) ) + (bit * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> ((Znth 1 (Znth bit (updated) __default) (0 : Int))))
  ** (naive_C_Rules.Int64Array2.full (( &( "cost" ) ) + ((bit + 1) * (sizeof(INT64) * 2))) ((30 - bit) - 1) 2 ((@sublist (List Int)) ((bit + 1)) (30) ((updated)))) := by
    dsimp only[updated]
    rw[slice_replace_outside [] current_costs 0 bit bit (replace_Znth 1 (CostAt current_costs bit 1+zeros) (Znth bit current_costs [])) (by omega) (by omega) (by omega) (Or.inr (le_refl _)),slice_replace_outside [] current_costs (bit+1) 30 bit (replace_Znth 1 (CostAt current_costs bit 1+zeros) (Znth bit current_costs [])) (by omega) (by omega) (by omega) (Or.inl (by omega))]
    rw[←cell_default (replace_Znth bit (replace_Znth 1 (CostAt current_costs bit 1+zeros) (Znth bit current_costs [])) current_costs) bit 0 __default (by rw[Zlength_replace_Znth];exact hlen) ⟨H7,H8⟩,←cell_default (replace_Znth bit (replace_Znth 1 (CostAt current_costs bit 1+zeros) (Znth bit current_costs [])) current_costs) bit 1 __default (by rw[Zlength_replace_Znth];exact hlen) ⟨H7,H8⟩]
    rw[cost_value_update current_costs bit 1 zeros bit 0 hlen ⟨H7,H8⟩ (by omega) hrow ⟨H7,H8⟩ (by omega),cost_value_update current_costs bit 1 zeros bit 1 hlen ⟨H7,H8⟩ (by omega) hrow ⟨H7,H8⟩ (by omega)]
    simp only[and_self,eq_self_iff_true,Int.reduceEq,true_and,ite_true,ite_false,Int.add_zero]
    rw[cell_default current_costs bit 0 __default hlen ⟨H7,H8⟩,cell_default current_costs bit 1 __default hlen ⟨H7,H8⟩]
    cancel
  have hp0 : ((0 : Int) <= l) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp1 : (l <= (i + 1)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp2 : ((i + 1) <= r) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp3 : (r <= n_total) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp4 : (n_total <= 300000) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp5 : ((0 : Int) <= bit) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp6 : (bit  <  30) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp7 : ((0 : Int) <= capacity) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp8 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp9 : (((@Zlength Int) (before)) = n_total) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp10 : (((@Zlength (Option Int)) (scratch)) = n_total) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp12 : ((0 : Int) <= zeros) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp13 : ((0 : Int) <= (ones + 1)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp14 : ((zeros + (ones + 1)) = ((i + 1) - l)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp15 : (zeros <= n_total) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp16 : ((ones + 1) <= n_total) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp17 : (SolveCountPrefix before cost_before (updated) l (i + 1) bit zeros (ones + 1)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp18 : (CostBound (updated) (capacity + (((i + 1) - l) * ((i + 1) - l)))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨updated,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hsp heap hh⟩

private noncomputable def canonical_solve_entail_wit_2_2 : Prop :=
(
forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (scratch : (List (Option Int))) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (current_costs : (List (List Int))) (i : Int) (zeros : Int) (ones : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i  <  r)) (PreH2 : ((0 : Int) <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : ((0 : Int) <= bit)) (PreH8 : (bit  <  30)) (PreH9 : ((0 : Int) <= capacity)) (PreH10 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH11 : (((@Zlength Int) (before)) = n_total)) (PreH12 : (((@Zlength (Option Int)) (scratch)) = n_total)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH14 : ((0 : Int) <= zeros)) (PreH15 : ((0 : Int) <= ones)) (PreH16 : ((zeros + ones) = (i - l))) (PreH17 : (zeros <= n_total)) (PreH18 : (ones <= n_total)) (PreH19 : (SolveCountPrefix before cost_before current_costs l i bit zeros ones)) (PreH20 : (CostBound current_costs (capacity + ((i - l) * (i - l))))) (PreH21 : ((Z.land (Z.shiftr (Znth i before (0 : Int)) bit) 1) = (0 : Int))) ,
  (naive_C_Rules.IntArray.full a_p n_total before)
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (naive_C_Rules.IntArray.mixed_full tmp_p n_total scratch)
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) bit 2 ((@sublist (List Int)) ((0 : Int)) (bit) (current_costs)))
  ** ((((( &( "cost" ) ) + (bit * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> (((Znth (0 : Int) (Znth bit current_costs __default) (0 : Int)) + ones)))
  ** ((((( &( "cost" ) ) + (bit * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> ((Znth 1 (Znth bit current_costs __default) (0 : Int))))
  ** (naive_C_Rules.Int64Array2.full (( &( "cost" ) ) + ((bit + 1) * (sizeof(INT64) * 2))) ((30 - bit) - 1) 2 ((@sublist (List Int)) ((bit + 1)) (30) (current_costs)))
|--
  EX current_costs_2 : (List (List Int)),
  “ ((0 : Int) <= l) ” &&
  “ (l <= (i + 1)) ” &&
  “ ((i + 1) <= r) ” &&
  “ (r <= n_total) ” &&
  “ (n_total <= 300000) ” &&
  “ ((0 : Int) <= bit) ” &&
  “ (bit  <  30) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807) ” &&
  “ (((@Zlength Int) (before)) = n_total) ” &&
  “ (((@Zlength (Option Int)) (scratch)) = n_total) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (zeros + 1)) ” &&
  “ ((0 : Int) <= ones) ” &&
  “ (((zeros + 1) + ones) = ((i + 1) - l)) ” &&
  “ ((zeros + 1) <= n_total) ” &&
  “ (ones <= n_total) ” &&
  “ (SolveCountPrefix before cost_before current_costs_2 l (i + 1) bit (zeros + 1) ones) ” &&
  “ (CostBound current_costs_2 (capacity + (((i + 1) - l) * ((i + 1) - l)))) ”
  &&  ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (naive_C_Rules.IntArray.full a_p n_total before)
  ** (naive_C_Rules.IntArray.mixed_full tmp_p n_total scratch)
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) bit 2 ((@sublist (List Int)) ((0 : Int)) (bit) (current_costs_2)))
  ** ((((( &( "cost" ) ) + (bit * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) (Znth bit current_costs_2 __default) (0 : Int))))
  ** ((((( &( "cost" ) ) + (bit * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> ((Znth 1 (Znth bit current_costs_2 __default) (0 : Int))))
  ** (naive_C_Rules.Int64Array2.full (( &( "cost" ) ) + ((bit + 1) * (sizeof(INT64) * 2))) ((30 - bit) - 1) 2 ((@sublist (List Int)) ((bit + 1)) (30) (current_costs_2)))
) ∨
(
forall (n_total : Int) (capacity : Int) (before : (List Int)) (scratch : (List (Option Int))) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (current_costs : (List (List Int))) (i : Int) (zeros : Int) (ones : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i  <  r)) (PreH2 : ((0 : Int) <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : ((0 : Int) <= bit)) (PreH8 : (bit  <  30)) (PreH9 : ((0 : Int) <= capacity)) (PreH10 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH11 : (((@Zlength Int) (before)) = n_total)) (PreH12 : (((@Zlength (Option Int)) (scratch)) = n_total)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH14 : ((0 : Int) <= zeros)) (PreH15 : ((0 : Int) <= ones)) (PreH16 : ((zeros + ones) = (i - l))) (PreH17 : (zeros <= n_total)) (PreH18 : (ones <= n_total)) (PreH19 : (SolveCountPrefix before cost_before current_costs l i bit zeros ones)) (PreH20 : (CostBound current_costs (capacity + ((i - l) * (i - l))))) (PreH21 : ((Z.land (Z.shiftr (Znth i before (0 : Int)) bit) 1) = (0 : Int))) ,
  TT && emp 
|--
  “ (CostBound current_costs (capacity + (((i + 1) - l) * ((i + 1) - l)))) ” &&
  “ (SolveCountPrefix before cost_before current_costs l (i + 1) bit (zeros + 1) ones) ” &&
  “ (((Znth (0 : Int) (Znth bit current_costs __default) (0 : Int)) + ones) = (Znth (0 : Int) (Znth bit current_costs __default) (0 : Int))) ”
  &&  emp
)

theorem proof_of_solve_entail_wit_2_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_goal.solve_entail_wit_2_2 := by
  change canonical_solve_entail_wit_2_2
  unfold canonical_solve_entail_wit_2_2
  left
  intro n_total a_p tmp_p capacity before scratch cost_before l r bit current_costs i zeros ones __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21
  let updated:=replace_Znth bit (replace_Znth 0 (CostAt current_costs bit 0+ones) (Znth bit current_costs [])) current_costs
  have hlen:=H19.2.2.2.1
  have hrow:=(H19.2.2.2.2.1 bit ⟨H7,H8⟩).2
  have hbit:BitAt (Znth i before 0) bit=0:=by
    exact H21
  have hprefix:=solve_count_step before cost_before current_costs l i bit zeros ones 0 ⟨H2,H3⟩ (by omega) ⟨H7,H8⟩ (by omega) hbit H19
  norm_num only[Int.reduceEq,ite_true,ite_false,Int.add_zero] at hprefix
  have hbound:=cost_bound_update current_costs bit 0 ones (capacity+(i-l)*(i-l)) (capacity+(i+1-l)*(i+1-l)) H20 ⟨H7,H8⟩ (by omega) hrow (by omega) (by nlinarith only[H2,H3,H14,H15,H16])
  have hsp:
    (naive_C_Rules.IntArray.full a_p n_total before)
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (naive_C_Rules.IntArray.mixed_full tmp_p n_total scratch)
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) bit 2 ((@sublist (List Int)) ((0 : Int)) (bit) (current_costs)))
  ** ((((( &( "cost" ) ) + (bit * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> (((Znth (0 : Int) (Znth bit current_costs __default) (0 : Int)) + ones)))
  ** ((((( &( "cost" ) ) + (bit * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> ((Znth 1 (Znth bit current_costs __default) (0 : Int))))
  ** (naive_C_Rules.Int64Array2.full (( &( "cost" ) ) + ((bit + 1) * (sizeof(INT64) * 2))) ((30 - bit) - 1) 2 ((@sublist (List Int)) ((bit + 1)) (30) (current_costs)))
    |-- ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (naive_C_Rules.IntArray.full a_p n_total before)
  ** (naive_C_Rules.IntArray.mixed_full tmp_p n_total scratch)
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) bit 2 ((@sublist (List Int)) ((0 : Int)) (bit) ((updated))))
  ** ((((( &( "cost" ) ) + (bit * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) (Znth bit (updated) __default) (0 : Int))))
  ** ((((( &( "cost" ) ) + (bit * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> ((Znth 1 (Znth bit (updated) __default) (0 : Int))))
  ** (naive_C_Rules.Int64Array2.full (( &( "cost" ) ) + ((bit + 1) * (sizeof(INT64) * 2))) ((30 - bit) - 1) 2 ((@sublist (List Int)) ((bit + 1)) (30) ((updated)))) := by
    dsimp only[updated]
    rw[slice_replace_outside [] current_costs 0 bit bit (replace_Znth 0 (CostAt current_costs bit 0+ones) (Znth bit current_costs [])) (by omega) (by omega) (by omega) (Or.inr (le_refl _)),slice_replace_outside [] current_costs (bit+1) 30 bit (replace_Znth 0 (CostAt current_costs bit 0+ones) (Znth bit current_costs [])) (by omega) (by omega) (by omega) (Or.inl (by omega))]
    rw[←cell_default (replace_Znth bit (replace_Znth 0 (CostAt current_costs bit 0+ones) (Znth bit current_costs [])) current_costs) bit 0 __default (by rw[Zlength_replace_Znth];exact hlen) ⟨H7,H8⟩,←cell_default (replace_Znth bit (replace_Znth 0 (CostAt current_costs bit 0+ones) (Znth bit current_costs [])) current_costs) bit 1 __default (by rw[Zlength_replace_Znth];exact hlen) ⟨H7,H8⟩]
    rw[cost_value_update current_costs bit 0 ones bit 0 hlen ⟨H7,H8⟩ (by omega) hrow ⟨H7,H8⟩ (by omega),cost_value_update current_costs bit 0 ones bit 1 hlen ⟨H7,H8⟩ (by omega) hrow ⟨H7,H8⟩ (by omega)]
    simp only[and_self,eq_self_iff_true,Int.reduceEq,true_and,ite_true,ite_false,Int.add_zero]
    rw[cell_default current_costs bit 0 __default hlen ⟨H7,H8⟩,cell_default current_costs bit 1 __default hlen ⟨H7,H8⟩]
    cancel
  have hp0 : ((0 : Int) <= l) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp1 : (l <= (i + 1)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp2 : ((i + 1) <= r) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp3 : (r <= n_total) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp4 : (n_total <= 300000) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp5 : ((0 : Int) <= bit) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp6 : (bit  <  30) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp7 : ((0 : Int) <= capacity) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp8 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp9 : (((@Zlength Int) (before)) = n_total) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp10 : (((@Zlength (Option Int)) (scratch)) = n_total) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp12 : ((0 : Int) <= (zeros + 1)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp13 : ((0 : Int) <= ones) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp14 : (((zeros + 1) + ones) = ((i + 1) - l)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp15 : ((zeros + 1) <= n_total) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp16 : (ones <= n_total) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp17 : (SolveCountPrefix before cost_before (updated) l (i + 1) bit (zeros + 1) ones) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp18 : (CostBound (updated) (capacity + (((i + 1) - l) * ((i + 1) - l)))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨updated,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hsp heap hh⟩

private noncomputable def canonical_solve_entail_wit_3 : Prop :=
(
forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (scratch : (List (Option Int))) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (current_costs : (List (List Int))) (i : Int) (zeros : Int) (ones : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i >= r)) (PreH2 : ((0 : Int) <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : ((0 : Int) <= bit)) (PreH8 : (bit  <  30)) (PreH9 : ((0 : Int) <= capacity)) (PreH10 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH11 : (((@Zlength Int) (before)) = n_total)) (PreH12 : (((@Zlength (Option Int)) (scratch)) = n_total)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH14 : ((0 : Int) <= zeros)) (PreH15 : ((0 : Int) <= ones)) (PreH16 : ((zeros + ones) = (i - l))) (PreH17 : (zeros <= n_total)) (PreH18 : (ones <= n_total)) (PreH19 : (SolveCountPrefix before cost_before current_costs l i bit zeros ones)) (PreH20 : (CostBound current_costs (capacity + ((i - l) * (i - l))))) ,
  ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (naive_C_Rules.IntArray.full a_p n_total before)
  ** (naive_C_Rules.IntArray.mixed_full tmp_p n_total scratch)
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) bit 2 ((@sublist (List Int)) ((0 : Int)) (bit) (current_costs)))
  ** ((((( &( "cost" ) ) + (bit * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) (Znth bit current_costs __default) (0 : Int))))
  ** ((((( &( "cost" ) ) + (bit * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> ((Znth 1 (Znth bit current_costs __default) (0 : Int))))
  ** (naive_C_Rules.Int64Array2.full (( &( "cost" ) ) + ((bit + 1) * (sizeof(INT64) * 2))) ((30 - bit) - 1) 2 ((@sublist (List Int)) ((bit + 1)) (30) (current_costs)))
|--
  EX counted_costs : (List (List Int)), EX scratch_current : (List (Option Int)),
  “ ((0 : Int) <= l) ” &&
  “ (l <= l) ” &&
  “ (l <= r) ” &&
  “ (r <= n_total) ” &&
  “ (n_total <= 300000) ” &&
  “ (l <= l) ” &&
  “ (l <= l) ” &&
  “ ((0 : Int) <= bit) ” &&
  “ (bit  <  30) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807) ” &&
  “ (((@Zlength Int) (before)) = n_total) ” &&
  “ (((@Zlength (Option Int)) (scratch_current)) = n_total) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000))) ” &&
  “ (SolveCountPrefix before cost_before counted_costs l r bit zeros ones) ” &&
  “ (CostBound counted_costs (capacity + ((r - l) * (r - l)))) ” &&
  “ (StablePartitionPrefix before scratch_current l r bit l l (0 : Int)) ”
  &&  ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (naive_C_Rules.IntArray.full a_p n_total before)
  ** (naive_C_Rules.IntArray.mixed_full tmp_p n_total scratch_current)
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs)
) ∨
(
forall (n_total : Int) (capacity : Int) (before : (List Int)) (scratch : (List (Option Int))) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (current_costs : (List (List Int))) (i : Int) (zeros : Int) (ones : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth 1 (Znth bit current_costs __default) (0 : Int)) <= 9223372036854775807)) (PreH2 : ((Znth (0 : Int) (Znth bit current_costs __default) (0 : Int)) <= 9223372036854775807)) (PreH3 : ((Znth 1 (Znth bit current_costs __default) (0 : Int)) >= (-9223372036854775808))) (PreH4 : ((Znth (0 : Int) (Znth bit current_costs __default) (0 : Int)) >= (-9223372036854775808))) (PreH5 : (i >= r)) (PreH6 : ((0 : Int) <= l)) (PreH7 : (l <= i)) (PreH8 : (i <= r)) (PreH9 : (r <= n_total)) (PreH10 : (n_total <= 300000)) (PreH11 : ((0 : Int) <= bit)) (PreH12 : (bit  <  30)) (PreH13 : ((0 : Int) <= capacity)) (PreH14 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH15 : (((@Zlength Int) (before)) = n_total)) (PreH16 : (((@Zlength (Option Int)) (scratch)) = n_total)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH18 : ((0 : Int) <= zeros)) (PreH19 : ((0 : Int) <= ones)) (PreH20 : ((zeros + ones) = (i - l))) (PreH21 : (zeros <= n_total)) (PreH22 : (ones <= n_total)) (PreH23 : (SolveCountPrefix before cost_before current_costs l i bit zeros ones)) (PreH24 : (CostBound current_costs (capacity + ((i - l) * (i - l))))) ,
  (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) bit 2 ((@sublist (List Int)) ((0 : Int)) (bit) (current_costs)))
  ** ((((( &( "cost" ) ) + (bit * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) (Znth bit current_costs __default) (0 : Int))))
  ** ((((( &( "cost" ) ) + (bit * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> ((Znth 1 (Znth bit current_costs __default) (0 : Int))))
  ** (naive_C_Rules.Int64Array2.full (( &( "cost" ) ) + ((bit + 1) * (sizeof(INT64) * 2))) ((30 - bit) - 1) 2 ((@sublist (List Int)) ((bit + 1)) (30) (current_costs)))
|--
  EX counted_costs : (List (List Int)),
  “ ((0 : Int) <= l) ” &&
  “ (l <= l) ” &&
  “ (l <= r) ” &&
  “ (r <= n_total) ” &&
  “ (n_total <= 300000) ” &&
  “ (l <= l) ” &&
  “ (l <= l) ” &&
  “ ((0 : Int) <= bit) ” &&
  “ (bit  <  30) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807) ” &&
  “ (((@Zlength Int) (before)) = n_total) ” &&
  “ (((@Zlength (Option Int)) (scratch)) = n_total) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000))) ” &&
  “ (SolveCountPrefix before cost_before counted_costs l r bit zeros ones) ” &&
  “ (CostBound counted_costs (capacity + ((r - l) * (r - l)))) ” &&
  “ (StablePartitionPrefix before scratch l r bit l l (0 : Int)) ”
  &&  (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs)
)

theorem proof_of_solve_entail_wit_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_goal.solve_entail_wit_3 := by
  change canonical_solve_entail_wit_3
  unfold canonical_solve_entail_wit_3
  right
  intro n_total capacity before scratch cost_before l r bit current_costs i zeros ones __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24
  have he:i=r:=by omega
  have hprefix:=he ▸ H23
  have hbound:=he ▸ H24
  have hstable:=stable_zero_init before scratch l r bit
  have hsp:
    (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) bit 2 ((@sublist (List Int)) ((0 : Int)) (bit) (current_costs)))
  ** ((((( &( "cost" ) ) + (bit * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) (Znth bit current_costs __default) (0 : Int))))
  ** ((((( &( "cost" ) ) + (bit * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> ((Znth 1 (Znth bit current_costs __default) (0 : Int))))
  ** (naive_C_Rules.Int64Array2.full (( &( "cost" ) ) + ((bit + 1) * (sizeof(INT64) * 2))) ((30 - bit) - 1) 2 ((@sublist (List Int)) ((bit + 1)) (30) (current_costs)))
    |-- (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) 30 2 (current_costs)) := by
    rw[Znth_indep current_costs bit __default [] (by rw[H23.2.2.2.1];omega)]
    simpa only[Int.zero_mul,Int.add_zero,Int.one_mul] using cost_row_merge ( &( "cost" ) ) bit current_costs H23.2.2.2.1 (by omega) ((H23.2.2.2.2.1 bit (by omega)).2)
  have hp0 : ((0 : Int) <= l) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp1 : (l <= l) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp2 : (l <= r) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp3 : (r <= n_total) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp4 : (n_total <= 300000) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp5 : (l <= l) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp6 : (l <= l) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp7 : ((0 : Int) <= bit) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp8 : (bit  <  30) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp9 : ((0 : Int) <= capacity) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp10 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp11 : (((@Zlength Int) (before)) = n_total) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp12 : (((@Zlength (Option Int)) (scratch)) = n_total) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp14 : (SolveCountPrefix before cost_before (current_costs) l r bit zeros ones) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp15 : (CostBound (current_costs) (capacity + ((r - l) * (r - l)))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp16 : (StablePartitionPrefix before scratch l r bit l l (0 : Int)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨current_costs,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hsp heap hh⟩

private noncomputable def canonical_solve_entail_wit_4_1 : Prop :=
(
forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (counted_costs : (List (List Int))) (scratch_current : (List (Option Int))) (i : Int) (p : Int) (ones : Int) (zeros : Int) ,
forall (PreH1 : ((Z.land (Z.shiftr (Znth i before (0 : Int)) bit) 1) = (0 : Int))) (PreH2 : (i  <  r)) (PreH3 : ((0 : Int) <= l)) (PreH4 : (l <= i)) (PreH5 : (i <= r)) (PreH6 : (r <= n_total)) (PreH7 : (n_total <= 300000)) (PreH8 : (l <= p)) (PreH9 : (p <= i)) (PreH10 : ((0 : Int) <= bit)) (PreH11 : (bit  <  30)) (PreH12 : ((0 : Int) <= capacity)) (PreH13 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH14 : (((@Zlength Int) (before)) = n_total)) (PreH15 : (((@Zlength (Option Int)) (scratch_current)) = n_total)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH17 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones)) (PreH18 : (CostBound counted_costs (capacity + ((r - l) * (r - l))))) (PreH19 : (StablePartitionPrefix before scratch_current l r bit i p (0 : Int))) ,
  (naive_C_Rules.IntArray.mixed_full tmp_p n_total ((@replace_Znth (Option Int)) (p) (((@Option.some Int) ((Znth i before (0 : Int))))) (scratch_current)))
  ** (naive_C_Rules.IntArray.full a_p n_total before)
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs)
|--
  EX counted_costs_2 : (List (List Int)), EX scratch_current_2 : (List (Option Int)),
  “ ((0 : Int) <= l) ” &&
  “ (l <= (i + 1)) ” &&
  “ ((i + 1) <= r) ” &&
  “ (r <= n_total) ” &&
  “ (n_total <= 300000) ” &&
  “ (l <= (p + 1)) ” &&
  “ ((p + 1) <= (i + 1)) ” &&
  “ ((0 : Int) <= bit) ” &&
  “ (bit  <  30) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807) ” &&
  “ (((@Zlength Int) (before)) = n_total) ” &&
  “ (((@Zlength (Option Int)) (scratch_current_2)) = n_total) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000))) ” &&
  “ (SolveCountPrefix before cost_before counted_costs_2 l r bit zeros ones) ” &&
  “ (CostBound counted_costs_2 (capacity + ((r - l) * (r - l)))) ” &&
  “ (StablePartitionPrefix before scratch_current_2 l r bit (i + 1) (p + 1) (0 : Int)) ”
  &&  ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (naive_C_Rules.IntArray.full a_p n_total before)
  ** (naive_C_Rules.IntArray.mixed_full tmp_p n_total scratch_current_2)
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs_2)
) ∨
(
forall (n_total : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (counted_costs : (List (List Int))) (scratch_current : (List (Option Int))) (i : Int) (p : Int) (ones : Int) (zeros : Int) ,
forall (PreH1 : ((Z.land (Z.shiftr (Znth i before (0 : Int)) bit) 1) = (0 : Int))) (PreH2 : (i  <  r)) (PreH3 : ((0 : Int) <= l)) (PreH4 : (l <= i)) (PreH5 : (i <= r)) (PreH6 : (r <= n_total)) (PreH7 : (n_total <= 300000)) (PreH8 : (l <= p)) (PreH9 : (p <= i)) (PreH10 : ((0 : Int) <= bit)) (PreH11 : (bit  <  30)) (PreH12 : ((0 : Int) <= capacity)) (PreH13 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH14 : (((@Zlength Int) (before)) = n_total)) (PreH15 : (((@Zlength (Option Int)) (scratch_current)) = n_total)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH17 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones)) (PreH18 : (CostBound counted_costs (capacity + ((r - l) * (r - l))))) (PreH19 : (StablePartitionPrefix before scratch_current l r bit i p (0 : Int))) ,
  TT && emp 
|--
  “ (StablePartitionPrefix before ((@replace_Znth (Option Int)) (p) (((@Option.some Int) ((Znth i before (0 : Int))))) (scratch_current)) l r bit (i + 1) (p + 1) (0 : Int)) ” &&
  “ (((@Zlength (Option Int)) (((@replace_Znth (Option Int)) (p) (((@Option.some Int) ((Znth i before (0 : Int))))) (scratch_current)))) = n_total) ”
  &&  emp
)

theorem proof_of_solve_entail_wit_4_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_goal.solve_entail_wit_4_1 := by
  change canonical_solve_entail_wit_4_1
  unfold canonical_solve_entail_wit_4_1
  right
  intro n_total capacity before cost_before l r bit counted_costs scratch_current i p ones zeros H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19
  have hstep:=stable_zero_step before scratch_current l r bit i p ⟨H3,H4⟩ H2 (by omega) ⟨H8,H9⟩ (by omega) H19
  have hsp:
    TT && emp
    |-- emp := by
    exact fun _ h=>h.2
  have hp0 : (StablePartitionPrefix before ((@replace_Znth (Option Int)) (p) (((@Option.some Int) ((Znth i before (0 : Int))))) (scratch_current)) l r bit (i + 1) (p + 1) (0 : Int)) := by
    exact hstep.1 H1
  have hp1 : (((@Zlength (Option Int)) (((@replace_Znth (Option Int)) (p) (((@Option.some Int) ((Znth i before (0 : Int))))) (scratch_current)))) = n_total) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨hp0,hp1,hsp heap hh⟩

private noncomputable def canonical_solve_entail_wit_4_2 : Prop :=
(
forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (counted_costs : (List (List Int))) (scratch_current : (List (Option Int))) (i : Int) (p : Int) (ones : Int) (zeros : Int) ,
forall (PreH1 : ((Z.land (Z.shiftr (Znth i before (0 : Int)) bit) 1) ≠ (0 : Int))) (PreH2 : (i  <  r)) (PreH3 : ((0 : Int) <= l)) (PreH4 : (l <= i)) (PreH5 : (i <= r)) (PreH6 : (r <= n_total)) (PreH7 : (n_total <= 300000)) (PreH8 : (l <= p)) (PreH9 : (p <= i)) (PreH10 : ((0 : Int) <= bit)) (PreH11 : (bit  <  30)) (PreH12 : ((0 : Int) <= capacity)) (PreH13 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH14 : (((@Zlength Int) (before)) = n_total)) (PreH15 : (((@Zlength (Option Int)) (scratch_current)) = n_total)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH17 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones)) (PreH18 : (CostBound counted_costs (capacity + ((r - l) * (r - l))))) (PreH19 : (StablePartitionPrefix before scratch_current l r bit i p (0 : Int))) ,
  (naive_C_Rules.IntArray.full a_p n_total before)
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (naive_C_Rules.IntArray.mixed_full tmp_p n_total scratch_current)
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs)
|--
  EX counted_costs_2 : (List (List Int)), EX scratch_current_2 : (List (Option Int)),
  “ ((0 : Int) <= l) ” &&
  “ (l <= (i + 1)) ” &&
  “ ((i + 1) <= r) ” &&
  “ (r <= n_total) ” &&
  “ (n_total <= 300000) ” &&
  “ (l <= p) ” &&
  “ (p <= (i + 1)) ” &&
  “ ((0 : Int) <= bit) ” &&
  “ (bit  <  30) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807) ” &&
  “ (((@Zlength Int) (before)) = n_total) ” &&
  “ (((@Zlength (Option Int)) (scratch_current_2)) = n_total) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000))) ” &&
  “ (SolveCountPrefix before cost_before counted_costs_2 l r bit zeros ones) ” &&
  “ (CostBound counted_costs_2 (capacity + ((r - l) * (r - l)))) ” &&
  “ (StablePartitionPrefix before scratch_current_2 l r bit (i + 1) p (0 : Int)) ”
  &&  ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (naive_C_Rules.IntArray.full a_p n_total before)
  ** (naive_C_Rules.IntArray.mixed_full tmp_p n_total scratch_current_2)
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs_2)
) ∨
(
forall (n_total : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (counted_costs : (List (List Int))) (scratch_current : (List (Option Int))) (i : Int) (p : Int) (ones : Int) (zeros : Int) ,
forall (PreH1 : ((Z.land (Z.shiftr (Znth i before (0 : Int)) bit) 1) ≠ (0 : Int))) (PreH2 : (i  <  r)) (PreH3 : ((0 : Int) <= l)) (PreH4 : (l <= i)) (PreH5 : (i <= r)) (PreH6 : (r <= n_total)) (PreH7 : (n_total <= 300000)) (PreH8 : (l <= p)) (PreH9 : (p <= i)) (PreH10 : ((0 : Int) <= bit)) (PreH11 : (bit  <  30)) (PreH12 : ((0 : Int) <= capacity)) (PreH13 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH14 : (((@Zlength Int) (before)) = n_total)) (PreH15 : (((@Zlength (Option Int)) (scratch_current)) = n_total)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH17 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones)) (PreH18 : (CostBound counted_costs (capacity + ((r - l) * (r - l))))) (PreH19 : (StablePartitionPrefix before scratch_current l r bit i p (0 : Int))) ,
  TT && emp 
|--
  “ (StablePartitionPrefix before scratch_current l r bit (i + 1) p (0 : Int)) ”
  &&  emp
)

theorem proof_of_solve_entail_wit_4_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_goal.solve_entail_wit_4_2 := by
  change canonical_solve_entail_wit_4_2
  unfold canonical_solve_entail_wit_4_2
  right
  intro n_total capacity before cost_before l r bit counted_costs scratch_current i p ones zeros H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19
  have hstep:=stable_zero_step before scratch_current l r bit i p ⟨H3,H4⟩ H2 (by omega) ⟨H8,H9⟩ (by omega) H19
  have hsp:
    TT && emp
    |-- emp := by
    exact fun _ h=>h.2
  have hp0 : (StablePartitionPrefix before scratch_current l r bit (i + 1) p (0 : Int)) := by
    exact hstep.2 H1
  intro heap hh
  exact ⟨hp0,hsp heap hh⟩

private noncomputable def canonical_solve_entail_wit_5 : Prop :=
(
forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (counted_costs : (List (List Int))) (scratch_current : (List (Option Int))) (i : Int) (p : Int) (ones : Int) (zeros : Int) ,
forall (PreH1 : (i >= r)) (PreH2 : ((0 : Int) <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : (l <= p)) (PreH8 : (p <= i)) (PreH9 : ((0 : Int) <= bit)) (PreH10 : (bit  <  30)) (PreH11 : ((0 : Int) <= capacity)) (PreH12 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH13 : (((@Zlength Int) (before)) = n_total)) (PreH14 : (((@Zlength (Option Int)) (scratch_current)) = n_total)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH16 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones)) (PreH17 : (CostBound counted_costs (capacity + ((r - l) * (r - l))))) (PreH18 : (StablePartitionPrefix before scratch_current l r bit i p (0 : Int))) ,
  ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (naive_C_Rules.IntArray.full a_p n_total before)
  ** (naive_C_Rules.IntArray.mixed_full tmp_p n_total scratch_current)
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs)
|--
  EX counted_costs_2 : (List (List Int)), EX scratch_current_2 : (List (Option Int)),
  “ ((0 : Int) <= l) ” &&
  “ (l <= l) ” &&
  “ (l <= r) ” &&
  “ (r <= n_total) ” &&
  “ (n_total <= 300000) ” &&
  “ (l <= p) ” &&
  “ (p <= p) ” &&
  “ (p <= r) ” &&
  “ (p = (l + zeros)) ” &&
  “ ((0 : Int) <= bit) ” &&
  “ (bit  <  30) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807) ” &&
  “ (((@Zlength Int) (before)) = n_total) ” &&
  “ (((@Zlength (Option Int)) (scratch_current_2)) = n_total) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000))) ” &&
  “ (SolveCountPrefix before cost_before counted_costs_2 l r bit zeros ones) ” &&
  “ (CostBound counted_costs_2 (capacity + ((r - l) * (r - l)))) ” &&
  “ (StablePartitionPrefix before scratch_current_2 l r bit l p 1) ”
  &&  ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (naive_C_Rules.IntArray.full a_p n_total before)
  ** (naive_C_Rules.IntArray.mixed_full tmp_p n_total scratch_current_2)
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs_2)
) ∨
(
forall (n_total : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (counted_costs : (List (List Int))) (scratch_current : (List (Option Int))) (i : Int) (p : Int) (ones : Int) (zeros : Int) ,
forall (PreH1 : (i >= r)) (PreH2 : ((0 : Int) <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : (l <= p)) (PreH8 : (p <= i)) (PreH9 : ((0 : Int) <= bit)) (PreH10 : (bit  <  30)) (PreH11 : ((0 : Int) <= capacity)) (PreH12 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH13 : (((@Zlength Int) (before)) = n_total)) (PreH14 : (((@Zlength (Option Int)) (scratch_current)) = n_total)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH16 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones)) (PreH17 : (CostBound counted_costs (capacity + ((r - l) * (r - l))))) (PreH18 : (StablePartitionPrefix before scratch_current l r bit i p (0 : Int))) ,
  TT && emp 
|--
  “ (StablePartitionPrefix before scratch_current l r bit l p 1) ” &&
  “ (p = (l + zeros)) ”
  &&  emp
)

theorem proof_of_solve_entail_wit_5 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_goal.solve_entail_wit_5 := by
  change canonical_solve_entail_wit_5
  unfold canonical_solve_entail_wit_5
  right
  intro n_total capacity before cost_before l r bit counted_costs scratch_current i p ones zeros H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18
  have he:i=r:=by omega
  have hstable:=stable_one_init before scratch_current l r bit p (he ▸ H18)
  have hmid:=stable_zero_mid before scratch_current l r bit p zeros (by omega) (by omega) (by omega) (by omega) (he ▸ H18) H16.1
  have hsp:
    TT && emp
    |-- emp := by
    exact fun _ h=>h.2
  have hp0 : (StablePartitionPrefix before scratch_current l r bit l p 1) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp1 : (p = (l + zeros)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨hp0,hp1,hsp heap hh⟩

private noncomputable def canonical_solve_entail_wit_6 : Prop :=
(
forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (counted_costs : (List (List Int))) (scratch_current : (List (Option Int))) (i : Int) (mid : Int) (p : Int) (zeros : Int) (ones : Int) ,
forall (PreH1 : (i  <  r)) (PreH2 : ((0 : Int) <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : (l <= mid)) (PreH8 : (mid <= p)) (PreH9 : (p <= r)) (PreH10 : (mid = (l + zeros))) (PreH11 : ((0 : Int) <= bit)) (PreH12 : (bit  <  30)) (PreH13 : ((0 : Int) <= capacity)) (PreH14 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH15 : (((@Zlength Int) (before)) = n_total)) (PreH16 : (((@Zlength (Option Int)) (scratch_current)) = n_total)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH18 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones)) (PreH19 : (CostBound counted_costs (capacity + ((r - l) * (r - l))))) (PreH20 : (StablePartitionPrefix before scratch_current l r bit i p 1)) (PreH21 : ((Z.land (Z.shiftr (Znth i before (0 : Int)) bit) 1) ≠ (0 : Int))) ,
  (naive_C_Rules.IntArray.full a_p n_total before)
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "bit" ) )) # Int |-> (bit))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "mid" ) )) # Int |-> (mid))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "zeros" ) )) # Int64 |-> (zeros))
  ** ((( &( "ones" ) )) # Int64 |-> (ones))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (naive_C_Rules.IntArray.mixed_full tmp_p n_total scratch_current)
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs)
|--
  “ (p  <  r) ” &&
  “ (ones <= 9223372036854775807) ” &&
  “ (zeros <= 9223372036854775807) ” &&
  “ (ones >= (-9223372036854775808)) ” &&
  “ (zeros >= (-9223372036854775808)) ” &&
  “ (mid <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (bit <= INT_MAX) ” &&
  “ (l <= INT_MAX) ” &&
  “ (mid >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ (bit >= INT_MIN) ” &&
  “ (l >= INT_MIN) ” &&
  “ (i  <  r) ” &&
  “ ((0 : Int) <= l) ” &&
  “ (l <= i) ” &&
  “ (i <= r) ” &&
  “ (r <= n_total) ” &&
  “ (n_total <= 300000) ” &&
  “ (l <= mid) ” &&
  “ (mid <= p) ” &&
  “ (p <= r) ” &&
  “ (mid = (l + zeros)) ” &&
  “ ((0 : Int) <= bit) ” &&
  “ (bit  <  30) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807) ” &&
  “ (((@Zlength Int) (before)) = n_total) ” &&
  “ (((@Zlength (Option Int)) (scratch_current)) = n_total) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000))) ” &&
  “ (SolveCountPrefix before cost_before counted_costs l r bit zeros ones) ” &&
  “ (CostBound counted_costs (capacity + ((r - l) * (r - l)))) ” &&
  “ (StablePartitionPrefix before scratch_current l r bit i p 1) ” &&
  “ ((Z.land (Z.shiftr (Znth i before (0 : Int)) bit) 1) ≠ (0 : Int)) ”
  &&  ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** (naive_C_Rules.IntArray.full a_p n_total before)
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "bit" ) )) # Int |-> (bit))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "mid" ) )) # Int |-> (mid))
  ** ((( &( "zeros" ) )) # Int64 |-> (zeros))
  ** ((( &( "ones" ) )) # Int64 |-> (ones))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (naive_C_Rules.IntArray.mixed_full tmp_p n_total scratch_current)
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs)
) ∨
(
forall (n_total : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (counted_costs : (List (List Int))) (scratch_current : (List (Option Int))) (i : Int) (mid : Int) (p : Int) (zeros : Int) (ones : Int) ,
forall (PreH1 : (ones <= 9223372036854775807)) (PreH2 : (zeros <= 9223372036854775807)) (PreH3 : (ones >= (-9223372036854775808))) (PreH4 : (zeros >= (-9223372036854775808))) (PreH5 : (p <= INT_MAX)) (PreH6 : (mid <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (bit <= INT_MAX)) (PreH9 : (r <= INT_MAX)) (PreH10 : (l <= INT_MAX)) (PreH11 : (p >= INT_MIN)) (PreH12 : (mid >= INT_MIN)) (PreH13 : (i >= INT_MIN)) (PreH14 : (bit >= INT_MIN)) (PreH15 : (r >= INT_MIN)) (PreH16 : (l >= INT_MIN)) (PreH17 : (i  <  r)) (PreH18 : ((0 : Int) <= l)) (PreH19 : (l <= i)) (PreH20 : (i <= r)) (PreH21 : (r <= n_total)) (PreH22 : (n_total <= 300000)) (PreH23 : (l <= mid)) (PreH24 : (mid <= p)) (PreH25 : (p <= r)) (PreH26 : (mid = (l + zeros))) (PreH27 : ((0 : Int) <= bit)) (PreH28 : (bit  <  30)) (PreH29 : ((0 : Int) <= capacity)) (PreH30 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH31 : (((@Zlength Int) (before)) = n_total)) (PreH32 : (((@Zlength (Option Int)) (scratch_current)) = n_total)) (PreH33 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH34 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones)) (PreH35 : (CostBound counted_costs (capacity + ((r - l) * (r - l))))) (PreH36 : (StablePartitionPrefix before scratch_current l r bit i p 1)) (PreH37 : ((Z.land (Z.shiftr (Znth i before (0 : Int)) bit) 1) ≠ (0 : Int))) ,
  TT && emp 
|--
  “ (p  <  r) ”
  &&  emp
)

theorem proof_of_solve_entail_wit_6 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_goal.solve_entail_wit_6 := by
  change canonical_solve_entail_wit_6
  unfold canonical_solve_entail_wit_6
  right
  intro n_total capacity before cost_before l r bit counted_costs scratch_current i mid p zeros ones H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37
  have hsp:
    TT && emp
    |-- emp := by
    exact fun _ h=>h.2
  have hp0 : (p  <  r) := by
    apply stable_one_room before scratch_current l r bit i p ⟨H18,H19⟩ H17 (by omega) (by omega) (by omega) H36
    rcases bit_binary (Znth i before 0) bit with h|h
    · exact False.elim (H37 h)
    · exact h
  intro heap hh
  exact ⟨hp0,hsp heap hh⟩

private noncomputable def canonical_solve_entail_wit_7_1 : Prop :=
(
forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (counted_costs : (List (List Int))) (scratch_current : (List (Option Int))) (i : Int) (mid : Int) (p : Int) (zeros : Int) (ones : Int) ,
forall (PreH1 : (p  <  r)) (PreH2 : (ones <= 9223372036854775807)) (PreH3 : (zeros <= 9223372036854775807)) (PreH4 : (ones >= (-9223372036854775808))) (PreH5 : (zeros >= (-9223372036854775808))) (PreH6 : (mid <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (bit <= INT_MAX)) (PreH9 : (l <= INT_MAX)) (PreH10 : (mid >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (bit >= INT_MIN)) (PreH13 : (l >= INT_MIN)) (PreH14 : (i  <  r)) (PreH15 : ((0 : Int) <= l)) (PreH16 : (l <= i)) (PreH17 : (i <= r)) (PreH18 : (r <= n_total)) (PreH19 : (n_total <= 300000)) (PreH20 : (l <= mid)) (PreH21 : (mid <= p)) (PreH22 : (p <= r)) (PreH23 : (mid = (l + zeros))) (PreH24 : ((0 : Int) <= bit)) (PreH25 : (bit  <  30)) (PreH26 : ((0 : Int) <= capacity)) (PreH27 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH28 : (((@Zlength Int) (before)) = n_total)) (PreH29 : (((@Zlength (Option Int)) (scratch_current)) = n_total)) (PreH30 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH31 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones)) (PreH32 : (CostBound counted_costs (capacity + ((r - l) * (r - l))))) (PreH33 : (StablePartitionPrefix before scratch_current l r bit i p 1)) (PreH34 : ((Z.land (Z.shiftr (Znth i before (0 : Int)) bit) 1) ≠ (0 : Int))) ,
  (naive_C_Rules.IntArray.mixed_full tmp_p n_total ((@replace_Znth (Option Int)) (p) (((@Option.some Int) ((Znth i before (0 : Int))))) (scratch_current)))
  ** (naive_C_Rules.IntArray.full a_p n_total before)
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs)
|--
  EX counted_costs_2 : (List (List Int)), EX scratch_current_2 : (List (Option Int)),
  “ ((0 : Int) <= l) ” &&
  “ (l <= (i + 1)) ” &&
  “ ((i + 1) <= r) ” &&
  “ (r <= n_total) ” &&
  “ (n_total <= 300000) ” &&
  “ (l <= mid) ” &&
  “ (mid <= (p + 1)) ” &&
  “ ((p + 1) <= r) ” &&
  “ (mid = (l + zeros)) ” &&
  “ ((0 : Int) <= bit) ” &&
  “ (bit  <  30) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807) ” &&
  “ (((@Zlength Int) (before)) = n_total) ” &&
  “ (((@Zlength (Option Int)) (scratch_current_2)) = n_total) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000))) ” &&
  “ (SolveCountPrefix before cost_before counted_costs_2 l r bit zeros ones) ” &&
  “ (CostBound counted_costs_2 (capacity + ((r - l) * (r - l)))) ” &&
  “ (StablePartitionPrefix before scratch_current_2 l r bit (i + 1) (p + 1) 1) ”
  &&  ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (naive_C_Rules.IntArray.full a_p n_total before)
  ** (naive_C_Rules.IntArray.mixed_full tmp_p n_total scratch_current_2)
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs_2)
) ∨
(
forall (n_total : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (counted_costs : (List (List Int))) (scratch_current : (List (Option Int))) (i : Int) (mid : Int) (p : Int) (zeros : Int) (ones : Int) ,
forall (PreH1 : (p  <  r)) (PreH2 : (ones <= 9223372036854775807)) (PreH3 : (zeros <= 9223372036854775807)) (PreH4 : (ones >= (-9223372036854775808))) (PreH5 : (zeros >= (-9223372036854775808))) (PreH6 : (mid <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (bit <= INT_MAX)) (PreH9 : (l <= INT_MAX)) (PreH10 : (mid >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (bit >= INT_MIN)) (PreH13 : (l >= INT_MIN)) (PreH14 : (i  <  r)) (PreH15 : ((0 : Int) <= l)) (PreH16 : (l <= i)) (PreH17 : (i <= r)) (PreH18 : (r <= n_total)) (PreH19 : (n_total <= 300000)) (PreH20 : (l <= mid)) (PreH21 : (mid <= p)) (PreH22 : (p <= r)) (PreH23 : (mid = (l + zeros))) (PreH24 : ((0 : Int) <= bit)) (PreH25 : (bit  <  30)) (PreH26 : ((0 : Int) <= capacity)) (PreH27 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH28 : (((@Zlength Int) (before)) = n_total)) (PreH29 : (((@Zlength (Option Int)) (scratch_current)) = n_total)) (PreH30 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH31 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones)) (PreH32 : (CostBound counted_costs (capacity + ((r - l) * (r - l))))) (PreH33 : (StablePartitionPrefix before scratch_current l r bit i p 1)) (PreH34 : ((Z.land (Z.shiftr (Znth i before (0 : Int)) bit) 1) ≠ (0 : Int))) ,
  TT && emp 
|--
  “ (StablePartitionPrefix before ((@replace_Znth (Option Int)) (p) (((@Option.some Int) ((Znth i before (0 : Int))))) (scratch_current)) l r bit (i + 1) (p + 1) 1) ” &&
  “ (((@Zlength (Option Int)) (((@replace_Znth (Option Int)) (p) (((@Option.some Int) ((Znth i before (0 : Int))))) (scratch_current)))) = n_total) ”
  &&  emp
)

theorem proof_of_solve_entail_wit_7_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_goal.solve_entail_wit_7_1 := by
  change canonical_solve_entail_wit_7_1
  unfold canonical_solve_entail_wit_7_1
  right
  intro n_total capacity before cost_before l r bit counted_costs scratch_current i mid p zeros ones H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34
  have hstep:=stable_one_step before scratch_current l r bit i p (by omega) H14 (by omega) (by omega) (by intro hb;omega) (by omega) H33
  have hsp:
    TT && emp
    |-- emp := by
    exact fun _ h=>h.2
  have hp0 : (StablePartitionPrefix before ((@replace_Znth (Option Int)) (p) (((@Option.some Int) ((Znth i before (0 : Int))))) (scratch_current)) l r bit (i + 1) (p + 1) 1) := by
    apply hstep.1
    rcases bit_binary (Znth i before 0) bit with h|h
    · exact False.elim (H34 h)
    · exact h
  have hp1 : (((@Zlength (Option Int)) (((@replace_Znth (Option Int)) (p) (((@Option.some Int) ((Znth i before (0 : Int))))) (scratch_current)))) = n_total) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨hp0,hp1,hsp heap hh⟩

private noncomputable def canonical_solve_entail_wit_7_2 : Prop :=
(
forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (counted_costs : (List (List Int))) (scratch_current : (List (Option Int))) (i : Int) (mid : Int) (p : Int) (zeros : Int) (ones : Int) ,
forall (PreH1 : (i  <  r)) (PreH2 : ((0 : Int) <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : (l <= mid)) (PreH8 : (mid <= p)) (PreH9 : (p <= r)) (PreH10 : (mid = (l + zeros))) (PreH11 : ((0 : Int) <= bit)) (PreH12 : (bit  <  30)) (PreH13 : ((0 : Int) <= capacity)) (PreH14 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH15 : (((@Zlength Int) (before)) = n_total)) (PreH16 : (((@Zlength (Option Int)) (scratch_current)) = n_total)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH18 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones)) (PreH19 : (CostBound counted_costs (capacity + ((r - l) * (r - l))))) (PreH20 : (StablePartitionPrefix before scratch_current l r bit i p 1)) (PreH21 : ((Z.land (Z.shiftr (Znth i before (0 : Int)) bit) 1) = (0 : Int))) ,
  (naive_C_Rules.IntArray.full a_p n_total before)
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (naive_C_Rules.IntArray.mixed_full tmp_p n_total scratch_current)
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs)
|--
  EX counted_costs_2 : (List (List Int)), EX scratch_current_2 : (List (Option Int)),
  “ ((0 : Int) <= l) ” &&
  “ (l <= (i + 1)) ” &&
  “ ((i + 1) <= r) ” &&
  “ (r <= n_total) ” &&
  “ (n_total <= 300000) ” &&
  “ (l <= mid) ” &&
  “ (mid <= p) ” &&
  “ (p <= r) ” &&
  “ (mid = (l + zeros)) ” &&
  “ ((0 : Int) <= bit) ” &&
  “ (bit  <  30) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807) ” &&
  “ (((@Zlength Int) (before)) = n_total) ” &&
  “ (((@Zlength (Option Int)) (scratch_current_2)) = n_total) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000))) ” &&
  “ (SolveCountPrefix before cost_before counted_costs_2 l r bit zeros ones) ” &&
  “ (CostBound counted_costs_2 (capacity + ((r - l) * (r - l)))) ” &&
  “ (StablePartitionPrefix before scratch_current_2 l r bit (i + 1) p 1) ”
  &&  ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (naive_C_Rules.IntArray.full a_p n_total before)
  ** (naive_C_Rules.IntArray.mixed_full tmp_p n_total scratch_current_2)
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs_2)
) ∨
(
forall (n_total : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (counted_costs : (List (List Int))) (scratch_current : (List (Option Int))) (i : Int) (mid : Int) (p : Int) (zeros : Int) (ones : Int) ,
forall (PreH1 : (i  <  r)) (PreH2 : ((0 : Int) <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : (l <= mid)) (PreH8 : (mid <= p)) (PreH9 : (p <= r)) (PreH10 : (mid = (l + zeros))) (PreH11 : ((0 : Int) <= bit)) (PreH12 : (bit  <  30)) (PreH13 : ((0 : Int) <= capacity)) (PreH14 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH15 : (((@Zlength Int) (before)) = n_total)) (PreH16 : (((@Zlength (Option Int)) (scratch_current)) = n_total)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH18 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones)) (PreH19 : (CostBound counted_costs (capacity + ((r - l) * (r - l))))) (PreH20 : (StablePartitionPrefix before scratch_current l r bit i p 1)) (PreH21 : ((Z.land (Z.shiftr (Znth i before (0 : Int)) bit) 1) = (0 : Int))) ,
  TT && emp 
|--
  “ (StablePartitionPrefix before scratch_current l r bit (i + 1) p 1) ”
  &&  emp
)

theorem proof_of_solve_entail_wit_7_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_goal.solve_entail_wit_7_2 := by
  change canonical_solve_entail_wit_7_2
  unfold canonical_solve_entail_wit_7_2
  right
  intro n_total capacity before cost_before l r bit counted_costs scratch_current i mid p zeros ones H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21
  have hstep:=stable_one_step before scratch_current l r bit i p (by omega) H1 (by omega) (by omega) (by intro hb;have he:BitAt (Znth i before 0) bit=0:=H21;omega) (by omega) H20
  have hsp:
    TT && emp
    |-- emp := by
    exact fun _ h=>h.2
  have hp0 : (StablePartitionPrefix before scratch_current l r bit (i + 1) p 1) := by
    apply hstep.2
    change BitAt (Znth i before 0) bit=0 at H21
    omega
  intro heap hh
  exact ⟨hp0,hsp heap hh⟩

private noncomputable def canonical_solve_entail_wit_8 : Prop :=
(
forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (counted_costs : (List (List Int))) (scratch_current : (List (Option Int))) (i : Int) (mid : Int) (p : Int) (zeros : Int) (ones : Int) ,
forall (__default : (List Int)),
forall (__default_2 : (Option Int)),
forall (PreH1 : (i >= r)) (PreH2 : ((0 : Int) <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : (l <= mid)) (PreH8 : (mid <= p)) (PreH9 : (p <= r)) (PreH10 : (mid = (l + zeros))) (PreH11 : ((0 : Int) <= bit)) (PreH12 : (bit  <  30)) (PreH13 : ((0 : Int) <= capacity)) (PreH14 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH15 : (((@Zlength Int) (before)) = n_total)) (PreH16 : (((@Zlength (Option Int)) (scratch_current)) = n_total)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH18 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones)) (PreH19 : (CostBound counted_costs (capacity + ((r - l) * (r - l))))) (PreH20 : (StablePartitionPrefix before scratch_current l r bit i p 1)) ,
  ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (naive_C_Rules.IntArray.full a_p n_total before)
  ** (naive_C_Rules.IntArray.mixed_full tmp_p n_total scratch_current)
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs)
|--
  EX counted_costs_2 : (List (List Int)), EX scratch_current_2 : (List (Option Int)), EX current : (List Int), EX partitioned : (List Int),
  “ ((0 : Int) <= l) ” &&
  “ (l <= l) ” &&
  “ (l <= r) ” &&
  “ (r <= n_total) ” &&
  “ (n_total <= 300000) ” &&
  “ (l <= mid) ” &&
  “ (mid <= r) ” &&
  “ (mid = (l + zeros)) ” &&
  “ (p = r) ” &&
  “ ((0 : Int) <= bit) ” &&
  “ (bit  <  30) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807) ” &&
  “ ((-1) <= (bit - 1)) ” &&
  “ ((bit - 1)  <  30) ” &&
  “ (((@Zlength Int) (before)) = n_total) ” &&
  “ (((@Zlength Int) (current)) = n_total) ” &&
  “ (((@Zlength (Option Int)) (scratch_current_2)) = n_total) ” &&
  “ (mid <= ((@Zlength Int) (current))) ” &&
  “ (((@Zlength (Option Int)) (scratch_current_2)) = ((@Zlength Int) (current))) ” &&
  “ (((@Zlength Int) (partitioned)) = (r - l)) ” &&
  “ (((@Zlength (List Int)) (counted_costs_2)) = 30) ” &&
  “ forall (b : Int), ((((0 : Int) <= b) ∧ (b  <  30)) -> (((((@Zlength Int) ((Znth b counted_costs_2 __default))) = 2) ∧ ((0 : Int) <= (Znth (0 : Int) (Znth b counted_costs_2 __default) (0 : Int)))) ∧ ((0 : Int) <= (Znth 1 (Znth b counted_costs_2 __default) (0 : Int))))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n_total)) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  ((@Zlength Int) (current)))) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  ((@Zlength Int) (partitioned)))) -> (((0 : Int) <= (Znth k partitioned (0 : Int))) ∧ ((Znth k partitioned (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), (((l <= k) ∧ (k  <  r)) -> ((Znth k scratch_current_2 __default_2) = ((@Option.some Int) ((Znth (k - l) partitioned (0 : Int)))))) ” &&
  “ ((l  <  r) -> ((((Znth l scratch_current_2 __default_2) = ((@Option.some Int) ((Znth (l - l) partitioned (0 : Int))))) ∧ ((0 : Int) <= (Znth (l - l) partitioned (0 : Int)))) ∧ ((Znth (l - l) partitioned (0 : Int)) <= 1000000000))) ” &&
  “ (SolveCountPrefix before cost_before counted_costs_2 l r bit zeros ones) ” &&
  “ (CostBound counted_costs_2 (capacity + ((r - l) * (r - l)))) ” &&
  “ (StablePartitionPrefix before scratch_current_2 l r bit r p 1) ” &&
  “ (PartitionCopyBack before current partitioned l r l) ”
  &&  ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (naive_C_Rules.IntArray.full a_p ((@Zlength Int) (current)) current)
  ** (naive_C_Rules.IntArray.mixed_full tmp_p ((@Zlength Int) (current)) scratch_current_2)
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs_2)
) ∨
(
forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (counted_costs : (List (List Int))) (scratch_current : (List (Option Int))) (i : Int) (mid : Int) (p : Int) (zeros : Int) (ones : Int) ,
forall (__default : (List Int)),
forall (__default_2 : (Option Int)),
forall (PreH1 : (i >= r)) (PreH2 : ((0 : Int) <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : (l <= mid)) (PreH8 : (mid <= p)) (PreH9 : (p <= r)) (PreH10 : (mid = (l + zeros))) (PreH11 : ((0 : Int) <= bit)) (PreH12 : (bit  <  30)) (PreH13 : ((0 : Int) <= capacity)) (PreH14 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH15 : (((@Zlength Int) (before)) = n_total)) (PreH16 : (((@Zlength (Option Int)) (scratch_current)) = n_total)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH18 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones)) (PreH19 : (CostBound counted_costs (capacity + ((r - l) * (r - l))))) (PreH20 : (StablePartitionPrefix before scratch_current l r bit i p 1)) ,
  (naive_C_Rules.IntArray.full a_p n_total before)
  ** (naive_C_Rules.IntArray.mixed_full tmp_p n_total scratch_current)
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs)
|--
  EX counted_costs_2 : (List (List Int)), EX scratch_current_2 : (List (Option Int)), EX current : (List Int), EX partitioned : (List Int),
  “ ((0 : Int) <= l) ” &&
  “ (l <= l) ” &&
  “ (l <= r) ” &&
  “ (r <= n_total) ” &&
  “ (n_total <= 300000) ” &&
  “ (l <= mid) ” &&
  “ (mid <= r) ” &&
  “ (mid = (l + zeros)) ” &&
  “ (p = r) ” &&
  “ ((0 : Int) <= bit) ” &&
  “ (bit  <  30) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807) ” &&
  “ ((-1) <= (bit - 1)) ” &&
  “ ((bit - 1)  <  30) ” &&
  “ (((@Zlength Int) (before)) = n_total) ” &&
  “ (((@Zlength Int) (current)) = n_total) ” &&
  “ (((@Zlength (Option Int)) (scratch_current_2)) = n_total) ” &&
  “ (mid <= ((@Zlength Int) (current))) ” &&
  “ (((@Zlength (Option Int)) (scratch_current_2)) = ((@Zlength Int) (current))) ” &&
  “ (((@Zlength Int) (partitioned)) = (r - l)) ” &&
  “ (((@Zlength (List Int)) (counted_costs_2)) = 30) ” &&
  “ forall (b : Int), ((((0 : Int) <= b) ∧ (b  <  30)) -> (((((@Zlength Int) ((Znth b counted_costs_2 __default))) = 2) ∧ ((0 : Int) <= (Znth (0 : Int) (Znth b counted_costs_2 __default) (0 : Int)))) ∧ ((0 : Int) <= (Znth 1 (Znth b counted_costs_2 __default) (0 : Int))))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n_total)) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  ((@Zlength Int) (current)))) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  ((@Zlength Int) (partitioned)))) -> (((0 : Int) <= (Znth k partitioned (0 : Int))) ∧ ((Znth k partitioned (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), (((l <= k) ∧ (k  <  r)) -> ((Znth k scratch_current_2 __default_2) = ((@Option.some Int) ((Znth (k - l) partitioned (0 : Int)))))) ” &&
  “ ((l  <  r) -> ((((Znth l scratch_current_2 __default_2) = ((@Option.some Int) ((Znth (l - l) partitioned (0 : Int))))) ∧ ((0 : Int) <= (Znth (l - l) partitioned (0 : Int)))) ∧ ((Znth (l - l) partitioned (0 : Int)) <= 1000000000))) ” &&
  “ (SolveCountPrefix before cost_before counted_costs_2 l r bit zeros ones) ” &&
  “ (CostBound counted_costs_2 (capacity + ((r - l) * (r - l)))) ” &&
  “ (StablePartitionPrefix before scratch_current_2 l r bit r p 1) ” &&
  “ (PartitionCopyBack before current partitioned l r l) ”
  &&  (naive_C_Rules.IntArray.full a_p ((@Zlength Int) (current)) current)
  ** (naive_C_Rules.IntArray.mixed_full tmp_p ((@Zlength Int) (current)) scratch_current_2)
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs_2)
)

theorem proof_of_solve_entail_wit_8 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_goal.solve_entail_wit_8 := by
  change canonical_solve_entail_wit_8
  unfold canonical_solve_entail_wit_8
  right
  intro n_total a_p tmp_p capacity before cost_before l r bit counted_costs scratch_current i mid p zeros ones __default __default_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20
  have he:i=r:=by omega
  have hend:=stable_one_complete before scratch_current l r bit p (by omega) (by omega) (by omega) (by omega) (he ▸ H20)
  let partition:=(sublist l r before).filter (BitIs bit 0)++(sublist l r before).filter (BitIs bit 1)
  have hperm:(sublist l r before).Perm partition:=filter_partition _ bit
  have hlen:Zlength partition=r-l:=by rw[filter_partition_length,slice_length before l r (by omega) (by omega)]
  have hvalues:=partition_values_bounds before partition l r (by omega) (by omega) hperm (by intro k hk;apply H17;omega)
  have hpoint:∀ k,l ≤ k ∧ k < r  →  Znth k scratch_current __default_2=some (Znth (k-l) partition 0):=by
    intro k hk
    exact initialized_slice_pointwise scratch_current l r partition __default_2 (by omega) (by omega) hend.2 k hk
  have hcopy:=partition_copy_init before partition l r (by omega) (by omega) hperm
  have hcostlen:=H18.2.2.2.1
  have hsp:
    (naive_C_Rules.IntArray.full a_p n_total before)
  ** (naive_C_Rules.IntArray.mixed_full tmp_p n_total scratch_current)
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs)
    |-- (naive_C_Rules.IntArray.full a_p ((@Zlength Int) ((before))) (before))
  ** (naive_C_Rules.IntArray.mixed_full tmp_p ((@Zlength Int) ((before))) (scratch_current))
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) 30 2 (counted_costs)) := by
    rw[H15]
    cancel
  have hp0 : ((0 : Int) <= l) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp1 : (l <= l) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp2 : (l <= r) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp3 : (r <= n_total) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp4 : (n_total <= 300000) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp5 : (l <= mid) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp6 : (mid <= r) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp7 : (mid = (l + zeros)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp8 : (p = r) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp9 : ((0 : Int) <= bit) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp10 : (bit  <  30) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp11 : ((0 : Int) <= capacity) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp12 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp13 : ((-1) <= (bit - 1)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp14 : ((bit - 1)  <  30) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp15 : (((@Zlength Int) (before)) = n_total) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp16 : (((@Zlength Int) ((before))) = n_total) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp17 : (((@Zlength (Option Int)) ((scratch_current))) = n_total) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp18 : (mid <= ((@Zlength Int) ((before)))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp19 : (((@Zlength (Option Int)) ((scratch_current))) = ((@Zlength Int) ((before)))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp20 : (((@Zlength Int) ((partition))) = (r - l)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp21 : (((@Zlength (List Int)) ((counted_costs))) = 30) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp22 : forall (b : Int), ((((0 : Int) <= b) ∧ (b  <  30)) -> (((((@Zlength Int) ((Znth b (counted_costs) __default))) = 2) ∧ ((0 : Int) <= (Znth (0 : Int) (Znth b (counted_costs) __default) (0 : Int)))) ∧ ((0 : Int) <= (Znth 1 (Znth b (counted_costs) __default) (0 : Int))))) := by
    intro b hb
    rw[Znth_indep counted_costs b __default [] (by rw[hcostlen];exact hb)]
    exact ⟨⟨(H18.2.2.2.2.1 b hb).2,(H19.2.2 b 0 hb (by omega)).1⟩,(H19.2.2 b 1 hb (by omega)).1⟩
  have hp23 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n_total)) -> (((0 : Int) <= (Znth k (before) (0 : Int))) ∧ ((Znth k (before) (0 : Int)) <= 1000000000))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  ((@Zlength Int) ((before))))) -> (((0 : Int) <= (Znth k (before) (0 : Int))) ∧ ((Znth k (before) (0 : Int)) <= 1000000000))) := by
    intro k hk;apply H17;omega
  have hp25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  ((@Zlength Int) ((partition))))) -> (((0 : Int) <= (Znth k (partition) (0 : Int))) ∧ ((Znth k (partition) (0 : Int)) <= 1000000000))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp26 : forall (k : Int), (((l <= k) ∧ (k  <  r)) -> ((Znth k (scratch_current) __default_2) = ((@Option.some Int) ((Znth (k - l) (partition) (0 : Int)))))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp27 : ((l  <  r) -> ((((Znth l (scratch_current) __default_2) = ((@Option.some Int) ((Znth (l - l) (partition) (0 : Int))))) ∧ ((0 : Int) <= (Znth (l - l) (partition) (0 : Int)))) ∧ ((Znth (l - l) (partition) (0 : Int)) <= 1000000000))) := by
    intro hl
    exact ⟨⟨hpoint l (by omega),(hvalues (l-l) (by omega)).1⟩,(hvalues (l-l) (by omega)).2⟩
  have hp28 : (SolveCountPrefix before cost_before (counted_costs) l r bit zeros ones) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp29 : (CostBound (counted_costs) (capacity + ((r - l) * (r - l)))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp30 : (StablePartitionPrefix before (scratch_current) l r bit r p 1) := by
    exact he ▸ H20
  have hp31 : (PartitionCopyBack before (before) (partition) l r l) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨counted_costs,scratch_current,before,partition,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hp20,hp21,hp22,hp23,hp24,hp25,hp26,hp27,hp28,hp29,hp30,hp31,hsp heap hh⟩

private noncomputable def canonical_solve_entail_wit_9 : Prop :=
(
forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (scratch_current : (List (Option Int))) (current : (List Int)) (partitioned : (List Int)) (counted_costs : (List (List Int))) (i : Int) (mid : Int) (zeros : Int) (p : Int) (ones : Int) ,
forall (__default : (List Int)),
forall (__default_2 : (Option Int)),
forall (PreH1 : (i  <  r)) (PreH2 : ((0 : Int) <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : (l <= mid)) (PreH8 : (mid <= r)) (PreH9 : (mid = (l + zeros))) (PreH10 : (p = r)) (PreH11 : ((0 : Int) <= bit)) (PreH12 : (bit  <  30)) (PreH13 : ((0 : Int) <= capacity)) (PreH14 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH15 : ((-1) <= (bit - 1))) (PreH16 : ((bit - 1)  <  30)) (PreH17 : (((@Zlength Int) (before)) = n_total)) (PreH18 : (((@Zlength Int) (current)) = n_total)) (PreH19 : (((@Zlength (Option Int)) (scratch_current)) = n_total)) (PreH20 : (mid <= ((@Zlength Int) (current)))) (PreH21 : (((@Zlength (Option Int)) (scratch_current)) = ((@Zlength Int) (current)))) (PreH22 : (((@Zlength Int) (partitioned)) = (r - l))) (PreH23 : (((@Zlength (List Int)) (counted_costs)) = 30)) (PreH24 : forall (b : Int), ((((0 : Int) <= b) ∧ (b  <  30)) -> (((((@Zlength Int) ((Znth b counted_costs __default))) = 2) ∧ ((0 : Int) <= (Znth (0 : Int) (Znth b counted_costs __default) (0 : Int)))) ∧ ((0 : Int) <= (Znth 1 (Znth b counted_costs __default) (0 : Int)))))) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n_total)) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000)))) (PreH26 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  ((@Zlength Int) (current)))) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000)))) (PreH27 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  ((@Zlength Int) (partitioned)))) -> (((0 : Int) <= (Znth k partitioned (0 : Int))) ∧ ((Znth k partitioned (0 : Int)) <= 1000000000)))) (PreH28 : forall (k : Int), (((l <= k) ∧ (k  <  r)) -> ((Znth k scratch_current __default_2) = ((@Option.some Int) ((Znth (k - l) partitioned (0 : Int))))))) (PreH29 : ((i  <  r) -> ((((Znth i scratch_current __default_2) = ((@Option.some Int) ((Znth (i - l) partitioned (0 : Int))))) ∧ ((0 : Int) <= (Znth (i - l) partitioned (0 : Int)))) ∧ ((Znth (i - l) partitioned (0 : Int)) <= 1000000000)))) (PreH30 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones)) (PreH31 : (CostBound counted_costs (capacity + ((r - l) * (r - l))))) (PreH32 : (StablePartitionPrefix before scratch_current l r bit r p 1)) (PreH33 : (PartitionCopyBack before current partitioned l r i)) ,
  ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (naive_C_Rules.IntArray.full a_p ((@Zlength Int) (current)) current)
  ** (naive_C_Rules.IntArray.mixed_full tmp_p ((@Zlength Int) (current)) scratch_current)
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs)
|--
  EX counted_costs_2 : (List (List Int)), EX scratch_current_2 : (List (Option Int)), EX current_2 : (List Int), EX partitioned_2 : (List Int),
  “ ((0 : Int) <= l) ” &&
  “ (l <= i) ” &&
  “ (i  <  r) ” &&
  “ (r <= n_total) ” &&
  “ (n_total <= 300000) ” &&
  “ (l <= mid) ” &&
  “ (mid <= r) ” &&
  “ (mid = (l + zeros)) ” &&
  “ (p = r) ” &&
  “ ((0 : Int) <= bit) ” &&
  “ (bit  <  30) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807) ” &&
  “ ((-1) <= (bit - 1)) ” &&
  “ ((bit - 1)  <  30) ” &&
  “ (((@Zlength Int) (before)) = n_total) ” &&
  “ (((@Zlength Int) (current_2)) = n_total) ” &&
  “ (((@Zlength (Option Int)) (scratch_current_2)) = n_total) ” &&
  “ (mid <= ((@Zlength Int) (current_2))) ” &&
  “ (((@Zlength (Option Int)) (scratch_current_2)) = ((@Zlength Int) (current_2))) ” &&
  “ (((@Zlength Int) (partitioned_2)) = (r - l)) ” &&
  “ (((@Zlength (List Int)) (counted_costs_2)) = 30) ” &&
  “ forall (b : Int), ((((0 : Int) <= b) ∧ (b  <  30)) -> (((((@Zlength Int) ((Znth b counted_costs_2 __default))) = 2) ∧ ((0 : Int) <= (Znth (0 : Int) (Znth b counted_costs_2 __default) (0 : Int)))) ∧ ((0 : Int) <= (Znth 1 (Znth b counted_costs_2 __default) (0 : Int))))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n_total)) -> (((0 : Int) <= (Znth k current_2 (0 : Int))) ∧ ((Znth k current_2 (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  ((@Zlength Int) (current_2)))) -> (((0 : Int) <= (Znth k current_2 (0 : Int))) ∧ ((Znth k current_2 (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  ((@Zlength Int) (partitioned_2)))) -> (((0 : Int) <= (Znth k partitioned_2 (0 : Int))) ∧ ((Znth k partitioned_2 (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), (((l <= k) ∧ (k  <  r)) -> ((Znth k scratch_current_2 __default_2) = ((@Option.some Int) ((Znth (k - l) partitioned_2 (0 : Int)))))) ” &&
  “ ((Znth i scratch_current_2 __default_2) = ((@Option.some Int) ((Znth (i - l) partitioned_2 (0 : Int))))) ” &&
  “ ((0 : Int) <= (Znth (i - l) partitioned_2 (0 : Int))) ” &&
  “ ((Znth (i - l) partitioned_2 (0 : Int)) <= 1000000000) ” &&
  “ (SolveCountPrefix before cost_before counted_costs_2 l r bit zeros ones) ” &&
  “ (CostBound counted_costs_2 (capacity + ((r - l) * (r - l)))) ” &&
  “ (StablePartitionPrefix before scratch_current_2 l r bit r p 1) ” &&
  “ (PartitionCopyBack before current_2 partitioned_2 l r i) ”
  &&  ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (naive_C_Rules.IntArray.full a_p ((@Zlength Int) (current_2)) current_2)
  ** (((tmp_p + (i * sizeof(INT)))) # Int |-> ((Znth (i - l) partitioned_2 (0 : Int))))
  ** (naive_C_Rules.IntArray.mixed_missing_i tmp_p i (0 : Int) ((@Zlength Int) (current_2)) scratch_current_2)
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs_2)
) ∨
(
forall (n_total : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (scratch_current : (List (Option Int))) (current : (List Int)) (partitioned : (List Int)) (counted_costs : (List (List Int))) (i : Int) (mid : Int) (zeros : Int) (p : Int) (ones : Int) ,
forall (__default : (List Int)),
forall (__default_2 : (Option Int)),
forall (PreH1 : (i  <  r)) (PreH2 : ((0 : Int) <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : (l <= mid)) (PreH8 : (mid <= r)) (PreH9 : (mid = (l + zeros))) (PreH10 : (p = r)) (PreH11 : ((0 : Int) <= bit)) (PreH12 : (bit  <  30)) (PreH13 : ((0 : Int) <= capacity)) (PreH14 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH15 : ((-1) <= (bit - 1))) (PreH16 : ((bit - 1)  <  30)) (PreH17 : (((@Zlength Int) (before)) = n_total)) (PreH18 : (((@Zlength Int) (current)) = n_total)) (PreH19 : (((@Zlength (Option Int)) (scratch_current)) = n_total)) (PreH20 : (mid <= ((@Zlength Int) (current)))) (PreH21 : (((@Zlength (Option Int)) (scratch_current)) = ((@Zlength Int) (current)))) (PreH22 : (((@Zlength Int) (partitioned)) = (r - l))) (PreH23 : (((@Zlength (List Int)) (counted_costs)) = 30)) (PreH24 : forall (b : Int), ((((0 : Int) <= b) ∧ (b  <  30)) -> (((((@Zlength Int) ((Znth b counted_costs __default))) = 2) ∧ ((0 : Int) <= (Znth (0 : Int) (Znth b counted_costs __default) (0 : Int)))) ∧ ((0 : Int) <= (Znth 1 (Znth b counted_costs __default) (0 : Int)))))) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n_total)) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000)))) (PreH26 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  ((@Zlength Int) (current)))) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000)))) (PreH27 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  ((@Zlength Int) (partitioned)))) -> (((0 : Int) <= (Znth k partitioned (0 : Int))) ∧ ((Znth k partitioned (0 : Int)) <= 1000000000)))) (PreH28 : forall (k : Int), (((l <= k) ∧ (k  <  r)) -> ((Znth k scratch_current __default_2) = ((@Option.some Int) ((Znth (k - l) partitioned (0 : Int))))))) (PreH29 : ((i  <  r) -> ((((Znth i scratch_current __default_2) = ((@Option.some Int) ((Znth (i - l) partitioned (0 : Int))))) ∧ ((0 : Int) <= (Znth (i - l) partitioned (0 : Int)))) ∧ ((Znth (i - l) partitioned (0 : Int)) <= 1000000000)))) (PreH30 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones)) (PreH31 : (CostBound counted_costs (capacity + ((r - l) * (r - l))))) (PreH32 : (StablePartitionPrefix before scratch_current l r bit r p 1)) (PreH33 : (PartitionCopyBack before current partitioned l r i)) ,
  TT && emp 
|--
  EX partitioned_2 : (List Int),
  “ ((Znth i scratch_current __default_2) = ((@Option.some Int) ((Znth (i - l) partitioned_2 (0 : Int))))) ” &&
  “ (((@Zlength Int) (partitioned_2)) = (r - l)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  ((@Zlength Int) (partitioned_2)))) -> (((0 : Int) <= (Znth k partitioned_2 (0 : Int))) ∧ ((Znth k partitioned_2 (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), (((l <= k) ∧ (k  <  r)) -> ((Znth k scratch_current __default_2) = ((@Option.some Int) ((Znth (k - l) partitioned_2 (0 : Int)))))) ” &&
  “ ((Znth i scratch_current __default_2) = ((@Option.some Int) ((Znth (i - l) partitioned_2 (0 : Int))))) ” &&
  “ ((0 : Int) <= (Znth (i - l) partitioned_2 (0 : Int))) ” &&
  “ ((Znth (i - l) partitioned_2 (0 : Int)) <= 1000000000) ” &&
  “ (PartitionCopyBack before current partitioned_2 l r i) ”
  &&  emp
)

theorem proof_of_solve_entail_wit_9 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_goal.solve_entail_wit_9 := by
  change canonical_solve_entail_wit_9
  unfold canonical_solve_entail_wit_9
  right
  intro n_total capacity before cost_before l r bit scratch_current current partitioned counted_costs i mid zeros p ones __default __default_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33
  have hv:=H29 H1
  have hsp:
    TT && emp
    |-- emp := by
    exact fun _ h=>h.2
  have hp0 : ((Znth i scratch_current __default_2) = ((@Option.some Int) ((Znth (i - l) (partitioned) (0 : Int))))) := by
    exact hv.1.1
  have hp1 : (((@Zlength Int) ((partitioned))) = (r - l)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp2 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  ((@Zlength Int) ((partitioned))))) -> (((0 : Int) <= (Znth k (partitioned) (0 : Int))) ∧ ((Znth k (partitioned) (0 : Int)) <= 1000000000))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp3 : forall (k : Int), (((l <= k) ∧ (k  <  r)) -> ((Znth k scratch_current __default_2) = ((@Option.some Int) ((Znth (k - l) (partitioned) (0 : Int)))))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp4 : ((Znth i scratch_current __default_2) = ((@Option.some Int) ((Znth (i - l) (partitioned) (0 : Int))))) := by
    exact hv.1.1
  have hp5 : ((0 : Int) <= (Znth (i - l) (partitioned) (0 : Int))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp6 : ((Znth (i - l) (partitioned) (0 : Int)) <= 1000000000) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp7 : (PartitionCopyBack before current (partitioned) l r i) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨partitioned,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hsp heap hh⟩

private noncomputable def canonical_solve_entail_wit_10 : Prop :=
(
forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (counted_costs : (List (List Int))) (scratch_current : (List (Option Int))) (current : (List Int)) (partitioned : (List Int)) (i : Int) (mid : Int) (zeros : Int) (p : Int) (ones : Int) ,
forall (__default : (List Int)),
forall (__default_2 : (Option Int)),
forall (PreH1 : ((0 : Int) <= l)) (PreH2 : (l <= i)) (PreH3 : (i  <  r)) (PreH4 : (r <= n_total)) (PreH5 : (n_total <= 300000)) (PreH6 : (l <= mid)) (PreH7 : (mid <= r)) (PreH8 : (mid = (l + zeros))) (PreH9 : (p = r)) (PreH10 : ((0 : Int) <= bit)) (PreH11 : (bit  <  30)) (PreH12 : ((0 : Int) <= capacity)) (PreH13 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH14 : ((-1) <= (bit - 1))) (PreH15 : ((bit - 1)  <  30)) (PreH16 : (((@Zlength Int) (before)) = n_total)) (PreH17 : (((@Zlength Int) (current)) = n_total)) (PreH18 : (((@Zlength (Option Int)) (scratch_current)) = n_total)) (PreH19 : (mid <= ((@Zlength Int) (current)))) (PreH20 : (((@Zlength (Option Int)) (scratch_current)) = ((@Zlength Int) (current)))) (PreH21 : (((@Zlength Int) (partitioned)) = (r - l))) (PreH22 : (((@Zlength (List Int)) (counted_costs)) = 30)) (PreH23 : forall (b : Int), ((((0 : Int) <= b) ∧ (b  <  30)) -> (((((@Zlength Int) ((Znth b counted_costs __default))) = 2) ∧ ((0 : Int) <= (Znth (0 : Int) (Znth b counted_costs __default) (0 : Int)))) ∧ ((0 : Int) <= (Znth 1 (Znth b counted_costs __default) (0 : Int)))))) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n_total)) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000)))) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  ((@Zlength Int) (current)))) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000)))) (PreH26 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  ((@Zlength Int) (partitioned)))) -> (((0 : Int) <= (Znth k partitioned (0 : Int))) ∧ ((Znth k partitioned (0 : Int)) <= 1000000000)))) (PreH27 : forall (k : Int), (((l <= k) ∧ (k  <  r)) -> ((Znth k scratch_current __default_2) = ((@Option.some Int) ((Znth (k - l) partitioned (0 : Int))))))) (PreH28 : ((Znth i scratch_current __default_2) = ((@Option.some Int) ((Znth (i - l) partitioned (0 : Int)))))) (PreH29 : ((0 : Int) <= (Znth (i - l) partitioned (0 : Int)))) (PreH30 : ((Znth (i - l) partitioned (0 : Int)) <= 1000000000)) (PreH31 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones)) (PreH32 : (CostBound counted_costs (capacity + ((r - l) * (r - l))))) (PreH33 : (StablePartitionPrefix before scratch_current l r bit r p 1)) (PreH34 : (PartitionCopyBack before current partitioned l r i)) ,
  ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (naive_C_Rules.IntArray.full a_p ((@Zlength Int) (current)) current)
  ** (((tmp_p + (i * sizeof(INT)))) # Int |-> ((Znth (i - l) partitioned (0 : Int))))
  ** (naive_C_Rules.IntArray.mixed_missing_i tmp_p i (0 : Int) ((@Zlength Int) (current)) scratch_current)
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs)
|--
  EX counted_costs_2 : (List (List Int)), EX scratch_current_2 : (List (Option Int)), EX current_2 : (List Int), EX partitioned_2 : (List Int),
  “ ((0 : Int) <= l) ” &&
  “ (l <= i) ” &&
  “ (i  <  r) ” &&
  “ (r <= n_total) ” &&
  “ (n_total <= 300000) ” &&
  “ (l <= mid) ” &&
  “ (mid <= r) ” &&
  “ (mid = (l + zeros)) ” &&
  “ (p = r) ” &&
  “ ((0 : Int) <= bit) ” &&
  “ (bit  <  30) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807) ” &&
  “ ((-1) <= (bit - 1)) ” &&
  “ ((bit - 1)  <  30) ” &&
  “ (((@Zlength Int) (before)) = n_total) ” &&
  “ (((@Zlength Int) (current_2)) = n_total) ” &&
  “ (((@Zlength (Option Int)) (scratch_current_2)) = n_total) ” &&
  “ (mid <= ((@Zlength Int) (current_2))) ” &&
  “ (((@Zlength (Option Int)) (scratch_current_2)) = ((@Zlength Int) (current_2))) ” &&
  “ (((@Zlength Int) (partitioned_2)) = (r - l)) ” &&
  “ (((@Zlength (List Int)) (counted_costs_2)) = 30) ” &&
  “ forall (b : Int), ((((0 : Int) <= b) ∧ (b  <  30)) -> (((((@Zlength Int) ((Znth b counted_costs_2 __default))) = 2) ∧ ((0 : Int) <= (Znth (0 : Int) (Znth b counted_costs_2 __default) (0 : Int)))) ∧ ((0 : Int) <= (Znth 1 (Znth b counted_costs_2 __default) (0 : Int))))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n_total)) -> (((0 : Int) <= (Znth k current_2 (0 : Int))) ∧ ((Znth k current_2 (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  ((@Zlength Int) (current_2)))) -> (((0 : Int) <= (Znth k current_2 (0 : Int))) ∧ ((Znth k current_2 (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  ((@Zlength Int) (partitioned_2)))) -> (((0 : Int) <= (Znth k partitioned_2 (0 : Int))) ∧ ((Znth k partitioned_2 (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), (((l <= k) ∧ (k  <  r)) -> ((Znth k scratch_current_2 __default_2) = ((@Option.some Int) ((Znth (k - l) partitioned_2 (0 : Int)))))) ” &&
  “ ((Znth i scratch_current_2 __default_2) = ((@Option.some Int) ((Znth (i - l) partitioned (0 : Int))))) ” &&
  “ ((Znth (i - l) partitioned (0 : Int)) = (Znth (i - l) partitioned_2 (0 : Int))) ” &&
  “ ((0 : Int) <= (Znth (i - l) partitioned (0 : Int))) ” &&
  “ ((Znth (i - l) partitioned (0 : Int)) <= 1000000000) ” &&
  “ (SolveCountPrefix before cost_before counted_costs_2 l r bit zeros ones) ” &&
  “ (CostBound counted_costs_2 (capacity + ((r - l) * (r - l)))) ” &&
  “ (StablePartitionPrefix before scratch_current_2 l r bit r p 1) ” &&
  “ (PartitionCopyBack before current_2 partitioned_2 l r i) ”
  &&  ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (naive_C_Rules.IntArray.full a_p ((@Zlength Int) (current_2)) current_2)
  ** (naive_C_Rules.IntArray.mixed_full tmp_p ((@Zlength Int) (current_2)) scratch_current_2)
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs_2)
) ∨
(
forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (counted_costs : (List (List Int))) (scratch_current : (List (Option Int))) (current : (List Int)) (partitioned : (List Int)) (i : Int) (mid : Int) (zeros : Int) (p : Int) (ones : Int) ,
forall (__default : (List Int)),
forall (__default_2 : (Option Int)),
forall (PreH1 : ((Znth (i - l) partitioned (0 : Int)) <= INT_MAX)) (PreH2 : ((Znth (i - l) partitioned (0 : Int)) >= INT_MIN)) (PreH3 : ((0 : Int) <= l)) (PreH4 : (l <= i)) (PreH5 : (i  <  r)) (PreH6 : (r <= n_total)) (PreH7 : (n_total <= 300000)) (PreH8 : (l <= mid)) (PreH9 : (mid <= r)) (PreH10 : (mid = (l + zeros))) (PreH11 : (p = r)) (PreH12 : ((0 : Int) <= bit)) (PreH13 : (bit  <  30)) (PreH14 : ((0 : Int) <= capacity)) (PreH15 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH16 : ((-1) <= (bit - 1))) (PreH17 : ((bit - 1)  <  30)) (PreH18 : (((@Zlength Int) (before)) = n_total)) (PreH19 : (((@Zlength Int) (current)) = n_total)) (PreH20 : (((@Zlength (Option Int)) (scratch_current)) = n_total)) (PreH21 : (mid <= ((@Zlength Int) (current)))) (PreH22 : (((@Zlength (Option Int)) (scratch_current)) = ((@Zlength Int) (current)))) (PreH23 : (((@Zlength Int) (partitioned)) = (r - l))) (PreH24 : (((@Zlength (List Int)) (counted_costs)) = 30)) (PreH25 : forall (b : Int), ((((0 : Int) <= b) ∧ (b  <  30)) -> (((((@Zlength Int) ((Znth b counted_costs __default))) = 2) ∧ ((0 : Int) <= (Znth (0 : Int) (Znth b counted_costs __default) (0 : Int)))) ∧ ((0 : Int) <= (Znth 1 (Znth b counted_costs __default) (0 : Int)))))) (PreH26 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n_total)) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000)))) (PreH27 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  ((@Zlength Int) (current)))) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000)))) (PreH28 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  ((@Zlength Int) (partitioned)))) -> (((0 : Int) <= (Znth k partitioned (0 : Int))) ∧ ((Znth k partitioned (0 : Int)) <= 1000000000)))) (PreH29 : forall (k : Int), (((l <= k) ∧ (k  <  r)) -> ((Znth k scratch_current __default_2) = ((@Option.some Int) ((Znth (k - l) partitioned (0 : Int))))))) (PreH30 : ((Znth i scratch_current __default_2) = ((@Option.some Int) ((Znth (i - l) partitioned (0 : Int)))))) (PreH31 : ((0 : Int) <= (Znth (i - l) partitioned (0 : Int)))) (PreH32 : ((Znth (i - l) partitioned (0 : Int)) <= 1000000000)) (PreH33 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones)) (PreH34 : (CostBound counted_costs (capacity + ((r - l) * (r - l))))) (PreH35 : (StablePartitionPrefix before scratch_current l r bit r p 1)) (PreH36 : (PartitionCopyBack before current partitioned l r i)) ,
  (naive_C_Rules.IntArray.full a_p ((@Zlength Int) (current)) current)
  ** (((tmp_p + (i * sizeof(INT)))) # Int |-> ((Znth (i - l) partitioned (0 : Int))))
  ** (naive_C_Rules.IntArray.mixed_missing_i tmp_p i (0 : Int) ((@Zlength Int) (current)) scratch_current)
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs)
|--
  EX counted_costs_2 : (List (List Int)), EX scratch_current_2 : (List (Option Int)), EX current_2 : (List Int), EX partitioned_2 : (List Int),
  “ ((0 : Int) <= l) ” &&
  “ (l <= i) ” &&
  “ (i  <  r) ” &&
  “ (r <= n_total) ” &&
  “ (n_total <= 300000) ” &&
  “ (l <= mid) ” &&
  “ (mid <= r) ” &&
  “ (mid = (l + zeros)) ” &&
  “ (p = r) ” &&
  “ ((0 : Int) <= bit) ” &&
  “ (bit  <  30) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807) ” &&
  “ ((-1) <= (bit - 1)) ” &&
  “ ((bit - 1)  <  30) ” &&
  “ (((@Zlength Int) (before)) = n_total) ” &&
  “ (((@Zlength Int) (current_2)) = n_total) ” &&
  “ (((@Zlength (Option Int)) (scratch_current_2)) = n_total) ” &&
  “ (mid <= ((@Zlength Int) (current_2))) ” &&
  “ (((@Zlength (Option Int)) (scratch_current_2)) = ((@Zlength Int) (current_2))) ” &&
  “ (((@Zlength Int) (partitioned_2)) = (r - l)) ” &&
  “ (((@Zlength (List Int)) (counted_costs_2)) = 30) ” &&
  “ forall (b : Int), ((((0 : Int) <= b) ∧ (b  <  30)) -> (((((@Zlength Int) ((Znth b counted_costs_2 __default))) = 2) ∧ ((0 : Int) <= (Znth (0 : Int) (Znth b counted_costs_2 __default) (0 : Int)))) ∧ ((0 : Int) <= (Znth 1 (Znth b counted_costs_2 __default) (0 : Int))))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n_total)) -> (((0 : Int) <= (Znth k current_2 (0 : Int))) ∧ ((Znth k current_2 (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  ((@Zlength Int) (current_2)))) -> (((0 : Int) <= (Znth k current_2 (0 : Int))) ∧ ((Znth k current_2 (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  ((@Zlength Int) (partitioned_2)))) -> (((0 : Int) <= (Znth k partitioned_2 (0 : Int))) ∧ ((Znth k partitioned_2 (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), (((l <= k) ∧ (k  <  r)) -> ((Znth k scratch_current_2 __default_2) = ((@Option.some Int) ((Znth (k - l) partitioned_2 (0 : Int)))))) ” &&
  “ ((Znth i scratch_current_2 __default_2) = ((@Option.some Int) ((Znth (i - l) partitioned (0 : Int))))) ” &&
  “ ((Znth (i - l) partitioned (0 : Int)) = (Znth (i - l) partitioned_2 (0 : Int))) ” &&
  “ ((0 : Int) <= (Znth (i - l) partitioned (0 : Int))) ” &&
  “ ((Znth (i - l) partitioned (0 : Int)) <= 1000000000) ” &&
  “ (SolveCountPrefix before cost_before counted_costs_2 l r bit zeros ones) ” &&
  “ (CostBound counted_costs_2 (capacity + ((r - l) * (r - l)))) ” &&
  “ (StablePartitionPrefix before scratch_current_2 l r bit r p 1) ” &&
  “ (PartitionCopyBack before current_2 partitioned_2 l r i) ”
  &&  (naive_C_Rules.IntArray.full a_p ((@Zlength Int) (current_2)) current_2)
  ** (naive_C_Rules.IntArray.mixed_full tmp_p ((@Zlength Int) (current_2)) scratch_current_2)
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs_2)
)

theorem proof_of_solve_entail_wit_10 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_goal.solve_entail_wit_10 := by
  change canonical_solve_entail_wit_10
  unfold canonical_solve_entail_wit_10
  right
  intro n_total a_p tmp_p capacity before cost_before l r bit counted_costs scratch_current current partitioned i mid zeros p ones __default __default_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36
  have hsp:
    (naive_C_Rules.IntArray.full a_p ((@Zlength Int) (current)) current)
  ** (((tmp_p + (i * sizeof(INT)))) # Int |-> ((Znth (i - l) partitioned (0 : Int))))
  ** (naive_C_Rules.IntArray.mixed_missing_i tmp_p i (0 : Int) ((@Zlength Int) (current)) scratch_current)
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs)
    |-- (naive_C_Rules.IntArray.full a_p ((@Zlength Int) ((current))) (current))
  ** (naive_C_Rules.IntArray.mixed_full tmp_p ((@Zlength Int) ((current))) (scratch_current))
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) 30 2 (counted_costs)) := by
    have hm:=naive_C_Rules.IntArray.mixed_missing_i_merge_to_mixed_full tmp_p i (Zlength current) (some (Znth (i-l) partitioned 0)) scratch_current (by omega)
    have he:replace_Znth i (some (Znth (i-l) partitioned 0)) scratch_current=scratch_current:=by rw[←H30,replace_Znth_Znth]
    rw[he] at hm
    change (((tmp_p+i*sizeof(INT)) # Int |-> Znth (i-l) partitioned 0) ** naive_C_Rules.IntArray.mixed_missing_i tmp_p i 0 (Zlength current) scratch_current |-- naive_C_Rules.IntArray.mixed_full tmp_p (Zlength current) scratch_current) at hm
    sep_apply hm
    cancel
  have hp0 : ((0 : Int) <= l) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp1 : (l <= i) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp2 : (i  <  r) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp3 : (r <= n_total) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp4 : (n_total <= 300000) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp5 : (l <= mid) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp6 : (mid <= r) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp7 : (mid = (l + zeros)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp8 : (p = r) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp9 : ((0 : Int) <= bit) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp10 : (bit  <  30) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp11 : ((0 : Int) <= capacity) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp12 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp13 : ((-1) <= (bit - 1)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp14 : ((bit - 1)  <  30) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp15 : (((@Zlength Int) (before)) = n_total) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp16 : (((@Zlength Int) ((current))) = n_total) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp17 : (((@Zlength (Option Int)) ((scratch_current))) = n_total) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp18 : (mid <= ((@Zlength Int) ((current)))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp19 : (((@Zlength (Option Int)) ((scratch_current))) = ((@Zlength Int) ((current)))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp20 : (((@Zlength Int) ((partitioned))) = (r - l)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp21 : (((@Zlength (List Int)) ((counted_costs))) = 30) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp22 : forall (b : Int), ((((0 : Int) <= b) ∧ (b  <  30)) -> (((((@Zlength Int) ((Znth b (counted_costs) __default))) = 2) ∧ ((0 : Int) <= (Znth (0 : Int) (Znth b (counted_costs) __default) (0 : Int)))) ∧ ((0 : Int) <= (Znth 1 (Znth b (counted_costs) __default) (0 : Int))))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp23 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n_total)) -> (((0 : Int) <= (Znth k (current) (0 : Int))) ∧ ((Znth k (current) (0 : Int)) <= 1000000000))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  ((@Zlength Int) ((current))))) -> (((0 : Int) <= (Znth k (current) (0 : Int))) ∧ ((Znth k (current) (0 : Int)) <= 1000000000))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  ((@Zlength Int) ((partitioned))))) -> (((0 : Int) <= (Znth k (partitioned) (0 : Int))) ∧ ((Znth k (partitioned) (0 : Int)) <= 1000000000))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp26 : forall (k : Int), (((l <= k) ∧ (k  <  r)) -> ((Znth k (scratch_current) __default_2) = ((@Option.some Int) ((Znth (k - l) (partitioned) (0 : Int)))))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp27 : ((Znth i (scratch_current) __default_2) = ((@Option.some Int) ((Znth (i - l) partitioned (0 : Int))))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp28 : ((Znth (i - l) partitioned (0 : Int)) = (Znth (i - l) (partitioned) (0 : Int))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp29 : ((0 : Int) <= (Znth (i - l) partitioned (0 : Int))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp30 : ((Znth (i - l) partitioned (0 : Int)) <= 1000000000) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp31 : (SolveCountPrefix before cost_before (counted_costs) l r bit zeros ones) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp32 : (CostBound (counted_costs) (capacity + ((r - l) * (r - l)))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp33 : (StablePartitionPrefix before (scratch_current) l r bit r p 1) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp34 : (PartitionCopyBack before (current) (partitioned) l r i) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨counted_costs,scratch_current,current,partitioned,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hp20,hp21,hp22,hp23,hp24,hp25,hp26,hp27,hp28,hp29,hp30,hp31,hp32,hp33,hp34,hsp heap hh⟩

private noncomputable def canonical_solve_entail_wit_11 : Prop :=
(
forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (counted_costs : (List (List Int))) (scratch_current : (List (Option Int))) (current : (List Int)) (partitioned : (List Int)) (i : Int) (mid : Int) (zeros : Int) (p : Int) (value : Int) (ones : Int) ,
forall (__default : (List Int)),
forall (__default_2 : (Option Int)),
forall (PreH1 : ((0 : Int) <= l)) (PreH2 : (l <= i)) (PreH3 : (i  <  r)) (PreH4 : (r <= n_total)) (PreH5 : (n_total <= 300000)) (PreH6 : (l <= mid)) (PreH7 : (mid <= r)) (PreH8 : (mid = (l + zeros))) (PreH9 : (p = r)) (PreH10 : ((0 : Int) <= bit)) (PreH11 : (bit  <  30)) (PreH12 : ((0 : Int) <= capacity)) (PreH13 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH14 : ((-1) <= (bit - 1))) (PreH15 : ((bit - 1)  <  30)) (PreH16 : (((@Zlength Int) (before)) = n_total)) (PreH17 : (((@Zlength Int) (current)) = n_total)) (PreH18 : (((@Zlength (Option Int)) (scratch_current)) = n_total)) (PreH19 : (mid <= ((@Zlength Int) (current)))) (PreH20 : (((@Zlength (Option Int)) (scratch_current)) = ((@Zlength Int) (current)))) (PreH21 : (((@Zlength Int) (partitioned)) = (r - l))) (PreH22 : (((@Zlength (List Int)) (counted_costs)) = 30)) (PreH23 : forall (b : Int), ((((0 : Int) <= b) ∧ (b  <  30)) -> (((((@Zlength Int) ((Znth b counted_costs __default))) = 2) ∧ ((0 : Int) <= (Znth (0 : Int) (Znth b counted_costs __default) (0 : Int)))) ∧ ((0 : Int) <= (Znth 1 (Znth b counted_costs __default) (0 : Int)))))) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n_total)) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000)))) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  ((@Zlength Int) (current)))) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000)))) (PreH26 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  ((@Zlength Int) (partitioned)))) -> (((0 : Int) <= (Znth k partitioned (0 : Int))) ∧ ((Znth k partitioned (0 : Int)) <= 1000000000)))) (PreH27 : forall (k : Int), (((l <= k) ∧ (k  <  r)) -> ((Znth k scratch_current __default_2) = ((@Option.some Int) ((Znth (k - l) partitioned (0 : Int))))))) (PreH28 : ((Znth i scratch_current __default_2) = ((@Option.some Int) (value)))) (PreH29 : (value = (Znth (i - l) partitioned (0 : Int)))) (PreH30 : ((0 : Int) <= value)) (PreH31 : (value <= 1000000000)) (PreH32 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones)) (PreH33 : (CostBound counted_costs (capacity + ((r - l) * (r - l))))) (PreH34 : (StablePartitionPrefix before scratch_current l r bit r p 1)) (PreH35 : (PartitionCopyBack before current partitioned l r i)) ,
  (naive_C_Rules.IntArray.full a_p ((@Zlength Int) (current)) ((@replace_Znth Int) (i) (value) (current)))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (naive_C_Rules.IntArray.mixed_full tmp_p ((@Zlength Int) (current)) scratch_current)
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs)
|--
  EX counted_costs_2 : (List (List Int)), EX scratch_current_2 : (List (Option Int)), EX current_2 : (List Int), EX partitioned_2 : (List Int),
  “ ((0 : Int) <= l) ” &&
  “ (l <= (i + 1)) ” &&
  “ ((i + 1) <= r) ” &&
  “ (r <= n_total) ” &&
  “ (n_total <= 300000) ” &&
  “ (l <= mid) ” &&
  “ (mid <= r) ” &&
  “ (mid = (l + zeros)) ” &&
  “ (p = r) ” &&
  “ ((0 : Int) <= bit) ” &&
  “ (bit  <  30) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807) ” &&
  “ ((-1) <= (bit - 1)) ” &&
  “ ((bit - 1)  <  30) ” &&
  “ (((@Zlength Int) (before)) = n_total) ” &&
  “ (((@Zlength Int) (current_2)) = n_total) ” &&
  “ (((@Zlength (Option Int)) (scratch_current_2)) = n_total) ” &&
  “ (mid <= ((@Zlength Int) (current_2))) ” &&
  “ (((@Zlength (Option Int)) (scratch_current_2)) = ((@Zlength Int) (current_2))) ” &&
  “ (((@Zlength Int) (partitioned_2)) = (r - l)) ” &&
  “ (((@Zlength (List Int)) (counted_costs_2)) = 30) ” &&
  “ forall (b : Int), ((((0 : Int) <= b) ∧ (b  <  30)) -> (((((@Zlength Int) ((Znth b counted_costs_2 __default))) = 2) ∧ ((0 : Int) <= (Znth (0 : Int) (Znth b counted_costs_2 __default) (0 : Int)))) ∧ ((0 : Int) <= (Znth 1 (Znth b counted_costs_2 __default) (0 : Int))))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n_total)) -> (((0 : Int) <= (Znth k current_2 (0 : Int))) ∧ ((Znth k current_2 (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  ((@Zlength Int) (current_2)))) -> (((0 : Int) <= (Znth k current_2 (0 : Int))) ∧ ((Znth k current_2 (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  ((@Zlength Int) (partitioned_2)))) -> (((0 : Int) <= (Znth k partitioned_2 (0 : Int))) ∧ ((Znth k partitioned_2 (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), (((l <= k) ∧ (k  <  r)) -> ((Znth k scratch_current_2 __default_2) = ((@Option.some Int) ((Znth (k - l) partitioned_2 (0 : Int)))))) ” &&
  “ (((i + 1)  <  r) -> ((((Znth (i + 1) scratch_current_2 __default_2) = ((@Option.some Int) ((Znth ((i + 1) - l) partitioned_2 (0 : Int))))) ∧ ((0 : Int) <= (Znth ((i + 1) - l) partitioned_2 (0 : Int)))) ∧ ((Znth ((i + 1) - l) partitioned_2 (0 : Int)) <= 1000000000))) ” &&
  “ (SolveCountPrefix before cost_before counted_costs_2 l r bit zeros ones) ” &&
  “ (CostBound counted_costs_2 (capacity + ((r - l) * (r - l)))) ” &&
  “ (StablePartitionPrefix before scratch_current_2 l r bit r p 1) ” &&
  “ (PartitionCopyBack before current_2 partitioned_2 l r (i + 1)) ”
  &&  ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (naive_C_Rules.IntArray.full a_p ((@Zlength Int) (current_2)) current_2)
  ** (naive_C_Rules.IntArray.mixed_full tmp_p ((@Zlength Int) (current_2)) scratch_current_2)
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs_2)
) ∨
(
forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (counted_costs : (List (List Int))) (scratch_current : (List (Option Int))) (current : (List Int)) (partitioned : (List Int)) (i : Int) (mid : Int) (zeros : Int) (p : Int) (value : Int) (ones : Int) ,
forall (__default : (List Int)),
forall (__default_2 : (Option Int)),
forall (PreH1 : ((0 : Int) <= l)) (PreH2 : (l <= i)) (PreH3 : (i  <  r)) (PreH4 : (r <= n_total)) (PreH5 : (n_total <= 300000)) (PreH6 : (l <= mid)) (PreH7 : (mid <= r)) (PreH8 : (mid = (l + zeros))) (PreH9 : (p = r)) (PreH10 : ((0 : Int) <= bit)) (PreH11 : (bit  <  30)) (PreH12 : ((0 : Int) <= capacity)) (PreH13 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH14 : ((-1) <= (bit - 1))) (PreH15 : ((bit - 1)  <  30)) (PreH16 : (((@Zlength Int) (before)) = n_total)) (PreH17 : (((@Zlength Int) (current)) = n_total)) (PreH18 : (((@Zlength (Option Int)) (scratch_current)) = n_total)) (PreH19 : (mid <= ((@Zlength Int) (current)))) (PreH20 : (((@Zlength (Option Int)) (scratch_current)) = ((@Zlength Int) (current)))) (PreH21 : (((@Zlength Int) (partitioned)) = (r - l))) (PreH22 : (((@Zlength (List Int)) (counted_costs)) = 30)) (PreH23 : forall (b : Int), ((((0 : Int) <= b) ∧ (b  <  30)) -> (((((@Zlength Int) ((Znth b counted_costs __default))) = 2) ∧ ((0 : Int) <= (Znth (0 : Int) (Znth b counted_costs __default) (0 : Int)))) ∧ ((0 : Int) <= (Znth 1 (Znth b counted_costs __default) (0 : Int)))))) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n_total)) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000)))) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  ((@Zlength Int) (current)))) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000)))) (PreH26 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  ((@Zlength Int) (partitioned)))) -> (((0 : Int) <= (Znth k partitioned (0 : Int))) ∧ ((Znth k partitioned (0 : Int)) <= 1000000000)))) (PreH27 : forall (k : Int), (((l <= k) ∧ (k  <  r)) -> ((Znth k scratch_current __default_2) = ((@Option.some Int) ((Znth (k - l) partitioned (0 : Int))))))) (PreH28 : ((Znth i scratch_current __default_2) = ((@Option.some Int) (value)))) (PreH29 : (value = (Znth (i - l) partitioned (0 : Int)))) (PreH30 : ((0 : Int) <= value)) (PreH31 : (value <= 1000000000)) (PreH32 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones)) (PreH33 : (CostBound counted_costs (capacity + ((r - l) * (r - l))))) (PreH34 : (StablePartitionPrefix before scratch_current l r bit r p 1)) (PreH35 : (PartitionCopyBack before current partitioned l r i)) ,
  (naive_C_Rules.IntArray.full a_p ((@Zlength Int) (current)) ((@replace_Znth Int) (i) (value) (current)))
  ** (naive_C_Rules.IntArray.mixed_full tmp_p ((@Zlength Int) (current)) scratch_current)
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs)
|--
  EX counted_costs_2 : (List (List Int)), EX scratch_current_2 : (List (Option Int)), EX current_2 : (List Int), EX partitioned_2 : (List Int),
  “ ((0 : Int) <= l) ” &&
  “ (l <= (i + 1)) ” &&
  “ ((i + 1) <= r) ” &&
  “ (r <= n_total) ” &&
  “ (n_total <= 300000) ” &&
  “ (l <= mid) ” &&
  “ (mid <= r) ” &&
  “ (mid = (l + zeros)) ” &&
  “ (p = r) ” &&
  “ ((0 : Int) <= bit) ” &&
  “ (bit  <  30) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807) ” &&
  “ ((-1) <= (bit - 1)) ” &&
  “ ((bit - 1)  <  30) ” &&
  “ (((@Zlength Int) (before)) = n_total) ” &&
  “ (((@Zlength Int) (current_2)) = n_total) ” &&
  “ (((@Zlength (Option Int)) (scratch_current_2)) = n_total) ” &&
  “ (mid <= ((@Zlength Int) (current_2))) ” &&
  “ (((@Zlength (Option Int)) (scratch_current_2)) = ((@Zlength Int) (current_2))) ” &&
  “ (((@Zlength Int) (partitioned_2)) = (r - l)) ” &&
  “ (((@Zlength (List Int)) (counted_costs_2)) = 30) ” &&
  “ forall (b : Int), ((((0 : Int) <= b) ∧ (b  <  30)) -> (((((@Zlength Int) ((Znth b counted_costs_2 __default))) = 2) ∧ ((0 : Int) <= (Znth (0 : Int) (Znth b counted_costs_2 __default) (0 : Int)))) ∧ ((0 : Int) <= (Znth 1 (Znth b counted_costs_2 __default) (0 : Int))))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n_total)) -> (((0 : Int) <= (Znth k current_2 (0 : Int))) ∧ ((Znth k current_2 (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  ((@Zlength Int) (current_2)))) -> (((0 : Int) <= (Znth k current_2 (0 : Int))) ∧ ((Znth k current_2 (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  ((@Zlength Int) (partitioned_2)))) -> (((0 : Int) <= (Znth k partitioned_2 (0 : Int))) ∧ ((Znth k partitioned_2 (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), (((l <= k) ∧ (k  <  r)) -> ((Znth k scratch_current_2 __default_2) = ((@Option.some Int) ((Znth (k - l) partitioned_2 (0 : Int)))))) ” &&
  “ (((i + 1)  <  r) -> ((((Znth (i + 1) scratch_current_2 __default_2) = ((@Option.some Int) ((Znth ((i + 1) - l) partitioned_2 (0 : Int))))) ∧ ((0 : Int) <= (Znth ((i + 1) - l) partitioned_2 (0 : Int)))) ∧ ((Znth ((i + 1) - l) partitioned_2 (0 : Int)) <= 1000000000))) ” &&
  “ (SolveCountPrefix before cost_before counted_costs_2 l r bit zeros ones) ” &&
  “ (CostBound counted_costs_2 (capacity + ((r - l) * (r - l)))) ” &&
  “ (StablePartitionPrefix before scratch_current_2 l r bit r p 1) ” &&
  “ (PartitionCopyBack before current_2 partitioned_2 l r (i + 1)) ”
  &&  (naive_C_Rules.IntArray.full a_p ((@Zlength Int) (current_2)) current_2)
  ** (naive_C_Rules.IntArray.mixed_full tmp_p ((@Zlength Int) (current_2)) scratch_current_2)
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs_2)
)

theorem proof_of_solve_entail_wit_11 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_goal.solve_entail_wit_11 := by
  change canonical_solve_entail_wit_11
  unfold canonical_solve_entail_wit_11
  right
  intro n_total a_p tmp_p capacity before cost_before l r bit counted_costs scratch_current current partitioned i mid zeros p value ones __default __default_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35
  have hcopy:=partition_copy_step before current partitioned l r i value ⟨H1,H2⟩ H3 (by omega) H29 H35
  have hvalues:=replace_values_bounds current i value (by omega) ⟨H30,H31⟩ H25
  have hsp:
    (naive_C_Rules.IntArray.full a_p ((@Zlength Int) (current)) ((@replace_Znth Int) (i) (value) (current)))
  ** (naive_C_Rules.IntArray.mixed_full tmp_p ((@Zlength Int) (current)) scratch_current)
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs)
    |-- (naive_C_Rules.IntArray.full a_p ((@Zlength Int) (((replace_Znth i value current)))) ((replace_Znth i value current)))
  ** (naive_C_Rules.IntArray.mixed_full tmp_p ((@Zlength Int) (((replace_Znth i value current)))) (scratch_current))
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) 30 2 (counted_costs)) := by
    simp only[Zlength_replace_Znth]
    cancel
  have hp0 : ((0 : Int) <= l) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp1 : (l <= (i + 1)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp2 : ((i + 1) <= r) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp3 : (r <= n_total) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp4 : (n_total <= 300000) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp5 : (l <= mid) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp6 : (mid <= r) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp7 : (mid = (l + zeros)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp8 : (p = r) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp9 : ((0 : Int) <= bit) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp10 : (bit  <  30) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp11 : ((0 : Int) <= capacity) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp12 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp13 : ((-1) <= (bit - 1)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp14 : ((bit - 1)  <  30) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp15 : (((@Zlength Int) (before)) = n_total) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp16 : (((@Zlength Int) (((replace_Znth i value current)))) = n_total) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp17 : (((@Zlength (Option Int)) ((scratch_current))) = n_total) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp18 : (mid <= ((@Zlength Int) (((replace_Znth i value current))))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp19 : (((@Zlength (Option Int)) ((scratch_current))) = ((@Zlength Int) (((replace_Znth i value current))))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp20 : (((@Zlength Int) ((partitioned))) = (r - l)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp21 : (((@Zlength (List Int)) ((counted_costs))) = 30) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp22 : forall (b : Int), ((((0 : Int) <= b) ∧ (b  <  30)) -> (((((@Zlength Int) ((Znth b (counted_costs) __default))) = 2) ∧ ((0 : Int) <= (Znth (0 : Int) (Znth b (counted_costs) __default) (0 : Int)))) ∧ ((0 : Int) <= (Znth 1 (Znth b (counted_costs) __default) (0 : Int))))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp23 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n_total)) -> (((0 : Int) <= (Znth k ((replace_Znth i value current)) (0 : Int))) ∧ ((Znth k ((replace_Znth i value current)) (0 : Int)) <= 1000000000))) := by
    intro k hk;apply hvalues;omega
  have hp24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  ((@Zlength Int) (((replace_Znth i value current)))))) -> (((0 : Int) <= (Znth k ((replace_Znth i value current)) (0 : Int))) ∧ ((Znth k ((replace_Znth i value current)) (0 : Int)) <= 1000000000))) := by
    intro k hk;apply hvalues;simp only[Zlength_replace_Znth] at hk;exact hk
  have hp25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  ((@Zlength Int) ((partitioned))))) -> (((0 : Int) <= (Znth k (partitioned) (0 : Int))) ∧ ((Znth k (partitioned) (0 : Int)) <= 1000000000))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp26 : forall (k : Int), (((l <= k) ∧ (k  <  r)) -> ((Znth k (scratch_current) __default_2) = ((@Option.some Int) ((Znth (k - l) (partitioned) (0 : Int)))))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp27 : (((i + 1)  <  r) -> ((((Znth (i + 1) (scratch_current) __default_2) = ((@Option.some Int) ((Znth ((i + 1) - l) (partitioned) (0 : Int))))) ∧ ((0 : Int) <= (Znth ((i + 1) - l) (partitioned) (0 : Int)))) ∧ ((Znth ((i + 1) - l) (partitioned) (0 : Int)) <= 1000000000))) := by
    intro hi
    exact ⟨⟨H27 (i+1) (by omega),(H26 (i+1-l) (by omega)).1⟩,(H26 (i+1-l) (by omega)).2⟩
  have hp28 : (SolveCountPrefix before cost_before (counted_costs) l r bit zeros ones) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp29 : (CostBound (counted_costs) (capacity + ((r - l) * (r - l)))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp30 : (StablePartitionPrefix before (scratch_current) l r bit r p 1) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp31 : (PartitionCopyBack before ((replace_Znth i value current)) (partitioned) l r (i + 1)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨counted_costs,scratch_current,(replace_Znth i value current),partitioned,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hp20,hp21,hp22,hp23,hp24,hp25,hp26,hp27,hp28,hp29,hp30,hp31,hsp heap hh⟩

private noncomputable def canonical_solve_entail_wit_12 : Prop :=
  (
forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (cost_before_2 : (List (List Int))) (scratch : (List (Option Int))) (before_2 : (List Int)) (partitioned : (List Int)) (i : Int) (mid : Int) (zeros : Int) (p : Int) (ones : Int) (after : (List Int)) (scratch_after : (List (Option Int))) (cost_after : (List (List Int))) ,
forall (__default : (List Int)),
forall (__default_2 : (Option Int)),
forall (PreH1 : (SolveEffect before_2 after cost_before_2 cost_after l mid (bit - 1))) (PreH2 : (CostBound cost_after ((capacity + ((r - l) * (r - l))) + ((((bit - 1) + 1) * (mid - l)) * (mid - l))))) (PreH3 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < ((@Zlength Int) (before_2)))) -> (((0 : Int) <= (Znth i_2 after (0 : Int))) ∧ ((Znth i_2 after (0 : Int)) <= 1000000000)))) (PreH4 : (i >= r)) (PreH5 : ((0 : Int) <= l)) (PreH6 : (l <= i)) (PreH7 : (i <= r)) (PreH8 : (r <= n_total)) (PreH9 : (n_total <= 300000)) (PreH10 : (l <= mid)) (PreH11 : (mid <= r)) (PreH12 : (mid = (l + zeros))) (PreH13 : (p = r)) (PreH14 : ((0 : Int) <= bit)) (PreH15 : (bit < 30)) (PreH16 : ((0 : Int) <= capacity)) (PreH17 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH18 : ((-1) <= (bit - 1))) (PreH19 : ((bit - 1) < 30)) (PreH20 : (((@Zlength Int) (before)) = n_total)) (PreH21 : (((@Zlength Int) (before_2)) = n_total)) (PreH22 : (((@Zlength (Option Int)) (scratch)) = n_total)) (PreH23 : (mid <= ((@Zlength Int) (before_2)))) (PreH24 : (((@Zlength (Option Int)) (scratch)) = ((@Zlength Int) (before_2)))) (PreH25 : (((@Zlength Int) (partitioned)) = (r - l))) (PreH26 : (((@Zlength (List Int)) (cost_before_2)) = 30)) (PreH27 : forall (b : Int), ((((0 : Int) <= b) ∧ (b < 30)) -> (((((@Zlength Int) ((Znth b cost_before_2 __default))) = 2) ∧ ((0 : Int) <= (Znth (0 : Int) (Znth b cost_before_2 __default) (0 : Int)))) ∧ ((0 : Int) <= (Znth 1 (Znth b cost_before_2 __default) (0 : Int)))))) (PreH28 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before_2 (0 : Int))) ∧ ((Znth k before_2 (0 : Int)) <= 1000000000)))) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (before_2)))) -> (((0 : Int) <= (Znth k before_2 (0 : Int))) ∧ ((Znth k before_2 (0 : Int)) <= 1000000000)))) (PreH30 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (partitioned)))) -> (((0 : Int) <= (Znth k partitioned (0 : Int))) ∧ ((Znth k partitioned (0 : Int)) <= 1000000000)))) (PreH31 : forall (k : Int), (((l <= k) ∧ (k < r)) -> ((Znth k scratch __default_2) = ((@Option.some Int) ((Znth (k - l) partitioned (0 : Int))))))) (PreH32 : ((i < r) -> ((((Znth i scratch __default_2) = ((@Option.some Int) ((Znth (i - l) partitioned (0 : Int))))) ∧ ((0 : Int) <= (Znth (i - l) partitioned (0 : Int)))) ∧ ((Znth (i - l) partitioned (0 : Int)) <= 1000000000)))) (PreH33 : (SolveCountPrefix before cost_before cost_before_2 l r bit zeros ones)) (PreH34 : (CostBound cost_before_2 (capacity + ((r - l) * (r - l))))) (PreH35 : (StablePartitionPrefix before scratch l r bit r p 1)) (PreH36 : (PartitionCopyBack before before_2 partitioned l r i)) ,
  ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (naive_C_Rules.IntArray.full a_p ((@Zlength Int) (before_2)) after)
  ** (naive_C_Rules.IntArray.mixed_full tmp_p ((@Zlength Int) (before_2)) scratch_after)
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) 30 2 cost_after)
|--
  EX partition_before : (List Int), EX partitioned_2 : (List Int), EX partition_scratch : (List (Option Int)), EX counted_costs_2 : (List (List Int)), EX first_after : (List Int), EX first_scratch : (List (Option Int)), EX first_cost : (List (List Int)),
  “ ((0 : Int) <= l) ” &&
  “ (l <= mid) ” &&
  “ (mid <= r) ” &&
  “ (r <= n_total) ” &&
  “ (n_total <= 300000) ” &&
  “ (mid = (l + zeros)) ” &&
  “ (p = r) ” &&
  “ ((0 : Int) <= bit) ” &&
  “ (bit < 30) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807) ” &&
  “ ((-1) <= (bit - 1)) ” &&
  “ ((bit - 1) < 30) ” &&
  “ (((@Zlength Int) (partition_before)) = n_total) ” &&
  “ (((@Zlength Int) (partitioned_2)) = (r - l)) ” &&
  “ (((@Zlength (Option Int)) (partition_scratch)) = n_total) ” &&
  “ (((@Zlength Int) (first_after)) = n_total) ” &&
  “ (((@Zlength (Option Int)) (first_scratch)) = n_total) ” &&
  “ (((@Zlength (List Int)) (first_cost)) = 30) ” &&
  “ forall (b : Int), ((((0 : Int) <= b) ∧ (b < 30)) -> (((((@Zlength Int) ((Znth b first_cost __default))) = 2) ∧ ((0 : Int) <= (Znth (0 : Int) (Znth b first_cost __default) (0 : Int)))) ∧ ((0 : Int) <= (Znth 1 (Znth b first_cost __default) (0 : Int))))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k first_after (0 : Int))) ∧ ((Znth k first_after (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), (((l <= k) ∧ (k < r)) -> ((Znth k partition_scratch __default_2) = ((@Option.some Int) ((Znth (k - l) partitioned_2 (0 : Int)))))) ” &&
  “ (SolveCountPrefix before cost_before counted_costs_2 l r bit zeros ones) ” &&
  “ (StablePartitionPrefix before partition_scratch l r bit r p 1) ” &&
  “ (PartitionCopyBack before partition_before partitioned_2 l r r) ” &&
  “ (SolveEffect partition_before first_after counted_costs_2 first_cost l mid (bit - 1)) ” &&
  “ (CostBound first_cost ((capacity + ((r - l) * (r - l))) + ((bit * (mid - l)) * (mid - l)))) ”
  &&  ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (naive_C_Rules.IntArray.full a_p ((@Zlength Int) (first_after)) first_after)
  ** (naive_C_Rules.IntArray.mixed_full tmp_p ((@Zlength Int) (first_after)) first_scratch)
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) 30 2 first_cost)
) ∨
(
forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (cost_before_2 : (List (List Int))) (scratch : (List (Option Int))) (before_2 : (List Int)) (partitioned : (List Int)) (i : Int) (mid : Int) (zeros : Int) (p : Int) (ones : Int) (after : (List Int)) (scratch_after : (List (Option Int))) (cost_after : (List (List Int))) ,
forall (__default : (List Int)),
forall (__default_2 : (Option Int)),
forall (PreH1 : (SolveEffect before_2 after cost_before_2 cost_after l mid (bit - 1))) (PreH2 : (CostBound cost_after ((capacity + ((r - l) * (r - l))) + ((((bit - 1) + 1) * (mid - l)) * (mid - l))))) (PreH3 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < ((@Zlength Int) (before_2)))) -> (((0 : Int) <= (Znth i_2 after (0 : Int))) ∧ ((Znth i_2 after (0 : Int)) <= 1000000000)))) (PreH4 : (i >= r)) (PreH5 : ((0 : Int) <= l)) (PreH6 : (l <= i)) (PreH7 : (i <= r)) (PreH8 : (r <= n_total)) (PreH9 : (n_total <= 300000)) (PreH10 : (l <= mid)) (PreH11 : (mid <= r)) (PreH12 : (mid = (l + zeros))) (PreH13 : (p = r)) (PreH14 : ((0 : Int) <= bit)) (PreH15 : (bit < 30)) (PreH16 : ((0 : Int) <= capacity)) (PreH17 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH18 : ((-1) <= (bit - 1))) (PreH19 : ((bit - 1) < 30)) (PreH20 : (((@Zlength Int) (before)) = n_total)) (PreH21 : (((@Zlength Int) (before_2)) = n_total)) (PreH22 : (((@Zlength (Option Int)) (scratch)) = n_total)) (PreH23 : (mid <= ((@Zlength Int) (before_2)))) (PreH24 : (((@Zlength (Option Int)) (scratch)) = ((@Zlength Int) (before_2)))) (PreH25 : (((@Zlength Int) (partitioned)) = (r - l))) (PreH26 : (((@Zlength (List Int)) (cost_before_2)) = 30)) (PreH27 : forall (b : Int), ((((0 : Int) <= b) ∧ (b < 30)) -> (((((@Zlength Int) ((Znth b cost_before_2 __default))) = 2) ∧ ((0 : Int) <= (Znth (0 : Int) (Znth b cost_before_2 __default) (0 : Int)))) ∧ ((0 : Int) <= (Znth 1 (Znth b cost_before_2 __default) (0 : Int)))))) (PreH28 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before_2 (0 : Int))) ∧ ((Znth k before_2 (0 : Int)) <= 1000000000)))) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (before_2)))) -> (((0 : Int) <= (Znth k before_2 (0 : Int))) ∧ ((Znth k before_2 (0 : Int)) <= 1000000000)))) (PreH30 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (partitioned)))) -> (((0 : Int) <= (Znth k partitioned (0 : Int))) ∧ ((Znth k partitioned (0 : Int)) <= 1000000000)))) (PreH31 : forall (k : Int), (((l <= k) ∧ (k < r)) -> ((Znth k scratch __default_2) = ((@Option.some Int) ((Znth (k - l) partitioned (0 : Int))))))) (PreH32 : ((i < r) -> ((((Znth i scratch __default_2) = ((@Option.some Int) ((Znth (i - l) partitioned (0 : Int))))) ∧ ((0 : Int) <= (Znth (i - l) partitioned (0 : Int)))) ∧ ((Znth (i - l) partitioned (0 : Int)) <= 1000000000)))) (PreH33 : (SolveCountPrefix before cost_before cost_before_2 l r bit zeros ones)) (PreH34 : (CostBound cost_before_2 (capacity + ((r - l) * (r - l))))) (PreH35 : (StablePartitionPrefix before scratch l r bit r p 1)) (PreH36 : (PartitionCopyBack before before_2 partitioned l r i)) ,
  (naive_C_Rules.IntArray.full a_p ((@Zlength Int) (before_2)) after)
  ** (naive_C_Rules.IntArray.mixed_full tmp_p ((@Zlength Int) (before_2)) scratch_after)
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) 30 2 cost_after)
|--
  EX partition_before : (List Int), EX partitioned_2 : (List Int), EX partition_scratch : (List (Option Int)), EX counted_costs_2 : (List (List Int)), EX first_after : (List Int), EX first_scratch : (List (Option Int)), EX first_cost : (List (List Int)),
  “ ((0 : Int) <= l) ” &&
  “ (l <= mid) ” &&
  “ (mid <= r) ” &&
  “ (r <= n_total) ” &&
  “ (n_total <= 300000) ” &&
  “ (mid = (l + zeros)) ” &&
  “ (p = r) ” &&
  “ ((0 : Int) <= bit) ” &&
  “ (bit < 30) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807) ” &&
  “ ((-1) <= (bit - 1)) ” &&
  “ ((bit - 1) < 30) ” &&
  “ (((@Zlength Int) (partition_before)) = n_total) ” &&
  “ (((@Zlength Int) (partitioned_2)) = (r - l)) ” &&
  “ (((@Zlength (Option Int)) (partition_scratch)) = n_total) ” &&
  “ (((@Zlength Int) (first_after)) = n_total) ” &&
  “ (((@Zlength (Option Int)) (first_scratch)) = n_total) ” &&
  “ (((@Zlength (List Int)) (first_cost)) = 30) ” &&
  “ forall (b : Int), ((((0 : Int) <= b) ∧ (b < 30)) -> (((((@Zlength Int) ((Znth b first_cost __default))) = 2) ∧ ((0 : Int) <= (Znth (0 : Int) (Znth b first_cost __default) (0 : Int)))) ∧ ((0 : Int) <= (Znth 1 (Znth b first_cost __default) (0 : Int))))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k first_after (0 : Int))) ∧ ((Znth k first_after (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), (((l <= k) ∧ (k < r)) -> ((Znth k partition_scratch __default_2) = ((@Option.some Int) ((Znth (k - l) partitioned_2 (0 : Int)))))) ” &&
  “ (SolveCountPrefix before cost_before counted_costs_2 l r bit zeros ones) ” &&
  “ (StablePartitionPrefix before partition_scratch l r bit r p 1) ” &&
  “ (PartitionCopyBack before partition_before partitioned_2 l r r) ” &&
  “ (SolveEffect partition_before first_after counted_costs_2 first_cost l mid (bit - 1)) ” &&
  “ (CostBound first_cost ((capacity + ((r - l) * (r - l))) + ((bit * (mid - l)) * (mid - l)))) ”
  &&  (naive_C_Rules.IntArray.full a_p ((@Zlength Int) (first_after)) first_after)
  ** (naive_C_Rules.IntArray.mixed_full tmp_p ((@Zlength Int) (first_after)) first_scratch)
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) 30 2 first_cost)
)

theorem proof_of_solve_entail_wit_12 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_goal.solve_entail_wit_12 := by
  change canonical_solve_entail_wit_12
  unfold canonical_solve_entail_wit_12
  right
  intro n_total a_p tmp_p capacity before cost_before l r bit cost_before_2 scratch before_2 partitioned i mid zeros p ones after scratch_after cost_after __default __default_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36
  prop_apply (naive_C_Rules.IntArray.mixed_full_Zlength tmp_p (Zlength before_2) scratch_after)
  Intros
  have he:i=r:=by omega
  have hcopy:=he ▸ H36
  have hlen:=H1.1
  have hcostlen:=H1.2.2.2.2.2.1
  have hsp:
    (naive_C_Rules.IntArray.full a_p ((@Zlength Int) (before_2)) after)
  ** (naive_C_Rules.IntArray.mixed_full tmp_p ((@Zlength Int) (before_2)) scratch_after)
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) 30 2 cost_after)
    |-- (naive_C_Rules.IntArray.full a_p ((@Zlength Int) ((after))) (after))
  ** (naive_C_Rules.IntArray.mixed_full tmp_p ((@Zlength Int) ((after))) (scratch_after))
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) 30 2 (cost_after)) := by
    rw[hlen]
    cancel
  have hp0 : ((0 : Int) <= l) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp1 : (l <= mid) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp2 : (mid <= r) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp3 : (r <= n_total) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp4 : (n_total <= 300000) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp5 : (mid = (l + zeros)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp6 : (p = r) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp7 : ((0 : Int) <= bit) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp8 : (bit  <  30) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp9 : ((0 : Int) <= capacity) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp10 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp11 : ((-1) <= (bit - 1)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp12 : ((bit - 1)  <  30) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp13 : (((@Zlength Int) ((before_2))) = n_total) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp14 : (((@Zlength Int) ((partitioned))) = (r - l)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp15 : (((@Zlength (Option Int)) ((scratch))) = n_total) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp16 : (((@Zlength Int) ((after))) = n_total) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp17 : (((@Zlength (Option Int)) ((scratch_after))) = n_total) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp18 : (((@Zlength (List Int)) ((cost_after))) = 30) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp19 : forall (b : Int), ((((0 : Int) <= b) ∧ (b  <  30)) -> (((((@Zlength Int) ((Znth b (cost_after) __default))) = 2) ∧ ((0 : Int) <= (Znth (0 : Int) (Znth b (cost_after) __default) (0 : Int)))) ∧ ((0 : Int) <= (Znth 1 (Znth b (cost_after) __default) (0 : Int))))) := by
    intro b hb
    rw[Znth_indep cost_after b __default [] (by rw[hcostlen];exact hb)]
    have hr:=(H1.2.2.2.2.2.2.1 b hb).2
    have h0:=H2.2.2 b 0 hb (by omega)
    have h1:=H2.2.2 b 1 hb (by omega)
    exact ⟨⟨hr,h0.1⟩,h1.1⟩
  have hp20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n_total)) -> (((0 : Int) <= (Znth k (after) (0 : Int))) ∧ ((Znth k (after) (0 : Int)) <= 1000000000))) := by
    intro k hk;apply H3;omega
  have hp21 : forall (k : Int), (((l <= k) ∧ (k  <  r)) -> ((Znth k (scratch) __default_2) = ((@Option.some Int) ((Znth (k - l) (partitioned) (0 : Int)))))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp22 : (SolveCountPrefix before cost_before (cost_before_2) l r bit zeros ones) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp23 : (StablePartitionPrefix before (scratch) l r bit r p 1) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp24 : (PartitionCopyBack before (before_2) (partitioned) l r r) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp25 : (SolveEffect (before_2) (after) (cost_before_2) (cost_after) l mid (bit - 1)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp26 : (CostBound (cost_after) ((capacity + ((r - l) * (r - l))) + ((bit * (mid - l)) * (mid - l)))) := by
    simpa only[show bit-1+1=bit by omega] using H2
  have hresult :
    (naive_C_Rules.IntArray.full a_p ((@Zlength Int) (before_2)) after)
  ** (naive_C_Rules.IntArray.mixed_full tmp_p ((@Zlength Int) (before_2)) scratch_after)
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) 30 2 cost_after)
    |-- EX partition_before : (List Int), EX partitioned_2 : (List Int), EX partition_scratch : (List (Option Int)), EX counted_costs : (List (List Int)), EX first_after : (List Int), EX first_scratch : (List (Option Int)), EX first_cost : (List (List Int)),
  “ ((0 : Int) <= l) ” &&
  “ (l <= mid) ” &&
  “ (mid <= r) ” &&
  “ (r <= n_total) ” &&
  “ (n_total <= 300000) ” &&
  “ (mid = (l + zeros)) ” &&
  “ (p = r) ” &&
  “ ((0 : Int) <= bit) ” &&
  “ (bit  <  30) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807) ” &&
  “ ((-1) <= (bit - 1)) ” &&
  “ ((bit - 1)  <  30) ” &&
  “ (((@Zlength Int) (partition_before)) = n_total) ” &&
  “ (((@Zlength Int) (partitioned_2)) = (r - l)) ” &&
  “ (((@Zlength (Option Int)) (partition_scratch)) = n_total) ” &&
  “ (((@Zlength Int) (first_after)) = n_total) ” &&
  “ (((@Zlength (Option Int)) (first_scratch)) = n_total) ” &&
  “ (((@Zlength (List Int)) (first_cost)) = 30) ” &&
  “ forall (b : Int), ((((0 : Int) <= b) ∧ (b  <  30)) -> (((((@Zlength Int) ((Znth b first_cost __default))) = 2) ∧ ((0 : Int) <= (Znth (0 : Int) (Znth b first_cost __default) (0 : Int)))) ∧ ((0 : Int) <= (Znth 1 (Znth b first_cost __default) (0 : Int))))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n_total)) -> (((0 : Int) <= (Znth k first_after (0 : Int))) ∧ ((Znth k first_after (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), (((l <= k) ∧ (k  <  r)) -> ((Znth k partition_scratch __default_2) = ((@Option.some Int) ((Znth (k - l) partitioned_2 (0 : Int)))))) ” &&
  “ (SolveCountPrefix before cost_before counted_costs l r bit zeros ones) ” &&
  “ (StablePartitionPrefix before partition_scratch l r bit r p 1) ” &&
  “ (PartitionCopyBack before partition_before partitioned_2 l r r) ” &&
  “ (SolveEffect partition_before first_after counted_costs first_cost l mid (bit - 1)) ” &&
  “ (CostBound first_cost ((capacity + ((r - l) * (r - l))) + ((bit * (mid - l)) * (mid - l)))) ”
  &&  (naive_C_Rules.IntArray.full a_p ((@Zlength Int) (first_after)) first_after)
  ** (naive_C_Rules.IntArray.mixed_full tmp_p ((@Zlength Int) (first_after)) first_scratch)
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) 30 2 first_cost) := by
    intro heap hh
    exact ⟨before_2,partitioned,scratch,cost_before_2,after,scratch_after,cost_after,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hp20,hp21,hp22,hp23,hp24,hp25,hp26,hsp heap hh⟩
  sep_apply_right hresult
  cancel

private noncomputable def canonical_solve_return_wit_1 : Prop :=
(
forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (scratch : (List (Option Int))) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (bit  <  (0 : Int))) (PreH2 : ((0 : Int) <= l)) (PreH3 : (l <= r)) (PreH4 : (r <= n_total)) (PreH5 : (n_total <= 300000)) (PreH6 : ((-1) <= bit)) (PreH7 : (bit  <  30)) (PreH8 : (((@Zlength Int) (before)) = n_total)) (PreH9 : (((@Zlength (Option Int)) (scratch)) = n_total)) (PreH10 : (((@Zlength (List Int)) (cost_before)) = 30)) (PreH11 : ((0 : Int) <= capacity)) (PreH12 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH13 : (CostBound cost_before capacity)) (PreH14 : forall (b : Int), ((((0 : Int) <= b) ∧ (b  <  30)) -> (((((@Zlength Int) ((Znth b cost_before __default))) = 2) ∧ ((0 : Int) <= (Znth (0 : Int) (Znth b cost_before __default) (0 : Int)))) ∧ ((0 : Int) <= (Znth 1 (Znth b cost_before __default) (0 : Int)))))) (PreH15 : forall (i : Int), ((((0 : Int) <= i) ∧ (i  <  n_total)) -> (((0 : Int) <= (Znth i before (0 : Int))) ∧ ((Znth i before (0 : Int)) <= 1000000000)))) ,
  ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (naive_C_Rules.IntArray.full a_p n_total before)
  ** (naive_C_Rules.IntArray.mixed_full tmp_p n_total scratch)
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) 30 2 cost_before)
|--
  EX after : (List Int), EX scratch_after : (List (Option Int)), EX cost_after : (List (List Int)),
  “ (SolveEffect before after cost_before cost_after l r bit) ” &&
  “ (CostBound cost_after (capacity + (((bit + 1) * (r - l)) * (r - l)))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i  <  n_total)) -> (((0 : Int) <= (Znth i after (0 : Int))) ∧ ((Znth i after (0 : Int)) <= 1000000000))) ”
  &&  ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (naive_C_Rules.IntArray.full a_p n_total after)
  ** (naive_C_Rules.IntArray.mixed_full tmp_p n_total scratch_after)
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) 30 2 cost_after)
) ∨
(
forall (n_total : Int) (capacity : Int) (before : (List Int)) (scratch : (List (Option Int))) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (bit  <  (0 : Int))) (PreH2 : ((0 : Int) <= l)) (PreH3 : (l <= r)) (PreH4 : (r <= n_total)) (PreH5 : (n_total <= 300000)) (PreH6 : ((-1) <= bit)) (PreH7 : (bit  <  30)) (PreH8 : (((@Zlength Int) (before)) = n_total)) (PreH9 : (((@Zlength (Option Int)) (scratch)) = n_total)) (PreH10 : (((@Zlength (List Int)) (cost_before)) = 30)) (PreH11 : ((0 : Int) <= capacity)) (PreH12 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH13 : (CostBound cost_before capacity)) (PreH14 : forall (b : Int), ((((0 : Int) <= b) ∧ (b  <  30)) -> (((((@Zlength Int) ((Znth b cost_before __default))) = 2) ∧ ((0 : Int) <= (Znth (0 : Int) (Znth b cost_before __default) (0 : Int)))) ∧ ((0 : Int) <= (Znth 1 (Znth b cost_before __default) (0 : Int)))))) (PreH15 : forall (i : Int), ((((0 : Int) <= i) ∧ (i  <  n_total)) -> (((0 : Int) <= (Znth i before (0 : Int))) ∧ ((Znth i before (0 : Int)) <= 1000000000)))) ,
  TT && emp 
|--
  “ (CostBound cost_before (capacity + (((bit + 1) * (r - l)) * (r - l)))) ” &&
  “ (SolveEffect before before cost_before cost_before l r bit) ”
  &&  emp
)

theorem proof_of_solve_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_goal.solve_return_wit_1 := by
  change canonical_solve_return_wit_1
  unfold canonical_solve_return_wit_1
  right
  intro n_total capacity before scratch cost_before l r bit __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15
  have hrows:∀ b,0 ≤ b ∧ b < 30  →  Zlength (Znth b cost_before [])=2:=by
    intro b hb
    rw[Znth_indep cost_before b [] __default (by rw[H10];exact hb)]
    exact (H14 b hb).1.1
  have he:bit=(-1):=by omega
  have hbound:=H13
  have heffect:=solve_effect_negative before cost_before l r bit H1 H10 hrows
  have hsp:
    TT && emp
    |-- emp := by
    exact fun _ h=>h.2
  have hp0 : (CostBound cost_before (capacity + (((bit + 1) * (r - l)) * (r - l)))) := by
    simpa only[he,Int.reduceNeg,Int.reduceAdd,Int.zero_mul,Int.add_zero] using hbound
  have hp1 : (SolveEffect before before cost_before cost_before l r bit) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨hp0,hp1,hsp heap hh⟩

private noncomputable def canonical_solve_return_wit_2 : Prop :=
(
forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (scratch : (List (Option Int))) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((r - l) <= 1)) (PreH2 : (bit >= (0 : Int))) (PreH3 : ((0 : Int) <= l)) (PreH4 : (l <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : ((-1) <= bit)) (PreH8 : (bit  <  30)) (PreH9 : (((@Zlength Int) (before)) = n_total)) (PreH10 : (((@Zlength (Option Int)) (scratch)) = n_total)) (PreH11 : (((@Zlength (List Int)) (cost_before)) = 30)) (PreH12 : ((0 : Int) <= capacity)) (PreH13 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH14 : (CostBound cost_before capacity)) (PreH15 : forall (b : Int), ((((0 : Int) <= b) ∧ (b  <  30)) -> (((((@Zlength Int) ((Znth b cost_before __default))) = 2) ∧ ((0 : Int) <= (Znth (0 : Int) (Znth b cost_before __default) (0 : Int)))) ∧ ((0 : Int) <= (Znth 1 (Znth b cost_before __default) (0 : Int)))))) (PreH16 : forall (i : Int), ((((0 : Int) <= i) ∧ (i  <  n_total)) -> (((0 : Int) <= (Znth i before (0 : Int))) ∧ ((Znth i before (0 : Int)) <= 1000000000)))) ,
  ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (naive_C_Rules.IntArray.full a_p n_total before)
  ** (naive_C_Rules.IntArray.mixed_full tmp_p n_total scratch)
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) 30 2 cost_before)
|--
  EX after : (List Int), EX scratch_after : (List (Option Int)), EX cost_after : (List (List Int)),
  “ (SolveEffect before after cost_before cost_after l r bit) ” &&
  “ (CostBound cost_after (capacity + (((bit + 1) * (r - l)) * (r - l)))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i  <  n_total)) -> (((0 : Int) <= (Znth i after (0 : Int))) ∧ ((Znth i after (0 : Int)) <= 1000000000))) ”
  &&  ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (naive_C_Rules.IntArray.full a_p n_total after)
  ** (naive_C_Rules.IntArray.mixed_full tmp_p n_total scratch_after)
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) 30 2 cost_after)
) ∨
(
forall (n_total : Int) (capacity : Int) (before : (List Int)) (scratch : (List (Option Int))) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((r - l) <= 1)) (PreH2 : (bit >= (0 : Int))) (PreH3 : ((0 : Int) <= l)) (PreH4 : (l <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : ((-1) <= bit)) (PreH8 : (bit  <  30)) (PreH9 : (((@Zlength Int) (before)) = n_total)) (PreH10 : (((@Zlength (Option Int)) (scratch)) = n_total)) (PreH11 : (((@Zlength (List Int)) (cost_before)) = 30)) (PreH12 : ((0 : Int) <= capacity)) (PreH13 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH14 : (CostBound cost_before capacity)) (PreH15 : forall (b : Int), ((((0 : Int) <= b) ∧ (b  <  30)) -> (((((@Zlength Int) ((Znth b cost_before __default))) = 2) ∧ ((0 : Int) <= (Znth (0 : Int) (Znth b cost_before __default) (0 : Int)))) ∧ ((0 : Int) <= (Znth 1 (Znth b cost_before __default) (0 : Int)))))) (PreH16 : forall (i : Int), ((((0 : Int) <= i) ∧ (i  <  n_total)) -> (((0 : Int) <= (Znth i before (0 : Int))) ∧ ((Znth i before (0 : Int)) <= 1000000000)))) ,
  TT && emp 
|--
  “ (CostBound cost_before (capacity + (((bit + 1) * (r - l)) * (r - l)))) ” &&
  “ (SolveEffect before before cost_before cost_before l r bit) ”
  &&  emp
)

theorem proof_of_solve_return_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_goal.solve_return_wit_2 := by
  change canonical_solve_return_wit_2
  unfold canonical_solve_return_wit_2
  right
  intro n_total capacity before scratch cost_before l r bit __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16
  have hrows:∀ b,0 ≤ b ∧ b < 30  →  Zlength (Znth b cost_before [])=2:=by
    intro b hb
    rw[Znth_indep cost_before b [] __default (by rw[H11];exact hb)]
    exact (H15 b hb).1.1
  have hbudget:=mul_nonneg (show 0 ≤ bit+1 by omega) (sq_nonneg (r-l))
  have hbound:=cost_bound_monotone cost_before capacity (capacity+(bit+1)*(r-l)*(r-l)) H14 (by nlinarith only[hbudget])
  have heffect:=solve_effect_short before cost_before l r bit ⟨H3,H4⟩ (by omega) H1 H11 hrows
  have hsp:
    TT && emp
    |-- emp := by
    exact fun _ h=>h.2
  have hp0 : (CostBound cost_before (capacity + (((bit + 1) * (r - l)) * (r - l)))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp1 : (SolveEffect before before cost_before cost_before l r bit) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨hp0,hp1,hsp heap hh⟩

private noncomputable def canonical_solve_return_wit_3 : Prop :=
  (
forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (partition_before : (List Int)) (partitioned : (List Int)) (partition_scratch : (List (Option Int))) (counted_costs : (List (List Int))) (before_2 : (List Int)) (scratch : (List (Option Int))) (cost_before_2 : (List (List Int))) (mid : Int) (zeros : Int) (p : Int) (ones : Int) (after : (List Int)) (scratch_after : (List (Option Int))) (cost_after : (List (List Int))) ,
forall (__default : (List Int)),
forall (__default_2 : (Option Int)),
forall (PreH1 : (SolveEffect before_2 after cost_before_2 cost_after mid r (bit - 1))) (PreH2 : (CostBound cost_after (((capacity + ((r - l) * (r - l))) + ((bit * (mid - l)) * (mid - l))) + ((((bit - 1) + 1) * (r - mid)) * (r - mid))))) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (before_2)))) -> (((0 : Int) <= (Znth i after (0 : Int))) ∧ ((Znth i after (0 : Int)) <= 1000000000)))) (PreH4 : ((0 : Int) <= l)) (PreH5 : (l <= mid)) (PreH6 : (mid <= r)) (PreH7 : (r <= n_total)) (PreH8 : (n_total <= 300000)) (PreH9 : (mid = (l + zeros))) (PreH10 : (p = r)) (PreH11 : ((0 : Int) <= bit)) (PreH12 : (bit < 30)) (PreH13 : ((0 : Int) <= capacity)) (PreH14 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH15 : ((-1) <= (bit - 1))) (PreH16 : ((bit - 1) < 30)) (PreH17 : (((@Zlength Int) (partition_before)) = n_total)) (PreH18 : (((@Zlength Int) (partitioned)) = (r - l))) (PreH19 : (((@Zlength (Option Int)) (partition_scratch)) = n_total)) (PreH20 : (((@Zlength Int) (before_2)) = n_total)) (PreH21 : (((@Zlength (Option Int)) (scratch)) = n_total)) (PreH22 : (((@Zlength (List Int)) (cost_before_2)) = 30)) (PreH23 : forall (b : Int), ((((0 : Int) <= b) ∧ (b < 30)) -> (((((@Zlength Int) ((Znth b cost_before_2 __default))) = 2) ∧ ((0 : Int) <= (Znth (0 : Int) (Znth b cost_before_2 __default) (0 : Int)))) ∧ ((0 : Int) <= (Znth 1 (Znth b cost_before_2 __default) (0 : Int)))))) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before_2 (0 : Int))) ∧ ((Znth k before_2 (0 : Int)) <= 1000000000)))) (PreH25 : forall (k : Int), (((l <= k) ∧ (k < r)) -> ((Znth k partition_scratch __default_2) = ((@Option.some Int) ((Znth (k - l) partitioned (0 : Int))))))) (PreH26 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones)) (PreH27 : (StablePartitionPrefix before partition_scratch l r bit r p 1)) (PreH28 : (PartitionCopyBack before partition_before partitioned l r r)) (PreH29 : (SolveEffect partition_before before_2 counted_costs cost_before_2 l mid (bit - 1))) (PreH30 : (CostBound cost_before_2 ((capacity + ((r - l) * (r - l))) + ((bit * (mid - l)) * (mid - l))))) ,
  ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (naive_C_Rules.IntArray.full a_p ((@Zlength Int) (before_2)) after)
  ** (naive_C_Rules.IntArray.mixed_full tmp_p ((@Zlength Int) (before_2)) scratch_after)
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) 30 2 cost_after)
|--
  EX after_2 : (List Int), EX scratch_after_2 : (List (Option Int)), EX cost_after_2 : (List (List Int)),
  “ (SolveEffect before after_2 cost_before cost_after_2 l r bit) ” &&
  “ (CostBound cost_after_2 (capacity + (((bit + 1) * (r - l)) * (r - l)))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n_total)) -> (((0 : Int) <= (Znth i after_2 (0 : Int))) ∧ ((Znth i after_2 (0 : Int)) <= 1000000000))) ”
  &&  ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (naive_C_Rules.IntArray.full a_p n_total after_2)
  ** (naive_C_Rules.IntArray.mixed_full tmp_p n_total scratch_after_2)
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) 30 2 cost_after_2)
) ∨
(
forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (partition_before : (List Int)) (partitioned : (List Int)) (partition_scratch : (List (Option Int))) (counted_costs : (List (List Int))) (before_2 : (List Int)) (scratch : (List (Option Int))) (cost_before_2 : (List (List Int))) (mid : Int) (zeros : Int) (p : Int) (ones : Int) (after : (List Int)) (scratch_after : (List (Option Int))) (cost_after : (List (List Int))) ,
forall (__default : (List Int)),
forall (__default_2 : (Option Int)),
forall (PreH1 : (SolveEffect before_2 after cost_before_2 cost_after mid r (bit - 1))) (PreH2 : (CostBound cost_after (((capacity + ((r - l) * (r - l))) + ((bit * (mid - l)) * (mid - l))) + ((((bit - 1) + 1) * (r - mid)) * (r - mid))))) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (before_2)))) -> (((0 : Int) <= (Znth i after (0 : Int))) ∧ ((Znth i after (0 : Int)) <= 1000000000)))) (PreH4 : ((0 : Int) <= l)) (PreH5 : (l <= mid)) (PreH6 : (mid <= r)) (PreH7 : (r <= n_total)) (PreH8 : (n_total <= 300000)) (PreH9 : (mid = (l + zeros))) (PreH10 : (p = r)) (PreH11 : ((0 : Int) <= bit)) (PreH12 : (bit < 30)) (PreH13 : ((0 : Int) <= capacity)) (PreH14 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH15 : ((-1) <= (bit - 1))) (PreH16 : ((bit - 1) < 30)) (PreH17 : (((@Zlength Int) (partition_before)) = n_total)) (PreH18 : (((@Zlength Int) (partitioned)) = (r - l))) (PreH19 : (((@Zlength (Option Int)) (partition_scratch)) = n_total)) (PreH20 : (((@Zlength Int) (before_2)) = n_total)) (PreH21 : (((@Zlength (Option Int)) (scratch)) = n_total)) (PreH22 : (((@Zlength (List Int)) (cost_before_2)) = 30)) (PreH23 : forall (b : Int), ((((0 : Int) <= b) ∧ (b < 30)) -> (((((@Zlength Int) ((Znth b cost_before_2 __default))) = 2) ∧ ((0 : Int) <= (Znth (0 : Int) (Znth b cost_before_2 __default) (0 : Int)))) ∧ ((0 : Int) <= (Znth 1 (Znth b cost_before_2 __default) (0 : Int)))))) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before_2 (0 : Int))) ∧ ((Znth k before_2 (0 : Int)) <= 1000000000)))) (PreH25 : forall (k : Int), (((l <= k) ∧ (k < r)) -> ((Znth k partition_scratch __default_2) = ((@Option.some Int) ((Znth (k - l) partitioned (0 : Int))))))) (PreH26 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones)) (PreH27 : (StablePartitionPrefix before partition_scratch l r bit r p 1)) (PreH28 : (PartitionCopyBack before partition_before partitioned l r r)) (PreH29 : (SolveEffect partition_before before_2 counted_costs cost_before_2 l mid (bit - 1))) (PreH30 : (CostBound cost_before_2 ((capacity + ((r - l) * (r - l))) + ((bit * (mid - l)) * (mid - l))))) ,
  (naive_C_Rules.IntArray.full a_p ((@Zlength Int) (before_2)) after)
  ** (naive_C_Rules.IntArray.mixed_full tmp_p ((@Zlength Int) (before_2)) scratch_after)
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) 30 2 cost_after)
|--
  EX after_2 : (List Int), EX scratch_after_2 : (List (Option Int)), EX cost_after_2 : (List (List Int)),
  “ (SolveEffect before after_2 cost_before cost_after_2 l r bit) ” &&
  “ (CostBound cost_after_2 (capacity + (((bit + 1) * (r - l)) * (r - l)))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n_total)) -> (((0 : Int) <= (Znth i after_2 (0 : Int))) ∧ ((Znth i after_2 (0 : Int)) <= 1000000000))) ”
  &&  (naive_C_Rules.IntArray.full a_p n_total after_2)
  ** (naive_C_Rules.IntArray.mixed_full tmp_p n_total scratch_after_2)
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) 30 2 cost_after_2)
)

theorem proof_of_solve_return_wit_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_goal.solve_return_wit_3 := by
  change canonical_solve_return_wit_3
  unfold canonical_solve_return_wit_3
  right
  intro n_total a_p tmp_p capacity before cost_before l r bit partition_before partitioned partition_scratch counted_costs before_2 scratch cost_before_2 mid zeros p ones after scratch_after cost_after __default __default_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30
  have hbeforelen:=H28.1
  have heffect:=solve_effect_compose before partition_before partitioned before_2 after partition_scratch cost_before counted_costs cost_before_2 cost_after l mid r bit zeros ones ⟨H4,H5⟩ H6 (by omega) (by omega) H18 (by intro k hk;rw[Znth_indep partition_scratch k none __default_2 (by omega)];exact H25 k hk) H9 H26 (H10 ▸ H27) H28 H29 H1
  have hbudget:=recursive_budget capacity bit (mid-l) (r-mid) H11 (by omega) (by omega)
  have hbound:=cost_bound_monotone cost_after _ (capacity+(bit+1)*(r-l)*(r-l)) H2 (by nlinarith only[hbudget])
  have hsp:
    (naive_C_Rules.IntArray.full a_p ((@Zlength Int) (before_2)) after)
  ** (naive_C_Rules.IntArray.mixed_full tmp_p ((@Zlength Int) (before_2)) scratch_after)
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) 30 2 cost_after)
    |-- (naive_C_Rules.IntArray.full a_p n_total (after))
  ** (naive_C_Rules.IntArray.mixed_full tmp_p n_total (scratch_after))
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) 30 2 (cost_after)) := by
    rw[H20]
    cancel
  have hp0 : (SolveEffect before (after) cost_before (cost_after) l r bit) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp1 : (CostBound (cost_after) (capacity + (((bit + 1) * (r - l)) * (r - l)))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp2 : forall (i : Int), ((((0 : Int) <= i) ∧ (i  <  n_total)) -> (((0 : Int) <= (Znth i (after) (0 : Int))) ∧ ((Znth i (after) (0 : Int)) <= 1000000000))) := by
    intro k hk;apply H3;omega
  intro heap hh
  exact ⟨after,scratch_after,cost_after,hp0,hp1,hp2,hsp heap hh⟩

private noncomputable def canonical_solve_partial_solve_wit_9_pure : Prop :=
  (
forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (counted_costs : (List (List Int))) (scratch_current : (List (Option Int))) (current : (List Int)) (partitioned : (List Int)) (i : Int) (mid : Int) (zeros : Int) (p : Int) (ones : Int) ,
forall (__default : (List Int)),
forall (__default_2 : (Option Int)),
forall (PreH1 : (i >= r)) (PreH2 : ((0 : Int) <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : (l <= mid)) (PreH8 : (mid <= r)) (PreH9 : (mid = (l + zeros))) (PreH10 : (p = r)) (PreH11 : ((0 : Int) <= bit)) (PreH12 : (bit < 30)) (PreH13 : ((0 : Int) <= capacity)) (PreH14 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH15 : ((-1) <= (bit - 1))) (PreH16 : ((bit - 1) < 30)) (PreH17 : (((@Zlength Int) (before)) = n_total)) (PreH18 : (((@Zlength Int) (current)) = n_total)) (PreH19 : (((@Zlength (Option Int)) (scratch_current)) = n_total)) (PreH20 : (mid <= ((@Zlength Int) (current)))) (PreH21 : (((@Zlength (Option Int)) (scratch_current)) = ((@Zlength Int) (current)))) (PreH22 : (((@Zlength Int) (partitioned)) = (r - l))) (PreH23 : (((@Zlength (List Int)) (counted_costs)) = 30)) (PreH24 : forall (b : Int), ((((0 : Int) <= b) ∧ (b < 30)) -> (((((@Zlength Int) ((Znth b counted_costs __default))) = 2) ∧ ((0 : Int) <= (Znth (0 : Int) (Znth b counted_costs __default) (0 : Int)))) ∧ ((0 : Int) <= (Znth 1 (Znth b counted_costs __default) (0 : Int)))))) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000)))) (PreH26 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (current)))) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000)))) (PreH27 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (partitioned)))) -> (((0 : Int) <= (Znth k partitioned (0 : Int))) ∧ ((Znth k partitioned (0 : Int)) <= 1000000000)))) (PreH28 : forall (k : Int), (((l <= k) ∧ (k < r)) -> ((Znth k scratch_current __default_2) = ((@Option.some Int) ((Znth (k - l) partitioned (0 : Int))))))) (PreH29 : ((i < r) -> ((((Znth i scratch_current __default_2) = ((@Option.some Int) ((Znth (i - l) partitioned (0 : Int))))) ∧ ((0 : Int) <= (Znth (i - l) partitioned (0 : Int)))) ∧ ((Znth (i - l) partitioned (0 : Int)) <= 1000000000)))) (PreH30 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones)) (PreH31 : (CostBound counted_costs (capacity + ((r - l) * (r - l))))) (PreH32 : (StablePartitionPrefix before scratch_current l r bit r p 1)) (PreH33 : (PartitionCopyBack before current partitioned l r i)) ,
  ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "bit" ) )) # Int |-> (bit))
  ** ((( &( "mid" ) )) # Int |-> (mid))
  ** ((( &( "zeros" ) )) # Int64 |-> (zeros))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ones" ) )) # Int64 |-> (ones))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (naive_C_Rules.IntArray.full a_p ((@Zlength Int) (current)) current)
  ** (naive_C_Rules.IntArray.mixed_full tmp_p ((@Zlength Int) (current)) scratch_current)
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs)
|--
  “ (((capacity + ((r - l) * (r - l))) + ((((bit - 1) + 1) * ((l + zeros) - l)) * ((l + zeros) - l))) <= 9223372036854775807) ” &&
  “ ((0 : Int) <= (capacity + ((r - l) * (r - l)))) ”
) ∨
(
forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (counted_costs : (List (List Int))) (scratch_current : (List (Option Int))) (current : (List Int)) (partitioned : (List Int)) (i : Int) (mid : Int) (zeros : Int) (p : Int) (ones : Int) ,
forall (__default : (List Int)),
forall (__default_2 : (Option Int)),
forall (PreH1 : (ones <= 9223372036854775807)) (PreH2 : (zeros <= 9223372036854775807)) (PreH3 : (ones >= (-9223372036854775808))) (PreH4 : (zeros >= (-9223372036854775808))) (PreH5 : (p <= INT_MAX)) (PreH6 : (mid <= INT_MAX)) (PreH7 : (bit <= INT_MAX)) (PreH8 : (r <= INT_MAX)) (PreH9 : (l <= INT_MAX)) (PreH10 : (p >= INT_MIN)) (PreH11 : (mid >= INT_MIN)) (PreH12 : (bit >= INT_MIN)) (PreH13 : (r >= INT_MIN)) (PreH14 : (l >= INT_MIN)) (PreH15 : (i >= r)) (PreH16 : ((0 : Int) <= l)) (PreH17 : (l <= i)) (PreH18 : (i <= r)) (PreH19 : (r <= n_total)) (PreH20 : (n_total <= 300000)) (PreH21 : (l <= mid)) (PreH22 : (mid <= r)) (PreH23 : (mid = (l + zeros))) (PreH24 : (p = r)) (PreH25 : ((0 : Int) <= bit)) (PreH26 : (bit < 30)) (PreH27 : ((0 : Int) <= capacity)) (PreH28 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH29 : ((-1) <= (bit - 1))) (PreH30 : ((bit - 1) < 30)) (PreH31 : (((@Zlength Int) (before)) = n_total)) (PreH32 : (((@Zlength Int) (current)) = n_total)) (PreH33 : (((@Zlength (Option Int)) (scratch_current)) = n_total)) (PreH34 : (mid <= ((@Zlength Int) (current)))) (PreH35 : (((@Zlength (Option Int)) (scratch_current)) = ((@Zlength Int) (current)))) (PreH36 : (((@Zlength Int) (partitioned)) = (r - l))) (PreH37 : (((@Zlength (List Int)) (counted_costs)) = 30)) (PreH38 : forall (b : Int), ((((0 : Int) <= b) ∧ (b < 30)) -> (((((@Zlength Int) ((Znth b counted_costs __default))) = 2) ∧ ((0 : Int) <= (Znth (0 : Int) (Znth b counted_costs __default) (0 : Int)))) ∧ ((0 : Int) <= (Znth 1 (Znth b counted_costs __default) (0 : Int)))))) (PreH39 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000)))) (PreH40 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (current)))) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000)))) (PreH41 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (partitioned)))) -> (((0 : Int) <= (Znth k partitioned (0 : Int))) ∧ ((Znth k partitioned (0 : Int)) <= 1000000000)))) (PreH42 : forall (k : Int), (((l <= k) ∧ (k < r)) -> ((Znth k scratch_current __default_2) = ((@Option.some Int) ((Znth (k - l) partitioned (0 : Int))))))) (PreH43 : ((i < r) -> ((((Znth i scratch_current __default_2) = ((@Option.some Int) ((Znth (i - l) partitioned (0 : Int))))) ∧ ((0 : Int) <= (Znth (i - l) partitioned (0 : Int)))) ∧ ((Znth (i - l) partitioned (0 : Int)) <= 1000000000)))) (PreH44 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones)) (PreH45 : (CostBound counted_costs (capacity + ((r - l) * (r - l))))) (PreH46 : (StablePartitionPrefix before scratch_current l r bit r p 1)) (PreH47 : (PartitionCopyBack before current partitioned l r i)) ,
  ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "bit" ) )) # Int |-> (bit))
  ** ((( &( "mid" ) )) # Int |-> (mid))
  ** ((( &( "zeros" ) )) # Int64 |-> (zeros))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ones" ) )) # Int64 |-> (ones))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (naive_C_Rules.IntArray.full a_p ((@Zlength Int) (current)) current)
  ** (naive_C_Rules.IntArray.mixed_full tmp_p ((@Zlength Int) (current)) scratch_current)
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs)
|--
  “ ((0 : Int) <= (capacity + ((r - l) * (r - l)))) ” &&
  “ (((capacity + ((r - l) * (r - l))) + ((((bit - 1) + 1) * ((l + zeros) - l)) * ((l + zeros) - l))) <= 9223372036854775807) ”
)

theorem proof_of_solve_partial_solve_wit_9_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_goal.solve_partial_solve_wit_9_pure := by
  change canonical_solve_partial_solve_wit_9_pure
  unfold canonical_solve_partial_solve_wit_9_pure
  right
  intro n_total a_p tmp_p capacity before cost_before l r bit counted_costs scratch_current current partitioned i mid zeros p ones __default __default_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41 H42 H43 H44 H45 H46 H47
  have hbudget:=recursive_budget capacity bit (mid-l) (r-mid) (by omega) (by omega) (by omega)
  have hleft:=mul_nonneg (show 0 ≤ bit by omega) (sq_nonneg (mid-l))
  have hright:=mul_nonneg (show 0 ≤ bit by omega) (sq_nonneg (r-mid))
  have hwhole:=sq_nonneg (r-l)
  have hp0 : ((0 : Int) <= (capacity + ((r - l) * (r - l)))) := by
    try rw[←H23]
    nlinarith only[hbudget,hleft,hright,hwhole,H23,H27,H28]
  have hp1 : (((capacity + ((r - l) * (r - l))) + ((((bit - 1) + 1) * ((l + zeros) - l)) * ((l + zeros) - l))) <= 9223372036854775807) := by
    try rw[←H23]
    nlinarith only[hbudget,hleft,hright,hwhole,H23,H27,H28]

  intro heap hh
  exact ⟨hp0,hp1⟩

private noncomputable def canonical_solve_partial_solve_wit_10_pure : Prop :=
  (
forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (partition_before : (List Int)) (partitioned : (List Int)) (partition_scratch : (List (Option Int))) (counted_costs : (List (List Int))) (first_after : (List Int)) (first_scratch : (List (Option Int))) (first_cost : (List (List Int))) (mid : Int) (zeros : Int) (p : Int) (ones : Int) ,
forall (__default : (List Int)),
forall (__default_2 : (Option Int)),
forall (PreH1 : ((0 : Int) <= l)) (PreH2 : (l <= mid)) (PreH3 : (mid <= r)) (PreH4 : (r <= n_total)) (PreH5 : (n_total <= 300000)) (PreH6 : (mid = (l + zeros))) (PreH7 : (p = r)) (PreH8 : ((0 : Int) <= bit)) (PreH9 : (bit < 30)) (PreH10 : ((0 : Int) <= capacity)) (PreH11 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH12 : ((-1) <= (bit - 1))) (PreH13 : ((bit - 1) < 30)) (PreH14 : (((@Zlength Int) (partition_before)) = n_total)) (PreH15 : (((@Zlength Int) (partitioned)) = (r - l))) (PreH16 : (((@Zlength (Option Int)) (partition_scratch)) = n_total)) (PreH17 : (((@Zlength Int) (first_after)) = n_total)) (PreH18 : (((@Zlength (Option Int)) (first_scratch)) = n_total)) (PreH19 : (((@Zlength (List Int)) (first_cost)) = 30)) (PreH20 : forall (b : Int), ((((0 : Int) <= b) ∧ (b < 30)) -> (((((@Zlength Int) ((Znth b first_cost __default))) = 2) ∧ ((0 : Int) <= (Znth (0 : Int) (Znth b first_cost __default) (0 : Int)))) ∧ ((0 : Int) <= (Znth 1 (Znth b first_cost __default) (0 : Int)))))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k first_after (0 : Int))) ∧ ((Znth k first_after (0 : Int)) <= 1000000000)))) (PreH22 : forall (k : Int), (((l <= k) ∧ (k < r)) -> ((Znth k partition_scratch __default_2) = ((@Option.some Int) ((Znth (k - l) partitioned (0 : Int))))))) (PreH23 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones)) (PreH24 : (StablePartitionPrefix before partition_scratch l r bit r p 1)) (PreH25 : (PartitionCopyBack before partition_before partitioned l r r)) (PreH26 : (SolveEffect partition_before first_after counted_costs first_cost l mid (bit - 1))) (PreH27 : (CostBound first_cost ((capacity + ((r - l) * (r - l))) + ((bit * (mid - l)) * (mid - l))))) ,
  ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "bit" ) )) # Int |-> (bit))
  ** ((( &( "mid" ) )) # Int |-> (mid))
  ** ((( &( "zeros" ) )) # Int64 |-> (zeros))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ones" ) )) # Int64 |-> (ones))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (naive_C_Rules.IntArray.full a_p ((@Zlength Int) (first_after)) first_after)
  ** (naive_C_Rules.IntArray.mixed_full tmp_p ((@Zlength Int) (first_after)) first_scratch)
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) 30 2 first_cost)
|--
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (first_after)))) -> (((0 : Int) <= (Znth i first_after (0 : Int))) ∧ ((Znth i first_after (0 : Int)) <= 1000000000))) ” &&
  “ ((((capacity + ((r - l) * (r - l))) + ((bit * ((l + zeros) - l)) * ((l + zeros) - l))) + ((((bit - 1) + 1) * (r - (l + zeros))) * (r - (l + zeros)))) <= 9223372036854775807) ” &&
  “ ((0 : Int) <= ((capacity + ((r - l) * (r - l))) + ((bit * ((l + zeros) - l)) * ((l + zeros) - l)))) ”
) ∨
(
forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (partition_before : (List Int)) (partitioned : (List Int)) (partition_scratch : (List (Option Int))) (counted_costs : (List (List Int))) (first_after : (List Int)) (first_scratch : (List (Option Int))) (first_cost : (List (List Int))) (mid : Int) (zeros : Int) (p : Int) (ones : Int) ,
forall (__default : (List Int)),
forall (__default_2 : (Option Int)),
forall (PreH1 : (ones <= 9223372036854775807)) (PreH2 : (zeros <= 9223372036854775807)) (PreH3 : (ones >= (-9223372036854775808))) (PreH4 : (zeros >= (-9223372036854775808))) (PreH5 : (p <= INT_MAX)) (PreH6 : (mid <= INT_MAX)) (PreH7 : (bit <= INT_MAX)) (PreH8 : (r <= INT_MAX)) (PreH9 : (l <= INT_MAX)) (PreH10 : (p >= INT_MIN)) (PreH11 : (mid >= INT_MIN)) (PreH12 : (bit >= INT_MIN)) (PreH13 : (r >= INT_MIN)) (PreH14 : (l >= INT_MIN)) (PreH15 : ((0 : Int) <= l)) (PreH16 : (l <= mid)) (PreH17 : (mid <= r)) (PreH18 : (r <= n_total)) (PreH19 : (n_total <= 300000)) (PreH20 : (mid = (l + zeros))) (PreH21 : (p = r)) (PreH22 : ((0 : Int) <= bit)) (PreH23 : (bit < 30)) (PreH24 : ((0 : Int) <= capacity)) (PreH25 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH26 : ((-1) <= (bit - 1))) (PreH27 : ((bit - 1) < 30)) (PreH28 : (((@Zlength Int) (partition_before)) = n_total)) (PreH29 : (((@Zlength Int) (partitioned)) = (r - l))) (PreH30 : (((@Zlength (Option Int)) (partition_scratch)) = n_total)) (PreH31 : (((@Zlength Int) (first_after)) = n_total)) (PreH32 : (((@Zlength (Option Int)) (first_scratch)) = n_total)) (PreH33 : (((@Zlength (List Int)) (first_cost)) = 30)) (PreH34 : forall (b : Int), ((((0 : Int) <= b) ∧ (b < 30)) -> (((((@Zlength Int) ((Znth b first_cost __default))) = 2) ∧ ((0 : Int) <= (Znth (0 : Int) (Znth b first_cost __default) (0 : Int)))) ∧ ((0 : Int) <= (Znth 1 (Znth b first_cost __default) (0 : Int)))))) (PreH35 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k first_after (0 : Int))) ∧ ((Znth k first_after (0 : Int)) <= 1000000000)))) (PreH36 : forall (k : Int), (((l <= k) ∧ (k < r)) -> ((Znth k partition_scratch __default_2) = ((@Option.some Int) ((Znth (k - l) partitioned (0 : Int))))))) (PreH37 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones)) (PreH38 : (StablePartitionPrefix before partition_scratch l r bit r p 1)) (PreH39 : (PartitionCopyBack before partition_before partitioned l r r)) (PreH40 : (SolveEffect partition_before first_after counted_costs first_cost l mid (bit - 1))) (PreH41 : (CostBound first_cost ((capacity + ((r - l) * (r - l))) + ((bit * (mid - l)) * (mid - l))))) ,
  ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "bit" ) )) # Int |-> (bit))
  ** ((( &( "mid" ) )) # Int |-> (mid))
  ** ((( &( "zeros" ) )) # Int64 |-> (zeros))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ones" ) )) # Int64 |-> (ones))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (naive_C_Rules.IntArray.full a_p ((@Zlength Int) (first_after)) first_after)
  ** (naive_C_Rules.IntArray.mixed_full tmp_p ((@Zlength Int) (first_after)) first_scratch)
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) 30 2 first_cost)
|--
  “ ((0 : Int) <= ((capacity + ((r - l) * (r - l))) + ((bit * ((l + zeros) - l)) * ((l + zeros) - l)))) ” &&
  “ ((((capacity + ((r - l) * (r - l))) + ((bit * ((l + zeros) - l)) * ((l + zeros) - l))) + ((((bit - 1) + 1) * (r - (l + zeros))) * (r - (l + zeros)))) <= 9223372036854775807) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (first_after)))) -> (((0 : Int) <= (Znth i first_after (0 : Int))) ∧ ((Znth i first_after (0 : Int)) <= 1000000000))) ”
)

theorem proof_of_solve_partial_solve_wit_10_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_goal.solve_partial_solve_wit_10_pure := by
  change canonical_solve_partial_solve_wit_10_pure
  unfold canonical_solve_partial_solve_wit_10_pure
  right
  intro n_total a_p tmp_p capacity before cost_before l r bit partition_before partitioned partition_scratch counted_costs first_after first_scratch first_cost mid zeros p ones __default __default_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41
  have hbudget:=recursive_budget capacity bit (mid-l) (r-mid) (by omega) (by omega) (by omega)
  have hleft:=mul_nonneg (show 0 ≤ bit by omega) (sq_nonneg (mid-l))
  have hright:=mul_nonneg (show 0 ≤ bit by omega) (sq_nonneg (r-mid))
  have hwhole:=sq_nonneg (r-l)
  have hp0 : ((0 : Int) <= ((capacity + ((r - l) * (r - l))) + ((bit * ((l + zeros) - l)) * ((l + zeros) - l)))) := by
    try rw[←H20]
    nlinarith only[hbudget,hleft,hright,hwhole,H20,H24,H25]
  have hp1 : ((((capacity + ((r - l) * (r - l))) + ((bit * ((l + zeros) - l)) * ((l + zeros) - l))) + ((((bit - 1) + 1) * (r - (l + zeros))) * (r - (l + zeros)))) <= 9223372036854775807) := by
    try rw[←H20]
    nlinarith only[hbudget,hleft,hright,hwhole,H20,H24,H25]
  have hp2 : forall (i : Int), ((((0 : Int) <= i) ∧ (i  <  ((@Zlength Int) (first_after)))) -> (((0 : Int) <= (Znth i first_after (0 : Int))) ∧ ((Znth i first_after (0 : Int)) <= 1000000000))) := by
    intro k hk;apply H35;omega


  intro heap hh
  exact ⟨hp0,hp1,hp2⟩

private noncomputable def canonical_solver_safety_wit_20 : Prop :=
(
forall (input_values : (List Int)) (input : Int) (n : Int) (out_inv : Int) (out_x : Int) (a_p : Int) (tmp_p : Int) (current : (List Int)) (tmp_cells : (List (Option Int))) (costs : (List (List Int))) (b : Int) (inv : Int) (x : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth 1 (Znth b costs __default) (0 : Int))  <  (Znth (0 : Int) (Znth b costs __default) (0 : Int)))) (PreH2 : (n = ((@Zlength Int) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : ((0 : Int) <= b)) (PreH6 : (b  <  30)) (PreH7 : ((0 : Int) <= inv)) (PreH8 : (inv <= 90000000000)) (PreH9 : ((0 : Int) <= x)) (PreH10 : (x  <  1073741824)) (PreH11 : (((@Zlength Int) (current)) = n)) (PreH12 : (((@Zlength (Option Int)) (tmp_cells)) = n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000)))) (PreH15 : (XorChoicePrefix input_values costs b inv x)) ,
  ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out_inv" ) )) # Ptr |-> (out_inv))
  ** ((( &( "out_x" ) )) # Ptr |-> (out_x))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "inv" ) )) # Int64 |-> (inv))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (naive_C_Rules.IntArray.full input n input_values)
  ** (naive_C_Rules.IntArray.full a_p n current)
  ** (naive_C_Rules.IntArray.mixed_full tmp_p n tmp_cells)
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) b 2 ((@sublist (List Int)) ((0 : Int)) (b) (costs)))
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) (Znth b costs __default) (0 : Int))))
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> ((Znth 1 (Znth b costs __default) (0 : Int))))
  ** (naive_C_Rules.Int64Array2.full (( &( "cost" ) ) + ((b + 1) * (sizeof(INT64) * 2))) ((30 - b) - 1) 2 ((@sublist (List Int)) ((b + 1)) (30) (costs)))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)
|--
  “ ((inv + (Znth 1 (Znth b costs __default) (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (inv + (Znth 1 (Znth b costs __default) (0 : Int)))) ”
) ∨
(
forall (input_values : (List Int)) (input : Int) (n : Int) (out_inv : Int) (out_x : Int) (a_p : Int) (tmp_p : Int) (current : (List Int)) (tmp_cells : (List (Option Int))) (costs : (List (List Int))) (b : Int) (inv : Int) (x : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth 1 (Znth b costs __default) (0 : Int))  <  (Znth (0 : Int) (Znth b costs __default) (0 : Int)))) (PreH2 : (n = ((@Zlength Int) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : ((0 : Int) <= b)) (PreH6 : (b  <  30)) (PreH7 : ((0 : Int) <= inv)) (PreH8 : (inv <= 90000000000)) (PreH9 : ((0 : Int) <= x)) (PreH10 : (x  <  1073741824)) (PreH11 : (((@Zlength Int) (current)) = n)) (PreH12 : (((@Zlength (Option Int)) (tmp_cells)) = n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000)))) (PreH15 : (XorChoicePrefix input_values costs b inv x)) ,
  ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out_inv" ) )) # Ptr |-> (out_inv))
  ** ((( &( "out_x" ) )) # Ptr |-> (out_x))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "inv" ) )) # Int64 |-> (inv))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (naive_C_Rules.IntArray.full input n input_values)
  ** (naive_C_Rules.IntArray.full a_p n current)
  ** (naive_C_Rules.IntArray.mixed_full tmp_p n tmp_cells)
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) b 2 ((@sublist (List Int)) ((0 : Int)) (b) (costs)))
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) (Znth b costs __default) (0 : Int))))
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> ((Znth 1 (Znth b costs __default) (0 : Int))))
  ** (naive_C_Rules.Int64Array2.full (( &( "cost" ) ) + ((b + 1) * (sizeof(INT64) * 2))) ((30 - b) - 1) 2 ((@sublist (List Int)) ((b + 1)) (30) (costs)))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)
|--
  “ ((inv + (Znth 1 (Znth b costs __default) (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (inv + (Znth 1 (Znth b costs __default) (0 : Int)))) ”
)

theorem proof_of_solver_safety_wit_20 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_goal.solver_safety_wit_20 := by
  change canonical_solver_safety_wit_20
  unfold canonical_solver_safety_wit_20
  right
  intro input_values input n out_inv out_x a_p tmp_p current tmp_cells costs b inv x __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15
  have h0:=cell_default costs b 0 __default H15.1.1 ⟨H5,H6⟩
  have h1:=cell_default costs b 1 __default H15.1.1 ⟨H5,H6⟩
  have hstep:=choice_step_one input_values costs b inv x ⟨H5,H6⟩ H15 (by rw[h0,h1];exact H1)
  rw[h1] at hstep
  have hbounds:=choice_count_bounds input_values costs (b+1) _ _ (by intro k hk;apply H13;omega) (by omega) hstep
  rw[←H2] at hbounds
  have hnbound:n*n ≤ 90000000000:=by nlinarith only[H3,H4]
  have hp0 : ((inv + (Znth 1 (Znth b costs __default) (0 : Int))) <= 9223372036854775807) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp1 : ((-9223372036854775808) <= (inv + (Znth 1 (Znth b costs __default) (0 : Int)))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨hp0,hp1⟩

private noncomputable def canonical_solver_safety_wit_22 : Prop :=
(
forall (input_values : (List Int)) (input : Int) (n : Int) (out_inv : Int) (out_x : Int) (a_p : Int) (tmp_p : Int) (current : (List Int)) (tmp_cells : (List (Option Int))) (costs : (List (List Int))) (b : Int) (inv : Int) (x : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth 1 (Znth b costs __default) (0 : Int))  <  (Znth (0 : Int) (Znth b costs __default) (0 : Int)))) (PreH2 : (n = ((@Zlength Int) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : ((0 : Int) <= b)) (PreH6 : (b  <  30)) (PreH7 : ((0 : Int) <= inv)) (PreH8 : (inv <= 90000000000)) (PreH9 : ((0 : Int) <= x)) (PreH10 : (x  <  1073741824)) (PreH11 : (((@Zlength Int) (current)) = n)) (PreH12 : (((@Zlength (Option Int)) (tmp_cells)) = n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000)))) (PreH15 : (XorChoicePrefix input_values costs b inv x)) ,
  ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out_inv" ) )) # Ptr |-> (out_inv))
  ** ((( &( "out_x" ) )) # Ptr |-> (out_x))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "inv" ) )) # Int64 |-> ((inv + (Znth 1 (Znth b costs __default) (0 : Int)))))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (naive_C_Rules.IntArray.full input n input_values)
  ** (naive_C_Rules.IntArray.full a_p n current)
  ** (naive_C_Rules.IntArray.mixed_full tmp_p n tmp_cells)
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) b 2 ((@sublist (List Int)) ((0 : Int)) (b) (costs)))
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) (Znth b costs __default) (0 : Int))))
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> ((Znth 1 (Znth b costs __default) (0 : Int))))
  ** (naive_C_Rules.Int64Array2.full (( &( "cost" ) ) + ((b + 1) * (sizeof(INT64) * 2))) ((30 - b) - 1) 2 ((@sublist (List Int)) ((b + 1)) (30) (costs)))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)
|--
  “ ((signed_last_nbits ((1 * (Z.pow (2) (b)))) (32)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (signed_last_nbits ((1 * (Z.pow (2) (b)))) (32))) ” &&
  “ (b <= 31) ” &&
  “ ((0 : Int) <= b) ”
) ∨
(
forall (input_values : (List Int)) (input : Int) (n : Int) (out_inv : Int) (out_x : Int) (a_p : Int) (tmp_p : Int) (current : (List Int)) (tmp_cells : (List (Option Int))) (costs : (List (List Int))) (b : Int) (inv : Int) (x : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth 1 (Znth b costs __default) (0 : Int))  <  (Znth (0 : Int) (Znth b costs __default) (0 : Int)))) (PreH2 : (n = ((@Zlength Int) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : ((0 : Int) <= b)) (PreH6 : (b  <  30)) (PreH7 : ((0 : Int) <= inv)) (PreH8 : (inv <= 90000000000)) (PreH9 : ((0 : Int) <= x)) (PreH10 : (x  <  1073741824)) (PreH11 : (((@Zlength Int) (current)) = n)) (PreH12 : (((@Zlength (Option Int)) (tmp_cells)) = n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000)))) (PreH15 : (XorChoicePrefix input_values costs b inv x)) ,
  ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out_inv" ) )) # Ptr |-> (out_inv))
  ** ((( &( "out_x" ) )) # Ptr |-> (out_x))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "inv" ) )) # Int64 |-> ((inv + (Znth 1 (Znth b costs __default) (0 : Int)))))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (naive_C_Rules.IntArray.full input n input_values)
  ** (naive_C_Rules.IntArray.full a_p n current)
  ** (naive_C_Rules.IntArray.mixed_full tmp_p n tmp_cells)
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) b 2 ((@sublist (List Int)) ((0 : Int)) (b) (costs)))
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) (Znth b costs __default) (0 : Int))))
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> ((Znth 1 (Znth b costs __default) (0 : Int))))
  ** (naive_C_Rules.Int64Array2.full (( &( "cost" ) ) + ((b + 1) * (sizeof(INT64) * 2))) ((30 - b) - 1) 2 ((@sublist (List Int)) ((b + 1)) (30) (costs)))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)
|--
  “ ((signed_last_nbits ((1 * (Z.pow (2) (b)))) (32)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (signed_last_nbits ((1 * (Z.pow (2) (b)))) (32))) ” &&
  “ (b <= 31) ” &&
  “ ((0 : Int) <= b) ”
)

theorem proof_of_solver_safety_wit_22 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_goal.solver_safety_wit_22 := by
  change canonical_solver_safety_wit_22
  unfold canonical_solver_safety_wit_22
  right
  intro input_values input n out_inv out_x a_p tmp_p current tmp_cells costs b inv x __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15
  have he:=signed_Lastnbits_range (1*Z.pow 2 b) 32 (by omega)
  change -2147483648 ≤ signed_last_nbits (1*Z.pow 2 b) 32 ∧ signed_last_nbits (1*Z.pow 2 b) 32 < 2147483648 at he
  have hp0 : ((signed_last_nbits ((1 * (Z.pow (2) (b)))) (32)) <= INT_MAX) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp1 : ((INT_MIN) <= (signed_last_nbits ((1 * (Z.pow (2) (b)))) (32))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp2 : (b <= 31) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp3 : ((0 : Int) <= b) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨hp0,hp1,hp2,hp3⟩

private noncomputable def canonical_solver_safety_wit_24 : Prop :=
(
forall (input_values : (List Int)) (input : Int) (n : Int) (out_inv : Int) (out_x : Int) (a_p : Int) (tmp_p : Int) (current : (List Int)) (tmp_cells : (List (Option Int))) (costs : (List (List Int))) (b : Int) (inv : Int) (x : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth 1 (Znth b costs __default) (0 : Int)) >= (Znth (0 : Int) (Znth b costs __default) (0 : Int)))) (PreH2 : (n = ((@Zlength Int) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : ((0 : Int) <= b)) (PreH6 : (b  <  30)) (PreH7 : ((0 : Int) <= inv)) (PreH8 : (inv <= 90000000000)) (PreH9 : ((0 : Int) <= x)) (PreH10 : (x  <  1073741824)) (PreH11 : (((@Zlength Int) (current)) = n)) (PreH12 : (((@Zlength (Option Int)) (tmp_cells)) = n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000)))) (PreH15 : (XorChoicePrefix input_values costs b inv x)) ,
  ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out_inv" ) )) # Ptr |-> (out_inv))
  ** ((( &( "out_x" ) )) # Ptr |-> (out_x))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "inv" ) )) # Int64 |-> (inv))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (naive_C_Rules.IntArray.full input n input_values)
  ** (naive_C_Rules.IntArray.full a_p n current)
  ** (naive_C_Rules.IntArray.mixed_full tmp_p n tmp_cells)
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) b 2 ((@sublist (List Int)) ((0 : Int)) (b) (costs)))
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) (Znth b costs __default) (0 : Int))))
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> ((Znth 1 (Znth b costs __default) (0 : Int))))
  ** (naive_C_Rules.Int64Array2.full (( &( "cost" ) ) + ((b + 1) * (sizeof(INT64) * 2))) ((30 - b) - 1) 2 ((@sublist (List Int)) ((b + 1)) (30) (costs)))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)
|--
  “ ((inv + (Znth (0 : Int) (Znth b costs __default) (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (inv + (Znth (0 : Int) (Znth b costs __default) (0 : Int)))) ”
) ∨
(
forall (input_values : (List Int)) (input : Int) (n : Int) (out_inv : Int) (out_x : Int) (a_p : Int) (tmp_p : Int) (current : (List Int)) (tmp_cells : (List (Option Int))) (costs : (List (List Int))) (b : Int) (inv : Int) (x : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth 1 (Znth b costs __default) (0 : Int)) >= (Znth (0 : Int) (Znth b costs __default) (0 : Int)))) (PreH2 : (n = ((@Zlength Int) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : ((0 : Int) <= b)) (PreH6 : (b  <  30)) (PreH7 : ((0 : Int) <= inv)) (PreH8 : (inv <= 90000000000)) (PreH9 : ((0 : Int) <= x)) (PreH10 : (x  <  1073741824)) (PreH11 : (((@Zlength Int) (current)) = n)) (PreH12 : (((@Zlength (Option Int)) (tmp_cells)) = n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000)))) (PreH15 : (XorChoicePrefix input_values costs b inv x)) ,
  ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out_inv" ) )) # Ptr |-> (out_inv))
  ** ((( &( "out_x" ) )) # Ptr |-> (out_x))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "inv" ) )) # Int64 |-> (inv))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (naive_C_Rules.IntArray.full input n input_values)
  ** (naive_C_Rules.IntArray.full a_p n current)
  ** (naive_C_Rules.IntArray.mixed_full tmp_p n tmp_cells)
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) b 2 ((@sublist (List Int)) ((0 : Int)) (b) (costs)))
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) (Znth b costs __default) (0 : Int))))
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> ((Znth 1 (Znth b costs __default) (0 : Int))))
  ** (naive_C_Rules.Int64Array2.full (( &( "cost" ) ) + ((b + 1) * (sizeof(INT64) * 2))) ((30 - b) - 1) 2 ((@sublist (List Int)) ((b + 1)) (30) (costs)))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)
|--
  “ ((inv + (Znth (0 : Int) (Znth b costs __default) (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (inv + (Znth (0 : Int) (Znth b costs __default) (0 : Int)))) ”
)

theorem proof_of_solver_safety_wit_24 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_goal.solver_safety_wit_24 := by
  change canonical_solver_safety_wit_24
  unfold canonical_solver_safety_wit_24
  right
  intro input_values input n out_inv out_x a_p tmp_p current tmp_cells costs b inv x __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15
  have h0:=cell_default costs b 0 __default H15.1.1 ⟨H5,H6⟩
  have h1:=cell_default costs b 1 __default H15.1.1 ⟨H5,H6⟩
  have hstep:=choice_step_zero input_values costs b inv x H5 H15 (by rw[h0,h1];exact H1)
  rw[h0] at hstep
  have hbounds:=choice_count_bounds input_values costs (b+1) _ _ (by intro k hk;apply H13;omega) (by omega) hstep
  rw[←H2] at hbounds
  have hnbound:n*n ≤ 90000000000:=by nlinarith only[H3,H4]
  have hp0 : ((inv + (Znth (0 : Int) (Znth b costs __default) (0 : Int))) <= 9223372036854775807) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp1 : ((-9223372036854775808) <= (inv + (Znth (0 : Int) (Znth b costs __default) (0 : Int)))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨hp0,hp1⟩

private noncomputable def canonical_solver_entail_wit_1 : Prop :=
  (
forall (input_values : (List Int)) (input : Int) (n : Int) (out_inv : Int) (out_x : Int) (retval : Int) (cells : (List (Option Int))) (retval_2 : Int) (cells_2 : (List (Option Int))) ,
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (((@Zlength (Option Int)) (cells_2)) = n)) (PreH3 : (retval ≠ (0 : Int))) (PreH4 : (((@Zlength (Option Int)) (cells)) = n)) (PreH5 : (1 <= ((@Zlength Int) (input_values)))) (PreH6 : (((@Zlength Int) (input_values)) <= 300000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (input_values)))) -> (((0 : Int) <= (Znth i input_values (0 : Int))) ∧ ((Znth i input_values (0 : Int)) <= 1000000000)))) (PreH8 : (n = ((@Zlength Int) (input_values)))) ,
  (naive_C_Rules.IntArray.mixed_full retval_2 n cells_2)
  ** (naive_C_Rules.IntArray.mixed_full retval n cells)
  ** (naive_C_Rules.IntArray.full input n input_values)
  ** (naive_C_Rules.Int64Array2.undef_full ( &( "cost" ) ) 30 2)
  ** ((( &( "a" ) )) # Ptr |-> (retval))
  ** ((( &( "tmp" ) )) # Ptr |-> (retval_2))
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)
|--
  EX a_p : Int, EX tmp_p : Int, EX a_cells : (List (Option Int)), EX tmp_cells : (List (Option Int)),
  “ (n = ((@Zlength Int) (input_values))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (((@Zlength (Option Int)) (a_cells)) = n) ” &&
  “ (((@Zlength (Option Int)) (tmp_cells)) = n) ” &&
  “ (InputCopyPrefix input_values a_cells (0 : Int)) ”
  &&  (naive_C_Rules.IntArray.full input n input_values)
  ** (naive_C_Rules.IntArray.mixed_full a_p n a_cells)
  ** (naive_C_Rules.IntArray.mixed_full tmp_p n tmp_cells)
  ** (naive_C_Rules.Int64Array2.undef_full ( &( "cost" ) ) 30 2)
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)
) ∨
(
forall (input_values : (List Int)) (n : Int) (retval : Int) (cells : (List (Option Int))) (retval_2 : Int) (cells_2 : (List (Option Int))) ,
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (((@Zlength (Option Int)) (cells_2)) = n)) (PreH3 : (retval ≠ (0 : Int))) (PreH4 : (((@Zlength (Option Int)) (cells)) = n)) (PreH5 : (1 <= ((@Zlength Int) (input_values)))) (PreH6 : (((@Zlength Int) (input_values)) <= 300000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (input_values)))) -> (((0 : Int) <= (Znth i input_values (0 : Int))) ∧ ((Znth i input_values (0 : Int)) <= 1000000000)))) (PreH8 : (n = ((@Zlength Int) (input_values)))) ,
  TT && emp 
|--
  “ (InputCopyPrefix input_values cells (0 : Int)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength (Option Int)) (cells_2)))) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_goal.solver_entail_wit_1 := by
  change canonical_solver_entail_wit_1
  unfold canonical_solver_entail_wit_1
  right
  intro input_values n retval cells retval_2 cells_2 H1 H2 H3 H4 H5 H6 H7 H8
  have hi:=input_copy_init input_values cells_2
  have hsp:
    TT && emp
    |-- emp := by
    exact fun _ h=>h.2
  have hp0 : (InputCopyPrefix input_values cells_2 (0 : Int)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp1 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  ((@Zlength (Option Int)) (cells_2)))) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000))) := by
    intro k hk;apply H7;omega
  intro heap hh
  exact ⟨hp0,hp1,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_2 : Prop :=
(
forall (input_values : (List Int)) (input : Int) (n : Int) (out_inv : Int) (out_x : Int) (a_p : Int) (tmp_p : Int) (a_cells : (List (Option Int))) (tmp_cells : (List (Option Int))) (i : Int) ,
forall (PreH1 : (i  <  n)) (PreH2 : (n = ((@Zlength Int) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength (Option Int)) (a_cells)) = n)) (PreH9 : (((@Zlength (Option Int)) (tmp_cells)) = n)) (PreH10 : (InputCopyPrefix input_values a_cells i)) ,
  (naive_C_Rules.IntArray.mixed_full a_p n ((@replace_Znth (Option Int)) (i) (((@Option.some Int) ((Znth i input_values (0 : Int))))) (a_cells)))
  ** (naive_C_Rules.IntArray.full input n input_values)
  ** (naive_C_Rules.IntArray.mixed_full tmp_p n tmp_cells)
  ** (naive_C_Rules.Int64Array2.undef_full ( &( "cost" ) ) 30 2)
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)
|--
  EX a_p_2 : Int, EX tmp_p_2 : Int, EX a_cells_2 : (List (Option Int)), EX tmp_cells_2 : (List (Option Int)),
  “ (n = ((@Zlength Int) (input_values))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (((@Zlength (Option Int)) (a_cells_2)) = n) ” &&
  “ (((@Zlength (Option Int)) (tmp_cells_2)) = n) ” &&
  “ (InputCopyPrefix input_values a_cells_2 (i + 1)) ”
  &&  (naive_C_Rules.IntArray.full input n input_values)
  ** (naive_C_Rules.IntArray.mixed_full a_p_2 n a_cells_2)
  ** (naive_C_Rules.IntArray.mixed_full tmp_p_2 n tmp_cells_2)
  ** (naive_C_Rules.Int64Array2.undef_full ( &( "cost" ) ) 30 2)
  ** ((( &( "a" ) )) # Ptr |-> (a_p_2))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p_2))
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)
) ∨
(
forall (input_values : (List Int)) (n : Int) (a_cells : (List (Option Int))) (tmp_cells : (List (Option Int))) (i : Int) ,
forall (PreH1 : (i  <  n)) (PreH2 : (n = ((@Zlength Int) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength (Option Int)) (a_cells)) = n)) (PreH9 : (((@Zlength (Option Int)) (tmp_cells)) = n)) (PreH10 : (InputCopyPrefix input_values a_cells i)) ,
  TT && emp 
|--
  “ (InputCopyPrefix input_values ((@replace_Znth (Option Int)) (i) (((@Option.some Int) ((Znth i input_values (0 : Int))))) (a_cells)) (i + 1)) ” &&
  “ (((@Zlength (Option Int)) (((@replace_Znth (Option Int)) (i) (((@Option.some Int) ((Znth i input_values (0 : Int))))) (a_cells)))) = n) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_goal.solver_entail_wit_2 := by
  change canonical_solver_entail_wit_2
  unfold canonical_solver_entail_wit_2
  right
  intro input_values n a_cells tmp_cells i H1 H2 H3 H4 H5 H6 H7 H8 H9 H10
  have hi:=input_copy_step input_values a_cells i (by omega) (by omega) H10
  have hsp:
    TT && emp
    |-- emp := by
    exact fun _ h=>h.2
  have hp0 : (InputCopyPrefix input_values ((@replace_Znth (Option Int)) (i) (((@Option.some Int) ((Znth i input_values (0 : Int))))) (a_cells)) (i + 1)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp1 : (((@Zlength (Option Int)) (((@replace_Znth (Option Int)) (i) (((@Option.some Int) ((Znth i input_values (0 : Int))))) (a_cells)))) = n) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨hp0,hp1,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_3 : Prop :=
(
forall (input_values : (List Int)) (input : Int) (n : Int) (out_inv : Int) (out_x : Int) (a_p : Int) (tmp_p : Int) (a_cells : (List (Option Int))) (tmp_cells : (List (Option Int))) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength (Option Int)) (a_cells)) = n)) (PreH9 : (((@Zlength (Option Int)) (tmp_cells)) = n)) (PreH10 : (InputCopyPrefix input_values a_cells i)) ,
  (naive_C_Rules.IntArray.full input n input_values)
  ** (naive_C_Rules.IntArray.mixed_full a_p n a_cells)
  ** (naive_C_Rules.IntArray.mixed_full tmp_p n tmp_cells)
  ** (naive_C_Rules.Int64Array2.undef_full ( &( "cost" ) ) 30 2)
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)
|--
  EX a_p_2 : Int, EX tmp_p_2 : Int, EX tmp_cells_2 : (List (Option Int)), EX cost_cells : (List (List (Option Int))), EX zero_rows : (List (List Int)),
  “ (n = ((@Zlength Int) (input_values))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 30) ” &&
  “ (((@Zlength (Option Int)) (tmp_cells_2)) = n) ” &&
  “ (((@Zlength (List Int)) (zero_rows)) = (0 : Int)) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row  <  (0 : Int))) -> (((((@Zlength Int) ((Znth row zero_rows __default))) = 2) ∧ ((Znth (0 : Int) (Znth row zero_rows __default) (0 : Int)) = (0 : Int))) ∧ ((Znth 1 (Znth row zero_rows __default) (0 : Int)) = (0 : Int)))) ” &&
  “ (ZeroCostPrefix cost_cells (0 : Int)) ”
  &&  (naive_C_Rules.IntArray.full input n input_values)
  ** (naive_C_Rules.IntArray.full a_p_2 n input_values)
  ** (naive_C_Rules.IntArray.mixed_full tmp_p_2 n tmp_cells_2)
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) (0 : Int) 2 zero_rows)
  ** (naive_C_Rules.Int64Array2.undef_full (( &( "cost" ) ) + ((0 : Int) * (sizeof(INT64) * 2))) (30 - (0 : Int)) 2)
  ** ((( &( "a" ) )) # Ptr |-> (a_p_2))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p_2))
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)
) ∨
(
forall (input_values : (List Int)) (n : Int) (a_p : Int) (a_cells : (List (Option Int))) (tmp_cells : (List (Option Int))) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength (Option Int)) (a_cells)) = n)) (PreH9 : (((@Zlength (Option Int)) (tmp_cells)) = n)) (PreH10 : (InputCopyPrefix input_values a_cells i)) ,
  (naive_C_Rules.IntArray.mixed_full a_p n a_cells)
  ** (naive_C_Rules.Int64Array2.undef_full ( &( "cost" ) ) 30 2)
|--
  EX cost_cells : (List (List (Option Int))), EX zero_rows : (List (List Int)),
  “ (n = ((@Zlength Int) (input_values))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 30) ” &&
  “ (((@Zlength (Option Int)) (tmp_cells)) = n) ” &&
  “ (((@Zlength (List Int)) (zero_rows)) = (0 : Int)) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row  <  (0 : Int))) -> (((((@Zlength Int) ((Znth row zero_rows __default))) = 2) ∧ ((Znth (0 : Int) (Znth row zero_rows __default) (0 : Int)) = (0 : Int))) ∧ ((Znth 1 (Znth row zero_rows __default) (0 : Int)) = (0 : Int)))) ” &&
  “ (ZeroCostPrefix cost_cells (0 : Int)) ”
  &&  (naive_C_Rules.IntArray.full a_p n input_values)
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) (0 : Int) 2 zero_rows)
  ** (naive_C_Rules.Int64Array2.undef_full (( &( "cost" ) ) + ((0 : Int) * (sizeof(INT64) * 2))) (30 - (0 : Int)) 2)
)

theorem proof_of_solver_entail_wit_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_goal.solver_entail_wit_3 := by
  change canonical_solver_entail_wit_3
  unfold canonical_solver_entail_wit_3
  right
  intro input_values n a_p a_cells tmp_cells i __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10
  have he:i=Zlength input_values:=by omega
  have ha:=input_copy_complete input_values a_cells (by omega) (he ▸ H10)
  have hz:ZeroCostPrefix (List.replicate 30 [none,none]) 0:=by
    apply zero_cost_init
    · rfl
    · intro row hr
      rw[Znth_repeat_lt [] 30 row [none,none] (by omega)]
      rfl
  have hsp:
    (naive_C_Rules.IntArray.mixed_full a_p n a_cells)
  ** (naive_C_Rules.Int64Array2.undef_full ( &( "cost" ) ) 30 2)
    |-- (naive_C_Rules.IntArray.full a_p n input_values)
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) (0 : Int) 2 ([]))
  ** (naive_C_Rules.Int64Array2.undef_full (( &( "cost" ) ) + ((0 : Int) * (sizeof(INT64) * 2))) (30 - (0 : Int)) 2) := by
    rw[ha]
    sep_apply (naive_C_Rules.IntArray.mixed_full_to_full a_p n input_values)
    rw[cost_full_zero_eq]
    simp only[Int.zero_mul,Int.add_zero,Int.sub_zero]
    cancel
  have hp0 : (n = ((@Zlength Int) (input_values))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp1 : (1 <= n) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp2 : (n <= 300000) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp3 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp4 : ((0 : Int) <= (0 : Int)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp5 : ((0 : Int) <= 30) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp6 : (((@Zlength (Option Int)) (tmp_cells)) = n) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp7 : (((@Zlength (List Int)) (([]))) = (0 : Int)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp8 : forall (row : Int), ((((0 : Int) <= row) ∧ (row  <  (0 : Int))) -> (((((@Zlength Int) ((Znth row ([]) __default))) = 2) ∧ ((Znth (0 : Int) (Znth row ([]) __default) (0 : Int)) = (0 : Int))) ∧ ((Znth 1 (Znth row ([]) __default) (0 : Int)) = (0 : Int)))) := by
    intro row hr;omega
  have hp9 : (ZeroCostPrefix ((List.replicate 30 [none,none])) (0 : Int)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨(List.replicate 30 [none,none]),[],hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_4 : Prop :=
(
forall (input_values : (List Int)) (input : Int) (n : Int) (out_inv : Int) (out_x : Int) (a_p : Int) (tmp_p : Int) (tmp_cells : (List (Option Int))) (cost_cells : (List (List (Option Int)))) (zero_rows : (List (List Int))) (b : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (b  <  30)) (PreH2 : (n = ((@Zlength Int) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000)))) (PreH6 : ((0 : Int) <= b)) (PreH7 : (b <= 30)) (PreH8 : (((@Zlength (Option Int)) (tmp_cells)) = n)) (PreH9 : (((@Zlength (List Int)) (zero_rows)) = b)) (PreH10 : forall (row : Int), ((((0 : Int) <= row) ∧ (row  <  b)) -> (((((@Zlength Int) ((Znth row zero_rows __default))) = 2) ∧ ((Znth (0 : Int) (Znth row zero_rows __default) (0 : Int)) = (0 : Int))) ∧ ((Znth 1 (Znth row zero_rows __default) (0 : Int)) = (0 : Int))))) (PreH11 : (ZeroCostPrefix cost_cells b)) ,
  (naive_C_Rules.IntArray.full input n input_values)
  ** (naive_C_Rules.IntArray.full a_p n input_values)
  ** (naive_C_Rules.IntArray.mixed_full tmp_p n tmp_cells)
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) b 2 zero_rows)
  ** (naive_C_Rules.Int64Array2.undef_full (( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) (30 - b) 2)
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)
|--
  EX a_p_2 : Int, EX tmp_p_2 : Int, EX tmp_cells_2 : (List (Option Int)), EX cost_cells_2 : (List (List (Option Int))), EX zero_rows_2 : (List (List Int)),
  “ (n = ((@Zlength Int) (input_values))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b  <  30) ” &&
  “ (((@Zlength (Option Int)) (tmp_cells_2)) = n) ” &&
  “ (((@Zlength (List Int)) (zero_rows_2)) = b) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row  <  b)) -> (((((@Zlength Int) ((Znth row zero_rows_2 __default))) = 2) ∧ ((Znth (0 : Int) (Znth row zero_rows_2 __default) (0 : Int)) = (0 : Int))) ∧ ((Znth 1 (Znth row zero_rows_2 __default) (0 : Int)) = (0 : Int)))) ” &&
  “ (ZeroCostPrefix cost_cells_2 b) ”
  &&  (naive_C_Rules.IntArray.full input n input_values)
  ** (naive_C_Rules.IntArray.full a_p_2 n input_values)
  ** (naive_C_Rules.IntArray.mixed_full tmp_p_2 n tmp_cells_2)
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) b 2 zero_rows_2)
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |->_)
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |->_)
  ** (naive_C_Rules.Int64Array2.undef_full (( &( "cost" ) ) + ((b + 1) * (sizeof(INT64) * 2))) ((30 - b) - 1) 2)
  ** ((( &( "a" ) )) # Ptr |-> (a_p_2))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p_2))
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)
) ∨
(
forall (input_values : (List Int)) (n : Int) (tmp_cells : (List (Option Int))) (cost_cells : (List (List (Option Int)))) (zero_rows : (List (List Int))) (b : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (b  <  30)) (PreH2 : (n = ((@Zlength Int) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000)))) (PreH6 : ((0 : Int) <= b)) (PreH7 : (b <= 30)) (PreH8 : (((@Zlength (Option Int)) (tmp_cells)) = n)) (PreH9 : (((@Zlength (List Int)) (zero_rows)) = b)) (PreH10 : forall (row : Int), ((((0 : Int) <= row) ∧ (row  <  b)) -> (((((@Zlength Int) ((Znth row zero_rows __default))) = 2) ∧ ((Znth (0 : Int) (Znth row zero_rows __default) (0 : Int)) = (0 : Int))) ∧ ((Znth 1 (Znth row zero_rows __default) (0 : Int)) = (0 : Int))))) (PreH11 : (ZeroCostPrefix cost_cells b)) ,
  (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) b 2 zero_rows)
  ** (naive_C_Rules.Int64Array2.undef_full (( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) (30 - b) 2)
|--
  EX cost_cells_2 : (List (List (Option Int))), EX zero_rows_2 : (List (List Int)), EX x : Int, EX x_2 : Int,
  “ (n = ((@Zlength Int) (input_values))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b  <  30) ” &&
  “ (((@Zlength (Option Int)) (tmp_cells)) = n) ” &&
  “ (((@Zlength (List Int)) (zero_rows_2)) = b) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row  <  b)) -> (((((@Zlength Int) ((Znth row zero_rows_2 __default))) = 2) ∧ ((Znth (0 : Int) (Znth row zero_rows_2 __default) (0 : Int)) = (0 : Int))) ∧ ((Znth 1 (Znth row zero_rows_2 __default) (0 : Int)) = (0 : Int)))) ” &&
  “ (ZeroCostPrefix cost_cells_2 b) ”
  &&  ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> (x_2))
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> (x))
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) b 2 zero_rows_2)
  ** (naive_C_Rules.Int64Array2.undef_full (( &( "cost" ) ) + ((b + 1) * (sizeof(INT64) * 2))) ((30 - b) - 1) 2)
)

theorem proof_of_solver_entail_wit_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_goal.solver_entail_wit_4 := by
  change canonical_solver_entail_wit_4
  unfold canonical_solver_entail_wit_4
  left
  intro input_values input n out_inv out_x a_p tmp_p tmp_cells cost_cells zero_rows b __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11
  have hsp:
    (naive_C_Rules.IntArray.full input n input_values)
  ** (naive_C_Rules.IntArray.full a_p n input_values)
  ** (naive_C_Rules.IntArray.mixed_full tmp_p n tmp_cells)
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) b 2 zero_rows)
  ** (naive_C_Rules.Int64Array2.undef_full (( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) (30 - b) 2)
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)
    |-- (naive_C_Rules.IntArray.full input n input_values)
  ** (naive_C_Rules.IntArray.full (a_p) n input_values)
  ** (naive_C_Rules.IntArray.mixed_full (tmp_p) n (tmp_cells))
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) b 2 (zero_rows))
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |->_)
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |->_)
  ** (naive_C_Rules.Int64Array2.undef_full (( &( "cost" ) ) + ((b + 1) * (sizeof(INT64) * 2))) ((30 - b) - 1) 2)
  ** ((( &( "a" ) )) # Ptr |-> ((a_p)))
  ** ((( &( "tmp" ) )) # Ptr |-> ((tmp_p)))
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_) := by
    have hhead:=cost_undef_head (( &( "cost" ) )+b*16) (30-b) (by omega)
    change naive_C_Rules.Int64Array2.undef_full (( &( "cost" ) )+b*(sizeof(INT64)*2)) (30-b) 2 |-- _ at hhead
    sep_apply hhead
    have he:( &( "cost" ) )+b*16+16=( &( "cost" ) )+(b+1)*16:=by omega
    simp only[Int.zero_mul,Int.add_zero,Int.one_mul,he]
    cancel
    change _ |-- naive_C_Rules.Int64Array2.undef_full (( &( "cost" ) )+(b+1)*16) (30-b-1) 2
    cancel
  have hp0 : (n = ((@Zlength Int) (input_values))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp1 : (1 <= n) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp2 : (n <= 300000) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp3 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp4 : ((0 : Int) <= b) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp5 : (b  <  30) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp6 : (((@Zlength (Option Int)) ((tmp_cells))) = n) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp7 : (((@Zlength (List Int)) ((zero_rows))) = b) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp8 : forall (row : Int), ((((0 : Int) <= row) ∧ (row  <  b)) -> (((((@Zlength Int) ((Znth row (zero_rows) __default))) = 2) ∧ ((Znth (0 : Int) (Znth row (zero_rows) __default) (0 : Int)) = (0 : Int))) ∧ ((Znth 1 (Znth row (zero_rows) __default) (0 : Int)) = (0 : Int)))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp9 : (ZeroCostPrefix (cost_cells) b) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨a_p,tmp_p,tmp_cells,cost_cells,zero_rows,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_5 : Prop :=
(
forall (input_values : (List Int)) (input : Int) (n : Int) (out_inv : Int) (out_x : Int) (a_p : Int) (tmp_p : Int) (tmp_cells : (List (Option Int))) (cost_cells : (List (List (Option Int)))) (zero_rows : (List (List Int))) (b : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (n = ((@Zlength Int) (input_values)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000)))) (PreH5 : ((0 : Int) <= b)) (PreH6 : (b  <  30)) (PreH7 : (((@Zlength (Option Int)) (tmp_cells)) = n)) (PreH8 : (((@Zlength (List Int)) (zero_rows)) = b)) (PreH9 : forall (row : Int), ((((0 : Int) <= row) ∧ (row  <  b)) -> (((((@Zlength Int) ((Znth row zero_rows __default))) = 2) ∧ ((Znth (0 : Int) (Znth row zero_rows __default) (0 : Int)) = (0 : Int))) ∧ ((Znth 1 (Znth row zero_rows __default) (0 : Int)) = (0 : Int))))) (PreH10 : (ZeroCostPrefix cost_cells b)) ,
  (naive_C_Rules.IntArray.full input n input_values)
  ** (naive_C_Rules.IntArray.full a_p n input_values)
  ** (naive_C_Rules.IntArray.mixed_full tmp_p n tmp_cells)
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) b 2 zero_rows)
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((0 : Int)))
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> ((0 : Int)))
  ** (naive_C_Rules.Int64Array2.undef_full (( &( "cost" ) ) + ((b + 1) * (sizeof(INT64) * 2))) ((30 - b) - 1) 2)
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)
|--
  EX a_p_2 : Int, EX tmp_p_2 : Int, EX tmp_cells_2 : (List (Option Int)), EX cost_cells_2 : (List (List (Option Int))), EX zero_rows_2 : (List (List Int)),
  “ (n = ((@Zlength Int) (input_values))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (b + 1)) ” &&
  “ ((b + 1) <= 30) ” &&
  “ (((@Zlength (Option Int)) (tmp_cells_2)) = n) ” &&
  “ (((@Zlength (List Int)) (zero_rows_2)) = (b + 1)) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row  <  (b + 1))) -> (((((@Zlength Int) ((Znth row zero_rows_2 __default))) = 2) ∧ ((Znth (0 : Int) (Znth row zero_rows_2 __default) (0 : Int)) = (0 : Int))) ∧ ((Znth 1 (Znth row zero_rows_2 __default) (0 : Int)) = (0 : Int)))) ” &&
  “ (ZeroCostPrefix cost_cells_2 (b + 1)) ”
  &&  (naive_C_Rules.IntArray.full input n input_values)
  ** (naive_C_Rules.IntArray.full a_p_2 n input_values)
  ** (naive_C_Rules.IntArray.mixed_full tmp_p_2 n tmp_cells_2)
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) (b + 1) 2 zero_rows_2)
  ** (naive_C_Rules.Int64Array2.undef_full (( &( "cost" ) ) + ((b + 1) * (sizeof(INT64) * 2))) (30 - (b + 1)) 2)
  ** ((( &( "a" ) )) # Ptr |-> (a_p_2))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p_2))
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)
) ∨
(
forall (input_values : (List Int)) (n : Int) (tmp_cells : (List (Option Int))) (cost_cells : (List (List (Option Int)))) (zero_rows : (List (List Int))) (b : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((0 : Int) <= 9223372036854775807)) (PreH2 : ((0 : Int) >= (-9223372036854775808))) (PreH3 : (n = ((@Zlength Int) (input_values)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= b)) (PreH8 : (b  <  30)) (PreH9 : (((@Zlength (Option Int)) (tmp_cells)) = n)) (PreH10 : (((@Zlength (List Int)) (zero_rows)) = b)) (PreH11 : forall (row : Int), ((((0 : Int) <= row) ∧ (row  <  b)) -> (((((@Zlength Int) ((Znth row zero_rows __default))) = 2) ∧ ((Znth (0 : Int) (Znth row zero_rows __default) (0 : Int)) = (0 : Int))) ∧ ((Znth 1 (Znth row zero_rows __default) (0 : Int)) = (0 : Int))))) (PreH12 : (ZeroCostPrefix cost_cells b)) ,
  (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) b 2 zero_rows)
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((0 : Int)))
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> ((0 : Int)))
  ** (naive_C_Rules.Int64Array2.undef_full (( &( "cost" ) ) + ((b + 1) * (sizeof(INT64) * 2))) ((30 - b) - 1) 2)
|--
  EX cost_cells_2 : (List (List (Option Int))), EX zero_rows_2 : (List (List Int)),
  “ (n = ((@Zlength Int) (input_values))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (b + 1)) ” &&
  “ ((b + 1) <= 30) ” &&
  “ (((@Zlength (Option Int)) (tmp_cells)) = n) ” &&
  “ (((@Zlength (List Int)) (zero_rows_2)) = (b + 1)) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row  <  (b + 1))) -> (((((@Zlength Int) ((Znth row zero_rows_2 __default))) = 2) ∧ ((Znth (0 : Int) (Znth row zero_rows_2 __default) (0 : Int)) = (0 : Int))) ∧ ((Znth 1 (Znth row zero_rows_2 __default) (0 : Int)) = (0 : Int)))) ” &&
  “ (ZeroCostPrefix cost_cells_2 (b + 1)) ”
  &&  (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) (b + 1) 2 zero_rows_2)
  ** (naive_C_Rules.Int64Array2.undef_full (( &( "cost" ) ) + ((b + 1) * (sizeof(INT64) * 2))) (30 - (b + 1)) 2)
)

theorem proof_of_solver_entail_wit_5 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_goal.solver_entail_wit_5 := by
  change canonical_solver_entail_wit_5
  unfold canonical_solver_entail_wit_5
  right
  intro input_values n tmp_cells cost_cells zero_rows b __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12
  have hz:=zero_cost_step cost_cells b ⟨H7,H8⟩ H12
  have hsp:
    (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) b 2 zero_rows)
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((0 : Int)))
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> ((0 : Int)))
  ** (naive_C_Rules.Int64Array2.undef_full (( &( "cost" ) ) + ((b + 1) * (sizeof(INT64) * 2))) ((30 - b) - 1) 2)
    |-- (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) (b + 1) 2 ((zero_rows++[[0,0]])))
  ** (naive_C_Rules.Int64Array2.undef_full (( &( "cost" ) ) + ((b + 1) * (sizeof(INT64) * 2))) (30 - (b + 1)) 2) := by
    have he:30-(b+1)=30-b-1:=by omega
    simp only[Int.zero_mul,Int.add_zero,Int.one_mul,he]
    sep_apply (row_two_merge (( &( "cost" ) )+b*16) [0,0] rfl)
    sep_apply (cost_full_snoc ( &( "cost" ) ) b zero_rows [0,0] H10)
    cancel
  have hp0 : (n = ((@Zlength Int) (input_values))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp1 : (1 <= n) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp2 : (n <= 300000) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp3 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp4 : ((0 : Int) <= (b + 1)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp5 : ((b + 1) <= 30) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp6 : (((@Zlength (Option Int)) (tmp_cells)) = n) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp7 : (((@Zlength (List Int)) (((zero_rows++[[0,0]])))) = (b + 1)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp8 : forall (row : Int), ((((0 : Int) <= row) ∧ (row  <  (b + 1))) -> (((((@Zlength Int) ((Znth row ((zero_rows++[[0,0]])) __default))) = 2) ∧ ((Znth (0 : Int) (Znth row ((zero_rows++[[0,0]])) __default) (0 : Int)) = (0 : Int))) ∧ ((Znth 1 (Znth row ((zero_rows++[[0,0]])) __default) (0 : Int)) = (0 : Int)))) := by
    intro row hr
    by_cases he:row < b
    · rw[nth_app_left zero_rows [[0,0]] row __default (by omega)]
      exact H11 row ⟨hr.1,he⟩
    · have he':row=Zlength zero_rows:=by omega
      rw[he',nth_snoc]
      exact ⟨⟨rfl,rfl⟩,rfl⟩
  have hp9 : (ZeroCostPrefix ((replace_Znth b [some 0,some 0] cost_cells)) (b + 1)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨(replace_Znth b [some 0,some 0] cost_cells),(zero_rows++[[0,0]]),hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_6 : Prop :=
(
forall (input_values : (List Int)) (input : Int) (n : Int) (out_inv : Int) (out_x : Int) (a_p : Int) (tmp_p : Int) (tmp_cells : (List (Option Int))) (cost_cells : (List (List (Option Int)))) (zero_rows : (List (List Int))) (b : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (b >= 30)) (PreH2 : (n = ((@Zlength Int) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000)))) (PreH6 : ((0 : Int) <= b)) (PreH7 : (b <= 30)) (PreH8 : (((@Zlength (Option Int)) (tmp_cells)) = n)) (PreH9 : (((@Zlength (List Int)) (zero_rows)) = b)) (PreH10 : forall (row : Int), ((((0 : Int) <= row) ∧ (row  <  b)) -> (((((@Zlength Int) ((Znth row zero_rows __default))) = 2) ∧ ((Znth (0 : Int) (Znth row zero_rows __default) (0 : Int)) = (0 : Int))) ∧ ((Znth 1 (Znth row zero_rows __default) (0 : Int)) = (0 : Int))))) (PreH11 : (ZeroCostPrefix cost_cells b)) ,
  (naive_C_Rules.IntArray.full input n input_values)
  ** (naive_C_Rules.IntArray.full a_p n input_values)
  ** (naive_C_Rules.IntArray.mixed_full tmp_p n tmp_cells)
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) b 2 zero_rows)
  ** (naive_C_Rules.Int64Array2.undef_full (( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) (30 - b) 2)
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)
|--
  EX a_p_2 : Int, EX tmp_p_2 : Int, EX tmp_cells_2 : (List (Option Int)), EX zero_costs : (List (List Int)),
  “ (n = ((@Zlength Int) (input_values))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (((@Zlength (Option Int)) (tmp_cells_2)) = ((@Zlength Int) (input_values))) ” &&
  “ (((@Zlength (List Int)) (zero_costs)) = 30) ” &&
  “ forall (b_2 : Int), ((((0 : Int) <= b_2) ∧ (b_2  <  30)) -> (((((@Zlength Int) ((Znth b_2 zero_costs __default))) = 2) ∧ ((Znth (0 : Int) (Znth b_2 zero_costs __default) (0 : Int)) = (0 : Int))) ∧ ((Znth 1 (Znth b_2 zero_costs __default) (0 : Int)) = (0 : Int)))) ” &&
  “ (CostBound zero_costs (0 : Int)) ” &&
  “ (((30 * n) * n) <= 9223372036854775807) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  ((@Zlength Int) (input_values)))) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000))) ”
  &&  (naive_C_Rules.IntArray.full input n input_values)
  ** (naive_C_Rules.IntArray.full a_p_2 ((@Zlength Int) (input_values)) input_values)
  ** (naive_C_Rules.IntArray.mixed_full tmp_p_2 ((@Zlength Int) (input_values)) tmp_cells_2)
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) 30 2 zero_costs)
  ** ((( &( "a" ) )) # Ptr |-> (a_p_2))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p_2))
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)
) ∨
(
forall (input_values : (List Int)) (n : Int) (a_p : Int) (tmp_p : Int) (tmp_cells : (List (Option Int))) (cost_cells : (List (List (Option Int)))) (zero_rows : (List (List Int))) (b : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (b >= 30)) (PreH2 : (n = ((@Zlength Int) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000)))) (PreH6 : ((0 : Int) <= b)) (PreH7 : (b <= 30)) (PreH8 : (((@Zlength (Option Int)) (tmp_cells)) = n)) (PreH9 : (((@Zlength (List Int)) (zero_rows)) = b)) (PreH10 : forall (row : Int), ((((0 : Int) <= row) ∧ (row  <  b)) -> (((((@Zlength Int) ((Znth row zero_rows __default))) = 2) ∧ ((Znth (0 : Int) (Znth row zero_rows __default) (0 : Int)) = (0 : Int))) ∧ ((Znth 1 (Znth row zero_rows __default) (0 : Int)) = (0 : Int))))) (PreH11 : (ZeroCostPrefix cost_cells b)) ,
  (naive_C_Rules.IntArray.full a_p n input_values)
  ** (naive_C_Rules.IntArray.mixed_full tmp_p n tmp_cells)
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) b 2 zero_rows)
  ** (naive_C_Rules.Int64Array2.undef_full (( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) (30 - b) 2)
|--
  EX tmp_cells_2 : (List (Option Int)), EX zero_costs : (List (List Int)),
  “ (n = ((@Zlength Int) (input_values))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (((@Zlength (Option Int)) (tmp_cells_2)) = ((@Zlength Int) (input_values))) ” &&
  “ (((@Zlength (List Int)) (zero_costs)) = 30) ” &&
  “ forall (b_2 : Int), ((((0 : Int) <= b_2) ∧ (b_2  <  30)) -> (((((@Zlength Int) ((Znth b_2 zero_costs __default))) = 2) ∧ ((Znth (0 : Int) (Znth b_2 zero_costs __default) (0 : Int)) = (0 : Int))) ∧ ((Znth 1 (Znth b_2 zero_costs __default) (0 : Int)) = (0 : Int)))) ” &&
  “ (CostBound zero_costs (0 : Int)) ” &&
  “ (((30 * n) * n) <= 9223372036854775807) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  ((@Zlength Int) (input_values)))) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000))) ”
  &&  (naive_C_Rules.IntArray.full a_p ((@Zlength Int) (input_values)) input_values)
  ** (naive_C_Rules.IntArray.mixed_full tmp_p ((@Zlength Int) (input_values)) tmp_cells_2)
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) 30 2 zero_costs)
)

theorem proof_of_solver_entail_wit_6 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_goal.solver_entail_wit_6 := by
  change canonical_solver_entail_wit_6
  unfold canonical_solver_entail_wit_6
  right
  intro input_values n a_p tmp_p tmp_cells cost_cells zero_rows b __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11
  have he:b=30:=by omega
  have hlen:Zlength zero_rows=30:=by omega
  have hz:CostBound zero_rows 0:=by
    refine ⟨by omega,hlen,?_⟩
    intro bit choice hb hc
    rw[cell_default zero_rows bit choice __default hlen hb]
    have hrow:=H10 bit (by omega)
    have heq:choice=0 ∨ choice=1:=by omega
    rcases heq with rfl|rfl <;> constructor <;> omega
  have hbudget:30*n*n ≤ 9223372036854775807:=by nlinarith only[H3,H4]
  have hsp:
    (naive_C_Rules.IntArray.full a_p n input_values)
  ** (naive_C_Rules.IntArray.mixed_full tmp_p n tmp_cells)
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) b 2 zero_rows)
  ** (naive_C_Rules.Int64Array2.undef_full (( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) (30 - b) 2)
    |-- (naive_C_Rules.IntArray.full a_p ((@Zlength Int) (input_values)) input_values)
  ** (naive_C_Rules.IntArray.mixed_full tmp_p ((@Zlength Int) (input_values)) (tmp_cells))
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) 30 2 (zero_rows)) := by
    rw[he,H2,Int.sub_self]
    sep_apply (cost_undef_empty (( &( "cost" ) )+30*16))
    cancel
  have hp0 : (n = ((@Zlength Int) (input_values))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp1 : (1 <= n) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp2 : (n <= 300000) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp3 : (((@Zlength (Option Int)) ((tmp_cells))) = ((@Zlength Int) (input_values))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp4 : (((@Zlength (List Int)) ((zero_rows))) = 30) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp5 : forall (b_2 : Int), ((((0 : Int) <= b_2) ∧ (b_2  <  30)) -> (((((@Zlength Int) ((Znth b_2 (zero_rows) __default))) = 2) ∧ ((Znth (0 : Int) (Znth b_2 (zero_rows) __default) (0 : Int)) = (0 : Int))) ∧ ((Znth 1 (Znth b_2 (zero_rows) __default) (0 : Int)) = (0 : Int)))) := by
    intro bit hb;apply H10;omega
  have hp6 : (CostBound (zero_rows) (0 : Int)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp7 : (((30 * n) * n) <= 9223372036854775807) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  ((@Zlength Int) (input_values)))) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000))) := by
    intro k hk;apply H5;omega
  intro heap hh
  exact ⟨tmp_cells,zero_rows,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_7 : Prop :=
  (
forall (input_values : (List Int)) (input : Int) (n : Int) (out_inv : Int) (out_x : Int) (a_p : Int) (tmp_p : Int) (scratch : (List (Option Int))) (cost_before : (List (List Int))) (after : (List Int)) (scratch_after : (List (Option Int))) (cost_after : (List (List Int))) ,
forall (__default : (List Int)),
forall (PreH1 : (SolveEffect input_values after cost_before cost_after (0 : Int) n 29)) (PreH2 : (CostBound cost_after ((0 : Int) + (((29 + 1) * (n - (0 : Int))) * (n - (0 : Int)))))) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (input_values)))) -> (((0 : Int) <= (Znth i after (0 : Int))) ∧ ((Znth i after (0 : Int)) <= 1000000000)))) (PreH4 : (n = ((@Zlength Int) (input_values)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (((@Zlength (Option Int)) (scratch)) = ((@Zlength Int) (input_values)))) (PreH8 : (((@Zlength (List Int)) (cost_before)) = 30)) (PreH9 : forall (b : Int), ((((0 : Int) <= b) ∧ (b < 30)) -> (((((@Zlength Int) ((Znth b cost_before __default))) = 2) ∧ ((Znth (0 : Int) (Znth b cost_before __default) (0 : Int)) = (0 : Int))) ∧ ((Znth 1 (Znth b cost_before __default) (0 : Int)) = (0 : Int))))) (PreH10 : (CostBound cost_before (0 : Int))) (PreH11 : (((30 * n) * n) <= 9223372036854775807)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (input_values)))) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000)))) ,
  ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (naive_C_Rules.IntArray.full a_p ((@Zlength Int) (input_values)) after)
  ** (naive_C_Rules.IntArray.mixed_full tmp_p ((@Zlength Int) (input_values)) scratch_after)
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) 30 2 cost_after)
  ** (naive_C_Rules.IntArray.full input n input_values)
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)
|--
  EX a_p_2 : Int, EX tmp_p_2 : Int, EX current : (List Int), EX tmp_cells_2 : (List (Option Int)), EX costs : (List (List Int)),
  “ (n = ((@Zlength Int) (input_values))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 30) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 90000000000) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) < 1073741824) ” &&
  “ (((@Zlength Int) (current)) = n) ” &&
  “ (((@Zlength (Option Int)) (tmp_cells_2)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000))) ” &&
  “ (XorChoicePrefix input_values costs (0 : Int) (0 : Int) (0 : Int)) ”
  &&  (naive_C_Rules.IntArray.full input n input_values)
  ** (naive_C_Rules.IntArray.full a_p_2 n current)
  ** (naive_C_Rules.IntArray.mixed_full tmp_p_2 n tmp_cells_2)
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) 30 2 costs)
  ** ((( &( "a" ) )) # Ptr |-> (a_p_2))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p_2))
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)
) ∨
(
forall (input_values : (List Int)) (n : Int) (scratch : (List (Option Int))) (cost_before : (List (List Int))) (after : (List Int)) (scratch_after : (List (Option Int))) (cost_after : (List (List Int))) ,
forall (__default : (List Int)),
forall (PreH1 : (SolveEffect input_values after cost_before cost_after (0 : Int) n 29)) (PreH2 : (CostBound cost_after ((0 : Int) + (((29 + 1) * (n - (0 : Int))) * (n - (0 : Int)))))) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (input_values)))) -> (((0 : Int) <= (Znth i after (0 : Int))) ∧ ((Znth i after (0 : Int)) <= 1000000000)))) (PreH4 : (n = ((@Zlength Int) (input_values)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (((@Zlength (Option Int)) (scratch)) = ((@Zlength Int) (input_values)))) (PreH8 : (((@Zlength (List Int)) (cost_before)) = 30)) (PreH9 : forall (b : Int), ((((0 : Int) <= b) ∧ (b < 30)) -> (((((@Zlength Int) ((Znth b cost_before __default))) = 2) ∧ ((Znth (0 : Int) (Znth b cost_before __default) (0 : Int)) = (0 : Int))) ∧ ((Znth 1 (Znth b cost_before __default) (0 : Int)) = (0 : Int))))) (PreH10 : (CostBound cost_before (0 : Int))) (PreH11 : (((30 * n) * n) <= 9223372036854775807)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (input_values)))) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000)))) ,
  TT && emp 
|--
  “ (XorChoicePrefix input_values cost_after (0 : Int) (0 : Int) (0 : Int)) ” &&
  “ (((@Zlength (Option Int)) (scratch_after)) = n) ” &&
  “ (((@Zlength Int) (after)) = n) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_7 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_goal.solver_entail_wit_7 := by
  change canonical_solver_entail_wit_7
  unfold canonical_solver_entail_wit_7
  left
  intro input_values input n out_inv out_x a_p tmp_p scratch cost_before after scratch_after cost_after __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12
  have hlen_resource :
    ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (naive_C_Rules.IntArray.full a_p ((@Zlength Int) (input_values)) after)
  ** (naive_C_Rules.IntArray.mixed_full tmp_p ((@Zlength Int) (input_values)) scratch_after)
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) 30 2 cost_after)
  ** (naive_C_Rules.IntArray.full input n input_values)
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)
    |-- “ Zlength scratch_after = Zlength input_values ” := by
    prop_apply (naive_C_Rules.IntArray.mixed_full_Zlength tmp_p (Zlength input_values) scratch_after)
    pureIntros
    dump_pre_spatial
    assumption
  intro heap hh
  have hscratch := hlen_resource heap hh
  change Zlength scratch_after = Zlength input_values at hscratch
  have hz:∀ b c,0 ≤ b ∧ b < 30  →  0 ≤ c ∧ c < 2  →  CostAt cost_before b c=0:=by
    intro b c hb hc;have hv:=H10.2.2 b c hb hc;omega
  have hc:=full_range_cost_table input_values after cost_before cost_after (H4 ▸ H1) hz
  have hi:=choice_init input_values cost_after hc
  have ha:=H1.1
  have hsp:
    ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (naive_C_Rules.IntArray.full a_p ((@Zlength Int) (input_values)) after)
  ** (naive_C_Rules.IntArray.mixed_full tmp_p ((@Zlength Int) (input_values)) scratch_after)
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) 30 2 cost_after)
  ** (naive_C_Rules.IntArray.full input n input_values)
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)
    |-- (naive_C_Rules.IntArray.full input n input_values)
  ** (naive_C_Rules.IntArray.full (a_p) n (after))
  ** (naive_C_Rules.IntArray.mixed_full (tmp_p) n (scratch_after))
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) 30 2 (cost_after))
  ** ((( &( "a" ) )) # Ptr |-> ((a_p)))
  ** ((( &( "tmp" ) )) # Ptr |-> ((tmp_p)))
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_) := by
    rw[H4]
    cancel
  have hp0 : (n = ((@Zlength Int) (input_values))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp1 : (1 <= n) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp2 : (n <= 300000) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp3 : ((0 : Int) <= (0 : Int)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp4 : ((0 : Int) <= 30) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp5 : ((0 : Int) <= (0 : Int)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp6 : ((0 : Int) <= 90000000000) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp7 : ((0 : Int) <= (0 : Int)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp8 : ((0 : Int)  <  1073741824) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp9 : (((@Zlength Int) ((after))) = n) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp10 : (((@Zlength (Option Int)) ((scratch_after))) = n) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000))) := by
    intro k hk;apply H12;omega
  have hp12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> (((0 : Int) <= (Znth k (after) (0 : Int))) ∧ ((Znth k (after) (0 : Int)) <= 1000000000))) := by
    intro k hk;apply H3;omega
  have hp13 : (XorChoicePrefix input_values (cost_after) (0 : Int) (0 : Int) (0 : Int)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  exact ⟨a_p,tmp_p,after,scratch_after,cost_after,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_8 : Prop :=
(
forall (input_values : (List Int)) (input : Int) (n : Int) (out_inv : Int) (out_x : Int) (a_p : Int) (tmp_p : Int) (current : (List Int)) (tmp_cells : (List (Option Int))) (costs : (List (List Int))) (b : Int) (inv : Int) (x : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (b  <  30)) (PreH2 : (n = ((@Zlength Int) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : ((0 : Int) <= b)) (PreH6 : (b <= 30)) (PreH7 : ((0 : Int) <= inv)) (PreH8 : (inv <= 90000000000)) (PreH9 : ((0 : Int) <= x)) (PreH10 : (x  <  1073741824)) (PreH11 : (((@Zlength Int) (current)) = n)) (PreH12 : (((@Zlength (Option Int)) (tmp_cells)) = n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000)))) (PreH15 : (XorChoicePrefix input_values costs b inv x)) ,
  (naive_C_Rules.IntArray.full input n input_values)
  ** (naive_C_Rules.IntArray.full a_p n current)
  ** (naive_C_Rules.IntArray.mixed_full tmp_p n tmp_cells)
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) 30 2 costs)
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)
|--
  EX a_p_2 : Int, EX tmp_p_2 : Int, EX current_2 : (List Int), EX tmp_cells_2 : (List (Option Int)), EX costs_2 : (List (List Int)),
  “ (n = ((@Zlength Int) (input_values))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b  <  30) ” &&
  “ ((0 : Int) <= inv) ” &&
  “ (inv <= 90000000000) ” &&
  “ ((0 : Int) <= x) ” &&
  “ (x  <  1073741824) ” &&
  “ (((@Zlength Int) (current_2)) = n) ” &&
  “ (((@Zlength (Option Int)) (tmp_cells_2)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> (((0 : Int) <= (Znth k current_2 (0 : Int))) ∧ ((Znth k current_2 (0 : Int)) <= 1000000000))) ” &&
  “ (XorChoicePrefix input_values costs_2 b inv x) ”
  &&  (naive_C_Rules.IntArray.full input n input_values)
  ** (naive_C_Rules.IntArray.full a_p_2 n current_2)
  ** (naive_C_Rules.IntArray.mixed_full tmp_p_2 n tmp_cells_2)
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) b 2 ((@sublist (List Int)) ((0 : Int)) (b) (costs_2)))
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) (Znth b costs_2 __default) (0 : Int))))
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> ((Znth 1 (Znth b costs_2 __default) (0 : Int))))
  ** (naive_C_Rules.Int64Array2.full (( &( "cost" ) ) + ((b + 1) * (sizeof(INT64) * 2))) ((30 - b) - 1) 2 ((@sublist (List Int)) ((b + 1)) (30) (costs_2)))
  ** ((( &( "a" ) )) # Ptr |-> (a_p_2))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p_2))
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)
) ∨
(
forall (input_values : (List Int)) (n : Int) (current : (List Int)) (tmp_cells : (List (Option Int))) (costs : (List (List Int))) (b : Int) (inv : Int) (x : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (b  <  30)) (PreH2 : (n = ((@Zlength Int) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : ((0 : Int) <= b)) (PreH6 : (b <= 30)) (PreH7 : ((0 : Int) <= inv)) (PreH8 : (inv <= 90000000000)) (PreH9 : ((0 : Int) <= x)) (PreH10 : (x  <  1073741824)) (PreH11 : (((@Zlength Int) (current)) = n)) (PreH12 : (((@Zlength (Option Int)) (tmp_cells)) = n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000)))) (PreH15 : (XorChoicePrefix input_values costs b inv x)) ,
  (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) 30 2 costs)
|--
  EX costs_2 : (List (List Int)),
  “ (n = ((@Zlength Int) (input_values))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b  <  30) ” &&
  “ ((0 : Int) <= inv) ” &&
  “ (inv <= 90000000000) ” &&
  “ ((0 : Int) <= x) ” &&
  “ (x  <  1073741824) ” &&
  “ (((@Zlength Int) (current)) = n) ” &&
  “ (((@Zlength (Option Int)) (tmp_cells)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000))) ” &&
  “ (XorChoicePrefix input_values costs_2 b inv x) ”
  &&  (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) b 2 ((@sublist (List Int)) ((0 : Int)) (b) (costs_2)))
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) (Znth b costs_2 __default) (0 : Int))))
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> ((Znth 1 (Znth b costs_2 __default) (0 : Int))))
  ** (naive_C_Rules.Int64Array2.full (( &( "cost" ) ) + ((b + 1) * (sizeof(INT64) * 2))) ((30 - b) - 1) 2 ((@sublist (List Int)) ((b + 1)) (30) (costs_2)))
)

theorem proof_of_solver_entail_wit_8 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_goal.solver_entail_wit_8 := by
  change canonical_solver_entail_wit_8
  unfold canonical_solver_entail_wit_8
  right
  intro input_values n current tmp_cells costs b inv x __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15
  have hr:=(H15.1.2.1 b (by omega))
  have hsp:
    (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) 30 2 costs)
    |-- (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) b 2 ((@sublist (List Int)) ((0 : Int)) (b) ((costs))))
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) (Znth b (costs) __default) (0 : Int))))
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> ((Znth 1 (Znth b (costs) __default) (0 : Int))))
  ** (naive_C_Rules.Int64Array2.full (( &( "cost" ) ) + ((b + 1) * (sizeof(INT64) * 2))) ((30 - b) - 1) 2 ((@sublist (List Int)) ((b + 1)) (30) ((costs)))) := by
    rw[Znth_indep costs b __default [] (by rw[H15.1.1];omega)]
    simpa only[Int.zero_mul,Int.add_zero,Int.one_mul] using cost_row_split ( &( "cost" ) ) b costs H15.1.1 (by omega) hr
  have hp0 : (n = ((@Zlength Int) (input_values))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp1 : (1 <= n) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp2 : (n <= 300000) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp3 : ((0 : Int) <= b) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp4 : (b  <  30) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp5 : ((0 : Int) <= inv) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp6 : (inv <= 90000000000) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp7 : ((0 : Int) <= x) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp8 : (x  <  1073741824) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp9 : (((@Zlength Int) (current)) = n) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp10 : (((@Zlength (Option Int)) (tmp_cells)) = n) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp13 : (XorChoicePrefix input_values (costs) b inv x) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨costs,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_9_1 : Prop :=
(
forall (input_values : (List Int)) (input : Int) (n : Int) (out_inv : Int) (out_x : Int) (a_p : Int) (tmp_p : Int) (current : (List Int)) (tmp_cells : (List (Option Int))) (costs : (List (List Int))) (b : Int) (inv : Int) (x : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth 1 (Znth b costs __default) (0 : Int))  <  (Znth (0 : Int) (Znth b costs __default) (0 : Int)))) (PreH2 : (n = ((@Zlength Int) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : ((0 : Int) <= b)) (PreH6 : (b  <  30)) (PreH7 : ((0 : Int) <= inv)) (PreH8 : (inv <= 90000000000)) (PreH9 : ((0 : Int) <= x)) (PreH10 : (x  <  1073741824)) (PreH11 : (((@Zlength Int) (current)) = n)) (PreH12 : (((@Zlength (Option Int)) (tmp_cells)) = n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000)))) (PreH15 : (XorChoicePrefix input_values costs b inv x)) ,
  (naive_C_Rules.IntArray.full input n input_values)
  ** (naive_C_Rules.IntArray.full a_p n current)
  ** (naive_C_Rules.IntArray.mixed_full tmp_p n tmp_cells)
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) b 2 ((@sublist (List Int)) ((0 : Int)) (b) (costs)))
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) (Znth b costs __default) (0 : Int))))
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> ((Znth 1 (Znth b costs __default) (0 : Int))))
  ** (naive_C_Rules.Int64Array2.full (( &( "cost" ) ) + ((b + 1) * (sizeof(INT64) * 2))) ((30 - b) - 1) 2 ((@sublist (List Int)) ((b + 1)) (30) (costs)))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)
|--
  EX a_p_2 : Int, EX tmp_p_2 : Int, EX current_2 : (List Int), EX tmp_cells_2 : (List (Option Int)), EX costs_2 : (List (List Int)),
  “ (n = ((@Zlength Int) (input_values))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ ((0 : Int) <= (b + 1)) ” &&
  “ ((b + 1) <= 30) ” &&
  “ ((0 : Int) <= (inv + (Znth 1 (Znth b costs __default) (0 : Int)))) ” &&
  “ ((inv + (Znth 1 (Znth b costs __default) (0 : Int))) <= 90000000000) ” &&
  “ ((0 : Int) <= (Z.lor x (signed_last_nbits ((Z.shiftl 1 b)) (32)))) ” &&
  “ ((Z.lor x (signed_last_nbits ((Z.shiftl 1 b)) (32)))  <  1073741824) ” &&
  “ (((@Zlength Int) (current_2)) = n) ” &&
  “ (((@Zlength (Option Int)) (tmp_cells_2)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> (((0 : Int) <= (Znth k current_2 (0 : Int))) ∧ ((Znth k current_2 (0 : Int)) <= 1000000000))) ” &&
  “ (XorChoicePrefix input_values costs_2 (b + 1) (inv + (Znth 1 (Znth b costs __default) (0 : Int))) (Z.lor x (signed_last_nbits ((Z.shiftl 1 b)) (32)))) ”
  &&  (naive_C_Rules.IntArray.full input n input_values)
  ** (naive_C_Rules.IntArray.full a_p_2 n current_2)
  ** (naive_C_Rules.IntArray.mixed_full tmp_p_2 n tmp_cells_2)
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) 30 2 costs_2)
  ** ((( &( "a" ) )) # Ptr |-> (a_p_2))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p_2))
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)
) ∨
(
forall (input_values : (List Int)) (n : Int) (current : (List Int)) (tmp_cells : (List (Option Int))) (costs : (List (List Int))) (b : Int) (inv : Int) (x : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth 1 (Znth b costs __default) (0 : Int)) <= 9223372036854775807)) (PreH2 : ((Znth (0 : Int) (Znth b costs __default) (0 : Int)) <= 9223372036854775807)) (PreH3 : ((Znth 1 (Znth b costs __default) (0 : Int)) >= (-9223372036854775808))) (PreH4 : ((Znth (0 : Int) (Znth b costs __default) (0 : Int)) >= (-9223372036854775808))) (PreH5 : ((Znth 1 (Znth b costs __default) (0 : Int))  <  (Znth (0 : Int) (Znth b costs __default) (0 : Int)))) (PreH6 : (n = ((@Zlength Int) (input_values)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 300000)) (PreH9 : ((0 : Int) <= b)) (PreH10 : (b  <  30)) (PreH11 : ((0 : Int) <= inv)) (PreH12 : (inv <= 90000000000)) (PreH13 : ((0 : Int) <= x)) (PreH14 : (x  <  1073741824)) (PreH15 : (((@Zlength Int) (current)) = n)) (PreH16 : (((@Zlength (Option Int)) (tmp_cells)) = n)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000)))) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000)))) (PreH19 : (XorChoicePrefix input_values costs b inv x)) ,
  (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) b 2 ((@sublist (List Int)) ((0 : Int)) (b) (costs)))
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) (Znth b costs __default) (0 : Int))))
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> ((Znth 1 (Znth b costs __default) (0 : Int))))
  ** (naive_C_Rules.Int64Array2.full (( &( "cost" ) ) + ((b + 1) * (sizeof(INT64) * 2))) ((30 - b) - 1) 2 ((@sublist (List Int)) ((b + 1)) (30) (costs)))
|--
  EX costs_2 : (List (List Int)),
  “ (n = ((@Zlength Int) (input_values))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ ((0 : Int) <= (b + 1)) ” &&
  “ ((b + 1) <= 30) ” &&
  “ ((0 : Int) <= (inv + (Znth 1 (Znth b costs __default) (0 : Int)))) ” &&
  “ ((inv + (Znth 1 (Znth b costs __default) (0 : Int))) <= 90000000000) ” &&
  “ ((0 : Int) <= (Z.lor x (signed_last_nbits ((Z.shiftl 1 b)) (32)))) ” &&
  “ ((Z.lor x (signed_last_nbits ((Z.shiftl 1 b)) (32)))  <  1073741824) ” &&
  “ (((@Zlength Int) (current)) = n) ” &&
  “ (((@Zlength (Option Int)) (tmp_cells)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000))) ” &&
  “ (XorChoicePrefix input_values costs_2 (b + 1) (inv + (Znth 1 (Znth b costs __default) (0 : Int))) (Z.lor x (signed_last_nbits ((Z.shiftl 1 b)) (32)))) ”
  &&  (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) 30 2 costs_2)
)

theorem proof_of_solver_entail_wit_9_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_goal.solver_entail_wit_9_1 := by
  change canonical_solver_entail_wit_9_1
  unfold canonical_solver_entail_wit_9_1
  right
  intro input_values n current tmp_cells costs b inv x __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19
  have h0:=cell_default costs b 0 __default H19.1.1 ⟨H9,H10⟩
  have h1:=cell_default costs b 1 __default H19.1.1 ⟨H9,H10⟩
  have hstep:=choice_step_one input_values costs b inv x ⟨H9,H10⟩ H19 (by rw[h0,h1];exact H5)
  rw[h1] at hstep
  have hbounds:=choice_count_bounds input_values costs (b+1) _ _ (by intro k hk;apply H17;omega) (by omega) hstep
  rw[←H6] at hbounds
  have hnbound:n*n ≤ 90000000000:=by nlinarith only[H7,H8]
  have hx:=choice_mask_bounds input_values costs (b+1) _ _ (by omega) hstep
  have hsp:
    (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) b 2 ((@sublist (List Int)) ((0 : Int)) (b) (costs)))
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) (Znth b costs __default) (0 : Int))))
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> ((Znth 1 (Znth b costs __default) (0 : Int))))
  ** (naive_C_Rules.Int64Array2.full (( &( "cost" ) ) + ((b + 1) * (sizeof(INT64) * 2))) ((30 - b) - 1) 2 ((@sublist (List Int)) ((b + 1)) (30) (costs)))
    |-- (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) 30 2 (costs)) := by
    rw[Znth_indep costs b __default [] (by rw[H19.1.1];omega)]
    simpa only[Int.zero_mul,Int.add_zero,Int.one_mul] using cost_row_merge ( &( "cost" ) ) b costs H19.1.1 (by omega) (H19.1.2.1 b (by omega))
  have hp0 : (n = ((@Zlength Int) (input_values))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp1 : (1 <= n) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp2 : (n <= 300000) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp3 : ((0 : Int) <= (b + 1)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp4 : ((b + 1) <= 30) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp5 : ((0 : Int) <= (inv + (Znth 1 (Znth b costs __default) (0 : Int)))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp6 : ((inv + (Znth 1 (Znth b costs __default) (0 : Int))) <= 90000000000) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp7 : ((0 : Int) <= (Z.lor x (signed_last_nbits ((Z.shiftl 1 b)) (32)))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp8 : ((Z.lor x (signed_last_nbits ((Z.shiftl 1 b)) (32)))  <  1073741824) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp9 : (((@Zlength Int) (current)) = n) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp10 : (((@Zlength (Option Int)) (tmp_cells)) = n) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp13 : (XorChoicePrefix input_values (costs) (b + 1) (inv + (Znth 1 (Znth b costs __default) (0 : Int))) (Z.lor x (signed_last_nbits ((Z.shiftl 1 b)) (32)))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨costs,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_9_2 : Prop :=
(
forall (input_values : (List Int)) (input : Int) (n : Int) (out_inv : Int) (out_x : Int) (a_p : Int) (tmp_p : Int) (current : (List Int)) (tmp_cells : (List (Option Int))) (costs : (List (List Int))) (b : Int) (inv : Int) (x : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth 1 (Znth b costs __default) (0 : Int)) >= (Znth (0 : Int) (Znth b costs __default) (0 : Int)))) (PreH2 : (n = ((@Zlength Int) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : ((0 : Int) <= b)) (PreH6 : (b  <  30)) (PreH7 : ((0 : Int) <= inv)) (PreH8 : (inv <= 90000000000)) (PreH9 : ((0 : Int) <= x)) (PreH10 : (x  <  1073741824)) (PreH11 : (((@Zlength Int) (current)) = n)) (PreH12 : (((@Zlength (Option Int)) (tmp_cells)) = n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000)))) (PreH15 : (XorChoicePrefix input_values costs b inv x)) ,
  (naive_C_Rules.IntArray.full input n input_values)
  ** (naive_C_Rules.IntArray.full a_p n current)
  ** (naive_C_Rules.IntArray.mixed_full tmp_p n tmp_cells)
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) b 2 ((@sublist (List Int)) ((0 : Int)) (b) (costs)))
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) (Znth b costs __default) (0 : Int))))
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> ((Znth 1 (Znth b costs __default) (0 : Int))))
  ** (naive_C_Rules.Int64Array2.full (( &( "cost" ) ) + ((b + 1) * (sizeof(INT64) * 2))) ((30 - b) - 1) 2 ((@sublist (List Int)) ((b + 1)) (30) (costs)))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)
|--
  EX a_p_2 : Int, EX tmp_p_2 : Int, EX current_2 : (List Int), EX tmp_cells_2 : (List (Option Int)), EX costs_2 : (List (List Int)),
  “ (n = ((@Zlength Int) (input_values))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ ((0 : Int) <= (b + 1)) ” &&
  “ ((b + 1) <= 30) ” &&
  “ ((0 : Int) <= (inv + (Znth (0 : Int) (Znth b costs __default) (0 : Int)))) ” &&
  “ ((inv + (Znth (0 : Int) (Znth b costs __default) (0 : Int))) <= 90000000000) ” &&
  “ ((0 : Int) <= x) ” &&
  “ (x  <  1073741824) ” &&
  “ (((@Zlength Int) (current_2)) = n) ” &&
  “ (((@Zlength (Option Int)) (tmp_cells_2)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> (((0 : Int) <= (Znth k current_2 (0 : Int))) ∧ ((Znth k current_2 (0 : Int)) <= 1000000000))) ” &&
  “ (XorChoicePrefix input_values costs_2 (b + 1) (inv + (Znth (0 : Int) (Znth b costs __default) (0 : Int))) x) ”
  &&  (naive_C_Rules.IntArray.full input n input_values)
  ** (naive_C_Rules.IntArray.full a_p_2 n current_2)
  ** (naive_C_Rules.IntArray.mixed_full tmp_p_2 n tmp_cells_2)
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) 30 2 costs_2)
  ** ((( &( "a" ) )) # Ptr |-> (a_p_2))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p_2))
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)
) ∨
(
forall (input_values : (List Int)) (n : Int) (current : (List Int)) (tmp_cells : (List (Option Int))) (costs : (List (List Int))) (b : Int) (inv : Int) (x : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth 1 (Znth b costs __default) (0 : Int)) <= 9223372036854775807)) (PreH2 : ((Znth (0 : Int) (Znth b costs __default) (0 : Int)) <= 9223372036854775807)) (PreH3 : ((Znth 1 (Znth b costs __default) (0 : Int)) >= (-9223372036854775808))) (PreH4 : ((Znth (0 : Int) (Znth b costs __default) (0 : Int)) >= (-9223372036854775808))) (PreH5 : ((Znth 1 (Znth b costs __default) (0 : Int)) >= (Znth (0 : Int) (Znth b costs __default) (0 : Int)))) (PreH6 : (n = ((@Zlength Int) (input_values)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 300000)) (PreH9 : ((0 : Int) <= b)) (PreH10 : (b  <  30)) (PreH11 : ((0 : Int) <= inv)) (PreH12 : (inv <= 90000000000)) (PreH13 : ((0 : Int) <= x)) (PreH14 : (x  <  1073741824)) (PreH15 : (((@Zlength Int) (current)) = n)) (PreH16 : (((@Zlength (Option Int)) (tmp_cells)) = n)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000)))) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000)))) (PreH19 : (XorChoicePrefix input_values costs b inv x)) ,
  (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) b 2 ((@sublist (List Int)) ((0 : Int)) (b) (costs)))
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) (Znth b costs __default) (0 : Int))))
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> ((Znth 1 (Znth b costs __default) (0 : Int))))
  ** (naive_C_Rules.Int64Array2.full (( &( "cost" ) ) + ((b + 1) * (sizeof(INT64) * 2))) ((30 - b) - 1) 2 ((@sublist (List Int)) ((b + 1)) (30) (costs)))
|--
  EX costs_2 : (List (List Int)),
  “ (n = ((@Zlength Int) (input_values))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ ((0 : Int) <= (b + 1)) ” &&
  “ ((b + 1) <= 30) ” &&
  “ ((0 : Int) <= (inv + (Znth (0 : Int) (Znth b costs __default) (0 : Int)))) ” &&
  “ ((inv + (Znth (0 : Int) (Znth b costs __default) (0 : Int))) <= 90000000000) ” &&
  “ ((0 : Int) <= x) ” &&
  “ (x  <  1073741824) ” &&
  “ (((@Zlength Int) (current)) = n) ” &&
  “ (((@Zlength (Option Int)) (tmp_cells)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000))) ” &&
  “ (XorChoicePrefix input_values costs_2 (b + 1) (inv + (Znth (0 : Int) (Znth b costs __default) (0 : Int))) x) ”
  &&  (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) 30 2 costs_2)
)

theorem proof_of_solver_entail_wit_9_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_goal.solver_entail_wit_9_2 := by
  change canonical_solver_entail_wit_9_2
  unfold canonical_solver_entail_wit_9_2
  right
  intro input_values n current tmp_cells costs b inv x __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19
  have h0:=cell_default costs b 0 __default H19.1.1 ⟨H9,H10⟩
  have h1:=cell_default costs b 1 __default H19.1.1 ⟨H9,H10⟩
  have hstep:=choice_step_zero input_values costs b inv x H9 H19 (by rw[h0,h1];exact H5)
  rw[h0] at hstep
  have hbounds:=choice_count_bounds input_values costs (b+1) _ _ (by intro k hk;apply H17;omega) (by omega) hstep
  rw[←H6] at hbounds
  have hnbound:n*n ≤ 90000000000:=by nlinarith only[H7,H8]
  have hx:=choice_mask_bounds input_values costs (b+1) _ _ (by omega) hstep
  have hsp:
    (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) b 2 ((@sublist (List Int)) ((0 : Int)) (b) (costs)))
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) (Znth b costs __default) (0 : Int))))
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> ((Znth 1 (Znth b costs __default) (0 : Int))))
  ** (naive_C_Rules.Int64Array2.full (( &( "cost" ) ) + ((b + 1) * (sizeof(INT64) * 2))) ((30 - b) - 1) 2 ((@sublist (List Int)) ((b + 1)) (30) (costs)))
    |-- (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) 30 2 (costs)) := by
    rw[Znth_indep costs b __default [] (by rw[H19.1.1];omega)]
    simpa only[Int.zero_mul,Int.add_zero,Int.one_mul] using cost_row_merge ( &( "cost" ) ) b costs H19.1.1 (by omega) (H19.1.2.1 b (by omega))
  have hp0 : (n = ((@Zlength Int) (input_values))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp1 : (1 <= n) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp2 : (n <= 300000) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp3 : ((0 : Int) <= (b + 1)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp4 : ((b + 1) <= 30) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp5 : ((0 : Int) <= (inv + (Znth (0 : Int) (Znth b costs __default) (0 : Int)))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp6 : ((inv + (Znth (0 : Int) (Znth b costs __default) (0 : Int))) <= 90000000000) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp7 : ((0 : Int) <= x) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp8 : (x  <  1073741824) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp9 : (((@Zlength Int) (current)) = n) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp10 : (((@Zlength (Option Int)) (tmp_cells)) = n) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp13 : (XorChoicePrefix input_values (costs) (b + 1) (inv + (Znth (0 : Int) (Znth b costs __default) (0 : Int))) x) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨costs,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_10 : Prop :=
(
forall (input_values : (List Int)) (input : Int) (n : Int) (out_inv : Int) (out_x : Int) (a_p : Int) (tmp_p : Int) (current : (List Int)) (tmp_cells : (List (Option Int))) (costs : (List (List Int))) (b : Int) (inv : Int) (x : Int) ,
forall (PreH1 : (b >= 30)) (PreH2 : (n = ((@Zlength Int) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : ((0 : Int) <= b)) (PreH6 : (b <= 30)) (PreH7 : ((0 : Int) <= inv)) (PreH8 : (inv <= 90000000000)) (PreH9 : ((0 : Int) <= x)) (PreH10 : (x  <  1073741824)) (PreH11 : (((@Zlength Int) (current)) = n)) (PreH12 : (((@Zlength (Option Int)) (tmp_cells)) = n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000)))) (PreH15 : (XorChoicePrefix input_values costs b inv x)) ,
  (naive_C_Rules.IntArray.full input n input_values)
  ** (naive_C_Rules.IntArray.full a_p n current)
  ** (naive_C_Rules.IntArray.mixed_full tmp_p n tmp_cells)
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) 30 2 costs)
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** ((out_inv) # Int64 |-> (inv))
  ** ((out_x) # Int |-> (x))
|--
  EX a_p_2 : Int, EX tmp_p_2 : Int, EX costs_2 : (List (List Int)),
  “ ((0 : Int) <= n) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_lib.Spec  input_values ((@Prod.mk Int Int) (inv) (x))) ”
  &&  (naive_C_Rules.IntArray.full input n input_values)
  ** (naive_C_Rules.IntArray.undef_full a_p_2 n)
  ** (naive_C_Rules.IntArray.undef_full tmp_p_2 n)
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) 30 2 costs_2)
  ** ((( &( "a" ) )) # Ptr |-> (a_p_2))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p_2))
  ** ((out_inv) # Int64 |-> (inv))
  ** ((out_x) # Int |-> (x))
) ∨
(
forall (input_values : (List Int)) (n : Int) (a_p : Int) (tmp_p : Int) (current : (List Int)) (tmp_cells : (List (Option Int))) (costs : (List (List Int))) (b : Int) (inv : Int) (x : Int) ,
forall (PreH1 : (b >= 30)) (PreH2 : (n = ((@Zlength Int) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : ((0 : Int) <= b)) (PreH6 : (b <= 30)) (PreH7 : ((0 : Int) <= inv)) (PreH8 : (inv <= 90000000000)) (PreH9 : ((0 : Int) <= x)) (PreH10 : (x  <  1073741824)) (PreH11 : (((@Zlength Int) (current)) = n)) (PreH12 : (((@Zlength (Option Int)) (tmp_cells)) = n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000)))) (PreH15 : (XorChoicePrefix input_values costs b inv x)) ,
  (naive_C_Rules.IntArray.full a_p n current)
  ** (naive_C_Rules.IntArray.mixed_full tmp_p n tmp_cells)
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) 30 2 costs)
|--
  EX costs_2 : (List (List Int)),
  “ ((0 : Int) <= n) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_lib.Spec  input_values ((@Prod.mk Int Int) (inv) (x))) ”
  &&  (naive_C_Rules.IntArray.undef_full a_p n)
  ** (naive_C_Rules.IntArray.undef_full tmp_p n)
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) 30 2 costs_2)
)

theorem proof_of_solver_entail_wit_10 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_goal.solver_entail_wit_10 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_goal.solver_entail_wit_10
  right
  intro input_values n current tmp_cells costs b inv x H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15
  have he : b = 30 := by omega
  have hs := choice_complete_spec input_values costs inv x (by intro k hk; apply H13; omega) (he ▸ H15)
  split_pure_spatial
  · cancel
  · dump_pre_spatial
    exact hs

private noncomputable def canonical_solver_partial_solve_wit_5_pure : Prop :=
  (
forall (input_values : (List Int)) (input : Int) (n : Int) (out_inv : Int) (out_x : Int) (a_p : Int) (tmp_p : Int) (tmp_cells : (List (Option Int))) (zero_costs : (List (List Int))) ,
forall (__default : (List Int)),
forall (PreH1 : (n = ((@Zlength Int) (input_values)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (((@Zlength (Option Int)) (tmp_cells)) = ((@Zlength Int) (input_values)))) (PreH5 : (((@Zlength (List Int)) (zero_costs)) = 30)) (PreH6 : forall (b : Int), ((((0 : Int) <= b) ∧ (b < 30)) -> (((((@Zlength Int) ((Znth b zero_costs __default))) = 2) ∧ ((Znth (0 : Int) (Znth b zero_costs __default) (0 : Int)) = (0 : Int))) ∧ ((Znth 1 (Znth b zero_costs __default) (0 : Int)) = (0 : Int))))) (PreH7 : (CostBound zero_costs (0 : Int))) (PreH8 : (((30 * n) * n) <= 9223372036854775807)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (input_values)))) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000)))) ,
  ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out_inv" ) )) # Ptr |-> (out_inv))
  ** ((( &( "out_x" ) )) # Ptr |-> (out_x))
  ** (naive_C_Rules.IntArray.full input n input_values)
  ** (naive_C_Rules.IntArray.full a_p ((@Zlength Int) (input_values)) input_values)
  ** (naive_C_Rules.IntArray.mixed_full tmp_p ((@Zlength Int) (input_values)) tmp_cells)
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) 30 2 zero_costs)
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)
|--
  “ forall (b : Int), ((((0 : Int) <= b) ∧ (b < 30)) -> (((((@Zlength Int) ((Znth b zero_costs __default))) = 2) ∧ ((0 : Int) <= (Znth (0 : Int) (Znth b zero_costs __default) (0 : Int)))) ∧ ((0 : Int) <= (Znth 1 (Znth b zero_costs __default) (0 : Int))))) ”
) ∨
(
forall (input_values : (List Int)) (input : Int) (n : Int) (out_inv : Int) (out_x : Int) (a_p : Int) (tmp_p : Int) (tmp_cells : (List (Option Int))) (zero_costs : (List (List Int))) ,
forall (__default : (List Int)),
forall (PreH1 : (n <= INT_MAX)) (PreH2 : (n >= INT_MIN)) (PreH3 : (n = ((@Zlength Int) (input_values)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (((@Zlength (Option Int)) (tmp_cells)) = ((@Zlength Int) (input_values)))) (PreH7 : (((@Zlength (List Int)) (zero_costs)) = 30)) (PreH8 : forall (b : Int), ((((0 : Int) <= b) ∧ (b < 30)) -> (((((@Zlength Int) ((Znth b zero_costs __default))) = 2) ∧ ((Znth (0 : Int) (Znth b zero_costs __default) (0 : Int)) = (0 : Int))) ∧ ((Znth 1 (Znth b zero_costs __default) (0 : Int)) = (0 : Int))))) (PreH9 : (CostBound zero_costs (0 : Int))) (PreH10 : (((30 * n) * n) <= 9223372036854775807)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (input_values)))) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000)))) ,
  ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out_inv" ) )) # Ptr |-> (out_inv))
  ** ((( &( "out_x" ) )) # Ptr |-> (out_x))
  ** (naive_C_Rules.IntArray.full input n input_values)
  ** (naive_C_Rules.IntArray.full a_p ((@Zlength Int) (input_values)) input_values)
  ** (naive_C_Rules.IntArray.mixed_full tmp_p ((@Zlength Int) (input_values)) tmp_cells)
  ** (naive_C_Rules.Int64Array2.full ( &( "cost" ) ) 30 2 zero_costs)
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)
|--
  “ forall (b : Int), ((((0 : Int) <= b) ∧ (b < 30)) -> (((((@Zlength Int) ((Znth b zero_costs __default))) = 2) ∧ ((0 : Int) <= (Znth (0 : Int) (Znth b zero_costs __default) (0 : Int)))) ∧ ((0 : Int) <= (Znth 1 (Znth b zero_costs __default) (0 : Int))))) ”
)

theorem proof_of_solver_partial_solve_wit_5_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_goal.solver_partial_solve_wit_5_pure := by
  change canonical_solver_partial_solve_wit_5_pure
  unfold canonical_solver_partial_solve_wit_5_pure
  right
  intro input_values input n out_inv out_x a_p tmp_p tmp_cells zero_costs __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11
  have hp0 : forall (b : Int), ((((0 : Int) <= b) ∧ (b  <  30)) -> (((((@Zlength Int) ((Znth b zero_costs __default))) = 2) ∧ ((0 : Int) <= (Znth (0 : Int) (Znth b zero_costs __default) (0 : Int)))) ∧ ((0 : Int) <= (Znth 1 (Znth b zero_costs __default) (0 : Int))))) := by
    intro b hb
    have hz:=H8 b hb
    exact ⟨⟨hz.1.1,by omega⟩,by omega⟩
  intro heap hh
  exact hp0

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_proof_manual
