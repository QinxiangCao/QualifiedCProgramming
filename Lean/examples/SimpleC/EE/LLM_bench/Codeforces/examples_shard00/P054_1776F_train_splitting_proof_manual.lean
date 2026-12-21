import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_goal
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_lib
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩



set_option maxRecDepth 4000
set_option linter.unusedVariables false



private noncomputable def canonical_solver_safety_wit_4 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (deg : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < m)) (PreH2 : (deg ≠ (0 : Int))) (PreH3 : (3 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((n - 1) <= m)) (PreH6 : (m <= 1225)) (PreH7 : (m = ((@Zlength (Int × Int)) (e)))) (PreH8 : (((@Zlength Int) (u_data)) = m)) (PreH9 : (((@Zlength Int) (v_data)) = m)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH11 : (Pre n e)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= m)) (PreH14 : (DegreePrefix n e i degrees)) (PreH15 : forall (x : Int), ((((0 : Int) <= x) ∧ (x < n)) -> (((0 : Int) <= (Znth x degrees (0 : Int))) ∧ ((Znth x degrees (0 : Int)) <= (2 * i))))) ,
  (naive_C_Rules.IntArray.full deg n ((@replace_Znth Int) ((Znth i u_data (0 : Int))) (((Znth (Znth i u_data (0 : Int)) degrees (0 : Int)) + 1)) (degrees)))
  ** (naive_C_Rules.IntArray.full v m v_data)
  ** (naive_C_Rules.IntArray.full u m u_data)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "colors" ) )) # Ptr |-> (colors))
  ** ((( &( "deg" ) )) # Ptr |-> (deg))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (naive_C_Rules.IntArray.undef_full colors m)
|--
  “ (((Znth (Znth i v_data (0 : Int)) ((@replace_Znth Int) ((Znth i u_data (0 : Int))) (((Znth (Znth i u_data (0 : Int)) degrees (0 : Int)) + 1)) (degrees)) (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (Znth i v_data (0 : Int)) ((@replace_Znth Int) ((Znth i u_data (0 : Int))) (((Znth (Znth i u_data (0 : Int)) degrees (0 : Int)) + 1)) (degrees)) (0 : Int)) + 1)) ”
) ∨
(
forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (deg : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < m)) (PreH2 : (deg ≠ (0 : Int))) (PreH3 : (3 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((n - 1) <= m)) (PreH6 : (m <= 1225)) (PreH7 : (m = ((@Zlength (Int × Int)) (e)))) (PreH8 : (((@Zlength Int) (u_data)) = m)) (PreH9 : (((@Zlength Int) (v_data)) = m)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH11 : (Pre n e)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= m)) (PreH14 : (DegreePrefix n e i degrees)) (PreH15 : forall (x : Int), ((((0 : Int) <= x) ∧ (x < n)) -> (((0 : Int) <= (Znth x degrees (0 : Int))) ∧ ((Znth x degrees (0 : Int)) <= (2 * i))))) ,
  (naive_C_Rules.IntArray.full deg n ((@replace_Znth Int) ((Znth i u_data (0 : Int))) (((Znth (Znth i u_data (0 : Int)) degrees (0 : Int)) + 1)) (degrees)))
  ** (naive_C_Rules.IntArray.full v m v_data)
  ** (naive_C_Rules.IntArray.full u m u_data)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "colors" ) )) # Ptr |-> (colors))
  ** ((( &( "deg" ) )) # Ptr |-> (deg))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (naive_C_Rules.IntArray.undef_full colors m)
|--
  “ (((Znth (Znth i v_data (0 : Int)) ((@replace_Znth Int) ((Znth i u_data (0 : Int))) (((Znth (Znth i u_data (0 : Int)) degrees (0 : Int)) + 1)) (degrees)) (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (Znth i v_data (0 : Int)) ((@replace_Znth Int) ((Znth i u_data (0 : Int))) (((Znth (Znth i u_data (0 : Int)) degrees (0 : Int)) + 1)) (degrees)) (0 : Int)) + 1)) ”
)

theorem proof_of_solver_safety_wit_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_goal.solver_safety_wit_4 := by
  change canonical_solver_safety_wit_4
  unfold canonical_solver_safety_wit_4
  left
  intro e u_data v_data n m u v colors degrees deg i __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15
  intro heap hh
  have ha:=H10 i (by omega)
  have he:Znth i e (0,0)=(Znth i u_data 0,Znth i v_data 0):=by
    have hd:=ListLib.Znth_indep e i __default (0,0) (by omega)
    change Znth i e __default=Znth i e (0,0) at hd
    rw[←hd]
    exact Prod.ext ha.1.2.symm ha.2.symm
  have hl:=H14.1
  have hb:=increment_bounds degrees (Znth i u_data 0) (2*i) (by omega)
    (by intro x hx;exact H15 x (by omega)) (Znth i v_data 0) (by omega)
  have hp0 : (((Znth (Znth i v_data (0 : Int)) ((@replace_Znth Int) ((Znth i u_data (0 : Int))) (((Znth (Znth i u_data (0 : Int)) degrees (0 : Int)) + 1)) (degrees)) (0 : Int)) + 1) <= INT_MAX) := by
    norm_num only [INT_MIN,INT_MAX]
    omega
  have hp1 : ((INT_MIN) <= ((Znth (Znth i v_data (0 : Int)) ((@replace_Znth Int) ((Znth i u_data (0 : Int))) (((Znth (Znth i u_data (0 : Int)) degrees (0 : Int)) + 1)) (degrees)) (0 : Int)) + 1)) := by
    norm_num only [INT_MIN,INT_MAX]
    omega
  exact ⟨hp0,hp1⟩

private noncomputable def canonical_solver_entail_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (3 <= n)) (PreH3 : (n <= 50)) (PreH4 : ((n - 1) <= ((@Zlength (Int × Int)) (e)))) (PreH5 : (((@Zlength (Int × Int)) (e)) <= 1225)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (e)))) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth i e __default)))) ∧ (((@Prod.fst Int Int) ((Znth i e __default))) < n)) ∧ (((0 : Int) <= ((@Prod.snd Int Int) ((Znth i e __default)))) ∧ (((@Prod.snd Int Int) ((Znth i e __default))) < n))))) (PreH7 : (Pre n e)) (PreH8 : (m = ((@Zlength (Int × Int)) (e)))) (PreH9 : (((@Zlength Int) (u_data)) = m)) (PreH10 : (((@Zlength Int) (v_data)) = m)) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth i e __default)))) ∧ ((Znth i v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth i e __default))))))) ,
  (naive_C_Rules.IntArray.full retval n ((@repeat_Z Int) ((0 : Int)) (n)))
  ** (naive_C_Rules.IntArray.full u m u_data)
  ** (naive_C_Rules.IntArray.full v m v_data)
  ** (naive_C_Rules.IntArray.undef_full colors m)
|--
  EX degrees : (List Int),
  “ (retval ≠ (0 : Int)) ” &&
  “ (3 <= n) ” &&
  “ (n <= 50) ” &&
  “ ((n - 1) <= m) ” &&
  “ (m <= 1225) ” &&
  “ (m = ((@Zlength (Int × Int)) (e))) ” &&
  “ (((@Zlength Int) (u_data)) = m) ” &&
  “ (((@Zlength Int) (v_data)) = m) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default)))))) ” &&
  “ (Pre n e) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (DegreePrefix n e (0 : Int) degrees) ” &&
  “ forall (x : Int), ((((0 : Int) <= x) ∧ (x < n)) -> (((0 : Int) <= (Znth x degrees (0 : Int))) ∧ ((Znth x degrees (0 : Int)) <= (2 * (0 : Int))))) ”
  &&  (naive_C_Rules.IntArray.full u m u_data)
  ** (naive_C_Rules.IntArray.full v m v_data)
  ** (naive_C_Rules.IntArray.undef_full colors m)
  ** (naive_C_Rules.IntArray.full retval n degrees)
) ∨
(
forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (3 <= n)) (PreH3 : (n <= 50)) (PreH4 : ((n - 1) <= ((@Zlength (Int × Int)) (e)))) (PreH5 : (((@Zlength (Int × Int)) (e)) <= 1225)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (e)))) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth i e __default)))) ∧ (((@Prod.fst Int Int) ((Znth i e __default))) < n)) ∧ (((0 : Int) <= ((@Prod.snd Int Int) ((Znth i e __default)))) ∧ (((@Prod.snd Int Int) ((Znth i e __default))) < n))))) (PreH7 : (Pre n e)) (PreH8 : (m = ((@Zlength (Int × Int)) (e)))) (PreH9 : (((@Zlength Int) (u_data)) = m)) (PreH10 : (((@Zlength Int) (v_data)) = m)) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth i e __default)))) ∧ ((Znth i v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth i e __default))))))) ,
  TT && emp 
|--
  “ forall (x : Int), ((((0 : Int) <= x) ∧ (x < n)) -> (((0 : Int) <= (Znth x ((@repeat_Z Int) ((0 : Int)) (n)) (0 : Int))) ∧ ((Znth x ((@repeat_Z Int) ((0 : Int)) (n)) (0 : Int)) <= (2 * (0 : Int))))) ” &&
  “ (DegreePrefix n e (0 : Int) ((@repeat_Z Int) ((0 : Int)) (n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default)))))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_goal.solver_entail_wit_1 := by
  change canonical_solver_entail_wit_1
  unfold canonical_solver_entail_wit_1
  left
  intro e u_data v_data n m u v colors retval __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11
  intro heap hh
  have hd:DegreePrefix n e 0 (repeat_Z (0:Int) n):=degree_prefix_zero n e (by omega)
  have hb:∀x:Int,0≤x ∧ x<n→0≤Znth x (repeat_Z (0:Int) n) 0 ∧ Znth x (repeat_Z (0:Int) n) 0≤2*0:=by
    intro x hx
    change 0≤Znth x (List.replicate n.toNat (0:Int)) 0 ∧ Znth x (List.replicate n.toNat (0:Int)) 0≤2*0
    rw[Znth_repeat 0 n.toNat x]
    omega
  have ha:∀k:Int,0≤k ∧ k<m→((0≤Znth k u_data 0 ∧ Znth k u_data 0<n) ∧ (0≤Znth k v_data 0 ∧ Znth k v_data 0<n)) ∧ Znth k u_data 0=(Znth k e __default).1 ∧ Znth k v_data 0=(Znth k e __default).2:=by
    intro k hk
    have hxy:=H11 k hk
    have hbounds:=H6 k (by omega)
    rw[hxy.1,hxy.2]
    exact ⟨hbounds,rfl,rfl⟩
  have hsp:
    (naive_C_Rules.IntArray.full retval n ((@repeat_Z Int) ((0 : Int)) (n)))
  ** (naive_C_Rules.IntArray.full u m u_data)
  ** (naive_C_Rules.IntArray.full v m v_data)
  ** (naive_C_Rules.IntArray.undef_full colors m)
    |-- (naive_C_Rules.IntArray.full u m u_data)
  ** (naive_C_Rules.IntArray.full v m v_data)
  ** (naive_C_Rules.IntArray.undef_full colors m)
  ** (naive_C_Rules.IntArray.full retval n (repeat_Z (0:Int) n)) := by
    cancel
  have hp0 : (retval ≠ (0 : Int)) := by
    first | assumption | rfl | omega
  have hp1 : (3 <= n) := by
    first | assumption | rfl | omega
  have hp2 : (n <= 50) := by
    first | assumption | rfl | omega
  have hp3 : ((n - 1) <= m) := by
    first | assumption | rfl | omega
  have hp4 : (m <= 1225) := by
    first | assumption | rfl | omega
  have hp5 : (m = ((@Zlength (Int × Int)) (e))) := by
    first | assumption | rfl | omega
  have hp6 : (((@Zlength Int) (u_data)) = m) := by
    first | assumption | rfl | omega
  have hp7 : (((@Zlength Int) (v_data)) = m) := by
    first | assumption | rfl | omega
  have hp8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default)))))) := by
    intro k hk
    have ht:=ha k hk
    exact ⟨⟨ht.1,ht.2.1⟩,ht.2.2⟩
  have hp9 : (Pre n e) := by
    first | assumption | rfl | omega
  have hp10 : ((0 : Int) <= (0 : Int)) := by
    first | assumption | rfl | omega
  have hp11 : ((0 : Int) <= m) := by
    first | assumption | rfl | omega
  have hp12 : (DegreePrefix n e (0 : Int) (repeat_Z (0:Int) n)) := by
    first | assumption | rfl | omega
  have hp13 : forall (x : Int), ((((0 : Int) <= x) ∧ (x < n)) -> (((0 : Int) <= (Znth x (repeat_Z (0:Int) n) (0 : Int))) ∧ ((Znth x (repeat_Z (0:Int) n) (0 : Int)) <= (2 * (0 : Int))))) := by
    first | assumption | rfl | omega
  exact ⟨repeat_Z (0:Int) n,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (deg : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < m)) (PreH2 : (deg ≠ (0 : Int))) (PreH3 : (3 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((n - 1) <= m)) (PreH6 : (m <= 1225)) (PreH7 : (m = ((@Zlength (Int × Int)) (e)))) (PreH8 : (((@Zlength Int) (u_data)) = m)) (PreH9 : (((@Zlength Int) (v_data)) = m)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH11 : (Pre n e)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= m)) (PreH14 : (DegreePrefix n e i degrees)) (PreH15 : forall (x : Int), ((((0 : Int) <= x) ∧ (x < n)) -> (((0 : Int) <= (Znth x degrees (0 : Int))) ∧ ((Znth x degrees (0 : Int)) <= (2 * i))))) ,
  (naive_C_Rules.IntArray.full deg n ((@replace_Znth Int) ((Znth i v_data (0 : Int))) (((Znth (Znth i v_data (0 : Int)) ((@replace_Znth Int) ((Znth i u_data (0 : Int))) (((Znth (Znth i u_data (0 : Int)) degrees (0 : Int)) + 1)) (degrees)) (0 : Int)) + 1)) (((@replace_Znth Int) ((Znth i u_data (0 : Int))) (((Znth (Znth i u_data (0 : Int)) degrees (0 : Int)) + 1)) (degrees)))))
  ** (naive_C_Rules.IntArray.full v m v_data)
  ** (naive_C_Rules.IntArray.full u m u_data)
  ** (naive_C_Rules.IntArray.undef_full colors m)
|--
  EX degrees_2 : (List Int),
  “ (deg ≠ (0 : Int)) ” &&
  “ (3 <= n) ” &&
  “ (n <= 50) ” &&
  “ ((n - 1) <= m) ” &&
  “ (m <= 1225) ” &&
  “ (m = ((@Zlength (Int × Int)) (e))) ” &&
  “ (((@Zlength Int) (u_data)) = m) ” &&
  “ (((@Zlength Int) (v_data)) = m) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default)))))) ” &&
  “ (Pre n e) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= m) ” &&
  “ (DegreePrefix n e (i + 1) degrees_2) ” &&
  “ forall (x : Int), ((((0 : Int) <= x) ∧ (x < n)) -> (((0 : Int) <= (Znth x degrees_2 (0 : Int))) ∧ ((Znth x degrees_2 (0 : Int)) <= (2 * (i + 1))))) ”
  &&  (naive_C_Rules.IntArray.full u m u_data)
  ** (naive_C_Rules.IntArray.full v m v_data)
  ** (naive_C_Rules.IntArray.undef_full colors m)
  ** (naive_C_Rules.IntArray.full deg n degrees_2)
) ∨
(
forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (degrees : (List Int)) (deg : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < m)) (PreH2 : (deg ≠ (0 : Int))) (PreH3 : (3 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((n - 1) <= m)) (PreH6 : (m <= 1225)) (PreH7 : (m = ((@Zlength (Int × Int)) (e)))) (PreH8 : (((@Zlength Int) (u_data)) = m)) (PreH9 : (((@Zlength Int) (v_data)) = m)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH11 : (Pre n e)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= m)) (PreH14 : (DegreePrefix n e i degrees)) (PreH15 : forall (x : Int), ((((0 : Int) <= x) ∧ (x < n)) -> (((0 : Int) <= (Znth x degrees (0 : Int))) ∧ ((Znth x degrees (0 : Int)) <= (2 * i))))) ,
  TT && emp 
|--
  “ forall (x : Int), ((((0 : Int) <= x) ∧ (x < n)) -> (((0 : Int) <= (Znth x ((@replace_Znth Int) ((Znth i v_data (0 : Int))) (((Znth (Znth i v_data (0 : Int)) ((@replace_Znth Int) ((Znth i u_data (0 : Int))) (((Znth (Znth i u_data (0 : Int)) degrees (0 : Int)) + 1)) (degrees)) (0 : Int)) + 1)) (((@replace_Znth Int) ((Znth i u_data (0 : Int))) (((Znth (Znth i u_data (0 : Int)) degrees (0 : Int)) + 1)) (degrees)))) (0 : Int))) ∧ ((Znth x ((@replace_Znth Int) ((Znth i v_data (0 : Int))) (((Znth (Znth i v_data (0 : Int)) ((@replace_Znth Int) ((Znth i u_data (0 : Int))) (((Znth (Znth i u_data (0 : Int)) degrees (0 : Int)) + 1)) (degrees)) (0 : Int)) + 1)) (((@replace_Znth Int) ((Znth i u_data (0 : Int))) (((Znth (Znth i u_data (0 : Int)) degrees (0 : Int)) + 1)) (degrees)))) (0 : Int)) <= (2 * (i + 1))))) ” &&
  “ (DegreePrefix n e (i + 1) ((@replace_Znth Int) ((Znth i v_data (0 : Int))) (((Znth (Znth i v_data (0 : Int)) ((@replace_Znth Int) ((Znth i u_data (0 : Int))) (((Znth (Znth i u_data (0 : Int)) degrees (0 : Int)) + 1)) (degrees)) (0 : Int)) + 1)) (((@replace_Znth Int) ((Znth i u_data (0 : Int))) (((Znth (Znth i u_data (0 : Int)) degrees (0 : Int)) + 1)) (degrees))))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_goal.solver_entail_wit_2 := by
  change canonical_solver_entail_wit_2
  unfold canonical_solver_entail_wit_2
  left
  intro e u_data v_data n m u v colors degrees deg i __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15
  intro heap hh
  have ha:=H10 i (by omega)
  have he:Znth i e (0,0)=(Znth i u_data 0,Znth i v_data 0):=by
    have hd:=ListLib.Znth_indep e i __default (0,0) (by omega)
    change Znth i e __default=Znth i e (0,0) at hd
    rw[←hd]
    exact Prod.ext ha.1.2.symm ha.2.symm
  have hd:=degree_prefix_step n i (Znth i u_data 0) (Znth i v_data 0) e degrees H11 (by omega) H14 he
  have hb:=increment_two_bounds n i (Znth i u_data 0) (Znth i v_data 0) degrees H14.1 ha.1.1.1 ha.1.1.2 H15
  have hsp:
    (naive_C_Rules.IntArray.full deg n ((@replace_Znth Int) ((Znth i v_data (0 : Int))) (((Znth (Znth i v_data (0 : Int)) ((@replace_Znth Int) ((Znth i u_data (0 : Int))) (((Znth (Znth i u_data (0 : Int)) degrees (0 : Int)) + 1)) (degrees)) (0 : Int)) + 1)) (((@replace_Znth Int) ((Znth i u_data (0 : Int))) (((Znth (Znth i u_data (0 : Int)) degrees (0 : Int)) + 1)) (degrees)))))
  ** (naive_C_Rules.IntArray.full v m v_data)
  ** (naive_C_Rules.IntArray.full u m u_data)
  ** (naive_C_Rules.IntArray.undef_full colors m)
    |-- (naive_C_Rules.IntArray.full u m u_data)
  ** (naive_C_Rules.IntArray.full v m v_data)
  ** (naive_C_Rules.IntArray.undef_full colors m)
  ** (naive_C_Rules.IntArray.full deg n (increment_two degrees (Znth i u_data 0) (Znth i v_data 0))) := by
    unfold increment_two
    cancel
  have hp0 : (deg ≠ (0 : Int)) := by
    first | assumption | rfl | omega
  have hp1 : (3 <= n) := by
    first | assumption | rfl | omega
  have hp2 : (n <= 50) := by
    first | assumption | rfl | omega
  have hp3 : ((n - 1) <= m) := by
    first | assumption | rfl | omega
  have hp4 : (m <= 1225) := by
    first | assumption | rfl | omega
  have hp5 : (m = ((@Zlength (Int × Int)) (e))) := by
    first | assumption | rfl | omega
  have hp6 : (((@Zlength Int) (u_data)) = m) := by
    first | assumption | rfl | omega
  have hp7 : (((@Zlength Int) (v_data)) = m) := by
    first | assumption | rfl | omega
  have hp8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default)))))) := by
    first | assumption | rfl | omega
  have hp9 : (Pre n e) := by
    first | assumption | rfl | omega
  have hp10 : ((0 : Int) <= (i + 1)) := by
    first | assumption | rfl | omega
  have hp11 : ((i + 1) <= m) := by
    first | assumption | rfl | omega
  have hp12 : (DegreePrefix n e (i + 1) (increment_two degrees (Znth i u_data 0) (Znth i v_data 0))) := by
    first | assumption | rfl | omega
  have hp13 : forall (x : Int), ((((0 : Int) <= x) ∧ (x < n)) -> (((0 : Int) <= (Znth x (increment_two degrees (Znth i u_data 0) (Znth i v_data 0)) (0 : Int))) ∧ ((Znth x (increment_two degrees (Znth i u_data 0) (Znth i v_data 0)) (0 : Int)) <= (2 * (i + 1))))) := by
    first | assumption | rfl | omega
  exact ⟨increment_two degrees (Znth i u_data 0) (Znth i v_data 0),hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_3 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (deg : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i >= m)) (PreH2 : (deg ≠ (0 : Int))) (PreH3 : (3 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((n - 1) <= m)) (PreH6 : (m <= 1225)) (PreH7 : (m = ((@Zlength (Int × Int)) (e)))) (PreH8 : (((@Zlength Int) (u_data)) = m)) (PreH9 : (((@Zlength Int) (v_data)) = m)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH11 : (Pre n e)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= m)) (PreH14 : (DegreePrefix n e i degrees)) (PreH15 : forall (x : Int), ((((0 : Int) <= x) ∧ (x < n)) -> (((0 : Int) <= (Znth x degrees (0 : Int))) ∧ ((Znth x degrees (0 : Int)) <= (2 * i))))) ,
  (naive_C_Rules.IntArray.full u m u_data)
  ** (naive_C_Rules.IntArray.full v m v_data)
  ** (naive_C_Rules.IntArray.undef_full colors m)
  ** (naive_C_Rules.IntArray.full deg n degrees)
|--
  EX degrees_2 : (List Int),
  “ (deg ≠ (0 : Int)) ” &&
  “ ((-1) = (-1)) ” &&
  “ (3 <= n) ” &&
  “ (n <= 50) ” &&
  “ ((n - 1) <= m) ” &&
  “ (m <= 1225) ” &&
  “ (m = ((@Zlength (Int × Int)) (e))) ” &&
  “ (((@Zlength Int) (u_data)) = m) ” &&
  “ (((@Zlength Int) (v_data)) = m) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default)))))) ” &&
  “ (Pre n e) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (DegreePrefix n e m degrees_2) ” &&
  “ (PivotPrefix n degrees_2 (0 : Int)) ” &&
  “ forall (x : Int), ((((0 : Int) <= x) ∧ (x < n)) -> (((0 : Int) <= (Znth x degrees_2 (0 : Int))) ∧ ((Znth x degrees_2 (0 : Int)) <= (n - 1)))) ”
  &&  (naive_C_Rules.IntArray.full u m u_data)
  ** (naive_C_Rules.IntArray.full v m v_data)
  ** (naive_C_Rules.IntArray.undef_full colors m)
  ** (naive_C_Rules.IntArray.full deg n degrees_2)
) ∨
(
forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (degrees : (List Int)) (deg : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i >= m)) (PreH2 : (deg ≠ (0 : Int))) (PreH3 : (3 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((n - 1) <= m)) (PreH6 : (m <= 1225)) (PreH7 : (m = ((@Zlength (Int × Int)) (e)))) (PreH8 : (((@Zlength Int) (u_data)) = m)) (PreH9 : (((@Zlength Int) (v_data)) = m)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH11 : (Pre n e)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= m)) (PreH14 : (DegreePrefix n e i degrees)) (PreH15 : forall (x : Int), ((((0 : Int) <= x) ∧ (x < n)) -> (((0 : Int) <= (Znth x degrees (0 : Int))) ∧ ((Znth x degrees (0 : Int)) <= (2 * i))))) ,
  TT && emp 
|--
  “ forall (x : Int), ((((0 : Int) <= x) ∧ (x < n)) -> (((0 : Int) <= (Znth x degrees (0 : Int))) ∧ ((Znth x degrees (0 : Int)) <= (n - 1)))) ” &&
  “ (PivotPrefix n degrees (0 : Int)) ” &&
  “ (DegreePrefix n e m degrees) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_goal.solver_entail_wit_3 := by
  change canonical_solver_entail_wit_3
  unfold canonical_solver_entail_wit_3
  left
  intro e u_data v_data n m u v colors degrees deg i __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15
  intro heap hh
  have hm:i=m:=by omega
  have hd:DegreePrefix n e m degrees:=by rw[←hm];exact H14
  have hb:=degree_prefix_bound n e degrees H11 (by rw[←H7];exact hd)
  have hp:PivotPrefix n degrees 0:=by intro x hx;omega
  have hsp:
    (naive_C_Rules.IntArray.full u m u_data)
  ** (naive_C_Rules.IntArray.full v m v_data)
  ** (naive_C_Rules.IntArray.undef_full colors m)
  ** (naive_C_Rules.IntArray.full deg n degrees)
    |-- (naive_C_Rules.IntArray.full u m u_data)
  ** (naive_C_Rules.IntArray.full v m v_data)
  ** (naive_C_Rules.IntArray.undef_full colors m)
  ** (naive_C_Rules.IntArray.full deg n (degrees)) := by
    cancel
  have hp0 : (deg ≠ (0 : Int)) := by
    first | assumption | rfl | omega
  have hp1 : ((-1) = (-1)) := by
    first | assumption | rfl | omega
  have hp2 : (3 <= n) := by
    first | assumption | rfl | omega
  have hp3 : (n <= 50) := by
    first | assumption | rfl | omega
  have hp4 : ((n - 1) <= m) := by
    first | assumption | rfl | omega
  have hp5 : (m <= 1225) := by
    first | assumption | rfl | omega
  have hp6 : (m = ((@Zlength (Int × Int)) (e))) := by
    first | assumption | rfl | omega
  have hp7 : (((@Zlength Int) (u_data)) = m) := by
    first | assumption | rfl | omega
  have hp8 : (((@Zlength Int) (v_data)) = m) := by
    first | assumption | rfl | omega
  have hp9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default)))))) := by
    first | assumption | rfl | omega
  have hp10 : (Pre n e) := by
    first | assumption | rfl | omega
  have hp11 : ((0 : Int) <= (0 : Int)) := by
    first | assumption | rfl | omega
  have hp12 : ((0 : Int) <= n) := by
    first | assumption | rfl | omega
  have hp13 : (DegreePrefix n e m (degrees)) := by
    first | assumption | rfl | omega
  have hp14 : (PivotPrefix n (degrees) (0 : Int)) := by
    first | assumption | rfl | omega
  have hp15 : forall (x : Int), ((((0 : Int) <= x) ∧ (x < n)) -> (((0 : Int) <= (Znth x (degrees) (0 : Int))) ∧ ((Znth x (degrees) (0 : Int)) <= (n - 1)))) := by
    first | assumption | rfl | omega
  exact ⟨degrees,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_4 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (deg : Int) (pivot : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth i degrees (0 : Int)) >= (n - 1))) (PreH2 : (i < n)) (PreH3 : (deg ≠ (0 : Int))) (PreH4 : (pivot = (-1))) (PreH5 : (3 <= n)) (PreH6 : (n <= 50)) (PreH7 : ((n - 1) <= m)) (PreH8 : (m <= 1225)) (PreH9 : (m = ((@Zlength (Int × Int)) (e)))) (PreH10 : (((@Zlength Int) (u_data)) = m)) (PreH11 : (((@Zlength Int) (v_data)) = m)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH13 : (Pre n e)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) (PreH16 : (DegreePrefix n e m degrees)) (PreH17 : (PivotPrefix n degrees i)) (PreH18 : forall (x : Int), ((((0 : Int) <= x) ∧ (x < n)) -> (((0 : Int) <= (Znth x degrees (0 : Int))) ∧ ((Znth x degrees (0 : Int)) <= (n - 1))))) ,
  (naive_C_Rules.IntArray.full deg n degrees)
  ** (naive_C_Rules.IntArray.full u m u_data)
  ** (naive_C_Rules.IntArray.full v m v_data)
  ** (naive_C_Rules.IntArray.undef_full colors m)
|--
  EX degrees_2 : (List Int),
  “ (deg ≠ (0 : Int)) ” &&
  “ (pivot = (-1)) ” &&
  “ (3 <= n) ” &&
  “ (n <= 50) ” &&
  “ ((n - 1) <= m) ” &&
  “ (m <= 1225) ” &&
  “ (m = ((@Zlength (Int × Int)) (e))) ” &&
  “ (((@Zlength Int) (u_data)) = m) ” &&
  “ (((@Zlength Int) (v_data)) = m) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default)))))) ” &&
  “ (Pre n e) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (DegreePrefix n e m degrees_2) ” &&
  “ (PivotPrefix n degrees_2 (i + 1)) ” &&
  “ forall (x : Int), ((((0 : Int) <= x) ∧ (x < n)) -> (((0 : Int) <= (Znth x degrees_2 (0 : Int))) ∧ ((Znth x degrees_2 (0 : Int)) <= (n - 1)))) ”
  &&  (naive_C_Rules.IntArray.full u m u_data)
  ** (naive_C_Rules.IntArray.full v m v_data)
  ** (naive_C_Rules.IntArray.undef_full colors m)
  ** (naive_C_Rules.IntArray.full deg n degrees_2)
) ∨
(
forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (degrees : (List Int)) (deg : Int) (pivot : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth i degrees (0 : Int)) >= (n - 1))) (PreH2 : (i < n)) (PreH3 : (deg ≠ (0 : Int))) (PreH4 : (pivot = (-1))) (PreH5 : (3 <= n)) (PreH6 : (n <= 50)) (PreH7 : ((n - 1) <= m)) (PreH8 : (m <= 1225)) (PreH9 : (m = ((@Zlength (Int × Int)) (e)))) (PreH10 : (((@Zlength Int) (u_data)) = m)) (PreH11 : (((@Zlength Int) (v_data)) = m)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH13 : (Pre n e)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) (PreH16 : (DegreePrefix n e m degrees)) (PreH17 : (PivotPrefix n degrees i)) (PreH18 : forall (x : Int), ((((0 : Int) <= x) ∧ (x < n)) -> (((0 : Int) <= (Znth x degrees (0 : Int))) ∧ ((Znth x degrees (0 : Int)) <= (n - 1))))) ,
  TT && emp 
|--
  “ (PivotPrefix n degrees (i + 1)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_goal.solver_entail_wit_4 := by
  change canonical_solver_entail_wit_4
  unfold canonical_solver_entail_wit_4
  left
  intro e u_data v_data n m u v colors degrees deg pivot i __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18
  intro heap hh
  have hp:PivotPrefix n degrees (i+1):=by
    intro x hx
    by_cases he:x=i
    · rw[he];exact H1
    · exact H17 x (by omega)
  have hsp:
    (naive_C_Rules.IntArray.full deg n degrees)
  ** (naive_C_Rules.IntArray.full u m u_data)
  ** (naive_C_Rules.IntArray.full v m v_data)
  ** (naive_C_Rules.IntArray.undef_full colors m)
    |-- (naive_C_Rules.IntArray.full u m u_data)
  ** (naive_C_Rules.IntArray.full v m v_data)
  ** (naive_C_Rules.IntArray.undef_full colors m)
  ** (naive_C_Rules.IntArray.full deg n (degrees)) := by
    cancel
  have hp0 : (deg ≠ (0 : Int)) := by
    first | assumption | rfl | omega
  have hp1 : (pivot = (-1)) := by
    first | assumption | rfl | omega
  have hp2 : (3 <= n) := by
    first | assumption | rfl | omega
  have hp3 : (n <= 50) := by
    first | assumption | rfl | omega
  have hp4 : ((n - 1) <= m) := by
    first | assumption | rfl | omega
  have hp5 : (m <= 1225) := by
    first | assumption | rfl | omega
  have hp6 : (m = ((@Zlength (Int × Int)) (e))) := by
    first | assumption | rfl | omega
  have hp7 : (((@Zlength Int) (u_data)) = m) := by
    first | assumption | rfl | omega
  have hp8 : (((@Zlength Int) (v_data)) = m) := by
    first | assumption | rfl | omega
  have hp9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default)))))) := by
    first | assumption | rfl | omega
  have hp10 : (Pre n e) := by
    first | assumption | rfl | omega
  have hp11 : ((0 : Int) <= (i + 1)) := by
    first | assumption | rfl | omega
  have hp12 : ((i + 1) <= n) := by
    first | assumption | rfl | omega
  have hp13 : (DegreePrefix n e m (degrees)) := by
    first | assumption | rfl | omega
  have hp14 : (PivotPrefix n (degrees) (i + 1)) := by
    first | assumption | rfl | omega
  have hp15 : forall (x : Int), ((((0 : Int) <= x) ∧ (x < n)) -> (((0 : Int) <= (Znth x (degrees) (0 : Int))) ∧ ((Znth x (degrees) (0 : Int)) <= (n - 1)))) := by
    first | assumption | rfl | omega
  exact ⟨degrees,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_5_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (deg : Int) (pivot : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i >= n)) (PreH2 : (deg ≠ (0 : Int))) (PreH3 : (pivot = (-1))) (PreH4 : (3 <= n)) (PreH5 : (n <= 50)) (PreH6 : ((n - 1) <= m)) (PreH7 : (m <= 1225)) (PreH8 : (m = ((@Zlength (Int × Int)) (e)))) (PreH9 : (((@Zlength Int) (u_data)) = m)) (PreH10 : (((@Zlength Int) (v_data)) = m)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH12 : (Pre n e)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : (DegreePrefix n e m degrees)) (PreH16 : (PivotPrefix n degrees i)) (PreH17 : forall (x : Int), ((((0 : Int) <= x) ∧ (x < n)) -> (((0 : Int) <= (Znth x degrees (0 : Int))) ∧ ((Znth x degrees (0 : Int)) <= (n - 1))))) ,
  (naive_C_Rules.IntArray.full u m u_data)
  ** (naive_C_Rules.IntArray.full v m v_data)
  ** (naive_C_Rules.IntArray.undef_full colors m)
  ** (naive_C_Rules.IntArray.full deg n degrees)
|--
  EX degrees_2 : (List Int),
  “ (deg ≠ (0 : Int)) ” &&
  “ (3 <= n) ” &&
  “ (n <= 50) ” &&
  “ ((n - 1) <= m) ” &&
  “ (m <= 1225) ” &&
  “ (m = ((@Zlength (Int × Int)) (e))) ” &&
  “ (((@Zlength Int) (u_data)) = m) ” &&
  “ (((@Zlength Int) (v_data)) = m) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default)))))) ” &&
  “ (Pre n e) ” &&
  “ (DegreePrefix n e m degrees_2) ” &&
  “ (PivotChoice n degrees_2 pivot) ”
  &&  (naive_C_Rules.IntArray.full u m u_data)
  ** (naive_C_Rules.IntArray.full v m v_data)
  ** (naive_C_Rules.IntArray.undef_full colors m)
  ** (naive_C_Rules.IntArray.full deg n degrees_2)
) ∨
(
forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (degrees : (List Int)) (deg : Int) (pivot : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i >= n)) (PreH2 : (deg ≠ (0 : Int))) (PreH3 : (pivot = (-1))) (PreH4 : (3 <= n)) (PreH5 : (n <= 50)) (PreH6 : ((n - 1) <= m)) (PreH7 : (m <= 1225)) (PreH8 : (m = ((@Zlength (Int × Int)) (e)))) (PreH9 : (((@Zlength Int) (u_data)) = m)) (PreH10 : (((@Zlength Int) (v_data)) = m)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH12 : (Pre n e)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : (DegreePrefix n e m degrees)) (PreH16 : (PivotPrefix n degrees i)) (PreH17 : forall (x : Int), ((((0 : Int) <= x) ∧ (x < n)) -> (((0 : Int) <= (Znth x degrees (0 : Int))) ∧ ((Znth x degrees (0 : Int)) <= (n - 1))))) ,
  TT && emp 
|--
  “ (PivotChoice n degrees (-1)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_5_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_goal.solver_entail_wit_5_1 := by
  change canonical_solver_entail_wit_5_1
  unfold canonical_solver_entail_wit_5_1
  left
  intro e u_data v_data n m u v colors degrees deg pivot i __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17
  intro heap hh
  have hp:PivotChoice n degrees pivot:=by
    apply Or.inr
    refine ⟨H3,?_⟩
    have hi:i=n:=by omega
    simpa only[hi] using H16
  have hsp:
    (naive_C_Rules.IntArray.full u m u_data)
  ** (naive_C_Rules.IntArray.full v m v_data)
  ** (naive_C_Rules.IntArray.undef_full colors m)
  ** (naive_C_Rules.IntArray.full deg n degrees)
    |-- (naive_C_Rules.IntArray.full u m u_data)
  ** (naive_C_Rules.IntArray.full v m v_data)
  ** (naive_C_Rules.IntArray.undef_full colors m)
  ** (naive_C_Rules.IntArray.full deg n (degrees)) := by
    cancel
  have hp0 : (deg ≠ (0 : Int)) := by
    first | assumption | rfl | omega
  have hp1 : (3 <= n) := by
    first | assumption | rfl | omega
  have hp2 : (n <= 50) := by
    first | assumption | rfl | omega
  have hp3 : ((n - 1) <= m) := by
    first | assumption | rfl | omega
  have hp4 : (m <= 1225) := by
    first | assumption | rfl | omega
  have hp5 : (m = ((@Zlength (Int × Int)) (e))) := by
    first | assumption | rfl | omega
  have hp6 : (((@Zlength Int) (u_data)) = m) := by
    first | assumption | rfl | omega
  have hp7 : (((@Zlength Int) (v_data)) = m) := by
    first | assumption | rfl | omega
  have hp8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default)))))) := by
    first | assumption | rfl | omega
  have hp9 : (Pre n e) := by
    first | assumption | rfl | omega
  have hp10 : (DegreePrefix n e m (degrees)) := by
    first | assumption | rfl | omega
  have hp11 : (PivotChoice n (degrees) pivot) := by
    first | assumption | rfl | omega
  exact ⟨degrees,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_5_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (deg : Int) (pivot : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth i degrees (0 : Int)) < (n - 1))) (PreH2 : (i < n)) (PreH3 : (deg ≠ (0 : Int))) (PreH4 : (pivot = (-1))) (PreH5 : (3 <= n)) (PreH6 : (n <= 50)) (PreH7 : ((n - 1) <= m)) (PreH8 : (m <= 1225)) (PreH9 : (m = ((@Zlength (Int × Int)) (e)))) (PreH10 : (((@Zlength Int) (u_data)) = m)) (PreH11 : (((@Zlength Int) (v_data)) = m)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH13 : (Pre n e)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) (PreH16 : (DegreePrefix n e m degrees)) (PreH17 : (PivotPrefix n degrees i)) (PreH18 : forall (x : Int), ((((0 : Int) <= x) ∧ (x < n)) -> (((0 : Int) <= (Znth x degrees (0 : Int))) ∧ ((Znth x degrees (0 : Int)) <= (n - 1))))) ,
  (naive_C_Rules.IntArray.full deg n degrees)
  ** (naive_C_Rules.IntArray.full u m u_data)
  ** (naive_C_Rules.IntArray.full v m v_data)
  ** (naive_C_Rules.IntArray.undef_full colors m)
|--
  EX degrees_2 : (List Int),
  “ (deg ≠ (0 : Int)) ” &&
  “ (3 <= n) ” &&
  “ (n <= 50) ” &&
  “ ((n - 1) <= m) ” &&
  “ (m <= 1225) ” &&
  “ (m = ((@Zlength (Int × Int)) (e))) ” &&
  “ (((@Zlength Int) (u_data)) = m) ” &&
  “ (((@Zlength Int) (v_data)) = m) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default)))))) ” &&
  “ (Pre n e) ” &&
  “ (DegreePrefix n e m degrees_2) ” &&
  “ (PivotChoice n degrees_2 i) ”
  &&  (naive_C_Rules.IntArray.full u m u_data)
  ** (naive_C_Rules.IntArray.full v m v_data)
  ** (naive_C_Rules.IntArray.undef_full colors m)
  ** (naive_C_Rules.IntArray.full deg n degrees_2)
) ∨
(
forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (degrees : (List Int)) (deg : Int) (pivot : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth i degrees (0 : Int)) < (n - 1))) (PreH2 : (i < n)) (PreH3 : (deg ≠ (0 : Int))) (PreH4 : (pivot = (-1))) (PreH5 : (3 <= n)) (PreH6 : (n <= 50)) (PreH7 : ((n - 1) <= m)) (PreH8 : (m <= 1225)) (PreH9 : (m = ((@Zlength (Int × Int)) (e)))) (PreH10 : (((@Zlength Int) (u_data)) = m)) (PreH11 : (((@Zlength Int) (v_data)) = m)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH13 : (Pre n e)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) (PreH16 : (DegreePrefix n e m degrees)) (PreH17 : (PivotPrefix n degrees i)) (PreH18 : forall (x : Int), ((((0 : Int) <= x) ∧ (x < n)) -> (((0 : Int) <= (Znth x degrees (0 : Int))) ∧ ((Znth x degrees (0 : Int)) <= (n - 1))))) ,
  TT && emp 
|--
  “ (PivotChoice n degrees i) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_5_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_goal.solver_entail_wit_5_2 := by
  change canonical_solver_entail_wit_5_2
  unfold canonical_solver_entail_wit_5_2
  left
  intro e u_data v_data n m u v colors degrees deg pivot i __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18
  intro heap hh
  have hp:PivotChoice n degrees i:=Or.inl ⟨⟨H14,H2⟩,H1,H17⟩
  have hsp:
    (naive_C_Rules.IntArray.full deg n degrees)
  ** (naive_C_Rules.IntArray.full u m u_data)
  ** (naive_C_Rules.IntArray.full v m v_data)
  ** (naive_C_Rules.IntArray.undef_full colors m)
    |-- (naive_C_Rules.IntArray.full u m u_data)
  ** (naive_C_Rules.IntArray.full v m v_data)
  ** (naive_C_Rules.IntArray.undef_full colors m)
  ** (naive_C_Rules.IntArray.full deg n (degrees)) := by
    cancel
  have hp0 : (deg ≠ (0 : Int)) := by
    first | assumption | rfl | omega
  have hp1 : (3 <= n) := by
    first | assumption | rfl | omega
  have hp2 : (n <= 50) := by
    first | assumption | rfl | omega
  have hp3 : ((n - 1) <= m) := by
    first | assumption | rfl | omega
  have hp4 : (m <= 1225) := by
    first | assumption | rfl | omega
  have hp5 : (m = ((@Zlength (Int × Int)) (e))) := by
    first | assumption | rfl | omega
  have hp6 : (((@Zlength Int) (u_data)) = m) := by
    first | assumption | rfl | omega
  have hp7 : (((@Zlength Int) (v_data)) = m) := by
    first | assumption | rfl | omega
  have hp8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default)))))) := by
    first | assumption | rfl | omega
  have hp9 : (Pre n e) := by
    first | assumption | rfl | omega
  have hp10 : (DegreePrefix n e m (degrees)) := by
    first | assumption | rfl | omega
  have hp11 : (PivotChoice n (degrees) i) := by
    first | assumption | rfl | omega
  exact ⟨degrees,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_6 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (deg : Int) (pivot : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (pivot >= (0 : Int))) (PreH2 : (deg ≠ (0 : Int))) (PreH3 : (3 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((n - 1) <= m)) (PreH6 : (m <= 1225)) (PreH7 : (m = ((@Zlength (Int × Int)) (e)))) (PreH8 : (((@Zlength Int) (u_data)) = m)) (PreH9 : (((@Zlength Int) (v_data)) = m)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH11 : (Pre n e)) (PreH12 : (DegreePrefix n e m degrees)) (PreH13 : (PivotChoice n degrees pivot)) ,
  (naive_C_Rules.IntArray.full u m u_data)
  ** (naive_C_Rules.IntArray.full v m v_data)
  ** (naive_C_Rules.IntArray.undef_full colors m)
  ** (naive_C_Rules.IntArray.full deg n degrees)
|--
  EX degrees_2 : (List Int), EX labels : (List Int),
  “ (deg ≠ (0 : Int)) ” &&
  “ (2 = 2) ” &&
  “ ((0 : Int) <= pivot) ” &&
  “ (pivot < n) ” &&
  “ (3 <= n) ” &&
  “ (n <= 50) ” &&
  “ ((n - 1) <= m) ” &&
  “ (m <= 1225) ” &&
  “ (m = ((@Zlength (Int × Int)) (e))) ” &&
  “ (((@Zlength Int) (u_data)) = m) ” &&
  “ (((@Zlength Int) (v_data)) = m) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default)))))) ” &&
  “ (Pre n e) ” &&
  “ (DegreePrefix n e m degrees_2) ” &&
  “ (PivotChoice n degrees_2 pivot) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (PivotColorPrefix e pivot (0 : Int) labels) ”
  &&  (naive_C_Rules.IntArray.full u m u_data)
  ** (naive_C_Rules.IntArray.full v m v_data)
  ** (naive_C_Rules.IntArray.seg colors (0 : Int) (0 : Int) labels)
  ** (naive_C_Rules.IntArray.undef_seg colors (0 : Int) m)
  ** (naive_C_Rules.IntArray.full deg n degrees_2)
) ∨
(
forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (degrees : (List Int)) (deg : Int) (pivot : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (pivot >= (0 : Int))) (PreH2 : (deg ≠ (0 : Int))) (PreH3 : (3 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((n - 1) <= m)) (PreH6 : (m <= 1225)) (PreH7 : (m = ((@Zlength (Int × Int)) (e)))) (PreH8 : (((@Zlength Int) (u_data)) = m)) (PreH9 : (((@Zlength Int) (v_data)) = m)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH11 : (Pre n e)) (PreH12 : (DegreePrefix n e m degrees)) (PreH13 : (PivotChoice n degrees pivot)) ,
  TT && emp 
|--
  “ (PivotColorPrefix e pivot (0 : Int) (@List.nil Int)) ” &&
  “ (pivot < n) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_6 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_goal.solver_entail_wit_6 := by
  change canonical_solver_entail_wit_6
  unfold canonical_solver_entail_wit_6
  left
  intro e u_data v_data n m u v colors degrees deg pivot __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13
  intro heap hh
  have hbound:pivot<n:=by
    rcases H13 with ⟨h,_,_⟩|⟨h,_⟩
    · exact h.2
    · omega
  have hp:PivotColorPrefix e pivot 0 []:=⟨rfl,by intro j hj;omega⟩
  have hsp:
    (naive_C_Rules.IntArray.full u m u_data)
  ** (naive_C_Rules.IntArray.full v m v_data)
  ** (naive_C_Rules.IntArray.undef_full colors m)
  ** (naive_C_Rules.IntArray.full deg n degrees)
    |-- (naive_C_Rules.IntArray.full u m u_data)
  ** (naive_C_Rules.IntArray.full v m v_data)
  ** (naive_C_Rules.IntArray.seg colors (0 : Int) (0 : Int) (([]:List Int)))
  ** (naive_C_Rules.IntArray.undef_seg colors (0 : Int) m)
  ** (naive_C_Rules.IntArray.full deg n (degrees)) := by
    sep_apply naive_C_Rules.IntArray.undef_full_to_undef_seg colors m
    have hem:emp |-- naive_C_Rules.IntArray.seg colors 0 0 []:=by
      intro state hh
      exact (naive_C_Rules.IntArray.seg_empty colors 0 0).2 state ⟨rfl,hh⟩
    cancel
    exact hem
  have hp0 : (deg ≠ (0 : Int)) := by
    first | assumption | rfl | omega
  have hp1 : (2 = 2) := by
    first | assumption | rfl | omega
  have hp2 : ((0 : Int) <= pivot) := by
    first | assumption | rfl | omega
  have hp3 : (pivot < n) := by
    first | assumption | rfl | omega
  have hp4 : (3 <= n) := by
    first | assumption | rfl | omega
  have hp5 : (n <= 50) := by
    first | assumption | rfl | omega
  have hp6 : ((n - 1) <= m) := by
    first | assumption | rfl | omega
  have hp7 : (m <= 1225) := by
    first | assumption | rfl | omega
  have hp8 : (m = ((@Zlength (Int × Int)) (e))) := by
    first | assumption | rfl | omega
  have hp9 : (((@Zlength Int) (u_data)) = m) := by
    first | assumption | rfl | omega
  have hp10 : (((@Zlength Int) (v_data)) = m) := by
    first | assumption | rfl | omega
  have hp11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default)))))) := by
    first | assumption | rfl | omega
  have hp12 : (Pre n e) := by
    first | assumption | rfl | omega
  have hp13 : (DegreePrefix n e m (degrees)) := by
    first | assumption | rfl | omega
  have hp14 : (PivotChoice n (degrees) pivot) := by
    first | assumption | rfl | omega
  have hp15 : ((0 : Int) <= (0 : Int)) := by
    first | assumption | rfl | omega
  have hp16 : ((0 : Int) <= m) := by
    first | assumption | rfl | omega
  have hp17 : (PivotColorPrefix e pivot (0 : Int) (([]:List Int))) := by
    first | assumption | rfl | omega
  exact ⟨degrees,([]:List Int),hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_7_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth i v_data (0 : Int)) = pivot)) (PreH2 : ((Znth i u_data (0 : Int)) ≠ pivot)) (PreH3 : (i < m)) (PreH4 : (deg ≠ (0 : Int))) (PreH5 : (kinds = 2)) (PreH6 : ((0 : Int) <= pivot)) (PreH7 : (pivot < n)) (PreH8 : (3 <= n)) (PreH9 : (n <= 50)) (PreH10 : ((n - 1) <= m)) (PreH11 : (m <= 1225)) (PreH12 : (m = ((@Zlength (Int × Int)) (e)))) (PreH13 : (((@Zlength Int) (u_data)) = m)) (PreH14 : (((@Zlength Int) (v_data)) = m)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH16 : (Pre n e)) (PreH17 : (DegreePrefix n e m degrees)) (PreH18 : (PivotChoice n degrees pivot)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= m)) (PreH21 : (PivotColorPrefix e pivot i labels)) ,
  (naive_C_Rules.IntArray.seg colors (0 : Int) (i + 1) (labels ++ (1 :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg colors (i + 1) m)
  ** (naive_C_Rules.IntArray.full v m v_data)
  ** (naive_C_Rules.IntArray.full u m u_data)
  ** (naive_C_Rules.IntArray.full deg n degrees)
|--
  EX degrees_2 : (List Int), EX labels_2 : (List Int),
  “ (deg ≠ (0 : Int)) ” &&
  “ (kinds = 2) ” &&
  “ ((0 : Int) <= pivot) ” &&
  “ (pivot < n) ” &&
  “ (3 <= n) ” &&
  “ (n <= 50) ” &&
  “ ((n - 1) <= m) ” &&
  “ (m <= 1225) ” &&
  “ (m = ((@Zlength (Int × Int)) (e))) ” &&
  “ (((@Zlength Int) (u_data)) = m) ” &&
  “ (((@Zlength Int) (v_data)) = m) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default)))))) ” &&
  “ (Pre n e) ” &&
  “ (DegreePrefix n e m degrees_2) ” &&
  “ (PivotChoice n degrees_2 pivot) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= m) ” &&
  “ (PivotColorPrefix e pivot (i + 1) labels_2) ”
  &&  (naive_C_Rules.IntArray.full u m u_data)
  ** (naive_C_Rules.IntArray.full v m v_data)
  ** (naive_C_Rules.IntArray.seg colors (0 : Int) (i + 1) labels_2)
  ** (naive_C_Rules.IntArray.undef_seg colors (i + 1) m)
  ** (naive_C_Rules.IntArray.full deg n degrees_2)
) ∨
(
forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth i v_data (0 : Int)) = pivot)) (PreH2 : ((Znth i u_data (0 : Int)) ≠ pivot)) (PreH3 : (i < m)) (PreH4 : (deg ≠ (0 : Int))) (PreH5 : (kinds = 2)) (PreH6 : ((0 : Int) <= pivot)) (PreH7 : (pivot < n)) (PreH8 : (3 <= n)) (PreH9 : (n <= 50)) (PreH10 : ((n - 1) <= m)) (PreH11 : (m <= 1225)) (PreH12 : (m = ((@Zlength (Int × Int)) (e)))) (PreH13 : (((@Zlength Int) (u_data)) = m)) (PreH14 : (((@Zlength Int) (v_data)) = m)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH16 : (Pre n e)) (PreH17 : (DegreePrefix n e m degrees)) (PreH18 : (PivotChoice n degrees pivot)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= m)) (PreH21 : (PivotColorPrefix e pivot i labels)) ,
  TT && emp 
|--
  “ (PivotColorPrefix e pivot (i + 1) (labels ++ (1 :: (@List.nil Int)))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_7_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_goal.solver_entail_wit_7_1 := by
  change canonical_solver_entail_wit_7_1
  unfold canonical_solver_entail_wit_7_1
  left
  intro e u_data v_data n m u v colors degrees labels deg kinds pivot i __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21
  intro heap hh
  have ha:=H15 i (by omega)
  have he:Znth i e (0,0)=(Znth i u_data 0,Znth i v_data 0):=by
    have hd:=ListLib.Znth_indep e i __default (0,0) (by omega)
    change Znth i e __default=Znth i e (0,0) at hd
    rw[←hd]
    exact Prod.ext ha.1.2.symm ha.2.symm
  have hinc:incidentB pivot (Znth i e (0,0))=true:=by
    apply (incidentB_iff _ _).mpr
    rw[he]
    unfold Incident
    dsimp only
    omega
  have hp:=pivot_color_step e pivot i 1 labels H21 (by rw[if_pos hinc])
  have hsp:
    (naive_C_Rules.IntArray.seg colors (0 : Int) (i + 1) (labels ++ (1 :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg colors (i + 1) m)
  ** (naive_C_Rules.IntArray.full v m v_data)
  ** (naive_C_Rules.IntArray.full u m u_data)
  ** (naive_C_Rules.IntArray.full deg n degrees)
    |-- (naive_C_Rules.IntArray.full u m u_data)
  ** (naive_C_Rules.IntArray.full v m v_data)
  ** (naive_C_Rules.IntArray.seg colors (0 : Int) (i + 1) (labels++[1]))
  ** (naive_C_Rules.IntArray.undef_seg colors (i + 1) m)
  ** (naive_C_Rules.IntArray.full deg n (degrees)) := by
    cancel
  have hp0 : (deg ≠ (0 : Int)) := by
    first | assumption | rfl | omega
  have hp1 : (kinds = 2) := by
    first | assumption | rfl | omega
  have hp2 : ((0 : Int) <= pivot) := by
    first | assumption | rfl | omega
  have hp3 : (pivot < n) := by
    first | assumption | rfl | omega
  have hp4 : (3 <= n) := by
    first | assumption | rfl | omega
  have hp5 : (n <= 50) := by
    first | assumption | rfl | omega
  have hp6 : ((n - 1) <= m) := by
    first | assumption | rfl | omega
  have hp7 : (m <= 1225) := by
    first | assumption | rfl | omega
  have hp8 : (m = ((@Zlength (Int × Int)) (e))) := by
    first | assumption | rfl | omega
  have hp9 : (((@Zlength Int) (u_data)) = m) := by
    first | assumption | rfl | omega
  have hp10 : (((@Zlength Int) (v_data)) = m) := by
    first | assumption | rfl | omega
  have hp11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default)))))) := by
    first | assumption | rfl | omega
  have hp12 : (Pre n e) := by
    first | assumption | rfl | omega
  have hp13 : (DegreePrefix n e m (degrees)) := by
    first | assumption | rfl | omega
  have hp14 : (PivotChoice n (degrees) pivot) := by
    first | assumption | rfl | omega
  have hp15 : ((0 : Int) <= (i + 1)) := by
    first | assumption | rfl | omega
  have hp16 : ((i + 1) <= m) := by
    first | assumption | rfl | omega
  have hp17 : (PivotColorPrefix e pivot (i + 1) (labels++[1])) := by
    first | assumption | rfl | omega
  exact ⟨degrees,labels++[1],hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_7_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth i u_data (0 : Int)) = pivot)) (PreH2 : (i < m)) (PreH3 : (deg ≠ (0 : Int))) (PreH4 : (kinds = 2)) (PreH5 : ((0 : Int) <= pivot)) (PreH6 : (pivot < n)) (PreH7 : (3 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((n - 1) <= m)) (PreH10 : (m <= 1225)) (PreH11 : (m = ((@Zlength (Int × Int)) (e)))) (PreH12 : (((@Zlength Int) (u_data)) = m)) (PreH13 : (((@Zlength Int) (v_data)) = m)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH15 : (Pre n e)) (PreH16 : (DegreePrefix n e m degrees)) (PreH17 : (PivotChoice n degrees pivot)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= m)) (PreH20 : (PivotColorPrefix e pivot i labels)) ,
  (naive_C_Rules.IntArray.seg colors (0 : Int) (i + 1) (labels ++ (1 :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg colors (i + 1) m)
  ** (naive_C_Rules.IntArray.full u m u_data)
  ** (naive_C_Rules.IntArray.full v m v_data)
  ** (naive_C_Rules.IntArray.full deg n degrees)
|--
  EX degrees_2 : (List Int), EX labels_2 : (List Int),
  “ (deg ≠ (0 : Int)) ” &&
  “ (kinds = 2) ” &&
  “ ((0 : Int) <= pivot) ” &&
  “ (pivot < n) ” &&
  “ (3 <= n) ” &&
  “ (n <= 50) ” &&
  “ ((n - 1) <= m) ” &&
  “ (m <= 1225) ” &&
  “ (m = ((@Zlength (Int × Int)) (e))) ” &&
  “ (((@Zlength Int) (u_data)) = m) ” &&
  “ (((@Zlength Int) (v_data)) = m) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default)))))) ” &&
  “ (Pre n e) ” &&
  “ (DegreePrefix n e m degrees_2) ” &&
  “ (PivotChoice n degrees_2 pivot) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= m) ” &&
  “ (PivotColorPrefix e pivot (i + 1) labels_2) ”
  &&  (naive_C_Rules.IntArray.full u m u_data)
  ** (naive_C_Rules.IntArray.full v m v_data)
  ** (naive_C_Rules.IntArray.seg colors (0 : Int) (i + 1) labels_2)
  ** (naive_C_Rules.IntArray.undef_seg colors (i + 1) m)
  ** (naive_C_Rules.IntArray.full deg n degrees_2)
) ∨
(
forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth i u_data (0 : Int)) = pivot)) (PreH2 : (i < m)) (PreH3 : (deg ≠ (0 : Int))) (PreH4 : (kinds = 2)) (PreH5 : ((0 : Int) <= pivot)) (PreH6 : (pivot < n)) (PreH7 : (3 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((n - 1) <= m)) (PreH10 : (m <= 1225)) (PreH11 : (m = ((@Zlength (Int × Int)) (e)))) (PreH12 : (((@Zlength Int) (u_data)) = m)) (PreH13 : (((@Zlength Int) (v_data)) = m)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH15 : (Pre n e)) (PreH16 : (DegreePrefix n e m degrees)) (PreH17 : (PivotChoice n degrees pivot)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= m)) (PreH20 : (PivotColorPrefix e pivot i labels)) ,
  TT && emp 
|--
  “ (PivotColorPrefix e pivot (i + 1) (labels ++ (1 :: (@List.nil Int)))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_7_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_goal.solver_entail_wit_7_2 := by
  change canonical_solver_entail_wit_7_2
  unfold canonical_solver_entail_wit_7_2
  left
  intro e u_data v_data n m u v colors degrees labels deg kinds pivot i __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20
  intro heap hh
  have ha:=H14 i (by omega)
  have he:Znth i e (0,0)=(Znth i u_data 0,Znth i v_data 0):=by
    have hd:=ListLib.Znth_indep e i __default (0,0) (by omega)
    change Znth i e __default=Znth i e (0,0) at hd
    rw[←hd]
    exact Prod.ext ha.1.2.symm ha.2.symm
  have hinc:incidentB pivot (Znth i e (0,0))=true:=by
    apply (incidentB_iff _ _).mpr
    rw[he]
    unfold Incident
    dsimp only
    omega
  have hp:=pivot_color_step e pivot i 1 labels H20 (by rw[if_pos hinc])
  have hsp:
    (naive_C_Rules.IntArray.seg colors (0 : Int) (i + 1) (labels ++ (1 :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg colors (i + 1) m)
  ** (naive_C_Rules.IntArray.full u m u_data)
  ** (naive_C_Rules.IntArray.full v m v_data)
  ** (naive_C_Rules.IntArray.full deg n degrees)
    |-- (naive_C_Rules.IntArray.full u m u_data)
  ** (naive_C_Rules.IntArray.full v m v_data)
  ** (naive_C_Rules.IntArray.seg colors (0 : Int) (i + 1) (labels++[1]))
  ** (naive_C_Rules.IntArray.undef_seg colors (i + 1) m)
  ** (naive_C_Rules.IntArray.full deg n (degrees)) := by
    cancel
  have hp0 : (deg ≠ (0 : Int)) := by
    first | assumption | rfl | omega
  have hp1 : (kinds = 2) := by
    first | assumption | rfl | omega
  have hp2 : ((0 : Int) <= pivot) := by
    first | assumption | rfl | omega
  have hp3 : (pivot < n) := by
    first | assumption | rfl | omega
  have hp4 : (3 <= n) := by
    first | assumption | rfl | omega
  have hp5 : (n <= 50) := by
    first | assumption | rfl | omega
  have hp6 : ((n - 1) <= m) := by
    first | assumption | rfl | omega
  have hp7 : (m <= 1225) := by
    first | assumption | rfl | omega
  have hp8 : (m = ((@Zlength (Int × Int)) (e))) := by
    first | assumption | rfl | omega
  have hp9 : (((@Zlength Int) (u_data)) = m) := by
    first | assumption | rfl | omega
  have hp10 : (((@Zlength Int) (v_data)) = m) := by
    first | assumption | rfl | omega
  have hp11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default)))))) := by
    first | assumption | rfl | omega
  have hp12 : (Pre n e) := by
    first | assumption | rfl | omega
  have hp13 : (DegreePrefix n e m (degrees)) := by
    first | assumption | rfl | omega
  have hp14 : (PivotChoice n (degrees) pivot) := by
    first | assumption | rfl | omega
  have hp15 : ((0 : Int) <= (i + 1)) := by
    first | assumption | rfl | omega
  have hp16 : ((i + 1) <= m) := by
    first | assumption | rfl | omega
  have hp17 : (PivotColorPrefix e pivot (i + 1) (labels++[1])) := by
    first | assumption | rfl | omega
  exact ⟨degrees,labels++[1],hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_7_3 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth i v_data (0 : Int)) ≠ pivot)) (PreH2 : ((Znth i u_data (0 : Int)) ≠ pivot)) (PreH3 : (i < m)) (PreH4 : (deg ≠ (0 : Int))) (PreH5 : (kinds = 2)) (PreH6 : ((0 : Int) <= pivot)) (PreH7 : (pivot < n)) (PreH8 : (3 <= n)) (PreH9 : (n <= 50)) (PreH10 : ((n - 1) <= m)) (PreH11 : (m <= 1225)) (PreH12 : (m = ((@Zlength (Int × Int)) (e)))) (PreH13 : (((@Zlength Int) (u_data)) = m)) (PreH14 : (((@Zlength Int) (v_data)) = m)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH16 : (Pre n e)) (PreH17 : (DegreePrefix n e m degrees)) (PreH18 : (PivotChoice n degrees pivot)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= m)) (PreH21 : (PivotColorPrefix e pivot i labels)) ,
  (naive_C_Rules.IntArray.seg colors (0 : Int) (i + 1) (labels ++ (2 :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg colors (i + 1) m)
  ** (naive_C_Rules.IntArray.full v m v_data)
  ** (naive_C_Rules.IntArray.full u m u_data)
  ** (naive_C_Rules.IntArray.full deg n degrees)
|--
  EX degrees_2 : (List Int), EX labels_2 : (List Int),
  “ (deg ≠ (0 : Int)) ” &&
  “ (kinds = 2) ” &&
  “ ((0 : Int) <= pivot) ” &&
  “ (pivot < n) ” &&
  “ (3 <= n) ” &&
  “ (n <= 50) ” &&
  “ ((n - 1) <= m) ” &&
  “ (m <= 1225) ” &&
  “ (m = ((@Zlength (Int × Int)) (e))) ” &&
  “ (((@Zlength Int) (u_data)) = m) ” &&
  “ (((@Zlength Int) (v_data)) = m) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default)))))) ” &&
  “ (Pre n e) ” &&
  “ (DegreePrefix n e m degrees_2) ” &&
  “ (PivotChoice n degrees_2 pivot) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= m) ” &&
  “ (PivotColorPrefix e pivot (i + 1) labels_2) ”
  &&  (naive_C_Rules.IntArray.full u m u_data)
  ** (naive_C_Rules.IntArray.full v m v_data)
  ** (naive_C_Rules.IntArray.seg colors (0 : Int) (i + 1) labels_2)
  ** (naive_C_Rules.IntArray.undef_seg colors (i + 1) m)
  ** (naive_C_Rules.IntArray.full deg n degrees_2)
) ∨
(
forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth i v_data (0 : Int)) ≠ pivot)) (PreH2 : ((Znth i u_data (0 : Int)) ≠ pivot)) (PreH3 : (i < m)) (PreH4 : (deg ≠ (0 : Int))) (PreH5 : (kinds = 2)) (PreH6 : ((0 : Int) <= pivot)) (PreH7 : (pivot < n)) (PreH8 : (3 <= n)) (PreH9 : (n <= 50)) (PreH10 : ((n - 1) <= m)) (PreH11 : (m <= 1225)) (PreH12 : (m = ((@Zlength (Int × Int)) (e)))) (PreH13 : (((@Zlength Int) (u_data)) = m)) (PreH14 : (((@Zlength Int) (v_data)) = m)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH16 : (Pre n e)) (PreH17 : (DegreePrefix n e m degrees)) (PreH18 : (PivotChoice n degrees pivot)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= m)) (PreH21 : (PivotColorPrefix e pivot i labels)) ,
  TT && emp 
|--
  “ (PivotColorPrefix e pivot (i + 1) (labels ++ (2 :: (@List.nil Int)))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_7_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_goal.solver_entail_wit_7_3 := by
  change canonical_solver_entail_wit_7_3
  unfold canonical_solver_entail_wit_7_3
  left
  intro e u_data v_data n m u v colors degrees labels deg kinds pivot i __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21
  intro heap hh
  have ha:=H15 i (by omega)
  have he:Znth i e (0,0)=(Znth i u_data 0,Znth i v_data 0):=by
    have hd:=ListLib.Znth_indep e i __default (0,0) (by omega)
    change Znth i e __default=Znth i e (0,0) at hd
    rw[←hd]
    exact Prod.ext ha.1.2.symm ha.2.symm
  have hinc:incidentB pivot (Znth i e (0,0))≠true:=by
    intro hh
    have hi:=(incidentB_iff _ _).mp hh
    rw[he] at hi
    unfold Incident at hi
    dsimp only at hi
    omega
  have hp:=pivot_color_step e pivot i 2 labels H21 (by rw[if_neg hinc])
  have hsp:
    (naive_C_Rules.IntArray.seg colors (0 : Int) (i + 1) (labels ++ (2 :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg colors (i + 1) m)
  ** (naive_C_Rules.IntArray.full v m v_data)
  ** (naive_C_Rules.IntArray.full u m u_data)
  ** (naive_C_Rules.IntArray.full deg n degrees)
    |-- (naive_C_Rules.IntArray.full u m u_data)
  ** (naive_C_Rules.IntArray.full v m v_data)
  ** (naive_C_Rules.IntArray.seg colors (0 : Int) (i + 1) (labels++[2]))
  ** (naive_C_Rules.IntArray.undef_seg colors (i + 1) m)
  ** (naive_C_Rules.IntArray.full deg n (degrees)) := by
    cancel
  have hp0 : (deg ≠ (0 : Int)) := by
    first | assumption | rfl | omega
  have hp1 : (kinds = 2) := by
    first | assumption | rfl | omega
  have hp2 : ((0 : Int) <= pivot) := by
    first | assumption | rfl | omega
  have hp3 : (pivot < n) := by
    first | assumption | rfl | omega
  have hp4 : (3 <= n) := by
    first | assumption | rfl | omega
  have hp5 : (n <= 50) := by
    first | assumption | rfl | omega
  have hp6 : ((n - 1) <= m) := by
    first | assumption | rfl | omega
  have hp7 : (m <= 1225) := by
    first | assumption | rfl | omega
  have hp8 : (m = ((@Zlength (Int × Int)) (e))) := by
    first | assumption | rfl | omega
  have hp9 : (((@Zlength Int) (u_data)) = m) := by
    first | assumption | rfl | omega
  have hp10 : (((@Zlength Int) (v_data)) = m) := by
    first | assumption | rfl | omega
  have hp11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default)))))) := by
    first | assumption | rfl | omega
  have hp12 : (Pre n e) := by
    first | assumption | rfl | omega
  have hp13 : (DegreePrefix n e m (degrees)) := by
    first | assumption | rfl | omega
  have hp14 : (PivotChoice n (degrees) pivot) := by
    first | assumption | rfl | omega
  have hp15 : ((0 : Int) <= (i + 1)) := by
    first | assumption | rfl | omega
  have hp16 : ((i + 1) <= m) := by
    first | assumption | rfl | omega
  have hp17 : (PivotColorPrefix e pivot (i + 1) (labels++[2])) := by
    first | assumption | rfl | omega
  exact ⟨degrees,labels++[2],hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_8 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (deg : Int) (pivot : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (pivot < (0 : Int))) (PreH2 : (deg ≠ (0 : Int))) (PreH3 : (3 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((n - 1) <= m)) (PreH6 : (m <= 1225)) (PreH7 : (m = ((@Zlength (Int × Int)) (e)))) (PreH8 : (((@Zlength Int) (u_data)) = m)) (PreH9 : (((@Zlength Int) (v_data)) = m)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH11 : (Pre n e)) (PreH12 : (DegreePrefix n e m degrees)) (PreH13 : (PivotChoice n degrees pivot)) ,
  (naive_C_Rules.IntArray.full u m u_data)
  ** (naive_C_Rules.IntArray.full v m v_data)
  ** (naive_C_Rules.IntArray.undef_full colors m)
  ** (naive_C_Rules.IntArray.full deg n degrees)
|--
  EX degrees_2 : (List Int), EX labels : (List Int),
  “ (deg ≠ (0 : Int)) ” &&
  “ (3 = 3) ” &&
  “ (pivot = (-1)) ” &&
  “ (3 <= n) ” &&
  “ (n <= 50) ” &&
  “ ((n - 1) <= m) ” &&
  “ (m <= 1225) ” &&
  “ (m = ((@Zlength (Int × Int)) (e))) ” &&
  “ (((@Zlength Int) (u_data)) = m) ” &&
  “ (((@Zlength Int) (v_data)) = m) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default)))))) ” &&
  “ (Pre n e) ” &&
  “ (DegreePrefix n e m degrees_2) ” &&
  “ (PivotChoice n degrees_2 pivot) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (1 = 1) ” &&
  “ (CompleteColorPrefix e (0 : Int) 1 labels) ”
  &&  (naive_C_Rules.IntArray.full u m u_data)
  ** (naive_C_Rules.IntArray.full v m v_data)
  ** (naive_C_Rules.IntArray.seg colors (0 : Int) (0 : Int) labels)
  ** (naive_C_Rules.IntArray.undef_seg colors (0 : Int) m)
  ** (naive_C_Rules.IntArray.full deg n degrees_2)
) ∨
(
forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (degrees : (List Int)) (deg : Int) (pivot : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (pivot < (0 : Int))) (PreH2 : (deg ≠ (0 : Int))) (PreH3 : (3 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((n - 1) <= m)) (PreH6 : (m <= 1225)) (PreH7 : (m = ((@Zlength (Int × Int)) (e)))) (PreH8 : (((@Zlength Int) (u_data)) = m)) (PreH9 : (((@Zlength Int) (v_data)) = m)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH11 : (Pre n e)) (PreH12 : (DegreePrefix n e m degrees)) (PreH13 : (PivotChoice n degrees pivot)) ,
  TT && emp 
|--
  “ (CompleteColorPrefix e (0 : Int) 1 (@List.nil Int)) ” &&
  “ (pivot = (-1)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_8 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_goal.solver_entail_wit_8 := by
  change canonical_solver_entail_wit_8
  unfold canonical_solver_entail_wit_8
  left
  intro e u_data v_data n m u v colors degrees deg pivot __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13
  intro heap hh
  have hpivot:pivot=-1:=by
    rcases H13 with ⟨h,_,_⟩|⟨h,_⟩
    · omega
    · exact h
  have hp:CompleteColorPrefix e 0 1 []:=⟨rfl,Or.inl ⟨rfl,by intro j hj;omega⟩⟩
  have hsp:
    (naive_C_Rules.IntArray.full u m u_data)
  ** (naive_C_Rules.IntArray.full v m v_data)
  ** (naive_C_Rules.IntArray.undef_full colors m)
  ** (naive_C_Rules.IntArray.full deg n degrees)
    |-- (naive_C_Rules.IntArray.full u m u_data)
  ** (naive_C_Rules.IntArray.full v m v_data)
  ** (naive_C_Rules.IntArray.seg colors (0 : Int) (0 : Int) (([]:List Int)))
  ** (naive_C_Rules.IntArray.undef_seg colors (0 : Int) m)
  ** (naive_C_Rules.IntArray.full deg n (degrees)) := by
    sep_apply naive_C_Rules.IntArray.undef_full_to_undef_seg colors m
    have hem:emp |-- naive_C_Rules.IntArray.seg colors 0 0 []:=by
      intro state hh
      exact (naive_C_Rules.IntArray.seg_empty colors 0 0).2 state ⟨rfl,hh⟩
    cancel
    exact hem
  have hp0 : (deg ≠ (0 : Int)) := by
    first | assumption | rfl | omega
  have hp1 : (3 = 3) := by
    first | assumption | rfl | omega
  have hp2 : (pivot = (-1)) := by
    first | assumption | rfl | omega
  have hp3 : (3 <= n) := by
    first | assumption | rfl | omega
  have hp4 : (n <= 50) := by
    first | assumption | rfl | omega
  have hp5 : ((n - 1) <= m) := by
    first | assumption | rfl | omega
  have hp6 : (m <= 1225) := by
    first | assumption | rfl | omega
  have hp7 : (m = ((@Zlength (Int × Int)) (e))) := by
    first | assumption | rfl | omega
  have hp8 : (((@Zlength Int) (u_data)) = m) := by
    first | assumption | rfl | omega
  have hp9 : (((@Zlength Int) (v_data)) = m) := by
    first | assumption | rfl | omega
  have hp10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default)))))) := by
    first | assumption | rfl | omega
  have hp11 : (Pre n e) := by
    first | assumption | rfl | omega
  have hp12 : (DegreePrefix n e m (degrees)) := by
    first | assumption | rfl | omega
  have hp13 : (PivotChoice n (degrees) pivot) := by
    first | assumption | rfl | omega
  have hp14 : ((0 : Int) <= (0 : Int)) := by
    first | assumption | rfl | omega
  have hp15 : ((0 : Int) <= m) := by
    first | assumption | rfl | omega
  have hp16 : (1 = 1) := by
    first | assumption | rfl | omega
  have hp17 : (CompleteColorPrefix e (0 : Int) 1 (([]:List Int))) := by
    first | assumption | rfl | omega
  exact ⟨degrees,([]:List Int),hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_9_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) (first : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (first = (0 : Int))) (PreH2 : ((Znth i u_data (0 : Int)) = (0 : Int))) (PreH3 : (i < m)) (PreH4 : (deg ≠ (0 : Int))) (PreH5 : (kinds = 3)) (PreH6 : (pivot = (-1))) (PreH7 : (3 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((n - 1) <= m)) (PreH10 : (m <= 1225)) (PreH11 : (m = ((@Zlength (Int × Int)) (e)))) (PreH12 : (((@Zlength Int) (u_data)) = m)) (PreH13 : (((@Zlength Int) (v_data)) = m)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH15 : (Pre n e)) (PreH16 : (DegreePrefix n e m degrees)) (PreH17 : (PivotChoice n degrees pivot)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= m)) (PreH20 : (first = (0 : Int))) (PreH21 : (CompleteColorPrefix e i first labels)) ,
  (naive_C_Rules.IntArray.seg colors (0 : Int) (i + 1) (labels ++ (2 :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg colors (i + 1) m)
  ** (naive_C_Rules.IntArray.full u m u_data)
  ** (naive_C_Rules.IntArray.full v m v_data)
  ** (naive_C_Rules.IntArray.full deg n degrees)
|--
  EX degrees_2 : (List Int), EX labels_2 : (List Int),
  “ (deg ≠ (0 : Int)) ” &&
  “ (kinds = 3) ” &&
  “ (pivot = (-1)) ” &&
  “ (3 <= n) ” &&
  “ (n <= 50) ” &&
  “ ((n - 1) <= m) ” &&
  “ (m <= 1225) ” &&
  “ (m = ((@Zlength (Int × Int)) (e))) ” &&
  “ (((@Zlength Int) (u_data)) = m) ” &&
  “ (((@Zlength Int) (v_data)) = m) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default)))))) ” &&
  “ (Pre n e) ” &&
  “ (DegreePrefix n e m degrees_2) ” &&
  “ (PivotChoice n degrees_2 pivot) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= m) ” &&
  “ ((0 : Int) = (0 : Int)) ” &&
  “ (CompleteColorPrefix e (i + 1) (0 : Int) labels_2) ”
  &&  (naive_C_Rules.IntArray.full u m u_data)
  ** (naive_C_Rules.IntArray.full v m v_data)
  ** (naive_C_Rules.IntArray.seg colors (0 : Int) (i + 1) labels_2)
  ** (naive_C_Rules.IntArray.undef_seg colors (i + 1) m)
  ** (naive_C_Rules.IntArray.full deg n degrees_2)
) ∨
(
forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) (first : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (first = (0 : Int))) (PreH2 : ((Znth i u_data (0 : Int)) = (0 : Int))) (PreH3 : (i < m)) (PreH4 : (deg ≠ (0 : Int))) (PreH5 : (kinds = 3)) (PreH6 : (pivot = (-1))) (PreH7 : (3 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((n - 1) <= m)) (PreH10 : (m <= 1225)) (PreH11 : (m = ((@Zlength (Int × Int)) (e)))) (PreH12 : (((@Zlength Int) (u_data)) = m)) (PreH13 : (((@Zlength Int) (v_data)) = m)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH15 : (Pre n e)) (PreH16 : (DegreePrefix n e m degrees)) (PreH17 : (PivotChoice n degrees pivot)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= m)) (PreH20 : (first = (0 : Int))) (PreH21 : (CompleteColorPrefix e i first labels)) ,
  TT && emp 
|--
  “ (CompleteColorPrefix e (i + 1) (0 : Int) (labels ++ (2 :: (@List.nil Int)))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_9_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_goal.solver_entail_wit_9_1 := by
  change canonical_solver_entail_wit_9_1
  unfold canonical_solver_entail_wit_9_1
  left
  intro e u_data v_data n m u v colors degrees labels deg kinds pivot i first __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21
  intro heap hh
  have ha:=H14 i (by omega)
  have he:Znth i e (0,0)=(Znth i u_data 0,Znth i v_data 0):=by
    have hd:=ListLib.Znth_indep e i __default (0,0) (by omega)
    change Znth i e __default=Znth i e (0,0) at hd
    rw[←hd]
    exact Prod.ext ha.1.2.symm ha.2.symm
  have hinc:Incident 0 (Znth i e (0,0)):=by
    rw[he]
    unfold Incident
    dsimp only
    omega
  have hp:=complete_later_step e i labels (by omega) (by rw[←H1];exact H21) hinc
  have hsp:
    (naive_C_Rules.IntArray.seg colors (0 : Int) (i + 1) (labels ++ (2 :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg colors (i + 1) m)
  ** (naive_C_Rules.IntArray.full u m u_data)
  ** (naive_C_Rules.IntArray.full v m v_data)
  ** (naive_C_Rules.IntArray.full deg n degrees)
    |-- (naive_C_Rules.IntArray.full u m u_data)
  ** (naive_C_Rules.IntArray.full v m v_data)
  ** (naive_C_Rules.IntArray.seg colors (0 : Int) (i + 1) (labels++[2]))
  ** (naive_C_Rules.IntArray.undef_seg colors (i + 1) m)
  ** (naive_C_Rules.IntArray.full deg n (degrees)) := by
    cancel
  have hp0 : (deg ≠ (0 : Int)) := by
    first | assumption | rfl | omega
  have hp1 : (kinds = 3) := by
    first | assumption | rfl | omega
  have hp2 : (pivot = (-1)) := by
    first | assumption | rfl | omega
  have hp3 : (3 <= n) := by
    first | assumption | rfl | omega
  have hp4 : (n <= 50) := by
    first | assumption | rfl | omega
  have hp5 : ((n - 1) <= m) := by
    first | assumption | rfl | omega
  have hp6 : (m <= 1225) := by
    first | assumption | rfl | omega
  have hp7 : (m = ((@Zlength (Int × Int)) (e))) := by
    first | assumption | rfl | omega
  have hp8 : (((@Zlength Int) (u_data)) = m) := by
    first | assumption | rfl | omega
  have hp9 : (((@Zlength Int) (v_data)) = m) := by
    first | assumption | rfl | omega
  have hp10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default)))))) := by
    first | assumption | rfl | omega
  have hp11 : (Pre n e) := by
    first | assumption | rfl | omega
  have hp12 : (DegreePrefix n e m (degrees)) := by
    first | assumption | rfl | omega
  have hp13 : (PivotChoice n (degrees) pivot) := by
    first | assumption | rfl | omega
  have hp14 : ((0 : Int) <= (i + 1)) := by
    first | assumption | rfl | omega
  have hp15 : ((i + 1) <= m) := by
    first | assumption | rfl | omega
  have hp16 : ((0 : Int) = (0 : Int)) := by
    first | assumption | rfl | omega
  have hp17 : (CompleteColorPrefix e (i + 1) (0 : Int) (labels++[2])) := by
    first | assumption | rfl | omega
  exact ⟨degrees,labels++[2],hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_9_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) (first : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (first ≠ (0 : Int))) (PreH2 : ((Znth i u_data (0 : Int)) = (0 : Int))) (PreH3 : (i < m)) (PreH4 : (deg ≠ (0 : Int))) (PreH5 : (kinds = 3)) (PreH6 : (pivot = (-1))) (PreH7 : (3 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((n - 1) <= m)) (PreH10 : (m <= 1225)) (PreH11 : (m = ((@Zlength (Int × Int)) (e)))) (PreH12 : (((@Zlength Int) (u_data)) = m)) (PreH13 : (((@Zlength Int) (v_data)) = m)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH15 : (Pre n e)) (PreH16 : (DegreePrefix n e m degrees)) (PreH17 : (PivotChoice n degrees pivot)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= m)) (PreH20 : (first = 1)) (PreH21 : (CompleteColorPrefix e i first labels)) ,
  (naive_C_Rules.IntArray.seg colors (0 : Int) (i + 1) (labels ++ (1 :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg colors (i + 1) m)
  ** (naive_C_Rules.IntArray.full u m u_data)
  ** (naive_C_Rules.IntArray.full v m v_data)
  ** (naive_C_Rules.IntArray.full deg n degrees)
|--
  EX degrees_2 : (List Int), EX labels_2 : (List Int),
  “ (deg ≠ (0 : Int)) ” &&
  “ (kinds = 3) ” &&
  “ (pivot = (-1)) ” &&
  “ (3 <= n) ” &&
  “ (n <= 50) ” &&
  “ ((n - 1) <= m) ” &&
  “ (m <= 1225) ” &&
  “ (m = ((@Zlength (Int × Int)) (e))) ” &&
  “ (((@Zlength Int) (u_data)) = m) ” &&
  “ (((@Zlength Int) (v_data)) = m) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default)))))) ” &&
  “ (Pre n e) ” &&
  “ (DegreePrefix n e m degrees_2) ” &&
  “ (PivotChoice n degrees_2 pivot) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= m) ” &&
  “ ((0 : Int) = (0 : Int)) ” &&
  “ (CompleteColorPrefix e (i + 1) (0 : Int) labels_2) ”
  &&  (naive_C_Rules.IntArray.full u m u_data)
  ** (naive_C_Rules.IntArray.full v m v_data)
  ** (naive_C_Rules.IntArray.seg colors (0 : Int) (i + 1) labels_2)
  ** (naive_C_Rules.IntArray.undef_seg colors (i + 1) m)
  ** (naive_C_Rules.IntArray.full deg n degrees_2)
) ∨
(
forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) (first : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (first ≠ (0 : Int))) (PreH2 : ((Znth i u_data (0 : Int)) = (0 : Int))) (PreH3 : (i < m)) (PreH4 : (deg ≠ (0 : Int))) (PreH5 : (kinds = 3)) (PreH6 : (pivot = (-1))) (PreH7 : (3 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((n - 1) <= m)) (PreH10 : (m <= 1225)) (PreH11 : (m = ((@Zlength (Int × Int)) (e)))) (PreH12 : (((@Zlength Int) (u_data)) = m)) (PreH13 : (((@Zlength Int) (v_data)) = m)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH15 : (Pre n e)) (PreH16 : (DegreePrefix n e m degrees)) (PreH17 : (PivotChoice n degrees pivot)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= m)) (PreH20 : (first = 1)) (PreH21 : (CompleteColorPrefix e i first labels)) ,
  TT && emp 
|--
  “ (CompleteColorPrefix e (i + 1) (0 : Int) (labels ++ (1 :: (@List.nil Int)))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_9_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_goal.solver_entail_wit_9_2 := by
  change canonical_solver_entail_wit_9_2
  unfold canonical_solver_entail_wit_9_2
  left
  intro e u_data v_data n m u v colors degrees labels deg kinds pivot i first __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21
  intro heap hh
  have ha:=H14 i (by omega)
  have he:Znth i e (0,0)=(Znth i u_data 0,Znth i v_data 0):=by
    have hd:=ListLib.Znth_indep e i __default (0,0) (by omega)
    change Znth i e __default=Znth i e (0,0) at hd
    rw[←hd]
    exact Prod.ext ha.1.2.symm ha.2.symm
  have hinc:Incident 0 (Znth i e (0,0)):=by
    rw[he]
    unfold Incident
    dsimp only
    omega
  have hp:=complete_first_step e i labels (by omega) (by rw[←H20];exact H21) hinc
  have hsp:
    (naive_C_Rules.IntArray.seg colors (0 : Int) (i + 1) (labels ++ (1 :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg colors (i + 1) m)
  ** (naive_C_Rules.IntArray.full u m u_data)
  ** (naive_C_Rules.IntArray.full v m v_data)
  ** (naive_C_Rules.IntArray.full deg n degrees)
    |-- (naive_C_Rules.IntArray.full u m u_data)
  ** (naive_C_Rules.IntArray.full v m v_data)
  ** (naive_C_Rules.IntArray.seg colors (0 : Int) (i + 1) (labels++[1]))
  ** (naive_C_Rules.IntArray.undef_seg colors (i + 1) m)
  ** (naive_C_Rules.IntArray.full deg n (degrees)) := by
    cancel
  have hp0 : (deg ≠ (0 : Int)) := by
    first | assumption | rfl | omega
  have hp1 : (kinds = 3) := by
    first | assumption | rfl | omega
  have hp2 : (pivot = (-1)) := by
    first | assumption | rfl | omega
  have hp3 : (3 <= n) := by
    first | assumption | rfl | omega
  have hp4 : (n <= 50) := by
    first | assumption | rfl | omega
  have hp5 : ((n - 1) <= m) := by
    first | assumption | rfl | omega
  have hp6 : (m <= 1225) := by
    first | assumption | rfl | omega
  have hp7 : (m = ((@Zlength (Int × Int)) (e))) := by
    first | assumption | rfl | omega
  have hp8 : (((@Zlength Int) (u_data)) = m) := by
    first | assumption | rfl | omega
  have hp9 : (((@Zlength Int) (v_data)) = m) := by
    first | assumption | rfl | omega
  have hp10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default)))))) := by
    first | assumption | rfl | omega
  have hp11 : (Pre n e) := by
    first | assumption | rfl | omega
  have hp12 : (DegreePrefix n e m (degrees)) := by
    first | assumption | rfl | omega
  have hp13 : (PivotChoice n (degrees) pivot) := by
    first | assumption | rfl | omega
  have hp14 : ((0 : Int) <= (i + 1)) := by
    first | assumption | rfl | omega
  have hp15 : ((i + 1) <= m) := by
    first | assumption | rfl | omega
  have hp16 : ((0 : Int) = (0 : Int)) := by
    first | assumption | rfl | omega
  have hp17 : (CompleteColorPrefix e (i + 1) (0 : Int) (labels++[1])) := by
    first | assumption | rfl | omega
  exact ⟨degrees,labels++[1],hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_9_3 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) (first : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (first ≠ (0 : Int))) (PreH2 : ((Znth i v_data (0 : Int)) = (0 : Int))) (PreH3 : ((Znth i u_data (0 : Int)) ≠ (0 : Int))) (PreH4 : (i < m)) (PreH5 : (deg ≠ (0 : Int))) (PreH6 : (kinds = 3)) (PreH7 : (pivot = (-1))) (PreH8 : (3 <= n)) (PreH9 : (n <= 50)) (PreH10 : ((n - 1) <= m)) (PreH11 : (m <= 1225)) (PreH12 : (m = ((@Zlength (Int × Int)) (e)))) (PreH13 : (((@Zlength Int) (u_data)) = m)) (PreH14 : (((@Zlength Int) (v_data)) = m)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH16 : (Pre n e)) (PreH17 : (DegreePrefix n e m degrees)) (PreH18 : (PivotChoice n degrees pivot)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= m)) (PreH21 : (first = 1)) (PreH22 : (CompleteColorPrefix e i first labels)) ,
  (naive_C_Rules.IntArray.seg colors (0 : Int) (i + 1) (labels ++ (1 :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg colors (i + 1) m)
  ** (naive_C_Rules.IntArray.full v m v_data)
  ** (naive_C_Rules.IntArray.full u m u_data)
  ** (naive_C_Rules.IntArray.full deg n degrees)
|--
  EX degrees_2 : (List Int), EX labels_2 : (List Int),
  “ (deg ≠ (0 : Int)) ” &&
  “ (kinds = 3) ” &&
  “ (pivot = (-1)) ” &&
  “ (3 <= n) ” &&
  “ (n <= 50) ” &&
  “ ((n - 1) <= m) ” &&
  “ (m <= 1225) ” &&
  “ (m = ((@Zlength (Int × Int)) (e))) ” &&
  “ (((@Zlength Int) (u_data)) = m) ” &&
  “ (((@Zlength Int) (v_data)) = m) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default)))))) ” &&
  “ (Pre n e) ” &&
  “ (DegreePrefix n e m degrees_2) ” &&
  “ (PivotChoice n degrees_2 pivot) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= m) ” &&
  “ ((0 : Int) = (0 : Int)) ” &&
  “ (CompleteColorPrefix e (i + 1) (0 : Int) labels_2) ”
  &&  (naive_C_Rules.IntArray.full u m u_data)
  ** (naive_C_Rules.IntArray.full v m v_data)
  ** (naive_C_Rules.IntArray.seg colors (0 : Int) (i + 1) labels_2)
  ** (naive_C_Rules.IntArray.undef_seg colors (i + 1) m)
  ** (naive_C_Rules.IntArray.full deg n degrees_2)
) ∨
(
forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) (first : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (first ≠ (0 : Int))) (PreH2 : ((Znth i v_data (0 : Int)) = (0 : Int))) (PreH3 : ((Znth i u_data (0 : Int)) ≠ (0 : Int))) (PreH4 : (i < m)) (PreH5 : (deg ≠ (0 : Int))) (PreH6 : (kinds = 3)) (PreH7 : (pivot = (-1))) (PreH8 : (3 <= n)) (PreH9 : (n <= 50)) (PreH10 : ((n - 1) <= m)) (PreH11 : (m <= 1225)) (PreH12 : (m = ((@Zlength (Int × Int)) (e)))) (PreH13 : (((@Zlength Int) (u_data)) = m)) (PreH14 : (((@Zlength Int) (v_data)) = m)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH16 : (Pre n e)) (PreH17 : (DegreePrefix n e m degrees)) (PreH18 : (PivotChoice n degrees pivot)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= m)) (PreH21 : (first = 1)) (PreH22 : (CompleteColorPrefix e i first labels)) ,
  TT && emp 
|--
  “ (CompleteColorPrefix e (i + 1) (0 : Int) (labels ++ (1 :: (@List.nil Int)))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_9_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_goal.solver_entail_wit_9_3 := by
  change canonical_solver_entail_wit_9_3
  unfold canonical_solver_entail_wit_9_3
  left
  intro e u_data v_data n m u v colors degrees labels deg kinds pivot i first __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22
  intro heap hh
  have ha:=H15 i (by omega)
  have he:Znth i e (0,0)=(Znth i u_data 0,Znth i v_data 0):=by
    have hd:=ListLib.Znth_indep e i __default (0,0) (by omega)
    change Znth i e __default=Znth i e (0,0) at hd
    rw[←hd]
    exact Prod.ext ha.1.2.symm ha.2.symm
  have hinc:Incident 0 (Znth i e (0,0)):=by
    rw[he]
    unfold Incident
    dsimp only
    omega
  have hp:=complete_first_step e i labels (by omega) (by rw[←H21];exact H22) hinc
  have hsp:
    (naive_C_Rules.IntArray.seg colors (0 : Int) (i + 1) (labels ++ (1 :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg colors (i + 1) m)
  ** (naive_C_Rules.IntArray.full v m v_data)
  ** (naive_C_Rules.IntArray.full u m u_data)
  ** (naive_C_Rules.IntArray.full deg n degrees)
    |-- (naive_C_Rules.IntArray.full u m u_data)
  ** (naive_C_Rules.IntArray.full v m v_data)
  ** (naive_C_Rules.IntArray.seg colors (0 : Int) (i + 1) (labels++[1]))
  ** (naive_C_Rules.IntArray.undef_seg colors (i + 1) m)
  ** (naive_C_Rules.IntArray.full deg n (degrees)) := by
    cancel
  have hp0 : (deg ≠ (0 : Int)) := by
    first | assumption | rfl | omega
  have hp1 : (kinds = 3) := by
    first | assumption | rfl | omega
  have hp2 : (pivot = (-1)) := by
    first | assumption | rfl | omega
  have hp3 : (3 <= n) := by
    first | assumption | rfl | omega
  have hp4 : (n <= 50) := by
    first | assumption | rfl | omega
  have hp5 : ((n - 1) <= m) := by
    first | assumption | rfl | omega
  have hp6 : (m <= 1225) := by
    first | assumption | rfl | omega
  have hp7 : (m = ((@Zlength (Int × Int)) (e))) := by
    first | assumption | rfl | omega
  have hp8 : (((@Zlength Int) (u_data)) = m) := by
    first | assumption | rfl | omega
  have hp9 : (((@Zlength Int) (v_data)) = m) := by
    first | assumption | rfl | omega
  have hp10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default)))))) := by
    first | assumption | rfl | omega
  have hp11 : (Pre n e) := by
    first | assumption | rfl | omega
  have hp12 : (DegreePrefix n e m (degrees)) := by
    first | assumption | rfl | omega
  have hp13 : (PivotChoice n (degrees) pivot) := by
    first | assumption | rfl | omega
  have hp14 : ((0 : Int) <= (i + 1)) := by
    first | assumption | rfl | omega
  have hp15 : ((i + 1) <= m) := by
    first | assumption | rfl | omega
  have hp16 : ((0 : Int) = (0 : Int)) := by
    first | assumption | rfl | omega
  have hp17 : (CompleteColorPrefix e (i + 1) (0 : Int) (labels++[1])) := by
    first | assumption | rfl | omega
  exact ⟨degrees,labels++[1],hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_9_4 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) (first : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (first = (0 : Int))) (PreH2 : ((Znth i v_data (0 : Int)) = (0 : Int))) (PreH3 : ((Znth i u_data (0 : Int)) ≠ (0 : Int))) (PreH4 : (i < m)) (PreH5 : (deg ≠ (0 : Int))) (PreH6 : (kinds = 3)) (PreH7 : (pivot = (-1))) (PreH8 : (3 <= n)) (PreH9 : (n <= 50)) (PreH10 : ((n - 1) <= m)) (PreH11 : (m <= 1225)) (PreH12 : (m = ((@Zlength (Int × Int)) (e)))) (PreH13 : (((@Zlength Int) (u_data)) = m)) (PreH14 : (((@Zlength Int) (v_data)) = m)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH16 : (Pre n e)) (PreH17 : (DegreePrefix n e m degrees)) (PreH18 : (PivotChoice n degrees pivot)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= m)) (PreH21 : (first = (0 : Int))) (PreH22 : (CompleteColorPrefix e i first labels)) ,
  (naive_C_Rules.IntArray.seg colors (0 : Int) (i + 1) (labels ++ (2 :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg colors (i + 1) m)
  ** (naive_C_Rules.IntArray.full v m v_data)
  ** (naive_C_Rules.IntArray.full u m u_data)
  ** (naive_C_Rules.IntArray.full deg n degrees)
|--
  EX degrees_2 : (List Int), EX labels_2 : (List Int),
  “ (deg ≠ (0 : Int)) ” &&
  “ (kinds = 3) ” &&
  “ (pivot = (-1)) ” &&
  “ (3 <= n) ” &&
  “ (n <= 50) ” &&
  “ ((n - 1) <= m) ” &&
  “ (m <= 1225) ” &&
  “ (m = ((@Zlength (Int × Int)) (e))) ” &&
  “ (((@Zlength Int) (u_data)) = m) ” &&
  “ (((@Zlength Int) (v_data)) = m) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default)))))) ” &&
  “ (Pre n e) ” &&
  “ (DegreePrefix n e m degrees_2) ” &&
  “ (PivotChoice n degrees_2 pivot) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= m) ” &&
  “ ((0 : Int) = (0 : Int)) ” &&
  “ (CompleteColorPrefix e (i + 1) (0 : Int) labels_2) ”
  &&  (naive_C_Rules.IntArray.full u m u_data)
  ** (naive_C_Rules.IntArray.full v m v_data)
  ** (naive_C_Rules.IntArray.seg colors (0 : Int) (i + 1) labels_2)
  ** (naive_C_Rules.IntArray.undef_seg colors (i + 1) m)
  ** (naive_C_Rules.IntArray.full deg n degrees_2)
) ∨
(
forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) (first : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (first = (0 : Int))) (PreH2 : ((Znth i v_data (0 : Int)) = (0 : Int))) (PreH3 : ((Znth i u_data (0 : Int)) ≠ (0 : Int))) (PreH4 : (i < m)) (PreH5 : (deg ≠ (0 : Int))) (PreH6 : (kinds = 3)) (PreH7 : (pivot = (-1))) (PreH8 : (3 <= n)) (PreH9 : (n <= 50)) (PreH10 : ((n - 1) <= m)) (PreH11 : (m <= 1225)) (PreH12 : (m = ((@Zlength (Int × Int)) (e)))) (PreH13 : (((@Zlength Int) (u_data)) = m)) (PreH14 : (((@Zlength Int) (v_data)) = m)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH16 : (Pre n e)) (PreH17 : (DegreePrefix n e m degrees)) (PreH18 : (PivotChoice n degrees pivot)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= m)) (PreH21 : (first = (0 : Int))) (PreH22 : (CompleteColorPrefix e i first labels)) ,
  TT && emp 
|--
  “ (CompleteColorPrefix e (i + 1) (0 : Int) (labels ++ (2 :: (@List.nil Int)))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_9_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_goal.solver_entail_wit_9_4 := by
  change canonical_solver_entail_wit_9_4
  unfold canonical_solver_entail_wit_9_4
  left
  intro e u_data v_data n m u v colors degrees labels deg kinds pivot i first __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22
  intro heap hh
  have ha:=H15 i (by omega)
  have he:Znth i e (0,0)=(Znth i u_data 0,Znth i v_data 0):=by
    have hd:=ListLib.Znth_indep e i __default (0,0) (by omega)
    change Znth i e __default=Znth i e (0,0) at hd
    rw[←hd]
    exact Prod.ext ha.1.2.symm ha.2.symm
  have hinc:Incident 0 (Znth i e (0,0)):=by
    rw[he]
    unfold Incident
    dsimp only
    omega
  have hp:=complete_later_step e i labels (by omega) (by rw[←H1];exact H22) hinc
  have hsp:
    (naive_C_Rules.IntArray.seg colors (0 : Int) (i + 1) (labels ++ (2 :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg colors (i + 1) m)
  ** (naive_C_Rules.IntArray.full v m v_data)
  ** (naive_C_Rules.IntArray.full u m u_data)
  ** (naive_C_Rules.IntArray.full deg n degrees)
    |-- (naive_C_Rules.IntArray.full u m u_data)
  ** (naive_C_Rules.IntArray.full v m v_data)
  ** (naive_C_Rules.IntArray.seg colors (0 : Int) (i + 1) (labels++[2]))
  ** (naive_C_Rules.IntArray.undef_seg colors (i + 1) m)
  ** (naive_C_Rules.IntArray.full deg n (degrees)) := by
    cancel
  have hp0 : (deg ≠ (0 : Int)) := by
    first | assumption | rfl | omega
  have hp1 : (kinds = 3) := by
    first | assumption | rfl | omega
  have hp2 : (pivot = (-1)) := by
    first | assumption | rfl | omega
  have hp3 : (3 <= n) := by
    first | assumption | rfl | omega
  have hp4 : (n <= 50) := by
    first | assumption | rfl | omega
  have hp5 : ((n - 1) <= m) := by
    first | assumption | rfl | omega
  have hp6 : (m <= 1225) := by
    first | assumption | rfl | omega
  have hp7 : (m = ((@Zlength (Int × Int)) (e))) := by
    first | assumption | rfl | omega
  have hp8 : (((@Zlength Int) (u_data)) = m) := by
    first | assumption | rfl | omega
  have hp9 : (((@Zlength Int) (v_data)) = m) := by
    first | assumption | rfl | omega
  have hp10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default)))))) := by
    first | assumption | rfl | omega
  have hp11 : (Pre n e) := by
    first | assumption | rfl | omega
  have hp12 : (DegreePrefix n e m (degrees)) := by
    first | assumption | rfl | omega
  have hp13 : (PivotChoice n (degrees) pivot) := by
    first | assumption | rfl | omega
  have hp14 : ((0 : Int) <= (i + 1)) := by
    first | assumption | rfl | omega
  have hp15 : ((i + 1) <= m) := by
    first | assumption | rfl | omega
  have hp16 : ((0 : Int) = (0 : Int)) := by
    first | assumption | rfl | omega
  have hp17 : (CompleteColorPrefix e (i + 1) (0 : Int) (labels++[2])) := by
    first | assumption | rfl | omega
  exact ⟨degrees,labels++[2],hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_9_5 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) (first : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth i v_data (0 : Int)) ≠ (0 : Int))) (PreH2 : ((Znth i u_data (0 : Int)) ≠ (0 : Int))) (PreH3 : (i < m)) (PreH4 : (deg ≠ (0 : Int))) (PreH5 : (kinds = 3)) (PreH6 : (pivot = (-1))) (PreH7 : (3 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((n - 1) <= m)) (PreH10 : (m <= 1225)) (PreH11 : (m = ((@Zlength (Int × Int)) (e)))) (PreH12 : (((@Zlength Int) (u_data)) = m)) (PreH13 : (((@Zlength Int) (v_data)) = m)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH15 : (Pre n e)) (PreH16 : (DegreePrefix n e m degrees)) (PreH17 : (PivotChoice n degrees pivot)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= m)) (PreH20 : (first = 1)) (PreH21 : (CompleteColorPrefix e i first labels)) ,
  (naive_C_Rules.IntArray.seg colors (0 : Int) (i + 1) (labels ++ (3 :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg colors (i + 1) m)
  ** (naive_C_Rules.IntArray.full v m v_data)
  ** (naive_C_Rules.IntArray.full u m u_data)
  ** (naive_C_Rules.IntArray.full deg n degrees)
|--
  EX degrees_2 : (List Int), EX labels_2 : (List Int),
  “ (deg ≠ (0 : Int)) ” &&
  “ (kinds = 3) ” &&
  “ (pivot = (-1)) ” &&
  “ (3 <= n) ” &&
  “ (n <= 50) ” &&
  “ ((n - 1) <= m) ” &&
  “ (m <= 1225) ” &&
  “ (m = ((@Zlength (Int × Int)) (e))) ” &&
  “ (((@Zlength Int) (u_data)) = m) ” &&
  “ (((@Zlength Int) (v_data)) = m) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default)))))) ” &&
  “ (Pre n e) ” &&
  “ (DegreePrefix n e m degrees_2) ” &&
  “ (PivotChoice n degrees_2 pivot) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= m) ” &&
  “ (first = 1) ” &&
  “ (CompleteColorPrefix e (i + 1) first labels_2) ”
  &&  (naive_C_Rules.IntArray.full u m u_data)
  ** (naive_C_Rules.IntArray.full v m v_data)
  ** (naive_C_Rules.IntArray.seg colors (0 : Int) (i + 1) labels_2)
  ** (naive_C_Rules.IntArray.undef_seg colors (i + 1) m)
  ** (naive_C_Rules.IntArray.full deg n degrees_2)
) ∨
(
forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) (first : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth i v_data (0 : Int)) ≠ (0 : Int))) (PreH2 : ((Znth i u_data (0 : Int)) ≠ (0 : Int))) (PreH3 : (i < m)) (PreH4 : (deg ≠ (0 : Int))) (PreH5 : (kinds = 3)) (PreH6 : (pivot = (-1))) (PreH7 : (3 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((n - 1) <= m)) (PreH10 : (m <= 1225)) (PreH11 : (m = ((@Zlength (Int × Int)) (e)))) (PreH12 : (((@Zlength Int) (u_data)) = m)) (PreH13 : (((@Zlength Int) (v_data)) = m)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH15 : (Pre n e)) (PreH16 : (DegreePrefix n e m degrees)) (PreH17 : (PivotChoice n degrees pivot)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= m)) (PreH20 : (first = 1)) (PreH21 : (CompleteColorPrefix e i first labels)) ,
  TT && emp 
|--
  “ (CompleteColorPrefix e (i + 1) 1 (labels ++ (3 :: (@List.nil Int)))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_9_5 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_goal.solver_entail_wit_9_5 := by
  change canonical_solver_entail_wit_9_5
  unfold canonical_solver_entail_wit_9_5
  left
  intro e u_data v_data n m u v colors degrees labels deg kinds pivot i first __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21
  intro heap hh
  have ha:=H14 i (by omega)
  have he:Znth i e (0,0)=(Znth i u_data 0,Znth i v_data 0):=by
    have hd:=ListLib.Znth_indep e i __default (0,0) (by omega)
    change Znth i e __default=Znth i e (0,0) at hd
    rw[←hd]
    exact Prod.ext ha.1.2.symm ha.2.symm
  have hinc:¬Incident 0 (Znth i e (0,0)):=by
    rw[he]
    unfold Incident
    dsimp only
    omega
  have hp:=complete_nonincident_step e i first labels (by omega) H21 hinc
  have hsp:
    (naive_C_Rules.IntArray.seg colors (0 : Int) (i + 1) (labels ++ (3 :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg colors (i + 1) m)
  ** (naive_C_Rules.IntArray.full v m v_data)
  ** (naive_C_Rules.IntArray.full u m u_data)
  ** (naive_C_Rules.IntArray.full deg n degrees)
    |-- (naive_C_Rules.IntArray.full u m u_data)
  ** (naive_C_Rules.IntArray.full v m v_data)
  ** (naive_C_Rules.IntArray.seg colors (0 : Int) (i + 1) (labels++[3]))
  ** (naive_C_Rules.IntArray.undef_seg colors (i + 1) m)
  ** (naive_C_Rules.IntArray.full deg n (degrees)) := by
    cancel
  have hp0 : (deg ≠ (0 : Int)) := by
    first | assumption | rfl | omega
  have hp1 : (kinds = 3) := by
    first | assumption | rfl | omega
  have hp2 : (pivot = (-1)) := by
    first | assumption | rfl | omega
  have hp3 : (3 <= n) := by
    first | assumption | rfl | omega
  have hp4 : (n <= 50) := by
    first | assumption | rfl | omega
  have hp5 : ((n - 1) <= m) := by
    first | assumption | rfl | omega
  have hp6 : (m <= 1225) := by
    first | assumption | rfl | omega
  have hp7 : (m = ((@Zlength (Int × Int)) (e))) := by
    first | assumption | rfl | omega
  have hp8 : (((@Zlength Int) (u_data)) = m) := by
    first | assumption | rfl | omega
  have hp9 : (((@Zlength Int) (v_data)) = m) := by
    first | assumption | rfl | omega
  have hp10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default)))))) := by
    first | assumption | rfl | omega
  have hp11 : (Pre n e) := by
    first | assumption | rfl | omega
  have hp12 : (DegreePrefix n e m (degrees)) := by
    first | assumption | rfl | omega
  have hp13 : (PivotChoice n (degrees) pivot) := by
    first | assumption | rfl | omega
  have hp14 : ((0 : Int) <= (i + 1)) := by
    first | assumption | rfl | omega
  have hp15 : ((i + 1) <= m) := by
    first | assumption | rfl | omega
  have hp16 : (first = 1) := by
    first | assumption | rfl | omega
  have hp17 : (CompleteColorPrefix e (i + 1) first (labels++[3])) := by
    first | assumption | rfl | omega
  exact ⟨degrees,labels++[3],hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_9_6 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) (first : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth i v_data (0 : Int)) ≠ (0 : Int))) (PreH2 : ((Znth i u_data (0 : Int)) ≠ (0 : Int))) (PreH3 : (i < m)) (PreH4 : (deg ≠ (0 : Int))) (PreH5 : (kinds = 3)) (PreH6 : (pivot = (-1))) (PreH7 : (3 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((n - 1) <= m)) (PreH10 : (m <= 1225)) (PreH11 : (m = ((@Zlength (Int × Int)) (e)))) (PreH12 : (((@Zlength Int) (u_data)) = m)) (PreH13 : (((@Zlength Int) (v_data)) = m)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH15 : (Pre n e)) (PreH16 : (DegreePrefix n e m degrees)) (PreH17 : (PivotChoice n degrees pivot)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= m)) (PreH20 : (first = (0 : Int))) (PreH21 : (CompleteColorPrefix e i first labels)) ,
  (naive_C_Rules.IntArray.seg colors (0 : Int) (i + 1) (labels ++ (3 :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg colors (i + 1) m)
  ** (naive_C_Rules.IntArray.full v m v_data)
  ** (naive_C_Rules.IntArray.full u m u_data)
  ** (naive_C_Rules.IntArray.full deg n degrees)
|--
  EX degrees_2 : (List Int), EX labels_2 : (List Int),
  “ (deg ≠ (0 : Int)) ” &&
  “ (kinds = 3) ” &&
  “ (pivot = (-1)) ” &&
  “ (3 <= n) ” &&
  “ (n <= 50) ” &&
  “ ((n - 1) <= m) ” &&
  “ (m <= 1225) ” &&
  “ (m = ((@Zlength (Int × Int)) (e))) ” &&
  “ (((@Zlength Int) (u_data)) = m) ” &&
  “ (((@Zlength Int) (v_data)) = m) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default)))))) ” &&
  “ (Pre n e) ” &&
  “ (DegreePrefix n e m degrees_2) ” &&
  “ (PivotChoice n degrees_2 pivot) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= m) ” &&
  “ (first = (0 : Int)) ” &&
  “ (CompleteColorPrefix e (i + 1) first labels_2) ”
  &&  (naive_C_Rules.IntArray.full u m u_data)
  ** (naive_C_Rules.IntArray.full v m v_data)
  ** (naive_C_Rules.IntArray.seg colors (0 : Int) (i + 1) labels_2)
  ** (naive_C_Rules.IntArray.undef_seg colors (i + 1) m)
  ** (naive_C_Rules.IntArray.full deg n degrees_2)
) ∨
(
forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) (first : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth i v_data (0 : Int)) ≠ (0 : Int))) (PreH2 : ((Znth i u_data (0 : Int)) ≠ (0 : Int))) (PreH3 : (i < m)) (PreH4 : (deg ≠ (0 : Int))) (PreH5 : (kinds = 3)) (PreH6 : (pivot = (-1))) (PreH7 : (3 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((n - 1) <= m)) (PreH10 : (m <= 1225)) (PreH11 : (m = ((@Zlength (Int × Int)) (e)))) (PreH12 : (((@Zlength Int) (u_data)) = m)) (PreH13 : (((@Zlength Int) (v_data)) = m)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH15 : (Pre n e)) (PreH16 : (DegreePrefix n e m degrees)) (PreH17 : (PivotChoice n degrees pivot)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= m)) (PreH20 : (first = (0 : Int))) (PreH21 : (CompleteColorPrefix e i first labels)) ,
  TT && emp 
|--
  “ (CompleteColorPrefix e (i + 1) (0 : Int) (labels ++ (3 :: (@List.nil Int)))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_9_6 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_goal.solver_entail_wit_9_6 := by
  change canonical_solver_entail_wit_9_6
  unfold canonical_solver_entail_wit_9_6
  left
  intro e u_data v_data n m u v colors degrees labels deg kinds pivot i first __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21
  intro heap hh
  have ha:=H14 i (by omega)
  have he:Znth i e (0,0)=(Znth i u_data 0,Znth i v_data 0):=by
    have hd:=ListLib.Znth_indep e i __default (0,0) (by omega)
    change Znth i e __default=Znth i e (0,0) at hd
    rw[←hd]
    exact Prod.ext ha.1.2.symm ha.2.symm
  have hinc:¬Incident 0 (Znth i e (0,0)):=by
    rw[he]
    unfold Incident
    dsimp only
    omega
  have hp:=complete_nonincident_step e i first labels (by omega) H21 hinc
  have hsp:
    (naive_C_Rules.IntArray.seg colors (0 : Int) (i + 1) (labels ++ (3 :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg colors (i + 1) m)
  ** (naive_C_Rules.IntArray.full v m v_data)
  ** (naive_C_Rules.IntArray.full u m u_data)
  ** (naive_C_Rules.IntArray.full deg n degrees)
    |-- (naive_C_Rules.IntArray.full u m u_data)
  ** (naive_C_Rules.IntArray.full v m v_data)
  ** (naive_C_Rules.IntArray.seg colors (0 : Int) (i + 1) (labels++[3]))
  ** (naive_C_Rules.IntArray.undef_seg colors (i + 1) m)
  ** (naive_C_Rules.IntArray.full deg n (degrees)) := by
    cancel
  have hp0 : (deg ≠ (0 : Int)) := by
    first | assumption | rfl | omega
  have hp1 : (kinds = 3) := by
    first | assumption | rfl | omega
  have hp2 : (pivot = (-1)) := by
    first | assumption | rfl | omega
  have hp3 : (3 <= n) := by
    first | assumption | rfl | omega
  have hp4 : (n <= 50) := by
    first | assumption | rfl | omega
  have hp5 : ((n - 1) <= m) := by
    first | assumption | rfl | omega
  have hp6 : (m <= 1225) := by
    first | assumption | rfl | omega
  have hp7 : (m = ((@Zlength (Int × Int)) (e))) := by
    first | assumption | rfl | omega
  have hp8 : (((@Zlength Int) (u_data)) = m) := by
    first | assumption | rfl | omega
  have hp9 : (((@Zlength Int) (v_data)) = m) := by
    first | assumption | rfl | omega
  have hp10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default)))))) := by
    first | assumption | rfl | omega
  have hp11 : (Pre n e) := by
    first | assumption | rfl | omega
  have hp12 : (DegreePrefix n e m (degrees)) := by
    first | assumption | rfl | omega
  have hp13 : (PivotChoice n (degrees) pivot) := by
    first | assumption | rfl | omega
  have hp14 : ((0 : Int) <= (i + 1)) := by
    first | assumption | rfl | omega
  have hp15 : ((i + 1) <= m) := by
    first | assumption | rfl | omega
  have hp16 : (first = (0 : Int)) := by
    first | assumption | rfl | omega
  have hp17 : (CompleteColorPrefix e (i + 1) first (labels++[3])) := by
    first | assumption | rfl | omega
  exact ⟨degrees,labels++[3],hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_10_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i >= m)) (PreH2 : (deg ≠ (0 : Int))) (PreH3 : (kinds = 2)) (PreH4 : ((0 : Int) <= pivot)) (PreH5 : (pivot < n)) (PreH6 : (3 <= n)) (PreH7 : (n <= 50)) (PreH8 : ((n - 1) <= m)) (PreH9 : (m <= 1225)) (PreH10 : (m = ((@Zlength (Int × Int)) (e)))) (PreH11 : (((@Zlength Int) (u_data)) = m)) (PreH12 : (((@Zlength Int) (v_data)) = m)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH14 : (Pre n e)) (PreH15 : (DegreePrefix n e m degrees)) (PreH16 : (PivotChoice n degrees pivot)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= m)) (PreH19 : (PivotColorPrefix e pivot i labels)) ,
  (naive_C_Rules.IntArray.full u m u_data)
  ** (naive_C_Rules.IntArray.full v m v_data)
  ** (naive_C_Rules.IntArray.seg colors (0 : Int) i labels)
  ** (naive_C_Rules.IntArray.undef_seg colors i m)
  ** (naive_C_Rules.IntArray.full deg n degrees)
|--
  EX degrees_2 : (List Int), EX result : (List Int),
  “ (deg ≠ (0 : Int)) ” &&
  “ (3 <= n) ” &&
  “ (n <= 50) ” &&
  “ ((0 : Int) <= pivot) ” &&
  “ (pivot < n) ” &&
  “ (kinds = 2) ” &&
  “ (m = ((@Zlength (Int × Int)) (e))) ” &&
  “ (((@Zlength Int) (u_data)) = m) ” &&
  “ (((@Zlength Int) (v_data)) = m) ” &&
  “ (Pre n e) ” &&
  “ (((@Zlength Int) (result)) = m) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_lib.Spec  n e ((@Prod.mk Int (List Int)) (kinds) (result))) ”
  &&  (naive_C_Rules.IntArray.full u m u_data)
  ** (naive_C_Rules.IntArray.full v m v_data)
  ** (naive_C_Rules.IntArray.full colors m result)
  ** (naive_C_Rules.IntArray.full deg n degrees_2)
) ∨
(
forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i >= m)) (PreH2 : (deg ≠ (0 : Int))) (PreH3 : (kinds = 2)) (PreH4 : ((0 : Int) <= pivot)) (PreH5 : (pivot < n)) (PreH6 : (3 <= n)) (PreH7 : (n <= 50)) (PreH8 : ((n - 1) <= m)) (PreH9 : (m <= 1225)) (PreH10 : (m = ((@Zlength (Int × Int)) (e)))) (PreH11 : (((@Zlength Int) (u_data)) = m)) (PreH12 : (((@Zlength Int) (v_data)) = m)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH14 : (Pre n e)) (PreH15 : (DegreePrefix n e m degrees)) (PreH16 : (PivotChoice n degrees pivot)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= m)) (PreH19 : (PivotColorPrefix e pivot i labels)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_lib.Spec  n e ((@Prod.mk Int (List Int)) (2) (labels))) ” &&
  “ (((@Zlength Int) (labels)) = m) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_10_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_goal.solver_entail_wit_10_1 := by
  change canonical_solver_entail_wit_10_1
  unfold canonical_solver_entail_wit_10_1
  left
  intro e u_data v_data n m u v colors degrees labels deg kinds pivot i __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19
  intro heap hh
  have hi:i=m:=by omega
  have hl:Zlength labels=m:=by rw[←hi];exact H19.1
  have hplan:ValidTrainPlan n e 2 labels:=by
    apply pivot_from_prefix n pivot e degrees labels H14
    · rw[←H10];exact H15
    · exact H16
    · exact ⟨by omega,by omega⟩
    · rw[←H10,←hi];exact H19
  have hspec:Spec n e (kinds,labels):=by rw[H3];exact hplan
  have hsp:
    (naive_C_Rules.IntArray.full u m u_data)
  ** (naive_C_Rules.IntArray.full v m v_data)
  ** (naive_C_Rules.IntArray.seg colors (0 : Int) i labels)
  ** (naive_C_Rules.IntArray.undef_seg colors i m)
  ** (naive_C_Rules.IntArray.full deg n degrees)
    |-- (naive_C_Rules.IntArray.full u m u_data)
  ** (naive_C_Rules.IntArray.full v m v_data)
  ** (naive_C_Rules.IntArray.full colors m (labels))
  ** (naive_C_Rules.IntArray.full deg n (degrees)) := by
    rw[hi]
    have hfull:naive_C_Rules.IntArray.seg colors 0 m labels |-- naive_C_Rules.IntArray.full colors m labels:=by
      simpa only[Int.zero_mul,Int.add_zero,Int.sub_zero] using naive_C_Rules.IntArray.seg_to_full colors 0 m labels
    sep_apply hfull
    rel_rw [naive_C_Rules.IntArray.undef_seg_empty colors m]
    cancel
  have hp0 : (deg ≠ (0 : Int)) := by
    first | assumption | rfl | omega
  have hp1 : (3 <= n) := by
    first | assumption | rfl | omega
  have hp2 : (n <= 50) := by
    first | assumption | rfl | omega
  have hp3 : ((0 : Int) <= pivot) := by
    first | assumption | rfl | omega
  have hp4 : (pivot < n) := by
    first | assumption | rfl | omega
  have hp5 : (kinds = 2) := by
    first | assumption | rfl | omega
  have hp6 : (m = ((@Zlength (Int × Int)) (e))) := by
    first | assumption | rfl | omega
  have hp7 : (((@Zlength Int) (u_data)) = m) := by
    first | assumption | rfl | omega
  have hp8 : (((@Zlength Int) (v_data)) = m) := by
    first | assumption | rfl | omega
  have hp9 : (Pre n e) := by
    first | assumption | rfl | omega
  have hp10 : (((@Zlength Int) ((labels))) = m) := by
    first | assumption | rfl | omega
  have hp11 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_lib.Spec  n e ((@Prod.mk Int (List Int)) (kinds) ((labels)))) := by
    first | assumption | rfl | omega
  exact ⟨degrees,labels,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_10_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) (first : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i >= m)) (PreH2 : (deg ≠ (0 : Int))) (PreH3 : (kinds = 3)) (PreH4 : (pivot = (-1))) (PreH5 : (3 <= n)) (PreH6 : (n <= 50)) (PreH7 : ((n - 1) <= m)) (PreH8 : (m <= 1225)) (PreH9 : (m = ((@Zlength (Int × Int)) (e)))) (PreH10 : (((@Zlength Int) (u_data)) = m)) (PreH11 : (((@Zlength Int) (v_data)) = m)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH13 : (Pre n e)) (PreH14 : (DegreePrefix n e m degrees)) (PreH15 : (PivotChoice n degrees pivot)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= m)) (PreH18 : (first = 1)) (PreH19 : (CompleteColorPrefix e i first labels)) ,
  (naive_C_Rules.IntArray.full u m u_data)
  ** (naive_C_Rules.IntArray.full v m v_data)
  ** (naive_C_Rules.IntArray.seg colors (0 : Int) i labels)
  ** (naive_C_Rules.IntArray.undef_seg colors i m)
  ** (naive_C_Rules.IntArray.full deg n degrees)
|--
  EX degrees_2 : (List Int), EX result : (List Int),
  “ (deg ≠ (0 : Int)) ” &&
  “ (3 <= n) ” &&
  “ (n <= 50) ” &&
  “ (pivot = (-1)) ” &&
  “ (kinds = 3) ” &&
  “ (m = ((@Zlength (Int × Int)) (e))) ” &&
  “ (((@Zlength Int) (u_data)) = m) ” &&
  “ (((@Zlength Int) (v_data)) = m) ” &&
  “ (Pre n e) ” &&
  “ (((@Zlength Int) (result)) = m) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_lib.Spec  n e ((@Prod.mk Int (List Int)) (kinds) (result))) ”
  &&  (naive_C_Rules.IntArray.full u m u_data)
  ** (naive_C_Rules.IntArray.full v m v_data)
  ** (naive_C_Rules.IntArray.full colors m result)
  ** (naive_C_Rules.IntArray.full deg n degrees_2)
) ∨
(
forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) (first : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i >= m)) (PreH2 : (deg ≠ (0 : Int))) (PreH3 : (kinds = 3)) (PreH4 : (pivot = (-1))) (PreH5 : (3 <= n)) (PreH6 : (n <= 50)) (PreH7 : ((n - 1) <= m)) (PreH8 : (m <= 1225)) (PreH9 : (m = ((@Zlength (Int × Int)) (e)))) (PreH10 : (((@Zlength Int) (u_data)) = m)) (PreH11 : (((@Zlength Int) (v_data)) = m)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH13 : (Pre n e)) (PreH14 : (DegreePrefix n e m degrees)) (PreH15 : (PivotChoice n degrees pivot)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= m)) (PreH18 : (first = 1)) (PreH19 : (CompleteColorPrefix e i first labels)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_lib.Spec  n e ((@Prod.mk Int (List Int)) (3) (labels))) ” &&
  “ (((@Zlength Int) (labels)) = m) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_10_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_goal.solver_entail_wit_10_2 := by
  change canonical_solver_entail_wit_10_2
  unfold canonical_solver_entail_wit_10_2
  left
  intro e u_data v_data n m u v colors degrees labels deg kinds pivot i first __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19
  intro heap hh
  have hi:i=m:=by omega
  have hl:Zlength labels=m:=by rw[←hi];exact H19.1
  have hplan:ValidTrainPlan n e 3 labels:=by
    apply complete_from_prefix n first e degrees labels H13
    · rw[←H9];exact H14
    · rw[←H4];exact H15
    · rw[←H9,←hi];exact H19
  have hspec:Spec n e (kinds,labels):=by rw[H3];exact hplan
  have hsp:
    (naive_C_Rules.IntArray.full u m u_data)
  ** (naive_C_Rules.IntArray.full v m v_data)
  ** (naive_C_Rules.IntArray.seg colors (0 : Int) i labels)
  ** (naive_C_Rules.IntArray.undef_seg colors i m)
  ** (naive_C_Rules.IntArray.full deg n degrees)
    |-- (naive_C_Rules.IntArray.full u m u_data)
  ** (naive_C_Rules.IntArray.full v m v_data)
  ** (naive_C_Rules.IntArray.full colors m (labels))
  ** (naive_C_Rules.IntArray.full deg n (degrees)) := by
    rw[hi]
    have hfull:naive_C_Rules.IntArray.seg colors 0 m labels |-- naive_C_Rules.IntArray.full colors m labels:=by
      simpa only[Int.zero_mul,Int.add_zero,Int.sub_zero] using naive_C_Rules.IntArray.seg_to_full colors 0 m labels
    sep_apply hfull
    rel_rw [naive_C_Rules.IntArray.undef_seg_empty colors m]
    cancel
  have hp0 : (deg ≠ (0 : Int)) := by
    first | assumption | rfl | omega
  have hp1 : (3 <= n) := by
    first | assumption | rfl | omega
  have hp2 : (n <= 50) := by
    first | assumption | rfl | omega
  have hp3 : (pivot = (-1)) := by
    first | assumption | rfl | omega
  have hp4 : (kinds = 3) := by
    first | assumption | rfl | omega
  have hp5 : (m = ((@Zlength (Int × Int)) (e))) := by
    first | assumption | rfl | omega
  have hp6 : (((@Zlength Int) (u_data)) = m) := by
    first | assumption | rfl | omega
  have hp7 : (((@Zlength Int) (v_data)) = m) := by
    first | assumption | rfl | omega
  have hp8 : (Pre n e) := by
    first | assumption | rfl | omega
  have hp9 : (((@Zlength Int) ((labels))) = m) := by
    first | assumption | rfl | omega
  have hp10 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_lib.Spec  n e ((@Prod.mk Int (List Int)) (kinds) ((labels)))) := by
    first | assumption | rfl | omega
  exact ⟨degrees,labels,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_10_3 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (u : Int) (v : Int) (colors : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) (first : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i >= m)) (PreH2 : (deg ≠ (0 : Int))) (PreH3 : (kinds = 3)) (PreH4 : (pivot = (-1))) (PreH5 : (3 <= n)) (PreH6 : (n <= 50)) (PreH7 : ((n - 1) <= m)) (PreH8 : (m <= 1225)) (PreH9 : (m = ((@Zlength (Int × Int)) (e)))) (PreH10 : (((@Zlength Int) (u_data)) = m)) (PreH11 : (((@Zlength Int) (v_data)) = m)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH13 : (Pre n e)) (PreH14 : (DegreePrefix n e m degrees)) (PreH15 : (PivotChoice n degrees pivot)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= m)) (PreH18 : (first = (0 : Int))) (PreH19 : (CompleteColorPrefix e i first labels)) ,
  (naive_C_Rules.IntArray.full u m u_data)
  ** (naive_C_Rules.IntArray.full v m v_data)
  ** (naive_C_Rules.IntArray.seg colors (0 : Int) i labels)
  ** (naive_C_Rules.IntArray.undef_seg colors i m)
  ** (naive_C_Rules.IntArray.full deg n degrees)
|--
  EX degrees_2 : (List Int), EX result : (List Int),
  “ (deg ≠ (0 : Int)) ” &&
  “ (3 <= n) ” &&
  “ (n <= 50) ” &&
  “ (pivot = (-1)) ” &&
  “ (kinds = 3) ” &&
  “ (m = ((@Zlength (Int × Int)) (e))) ” &&
  “ (((@Zlength Int) (u_data)) = m) ” &&
  “ (((@Zlength Int) (v_data)) = m) ” &&
  “ (Pre n e) ” &&
  “ (((@Zlength Int) (result)) = m) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_lib.Spec  n e ((@Prod.mk Int (List Int)) (kinds) (result))) ”
  &&  (naive_C_Rules.IntArray.full u m u_data)
  ** (naive_C_Rules.IntArray.full v m v_data)
  ** (naive_C_Rules.IntArray.full colors m result)
  ** (naive_C_Rules.IntArray.full deg n degrees_2)
) ∨
(
forall (e : (List (Int × Int))) (u_data : (List Int)) (v_data : (List Int)) (n : Int) (m : Int) (degrees : (List Int)) (labels : (List Int)) (deg : Int) (kinds : Int) (pivot : Int) (i : Int) (first : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i >= m)) (PreH2 : (deg ≠ (0 : Int))) (PreH3 : (kinds = 3)) (PreH4 : (pivot = (-1))) (PreH5 : (3 <= n)) (PreH6 : (n <= 50)) (PreH7 : ((n - 1) <= m)) (PreH8 : (m <= 1225)) (PreH9 : (m = ((@Zlength (Int × Int)) (e)))) (PreH10 : (((@Zlength Int) (u_data)) = m)) (PreH11 : (((@Zlength Int) (v_data)) = m)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((((((0 : Int) <= (Znth k u_data (0 : Int))) ∧ ((Znth k u_data (0 : Int)) < n)) ∧ (((0 : Int) <= (Znth k v_data (0 : Int))) ∧ ((Znth k v_data (0 : Int)) < n))) ∧ ((Znth k u_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth k e __default))))) ∧ ((Znth k v_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth k e __default))))))) (PreH13 : (Pre n e)) (PreH14 : (DegreePrefix n e m degrees)) (PreH15 : (PivotChoice n degrees pivot)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= m)) (PreH18 : (first = (0 : Int))) (PreH19 : (CompleteColorPrefix e i first labels)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_lib.Spec  n e ((@Prod.mk Int (List Int)) (3) (labels))) ” &&
  “ (((@Zlength Int) (labels)) = m) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_10_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_goal.solver_entail_wit_10_3 := by
  change canonical_solver_entail_wit_10_3
  unfold canonical_solver_entail_wit_10_3
  left
  intro e u_data v_data n m u v colors degrees labels deg kinds pivot i first __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19
  intro heap hh
  have hi:i=m:=by omega
  have hl:Zlength labels=m:=by rw[←hi];exact H19.1
  have hplan:ValidTrainPlan n e 3 labels:=by
    apply complete_from_prefix n first e degrees labels H13
    · rw[←H9];exact H14
    · rw[←H4];exact H15
    · rw[←H9,←hi];exact H19
  have hspec:Spec n e (kinds,labels):=by rw[H3];exact hplan
  have hsp:
    (naive_C_Rules.IntArray.full u m u_data)
  ** (naive_C_Rules.IntArray.full v m v_data)
  ** (naive_C_Rules.IntArray.seg colors (0 : Int) i labels)
  ** (naive_C_Rules.IntArray.undef_seg colors i m)
  ** (naive_C_Rules.IntArray.full deg n degrees)
    |-- (naive_C_Rules.IntArray.full u m u_data)
  ** (naive_C_Rules.IntArray.full v m v_data)
  ** (naive_C_Rules.IntArray.full colors m (labels))
  ** (naive_C_Rules.IntArray.full deg n (degrees)) := by
    rw[hi]
    have hfull:naive_C_Rules.IntArray.seg colors 0 m labels |-- naive_C_Rules.IntArray.full colors m labels:=by
      simpa only[Int.zero_mul,Int.add_zero,Int.sub_zero] using naive_C_Rules.IntArray.seg_to_full colors 0 m labels
    sep_apply hfull
    rel_rw [naive_C_Rules.IntArray.undef_seg_empty colors m]
    cancel
  have hp0 : (deg ≠ (0 : Int)) := by
    first | assumption | rfl | omega
  have hp1 : (3 <= n) := by
    first | assumption | rfl | omega
  have hp2 : (n <= 50) := by
    first | assumption | rfl | omega
  have hp3 : (pivot = (-1)) := by
    first | assumption | rfl | omega
  have hp4 : (kinds = 3) := by
    first | assumption | rfl | omega
  have hp5 : (m = ((@Zlength (Int × Int)) (e))) := by
    first | assumption | rfl | omega
  have hp6 : (((@Zlength Int) (u_data)) = m) := by
    first | assumption | rfl | omega
  have hp7 : (((@Zlength Int) (v_data)) = m) := by
    first | assumption | rfl | omega
  have hp8 : (Pre n e) := by
    first | assumption | rfl | omega
  have hp9 : (((@Zlength Int) ((labels))) = m) := by
    first | assumption | rfl | omega
  have hp10 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_lib.Spec  n e ((@Prod.mk Int (List Int)) (kinds) ((labels)))) := by
    first | assumption | rfl | omega
  exact ⟨degrees,labels,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hsp heap hh⟩

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_proof_manual
