From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.NOIP.y2021.P7961 Require Export p7961_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2021.P7961.p7961_lib.
Module Export ProgramPredicates := p7961_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module valid_sequence_weight.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32; i32;  * i32;  * (CT_array (i32) (Some 31));  * (CT_array (i32) (Some 31));  * (CT_array ((CT_array (i32) (Some 31))) (Some 31))], i32)%ctype :=
  fun F =>
ALL (values: (@list Z)),
ALL (coefficients: (@list (@list Z))),
ALL (power_values: (@list (@list Z))),
ALL (table: (@list (@list (@list Z)))),
HoareFun ([i32; i32; i32;  * i32;  * (CT_array (i32) (Some 31));  * (CT_array (i32) (Some 31));  * (CT_array ((CT_array (i32) (Some 31))) (Some 31))], i32)%ctype
  (fun '((_ as count), ((_ as last_exponent), ((_ as limit), ((_ as weights), ((_ as choose), ((_ as powers), (_ as evaluations))))))) =>
  (“ (1 <= count) ”
  &&  “ (count <= 30) ”
  &&  “ (0 <= last_exponent) ”
  &&  “ (last_exponent <= 100) ”
  &&  “ (1 <= limit) ”
  &&  “ (limit <= count) ”
  &&  “ forall (position : Z), (((0 <= position) /\ (position <= last_exponent)) -> ((1 <= (Znth position values 0)) /\ ((Znth position values 0) < 998244353))) ”
  &&  (IntArray.full weights (last_exponent + 1 ) values )
  **  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray3.full evaluations 102 31 31 table )))
  (fun '((_ as count), ((_ as last_exponent), ((_ as limit), ((_ as weights), ((_ as choose), ((_ as powers), (_ as evaluations))))))) retval =>
  (EX (coefficients_2: (@list (@list Z)))  (power_values_2: (@list (@list Z)))  (table_2: (@list (@list (@list Z)))) ,
  “ (retval = (ValidSequenceWeight (count) (last_exponent) (limit) (values))) ”
  &&  (IntArray.full weights (last_exponent + 1 ) values )
  **  (IntArray2.full choose 31 31 coefficients_2 )
  **  (IntArray2.full powers 101 31 power_values_2 )
  **  (IntArray3.full evaluations 102 31 31 table_2 )))
  F.
End WithCEnv.
End valid_sequence_weight.
Module evaluate_degree_filter.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32], i32)%ctype
  (fun '((_ as limit), (_ as inverse_point)) =>
  (“ (1 <= limit) ”
  &&  “ (limit <= 30) ”
  &&  “ (0 <= inverse_point) ”
  &&  “ (inverse_point < 998244353) ”
  &&  emp))
  (fun '((_ as limit), (_ as inverse_point)) retval =>
  (“ (retval = (DegreeFilterPrefix ((limit + 1 )) (inverse_point))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < 998244353) ”
  &&  emp))
  F.
End WithCEnv.
End evaluate_degree_filter.
Module evaluate_sequence_polynomial.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32; i32;  * (CT_array (i32) (Some 31));  * (CT_array (i32) (Some 31));  * (CT_array ((CT_array (i32) (Some 31))) (Some 31))], i32)%ctype :=
  fun F =>
ALL (coefficients: (@list (@list Z))),
ALL (power_values: (@list (@list Z))),
ALL (table: (@list (@list (@list Z)))),
HoareFun ([i32; i32; i32;  * (CT_array (i32) (Some 31));  * (CT_array (i32) (Some 31));  * (CT_array ((CT_array (i32) (Some 31))) (Some 31))], i32)%ctype
  (fun '((_ as count), ((_ as last_exponent), ((_ as point), ((_ as choose), ((_ as powers), (_ as evaluations)))))) =>
  (“ (1 <= count) ”
  &&  “ (count <= 30) ”
  &&  “ (0 <= last_exponent) ”
  &&  “ (last_exponent <= 100) ”
  &&  “ (0 <= point) ”
  &&  “ (point < 998244353) ”
  &&  “ (BinomialTablePrefix coefficients (count + 1 ) 0 ) ”
  &&  “ (WeightPowerTableConsistent power_values last_exponent count ) ”
  &&  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray3.full evaluations 102 31 31 table )))
  (fun '((_ as count), ((_ as last_exponent), ((_ as point), ((_ as choose), ((_ as powers), (_ as evaluations)))))) retval =>
  (EX (table_2: (@list (@list (@list Z)))) ,
  “ (retval = (SequenceEvaluation (count) (last_exponent) (point) ((EvaluationWeights (power_values) (last_exponent))) (0) (0) (0))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < 998244353) ”
  &&  (IntArray2.full choose 31 31 coefficients )
  **  (IntArray2.full powers 101 31 power_values )
  **  (IntArray3.full evaluations 102 31 31 table_2 )))
  F.
End WithCEnv.
End evaluate_sequence_polynomial.
Module evaluate_carry_bits.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32], i32)%ctype
  (fun '((_ as carry), (_ as point)) =>
  (“ (0 <= carry) ”
  &&  “ (carry <= 15) ”
  &&  “ (0 <= point) ”
  &&  “ (point < 998244353) ”
  &&  emp))
  (fun '((_ as carry), (_ as point)) retval =>
  (“ (retval = (CarryBitsEvaluation (carry) (point))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < 998244353) ”
  &&  emp))
  F.
End WithCEnv.
End evaluate_carry_bits.
Module build_weight_powers.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32;  * i32;  * (CT_array (i32) (Some 31))], void)%ctype :=
  fun F =>
ALL (values: (@list Z)),
ALL (power_values: (@list (@list Z))),
HoareFun ([i32; i32;  * i32;  * (CT_array (i32) (Some 31))], void)%ctype
  (fun '((_ as last_exponent), ((_ as count), ((_ as weights), (_ as powers)))) =>
  (“ (1 <= count) ”
  &&  “ (count <= 30) ”
  &&  “ (0 <= last_exponent) ”
  &&  “ (last_exponent <= 100) ”
  &&  “ forall (position : Z), (((0 <= position) /\ (position <= last_exponent)) -> ((1 <= (Znth position values 0)) /\ ((Znth position values 0) < 998244353))) ”
  &&  (IntArray.full weights (last_exponent + 1 ) values )
  **  (IntArray2.full powers 101 31 power_values )))
  (fun '((_ as last_exponent), ((_ as count), ((_ as weights), (_ as powers)))) (_ : unit) =>
  (EX (power_values_2: (@list (@list Z))) ,
  “ (WeightPowerTablePrefix power_values_2 values count (last_exponent + 1 ) 0 ) ”
  &&  (IntArray.full weights (last_exponent + 1 ) values )
  **  (IntArray2.full powers 101 31 power_values_2 )))
  F.
End WithCEnv.
End build_weight_powers.
Module build_binomial_table.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32;  * (CT_array (i32) (Some 31))], void)%ctype :=
  fun F =>
ALL (coefficients: (@list (@list Z))),
HoareFun ([i32;  * (CT_array (i32) (Some 31))], void)%ctype
  (fun '((_ as count), (_ as choose)) =>
  (“ (1 <= count) ”
  &&  “ (count <= 30) ”
  &&  (IntArray2.full choose 31 31 coefficients )))
  (fun '((_ as count), (_ as choose)) (_ : unit) =>
  (EX (coefficients_2: (@list (@list Z))) ,
  “ (BinomialTablePrefix coefficients_2 (count + 1 ) 0 ) ”
  &&  (IntArray2.full choose 31 31 coefficients_2 )))
  F.
End WithCEnv.
End build_binomial_table.
Module modular_sum.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32], i32)%ctype
  (fun '((_ as first), (_ as second)) =>
  (“ (0 <= first) ”
  &&  “ (first < 998244353) ”
  &&  “ (0 <= second) ”
  &&  “ (second < 998244353) ”
  &&  emp))
  (fun '((_ as first), (_ as second)) retval =>
  (“ (retval = ((first + second ) % ( 998244353 ) )) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < 998244353) ”
  &&  emp))
  F.
End WithCEnv.
End modular_sum.
Module modular_product.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32], i32)%ctype
  (fun '((_ as first), (_ as second)) =>
  (“ (0 <= first) ”
  &&  “ (first < 998244353) ”
  &&  “ (0 <= second) ”
  &&  “ (second < 998244353) ”
  &&  emp))
  (fun '((_ as first), (_ as second)) retval =>
  (“ (retval = ((first * second ) % ( 998244353 ) )) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < 998244353) ”
  &&  emp))
  F.
End WithCEnv.
End modular_product.
End Specs.

Module FnPtrSpec.
Module valid_sequence_weight.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "valid_sequence_weight" ) ) Specs.valid_sequence_weight.default.
End WithCEnv.
End valid_sequence_weight.
Module evaluate_degree_filter.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "evaluate_degree_filter" ) ) Specs.evaluate_degree_filter.default.
End WithCEnv.
End evaluate_degree_filter.
Module evaluate_sequence_polynomial.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "evaluate_sequence_polynomial" ) ) Specs.evaluate_sequence_polynomial.default.
End WithCEnv.
End evaluate_sequence_polynomial.
Module evaluate_carry_bits.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "evaluate_carry_bits" ) ) Specs.evaluate_carry_bits.default.
End WithCEnv.
End evaluate_carry_bits.
Module build_weight_powers.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "build_weight_powers" ) ) Specs.build_weight_powers.default.
End WithCEnv.
End build_weight_powers.
Module build_binomial_table.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "build_binomial_table" ) ) Specs.build_binomial_table.default.
End WithCEnv.
End build_binomial_table.
Module modular_sum.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "modular_sum" ) ) Specs.modular_sum.default.
End WithCEnv.
End modular_sum.
Module modular_product.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "modular_product" ) ) Specs.modular_product.default.
End WithCEnv.
End modular_product.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
