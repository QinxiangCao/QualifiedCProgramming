Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpn_div_qr_pi1_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpn_div_qr_pi1_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Local Open Scope sac.

Require Import SimpleC.EE.Applications_human.gmp.minigmp.mpn_div_qr_pi1_proof_manual1.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.mpn_div_qr_pi1_proof_manual2.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.mpn_div_qr_pi1_proof_manual3.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.mpn_div_qr_pi1_proof_manual4.

Include SimpleC.EE.Applications_human.gmp.minigmp.mpn_div_qr_pi1_proof_manual1.
Include SimpleC.EE.Applications_human.gmp.minigmp.mpn_div_qr_pi1_proof_manual2.
Include SimpleC.EE.Applications_human.gmp.minigmp.mpn_div_qr_pi1_proof_manual3.
Include SimpleC.EE.Applications_human.gmp.minigmp.mpn_div_qr_pi1_proof_manual4.
