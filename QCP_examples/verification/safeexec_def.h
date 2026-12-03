/*@ Printing Lean Name tt := Unit.unit */
/*@ Printing Lean Name safeExec := MonadLib.StateRelMonad.safeExec */
/*@ Printing Lean Name ATrue := MonadLib.StateRelMonad.ATrue */
/*@ Import Lean import MonadLib.StateRelMonad.safeexec_lib */
/*@ Import Lean open MonadLib MonadLib.StateRelMonad */
/*@ Printing Lean Name program := MonadLib.StateRelMonad.M */
/*@ Extern Coq (program :: * => * => *) */
/*@ Extern Coq (unit :: *) */
/*@ Extern Coq (safeExec : {Sigma} {A} -> (Sigma -> Prop) -> program Sigma A -> (A -> Sigma -> Prop) -> Prop)
               (bind: {Sigma} {A} {B} ->  program Sigma A -> (A -> program Sigma B) -> program Sigma B)
               (return : {Sigma} {A} -> A -> program Sigma A) 
               (applyf: {A} {B} -> (A -> B) -> A -> B)
               (tt: unit)
               (ATrue: {A} -> A -> Prop)
                */

/*@ Printing Coq Name program := StateRelMonad.M */
/*@ Printing Strategy Name program := StateRelMonad.M */
/*@ Printing Strategy No @ bind */

/*@ Import Coq From SimpleC.Verification Require Import SafeExecPrelude */

/*@ include strategies "safeexec.strategies" */
