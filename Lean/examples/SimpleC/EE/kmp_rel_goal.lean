import SimpleC.EE.kmp_rel_lib
import SimpleC.EE.safeexecE_strategy_proof
import SimpleC.SL.SeparationLogic

set_option maxHeartbeats 3000000
set_option maxRecDepth 7000
set_option linter.unusedVariables false

namespace SimpleC.EE.kmp_rel_goal

open AUXLib
open MonadLib
open MonadLib.MonadErr
open MonadLib.Examples.kmp
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.SL.CNotation
open SimpleC.EE.kmp_rel_lib
open scoped SimpleC.SL.SAC
open scoped MonadNotation

local instance kmp_rel_goalSacContext : SacContext := ⟨naive_C_Rules⟩

noncomputable abbrev charArray := naive_C_Rules.CharArray
noncomputable abbrev intArray := naive_C_Rules.IntArray
noncomputable abbrev intSize : Int := sizeof_front_end_type FET_int

noncomputable def inner_entail_wit_2 : Prop :=
  (forall (vnext_pre str_pre : Int)
      (X_low_level_spec : Int -> Unit -> Prop)
      (m_low_level_spec n_low_level_spec : Int)
      (vnext0_low_level_spec str0_low_level_spec : List Int)
      (ch j : Int)
      (PreH1 : safeExec ATrue
        (inner_loop 0 str0_low_level_spec vnext0_low_level_spec ch j)
        X_low_level_spec)
      (PreH2 : m_low_level_spec <= n_low_level_spec)
      (PreH3 : n_low_level_spec < INT_MAX),
    charArray.full str_pre (n_low_level_spec + 1)
        (str0_low_level_spec ++ [0]) **
      intArray.full vnext_pre m_low_level_spec vnext0_low_level_spec |--
    “ 0 <= j ” && “ j < m_low_level_spec ” &&
      “ safeExec ATrue
        (inner_loop 0 str0_low_level_spec vnext0_low_level_spec ch j)
        X_low_level_spec ” &&
      “ m_low_level_spec <= n_low_level_spec ” &&
      “ n_low_level_spec < INT_MAX ” &&
      charArray.full str_pre (n_low_level_spec + 1)
        (str0_low_level_spec ++ [0]) **
      intArray.full vnext_pre m_low_level_spec vnext0_low_level_spec) ∨
  (forall (X_low_level_spec : Int -> Unit -> Prop)
      (m_low_level_spec n_low_level_spec : Int)
      (vnext0_low_level_spec str0_low_level_spec : List Int)
      (ch j : Int)
      (PreH1 : safeExec ATrue
        (inner_loop 0 str0_low_level_spec vnext0_low_level_spec ch j)
        X_low_level_spec)
      (PreH2 : m_low_level_spec <= n_low_level_spec)
      (PreH3 : n_low_level_spec < INT_MAX),
    TT && emp |-- “ j < m_low_level_spec ” && “ 0 <= j ” && emp)

noncomputable def inner_entail_wit_3 : Prop :=
  (forall (vnext_pre str_pre : Int)
      (X_low_level_spec : Int -> Unit -> Prop)
      (m_low_level_spec n_low_level_spec : Int)
      (vnext0_low_level_spec str0_low_level_spec : List Int)
      (ch j : Int) (PreH1 : j ≠ 0)
      (PreH2 : Znth j (str0_low_level_spec ++ [0]) 0 ≠ ch)
      (PreH3 : 0 <= j) (PreH4 : j < m_low_level_spec)
      (PreH5 : safeExec ATrue
        (inner_loop 0 str0_low_level_spec vnext0_low_level_spec ch j)
        X_low_level_spec)
      (PreH6 : m_low_level_spec <= n_low_level_spec)
      (PreH7 : n_low_level_spec < INT_MAX),
    intArray.full vnext_pre m_low_level_spec vnext0_low_level_spec **
      charArray.full str_pre (n_low_level_spec + 1)
        (str0_low_level_spec ++ [0]) |--
    “ safeExec ATrue
        (inner_loop 0 str0_low_level_spec vnext0_low_level_spec ch
          (Znth (j - 1) vnext0_low_level_spec 0)) X_low_level_spec ” &&
      “ m_low_level_spec <= n_low_level_spec ” &&
      “ n_low_level_spec < INT_MAX ” &&
      charArray.full str_pre (n_low_level_spec + 1)
        (str0_low_level_spec ++ [0]) **
      intArray.full vnext_pre m_low_level_spec vnext0_low_level_spec) ∨
  (forall (X_low_level_spec : Int -> Unit -> Prop)
      (m_low_level_spec n_low_level_spec : Int)
      (vnext0_low_level_spec str0_low_level_spec : List Int)
      (ch j : Int) (PreH1 : j ≠ 0)
      (PreH2 : Znth j (str0_low_level_spec ++ [0]) 0 ≠ ch)
      (PreH3 : 0 <= j) (PreH4 : j < m_low_level_spec)
      (PreH5 : safeExec ATrue
        (inner_loop 0 str0_low_level_spec vnext0_low_level_spec ch j)
        X_low_level_spec)
      (PreH6 : m_low_level_spec <= n_low_level_spec)
      (PreH7 : n_low_level_spec < INT_MAX),
    TT && emp |--
      “ safeExec ATrue
        (inner_loop 0 str0_low_level_spec vnext0_low_level_spec ch
          (Znth (j - 1) vnext0_low_level_spec 0)) X_low_level_spec ” && emp)

noncomputable def inner_return_wit_1 : Prop :=
  (forall (vnext_pre str_pre : Int)
      (X_low_level_spec : Int -> Unit -> Prop)
      (m_low_level_spec n_low_level_spec : Int)
      (vnext0_low_level_spec str0_low_level_spec : List Int)
      (ch j : Int) (PreH1 : j = 0)
      (PreH2 : Znth j (str0_low_level_spec ++ [0]) 0 ≠ ch)
      (PreH3 : 0 <= j) (PreH4 : j < m_low_level_spec)
      (PreH5 : safeExec ATrue
        (inner_loop 0 str0_low_level_spec vnext0_low_level_spec ch j)
        X_low_level_spec)
      (PreH6 : m_low_level_spec <= n_low_level_spec)
      (PreH7 : n_low_level_spec < INT_MAX),
    charArray.full str_pre (n_low_level_spec + 1)
        (str0_low_level_spec ++ [0]) **
      intArray.full vnext_pre m_low_level_spec vnext0_low_level_spec |--
    “ safeExec ATrue (MonadErr.ret 0) X_low_level_spec ” &&
      “ 0 <= (0 : Int) ” && “ (0 : Int) < m_low_level_spec + 1 ” &&
      charArray.full str_pre (n_low_level_spec + 1)
        (str0_low_level_spec ++ [0]) **
      intArray.full vnext_pre m_low_level_spec vnext0_low_level_spec) ∨
  (forall (X_low_level_spec : Int -> Unit -> Prop)
      (m_low_level_spec n_low_level_spec : Int)
      (vnext0_low_level_spec str0_low_level_spec : List Int)
      (ch j : Int) (PreH1 : j = 0)
      (PreH2 : Znth j (str0_low_level_spec ++ [0]) 0 ≠ ch)
      (PreH3 : 0 <= j) (PreH4 : j < m_low_level_spec)
      (PreH5 : safeExec ATrue
        (inner_loop 0 str0_low_level_spec vnext0_low_level_spec ch j)
        X_low_level_spec)
      (PreH6 : m_low_level_spec <= n_low_level_spec)
      (PreH7 : n_low_level_spec < INT_MAX),
    TT && emp |-- “ safeExec ATrue (MonadErr.ret 0) X_low_level_spec ” && emp)

noncomputable def inner_return_wit_2 : Prop :=
  (forall (vnext_pre str_pre : Int)
      (X_low_level_spec : Int -> Unit -> Prop)
      (m_low_level_spec n_low_level_spec : Int)
      (vnext0_low_level_spec str0_low_level_spec : List Int)
      (ch j : Int)
      (PreH1 : Znth j (str0_low_level_spec ++ [0]) 0 = ch)
      (PreH2 : 0 <= j) (PreH3 : j < m_low_level_spec)
      (PreH4 : safeExec ATrue
        (inner_loop 0 str0_low_level_spec vnext0_low_level_spec ch j)
        X_low_level_spec)
      (PreH5 : m_low_level_spec <= n_low_level_spec)
      (PreH6 : n_low_level_spec < INT_MAX),
    charArray.full str_pre (n_low_level_spec + 1)
        (str0_low_level_spec ++ [0]) **
      intArray.full vnext_pre m_low_level_spec vnext0_low_level_spec |--
    “ safeExec ATrue (MonadErr.ret (j + 1)) X_low_level_spec ” &&
      “ 0 <= j + 1 ” && “ j + 1 < m_low_level_spec + 1 ” &&
      charArray.full str_pre (n_low_level_spec + 1)
        (str0_low_level_spec ++ [0]) **
      intArray.full vnext_pre m_low_level_spec vnext0_low_level_spec) ∨
  (forall (X_low_level_spec : Int -> Unit -> Prop)
      (m_low_level_spec n_low_level_spec : Int)
      (vnext0_low_level_spec str0_low_level_spec : List Int)
      (ch j : Int)
      (PreH1 : Znth j (str0_low_level_spec ++ [0]) 0 = ch)
      (PreH2 : 0 <= j) (PreH3 : j < m_low_level_spec)
      (PreH4 : safeExec ATrue
        (inner_loop 0 str0_low_level_spec vnext0_low_level_spec ch j)
        X_low_level_spec)
      (PreH5 : m_low_level_spec <= n_low_level_spec)
      (PreH6 : n_low_level_spec < INT_MAX),
    TT && emp |--
      “ safeExec ATrue (MonadErr.ret (j + 1)) X_low_level_spec ” && emp)

noncomputable def constr_entail_wit_1 : Prop :=
  (forall (patn_pre : Int) (X_low_level_spec : List Int -> Unit -> Prop)
      (n_low_level_spec : Int) (str_low_level_spec : List Int)
      (retval_2 : Int) (l : List Int) (retval : Int)
      (PreH1 : retval_2 = n_low_level_spec)
      (PreH2 : safeExec ATrue (constr_loop 0 str_low_level_spec)
        X_low_level_spec)
      (PreH3 : n_low_level_spec > 0) (PreH4 : n_low_level_spec < INT_MAX),
    intArray.full retval retval_2 (replace_Znth 0 (0 : Int) l) **
        charArray.full patn_pre (n_low_level_spec + 1)
          (str_low_level_spec ++ [0]) **
        (&("len") # INT |-> (retval_2)) |--
      EX l0 : List Int, EX vnext0 : List Int,
        “ safeExec ATrue
          (constr_loop_from 0 str_low_level_spec 1 vnext0 0)
          X_low_level_spec ” &&
        “ n_low_level_spec < INT_MAX ” && “ (1 : Int) <= 1 ” &&
        (&("len") # INT |-> (n_low_level_spec)) **
        charArray.full patn_pre (n_low_level_spec + 1)
          (str_low_level_spec ++ [0]) **
        intArray.full retval 1 vnext0 **
        intArray.full (retval + 1 * intSize) (n_low_level_spec - 1) l0) ∨
  (forall (X_low_level_spec : List Int -> Unit -> Prop)
      (n_low_level_spec : Int) (str_low_level_spec : List Int)
      (retval_2 : Int) (l : List Int) (retval : Int)
      (PreH1 : retval_2 = n_low_level_spec)
      (PreH2 : safeExec ATrue (constr_loop 0 str_low_level_spec)
        X_low_level_spec)
      (PreH3 : n_low_level_spec > 0) (PreH4 : n_low_level_spec < INT_MAX),
    intArray.full retval retval_2 (replace_Znth 0 (0 : Int) l) |--
      EX l0 : List Int, EX vnext0 : List Int,
        “ retval_2 = n_low_level_spec ” &&
        “ safeExec ATrue
          (constr_loop_from 0 str_low_level_spec 1 vnext0 0)
          X_low_level_spec ” &&
        “ n_low_level_spec < INT_MAX ” && “ (1 : Int) <= 1 ” &&
        intArray.full retval 1 vnext0 **
        intArray.full (retval + 1 * intSize) (n_low_level_spec - 1) l0)

noncomputable def constr_entail_wit_2 : Prop :=
  (forall (patn_pre : Int) (X_low_level_spec : List Int -> Unit -> Prop)
      (n_low_level_spec : Int) (str_low_level_spec l0_2 : List Int)
      (vnext i : Int) (vnext0_2 : List Int) (retval a : Int) (l1 : List Int)
      (PreH1 : l0_2 = a :: l1)
      (PreH2 : safeExec ATrue
        (applyf (constr_loop_from_after 0 str_low_level_spec i vnext0_2) retval)
        X_low_level_spec)
      (PreH3 : 0 <= retval) (PreH4 : retval < i + 1)
      (PreH5 : i < n_low_level_spec) (PreH6 : n_low_level_spec < INT_MAX)
      (PreH7 : 1 <= i),
    intArray.full vnext (i + 1)
          (replace_Znth i retval (vnext0_2 ++ [a])) **
        intArray.full (vnext + (i + 1) * intSize)
          (n_low_level_spec - (i + 1)) l1 **
        charArray.full patn_pre (n_low_level_spec + 1)
          (str_low_level_spec ++ [0]) |--
      EX l0 : List Int, EX vnext0 : List Int,
        “ safeExec ATrue
          (constr_loop_from 0 str_low_level_spec (i + 1) vnext0 retval)
          X_low_level_spec ” &&
        “ n_low_level_spec < INT_MAX ” && “ 1 <= i + 1 ” &&
        charArray.full patn_pre (n_low_level_spec + 1)
          (str_low_level_spec ++ [0]) **
        intArray.full vnext (i + 1) vnext0 **
        intArray.full (vnext + (i + 1) * intSize)
          (n_low_level_spec - (i + 1)) l0) ∨
  (forall (X_low_level_spec : List Int -> Unit -> Prop)
      (n_low_level_spec : Int) (str_low_level_spec l0_2 : List Int)
      (i : Int) (vnext0_2 : List Int) (retval a : Int) (l1 : List Int)
      (PreH1 : l0_2 = a :: l1)
      (PreH2 : safeExec ATrue
        (applyf (constr_loop_from_after 0 str_low_level_spec i vnext0_2) retval)
        X_low_level_spec)
      (PreH3 : 0 <= retval) (PreH4 : retval < i + 1)
      (PreH5 : i < n_low_level_spec) (PreH6 : n_low_level_spec < INT_MAX)
      (PreH7 : 1 <= i),
    TT && emp |--
      “ safeExec ATrue
        (constr_loop_from 0 str_low_level_spec (i + 1)
          (replace_Znth i retval (vnext0_2 ++ [a])) retval)
        X_low_level_spec ” && emp)

noncomputable def constr_return_wit_1 : Prop :=
  (forall (patn_pre : Int) (X_low_level_spec : List Int -> Unit -> Prop)
      (n_low_level_spec : Int) (str_low_level_spec l0 : List Int)
      (vnext_2 i : Int) (vnext0 : List Int) (j : Int)
      (PreH1 : i >= n_low_level_spec)
      (PreH2 : safeExec ATrue
        (constr_loop_from 0 str_low_level_spec i vnext0 j) X_low_level_spec)
      (PreH3 : n_low_level_spec < INT_MAX) (PreH4 : 1 <= i),
    charArray.full patn_pre (n_low_level_spec + 1)
          (str_low_level_spec ++ [0]) **
        intArray.full vnext_2 i vnext0 **
        intArray.full (vnext_2 + i * intSize) (n_low_level_spec - i) l0 |--
      EX vnext : List Int,
        “ safeExec ATrue (MonadErr.ret vnext) X_low_level_spec ” &&
        intArray.full vnext_2 n_low_level_spec vnext **
        charArray.full patn_pre (n_low_level_spec + 1)
          (str_low_level_spec ++ [0])) ∨
  (forall (X_low_level_spec : List Int -> Unit -> Prop)
      (n_low_level_spec : Int) (str_low_level_spec l0 : List Int)
      (vnext_2 i : Int) (vnext0 : List Int) (j : Int)
      (PreH1 : i >= n_low_level_spec)
      (PreH2 : safeExec ATrue
        (constr_loop_from 0 str_low_level_spec i vnext0 j) X_low_level_spec)
      (PreH3 : n_low_level_spec < INT_MAX) (PreH4 : 1 <= i),
    intArray.full vnext_2 i vnext0 **
        intArray.full (vnext_2 + i * intSize) (n_low_level_spec - i) l0 |--
      EX vnext : List Int,
        “ safeExec ATrue (MonadErr.ret vnext) X_low_level_spec ” &&
        intArray.full vnext_2 n_low_level_spec vnext)

noncomputable def constr_partial_solve_wit_5_pure : Prop :=
  (forall (patn_pre : Int) (X_low_level_spec : List Int -> Unit -> Prop)
      (n_low_level_spec : Int) (str_low_level_spec l0 : List Int)
      (vnext i j : Int) (vnext0 : List Int)
      (PreH1 : i < n_low_level_spec)
      (PreH2 : safeExec ATrue
        (constr_loop_from 0 str_low_level_spec i vnext0 j) X_low_level_spec)
      (PreH3 : n_low_level_spec < INT_MAX) (PreH4 : 1 <= i),
    charArray.full patn_pre (n_low_level_spec + 1)
          (str_low_level_spec ++ [0]) **
        (&("j") # INT |-> (j)) **
        (&("i") # INT |-> (i)) **
        (&("patn") # PTR |-> (patn_pre)) **
        (&("len") # INT |-> (n_low_level_spec)) **
        (&("vnext") # PTR |-> (vnext)) **
        intArray.full vnext i vnext0 **
        intArray.full (vnext + i * intSize) (n_low_level_spec - i) l0 |--
      “ i <= n_low_level_spec ” && “ n_low_level_spec < INT_MAX ” &&
      “ safeExec ATrue
        (MonadErr.bind
          (inner_loop 0 str_low_level_spec vnext0
            (Znth i (str_low_level_spec ++ [0]) 0) j)
          (constr_loop_from_after 0 str_low_level_spec i vnext0))
        X_low_level_spec ”) ∨
  (forall (patn_pre : Int) (X_low_level_spec : List Int -> Unit -> Prop)
      (n_low_level_spec : Int) (str_low_level_spec l0 : List Int)
      (vnext i j : Int) (vnext0 : List Int)
      (PreH1 : n_low_level_spec <= INT_MAX) (PreH2 : i <= INT_MAX)
      (PreH3 : j <= INT_MAX) (PreH4 : n_low_level_spec >= INT_MIN)
      (PreH5 : i >= INT_MIN) (PreH6 : j >= INT_MIN)
      (PreH7 : i < n_low_level_spec)
      (PreH8 : safeExec ATrue
        (constr_loop_from 0 str_low_level_spec i vnext0 j) X_low_level_spec)
      (PreH9 : n_low_level_spec < INT_MAX) (PreH10 : 1 <= i),
    charArray.full patn_pre (n_low_level_spec + 1)
          (str_low_level_spec ++ [0]) **
        (&("j") # INT |-> (j)) **
        (&("i") # INT |-> (i)) **
        (&("patn") # PTR |-> (patn_pre)) **
        (&("len") # INT |-> (n_low_level_spec)) **
        (&("vnext") # PTR |-> (vnext)) **
        intArray.full vnext i vnext0 **
        intArray.full (vnext + i * intSize) (n_low_level_spec - i) l0 |--
      “ safeExec ATrue
        (MonadErr.bind
          (inner_loop 0 str_low_level_spec vnext0
            (Znth i (str_low_level_spec ++ [0]) 0) j)
          (constr_loop_from_after 0 str_low_level_spec i vnext0))
        X_low_level_spec ”)

noncomputable def constr_which_implies_wit_1 : Prop :=
  (forall (n_low_level_spec : Int) (l0 : List Int) (i vnext : Int)
      (PreH1 : i < n_low_level_spec),
    intArray.full (vnext + i * intSize) (n_low_level_spec - i) l0 |--
      EX a : Int, EX l1 : List Int,
        “ l0 = a :: l1 ” &&
        ((vnext + i * intSize) # INT |-> (a)) **
        intArray.full (vnext + (i + 1) * intSize)
          (n_low_level_spec - (i + 1)) l1) ∨
  (forall (n_low_level_spec : Int) (l0 : List Int) (i vnext : Int)
      (PreH1 : i < n_low_level_spec),
    intArray.full (vnext + i * intSize) (n_low_level_spec - i) l0 |--
      EX a : Int, EX l1 : List Int,
        “ l0 = a :: l1 ” &&
        ((vnext + i * intSize) # INT |-> (a)) **
        intArray.full (vnext + (i + 1) * intSize)
          (n_low_level_spec - (i + 1)) l1)

noncomputable def match_entail_wit_1 : Prop :=
  (forall (vnext_pre text_pre patn_pre : Int)
      (X_low_level_spec : Option Int -> Unit -> Prop)
      (m_low_level_spec n_low_level_spec : Int)
      (vnext0_low_level_spec text0_low_level_spec patn0_low_level_spec : List Int)
      (retval retval_2 : Int) (PreH1 : retval_2 = n_low_level_spec)
      (PreH2 : retval = m_low_level_spec)
      (PreH3 : safeExec ATrue
        (match_loop 0 patn0_low_level_spec text0_low_level_spec
          vnext0_low_level_spec) X_low_level_spec)
      (PreH4 : n_low_level_spec > 0) (PreH5 : n_low_level_spec < INT_MAX)
      (PreH6 : m_low_level_spec < INT_MAX),
    charArray.full patn_pre (n_low_level_spec + 1)
          (patn0_low_level_spec ++ [0]) **
        (&("patn_len") # INT |-> (retval_2)) **
        charArray.full text_pre (m_low_level_spec + 1)
          (text0_low_level_spec ++ [0]) **
        (&("text_len") # INT |-> (retval)) **
        intArray.full vnext_pre n_low_level_spec vnext0_low_level_spec |--
      “ safeExec ATrue
        (match_loop_from 0 patn0_low_level_spec text0_low_level_spec
          vnext0_low_level_spec 0 0) X_low_level_spec ” &&
      “ n_low_level_spec < INT_MAX ” && “ m_low_level_spec < INT_MAX ” &&
      “ (0 : Int) >= 0 ” && “ retval_2 = n_low_level_spec ” &&
      “ retval = m_low_level_spec ” && “ n_low_level_spec > 0 ” &&
      “ n_low_level_spec < INT_MAX ” && “ m_low_level_spec < INT_MAX ” &&
      (&("text_len") # INT |-> (m_low_level_spec)) **
      (&("patn_len") # INT |-> (n_low_level_spec)) **
      charArray.full patn_pre (n_low_level_spec + 1)
        (patn0_low_level_spec ++ [0]) **
      charArray.full text_pre (m_low_level_spec + 1)
        (text0_low_level_spec ++ [0]) **
      intArray.full vnext_pre n_low_level_spec vnext0_low_level_spec) ∨
  (forall (X_low_level_spec : Option Int -> Unit -> Prop)
      (m_low_level_spec n_low_level_spec : Int)
      (vnext0_low_level_spec text0_low_level_spec patn0_low_level_spec : List Int)
      (retval retval_2 : Int) (PreH1 : retval_2 = n_low_level_spec)
      (PreH2 : retval = m_low_level_spec)
      (PreH3 : safeExec ATrue
        (match_loop 0 patn0_low_level_spec text0_low_level_spec
          vnext0_low_level_spec) X_low_level_spec)
      (PreH4 : n_low_level_spec > 0) (PreH5 : n_low_level_spec < INT_MAX)
      (PreH6 : m_low_level_spec < INT_MAX),
    TT && emp |--
      “ safeExec ATrue
        (match_loop_from 0 patn0_low_level_spec text0_low_level_spec
          vnext0_low_level_spec 0 0) X_low_level_spec ” && emp)

noncomputable def match_entail_wit_2 : Prop :=
  (forall (vnext_pre text_pre patn_pre : Int)
      (X_low_level_spec : Option Int -> Unit -> Prop)
      (m_low_level_spec n_low_level_spec : Int)
      (vnext0_low_level_spec text0_low_level_spec patn0_low_level_spec : List Int)
      (retval retval_2 i retval_3 : Int)
      (PreH1 : retval_3 ≠ n_low_level_spec)
      (PreH2 : safeExec ATrue
        (applyf (match_loop_from_after 0 patn0_low_level_spec
          text0_low_level_spec vnext0_low_level_spec i) retval_3)
        X_low_level_spec)
      (PreH3 : 0 <= retval_3) (PreH4 : retval_3 < n_low_level_spec + 1)
      (PreH5 : i < m_low_level_spec) (PreH6 : n_low_level_spec < INT_MAX)
      (PreH7 : m_low_level_spec < INT_MAX) (PreH8 : i >= 0)
      (PreH9 : retval_2 = n_low_level_spec)
      (PreH10 : retval = m_low_level_spec) (PreH11 : n_low_level_spec > 0)
      (PreH12 : n_low_level_spec < INT_MAX)
      (PreH13 : m_low_level_spec < INT_MAX),
    charArray.full patn_pre (n_low_level_spec + 1)
          (patn0_low_level_spec ++ [0]) **
        intArray.full vnext_pre n_low_level_spec vnext0_low_level_spec **
        charArray.full text_pre (m_low_level_spec + 1)
          (text0_low_level_spec ++ [0]) |--
      “ safeExec ATrue
        (match_loop_from 0 patn0_low_level_spec text0_low_level_spec
          vnext0_low_level_spec (i + 1) retval_3) X_low_level_spec ” &&
      “ n_low_level_spec < INT_MAX ” && “ m_low_level_spec < INT_MAX ” &&
      “ i + 1 >= 0 ” && “ retval_2 = n_low_level_spec ” &&
      “ retval = m_low_level_spec ” && “ n_low_level_spec > 0 ” &&
      “ n_low_level_spec < INT_MAX ” && “ m_low_level_spec < INT_MAX ” &&
      charArray.full patn_pre (n_low_level_spec + 1)
        (patn0_low_level_spec ++ [0]) **
      charArray.full text_pre (m_low_level_spec + 1)
        (text0_low_level_spec ++ [0]) **
      intArray.full vnext_pre n_low_level_spec vnext0_low_level_spec) ∨
  (forall (X_low_level_spec : Option Int -> Unit -> Prop)
      (m_low_level_spec n_low_level_spec : Int)
      (vnext0_low_level_spec text0_low_level_spec patn0_low_level_spec : List Int)
      (retval retval_2 i retval_3 : Int)
      (PreH1 : retval_3 ≠ n_low_level_spec)
      (PreH2 : safeExec ATrue
        (applyf (match_loop_from_after 0 patn0_low_level_spec
          text0_low_level_spec vnext0_low_level_spec i) retval_3)
        X_low_level_spec)
      (PreH3 : 0 <= retval_3) (PreH4 : retval_3 < n_low_level_spec + 1)
      (PreH5 : i < m_low_level_spec) (PreH6 : n_low_level_spec < INT_MAX)
      (PreH7 : m_low_level_spec < INT_MAX) (PreH8 : i >= 0)
      (PreH9 : retval_2 = n_low_level_spec)
      (PreH10 : retval = m_low_level_spec) (PreH11 : n_low_level_spec > 0)
      (PreH12 : n_low_level_spec < INT_MAX)
      (PreH13 : m_low_level_spec < INT_MAX),
    TT && emp |--
      “ safeExec ATrue
        (match_loop_from 0 patn0_low_level_spec text0_low_level_spec
          vnext0_low_level_spec (i + 1) retval_3) X_low_level_spec ” && emp)

noncomputable def match_return_wit_1 : Prop :=
  (forall (vnext_pre text_pre patn_pre : Int)
      (X_low_level_spec : Option Int -> Unit -> Prop)
      (m_low_level_spec n_low_level_spec : Int)
      (vnext0_low_level_spec text0_low_level_spec patn0_low_level_spec : List Int)
      (retval retval_2 i j : Int) (PreH1 : i >= m_low_level_spec)
      (PreH2 : safeExec ATrue
        (match_loop_from 0 patn0_low_level_spec text0_low_level_spec
          vnext0_low_level_spec i j) X_low_level_spec)
      (PreH3 : n_low_level_spec < INT_MAX) (PreH4 : m_low_level_spec < INT_MAX)
      (PreH5 : i >= 0) (PreH6 : retval_2 = n_low_level_spec)
      (PreH7 : retval = m_low_level_spec) (PreH8 : n_low_level_spec > 0)
      (PreH9 : n_low_level_spec < INT_MAX)
      (PreH10 : m_low_level_spec < INT_MAX),
    charArray.full patn_pre (n_low_level_spec + 1)
          (patn0_low_level_spec ++ [0]) **
        charArray.full text_pre (m_low_level_spec + 1)
          (text0_low_level_spec ++ [0]) **
        intArray.full vnext_pre n_low_level_spec vnext0_low_level_spec |--
      EX ret : Option Int,
        “ safeExec ATrue (MonadErr.ret ret) X_low_level_spec ” &&
        “ (-1 : Int) = option_int_repr ret ” &&
        charArray.full patn_pre (n_low_level_spec + 1)
          (patn0_low_level_spec ++ [0]) **
        charArray.full text_pre (m_low_level_spec + 1)
          (text0_low_level_spec ++ [0]) **
        intArray.full vnext_pre n_low_level_spec vnext0_low_level_spec) ∨
  (forall (X_low_level_spec : Option Int -> Unit -> Prop)
      (m_low_level_spec n_low_level_spec : Int)
      (vnext0_low_level_spec text0_low_level_spec patn0_low_level_spec : List Int)
      (retval retval_2 i j : Int) (PreH1 : i >= m_low_level_spec)
      (PreH2 : safeExec ATrue
        (match_loop_from 0 patn0_low_level_spec text0_low_level_spec
          vnext0_low_level_spec i j) X_low_level_spec)
      (PreH3 : n_low_level_spec < INT_MAX) (PreH4 : m_low_level_spec < INT_MAX)
      (PreH5 : i >= 0) (PreH6 : retval_2 = n_low_level_spec)
      (PreH7 : retval = m_low_level_spec) (PreH8 : n_low_level_spec > 0)
      (PreH9 : n_low_level_spec < INT_MAX)
      (PreH10 : m_low_level_spec < INT_MAX),
    TT && emp |-- EX ret : Option Int,
      “ safeExec ATrue (MonadErr.ret ret) X_low_level_spec ” &&
      “ (-1 : Int) = option_int_repr ret ” && emp)

noncomputable def match_return_wit_2 : Prop :=
  (forall (vnext_pre text_pre patn_pre : Int)
      (X_low_level_spec : Option Int -> Unit -> Prop)
      (m_low_level_spec n_low_level_spec : Int)
      (vnext0_low_level_spec text0_low_level_spec patn0_low_level_spec : List Int)
      (retval retval_2 i retval_3 : Int)
      (PreH1 : retval_3 = n_low_level_spec)
      (PreH2 : safeExec ATrue
        (applyf (match_loop_from_after 0 patn0_low_level_spec
          text0_low_level_spec vnext0_low_level_spec i) retval_3)
        X_low_level_spec)
      (PreH3 : 0 <= retval_3) (PreH4 : retval_3 < n_low_level_spec + 1)
      (PreH5 : i < m_low_level_spec) (PreH6 : n_low_level_spec < INT_MAX)
      (PreH7 : m_low_level_spec < INT_MAX) (PreH8 : i >= 0)
      (PreH9 : retval_2 = n_low_level_spec)
      (PreH10 : retval = m_low_level_spec) (PreH11 : n_low_level_spec > 0)
      (PreH12 : n_low_level_spec < INT_MAX)
      (PreH13 : m_low_level_spec < INT_MAX),
    charArray.full patn_pre (n_low_level_spec + 1)
          (patn0_low_level_spec ++ [0]) **
        intArray.full vnext_pre n_low_level_spec vnext0_low_level_spec **
        charArray.full text_pre (m_low_level_spec + 1)
          (text0_low_level_spec ++ [0]) |--
      EX ret : Option Int,
        “ safeExec ATrue (MonadErr.ret ret) X_low_level_spec ” &&
        “ i - n_low_level_spec + 1 = option_int_repr ret ” &&
        charArray.full patn_pre (n_low_level_spec + 1)
          (patn0_low_level_spec ++ [0]) **
        charArray.full text_pre (m_low_level_spec + 1)
          (text0_low_level_spec ++ [0]) **
        intArray.full vnext_pre n_low_level_spec vnext0_low_level_spec) ∨
  (forall (X_low_level_spec : Option Int -> Unit -> Prop)
      (m_low_level_spec n_low_level_spec : Int)
      (vnext0_low_level_spec text0_low_level_spec patn0_low_level_spec : List Int)
      (retval retval_2 i retval_3 : Int)
      (PreH1 : retval_3 = n_low_level_spec)
      (PreH2 : safeExec ATrue
        (applyf (match_loop_from_after 0 patn0_low_level_spec
          text0_low_level_spec vnext0_low_level_spec i) retval_3)
        X_low_level_spec)
      (PreH3 : 0 <= retval_3) (PreH4 : retval_3 < n_low_level_spec + 1)
      (PreH5 : i < m_low_level_spec) (PreH6 : n_low_level_spec < INT_MAX)
      (PreH7 : m_low_level_spec < INT_MAX) (PreH8 : i >= 0)
      (PreH9 : retval_2 = n_low_level_spec)
      (PreH10 : retval = m_low_level_spec) (PreH11 : n_low_level_spec > 0)
      (PreH12 : n_low_level_spec < INT_MAX)
      (PreH13 : m_low_level_spec < INT_MAX),
    TT && emp |-- EX ret : Option Int,
      “ safeExec ATrue (MonadErr.ret ret) X_low_level_spec ” &&
      “ i - n_low_level_spec + 1 = option_int_repr ret ” && emp)

noncomputable def match_partial_solve_wit_4_pure : Prop :=
  (forall (vnext_pre text_pre patn_pre : Int)
      (X_low_level_spec : Option Int -> Unit -> Prop)
      (m_low_level_spec n_low_level_spec : Int)
      (vnext0_low_level_spec text0_low_level_spec patn0_low_level_spec : List Int)
      (retval retval_2 i j : Int) (PreH1 : i < m_low_level_spec)
      (PreH2 : safeExec ATrue
        (match_loop_from 0 patn0_low_level_spec text0_low_level_spec
          vnext0_low_level_spec i j) X_low_level_spec)
      (PreH3 : n_low_level_spec < INT_MAX) (PreH4 : m_low_level_spec < INT_MAX)
      (PreH5 : i >= 0) (PreH6 : retval_2 = n_low_level_spec)
      (PreH7 : retval = m_low_level_spec) (PreH8 : n_low_level_spec > 0)
      (PreH9 : n_low_level_spec < INT_MAX)
      (PreH10 : m_low_level_spec < INT_MAX),
    charArray.full text_pre (m_low_level_spec + 1)
          (text0_low_level_spec ++ [0]) **
        (&("j") # INT |-> (j)) **
        (&("i") # INT |-> (i)) **
        (&("vnext") # PTR |-> (vnext_pre)) **
        (&("text") # PTR |-> (text_pre)) **
        (&("patn") # PTR |-> (patn_pre)) **
        (&("text_len") # INT |-> (m_low_level_spec)) **
        (&("patn_len") # INT |-> (n_low_level_spec)) **
        charArray.full patn_pre (n_low_level_spec + 1)
          (patn0_low_level_spec ++ [0]) **
        intArray.full vnext_pre n_low_level_spec vnext0_low_level_spec |--
      “ n_low_level_spec <= n_low_level_spec ” &&
      “ n_low_level_spec < INT_MAX ” &&
      “ safeExec ATrue
        (MonadErr.bind
          (inner_loop 0 patn0_low_level_spec vnext0_low_level_spec
            (Znth i (text0_low_level_spec ++ [0]) 0) j)
          (match_loop_from_after 0 patn0_low_level_spec text0_low_level_spec
            vnext0_low_level_spec i)) X_low_level_spec ”) ∨
  (forall (vnext_pre text_pre patn_pre : Int)
      (X_low_level_spec : Option Int -> Unit -> Prop)
      (m_low_level_spec n_low_level_spec : Int)
      (vnext0_low_level_spec text0_low_level_spec patn0_low_level_spec : List Int)
      (retval retval_2 i j : Int)
      (PreH1 : n_low_level_spec <= INT_MAX) (PreH2 : m_low_level_spec <= INT_MAX)
      (PreH3 : i <= INT_MAX) (PreH4 : j <= INT_MAX)
      (PreH5 : n_low_level_spec >= INT_MIN) (PreH6 : m_low_level_spec >= INT_MIN)
      (PreH7 : i >= INT_MIN) (PreH8 : j >= INT_MIN)
      (PreH9 : i < m_low_level_spec)
      (PreH10 : safeExec ATrue
        (match_loop_from 0 patn0_low_level_spec text0_low_level_spec
          vnext0_low_level_spec i j) X_low_level_spec)
      (PreH11 : n_low_level_spec < INT_MAX)
      (PreH12 : m_low_level_spec < INT_MAX) (PreH13 : i >= 0)
      (PreH14 : retval_2 = n_low_level_spec)
      (PreH15 : retval = m_low_level_spec) (PreH16 : n_low_level_spec > 0)
      (PreH17 : n_low_level_spec < INT_MAX)
      (PreH18 : m_low_level_spec < INT_MAX),
    charArray.full text_pre (m_low_level_spec + 1)
          (text0_low_level_spec ++ [0]) **
        (&("j") # INT |-> (j)) **
        (&("i") # INT |-> (i)) **
        (&("vnext") # PTR |-> (vnext_pre)) **
        (&("text") # PTR |-> (text_pre)) **
        (&("patn") # PTR |-> (patn_pre)) **
        (&("text_len") # INT |-> (m_low_level_spec)) **
        (&("patn_len") # INT |-> (n_low_level_spec)) **
        charArray.full patn_pre (n_low_level_spec + 1)
          (patn0_low_level_spec ++ [0]) **
        intArray.full vnext_pre n_low_level_spec vnext0_low_level_spec |--
      “ safeExec ATrue
        (MonadErr.bind
          (inner_loop 0 patn0_low_level_spec vnext0_low_level_spec
            (Znth i (text0_low_level_spec ++ [0]) 0) j)
          (match_loop_from_after 0 patn0_low_level_spec text0_low_level_spec
            vnext0_low_level_spec i)) X_low_level_spec ”)

noncomputable def match_derive_high_level_spec_by_low_level_spec : Prop :=
  forall (vnext_pre text_pre patn_pre : Int)
      (m_high_level_spec n_high_level_spec : Int)
      (vnext0_high_level_spec text0_high_level_spec
        patn0_high_level_spec : List Int),
    “ is_prefix_func vnext0_high_level_spec patn0_high_level_spec ” &&
      “ n_high_level_spec > 0 ” && “ n_high_level_spec < INT_MAX ” &&
      “ m_high_level_spec < INT_MAX ” &&
      charArray.full patn_pre (n_high_level_spec + 1)
          (patn0_high_level_spec ++ [0]) **
        charArray.full text_pre (m_high_level_spec + 1)
          (text0_high_level_spec ++ [0]) **
        intArray.full vnext_pre n_high_level_spec vnext0_high_level_spec |--
    EX patn0_low_level_spec : List Int,
    EX text0_low_level_spec : List Int,
    EX vnext0_low_level_spec : List Int,
    EX n_low_level_spec : Int,
    EX m_low_level_spec : Int,
    EX X_low_level_spec : (Option Int -> Unit -> Prop),
      (“ safeExec ATrue
          (match_loop 0 patn0_low_level_spec text0_low_level_spec
            vnext0_low_level_spec) X_low_level_spec ” &&
        “ n_low_level_spec > 0 ” && “ n_low_level_spec < INT_MAX ” &&
        “ m_low_level_spec < INT_MAX ” &&
        charArray.full patn_pre (n_low_level_spec + 1)
            (patn0_low_level_spec ++ [0]) **
          charArray.full text_pre (m_low_level_spec + 1)
            (text0_low_level_spec ++ [0]) **
          intArray.full vnext_pre n_low_level_spec vnext0_low_level_spec) **
      ((EX ret : Option Int, EX retval_2 : Int,
          “ safeExec ATrue (MonadErr.ret ret) X_low_level_spec ” &&
          “ retval_2 = option_int_repr ret ” &&
          charArray.full patn_pre (n_low_level_spec + 1)
              (patn0_low_level_spec ++ [0]) **
            charArray.full text_pre (m_low_level_spec + 1)
              (text0_low_level_spec ++ [0]) **
            intArray.full vnext_pre n_low_level_spec vnext0_low_level_spec) -*
        ((EX retval : Int,
            “ retval = (-1 : Int) ” &&
            “ no_occurance patn0_high_level_spec text0_high_level_spec ” &&
            charArray.full patn_pre (n_high_level_spec + 1)
                (patn0_high_level_spec ++ [0]) **
              charArray.full text_pre (m_high_level_spec + 1)
                (text0_high_level_spec ++ [0]) **
              intArray.full vnext_pre n_high_level_spec
                vnext0_high_level_spec) ||
          (EX retval : Int,
            “ retval >= 0 ” &&
            “ first_occur patn0_high_level_spec text0_high_level_spec retval ” &&
            charArray.full patn_pre (n_high_level_spec + 1)
                (patn0_high_level_spec ++ [0]) **
              charArray.full text_pre (m_high_level_spec + 1)
                (text0_high_level_spec ++ [0]) **
              intArray.full vnext_pre n_high_level_spec
                vnext0_high_level_spec)))

noncomputable def constr_derive_high_level_spec_by_low_level_spec : Prop :=
  forall (patn_pre n_high_level_spec : Int)
      (str_high_level_spec : List Int),
    “ n_high_level_spec > 0 ” && “ n_high_level_spec < INT_MAX ” &&
      charArray.full patn_pre (n_high_level_spec + 1)
        (str_high_level_spec ++ [0]) |--
    EX str_low_level_spec : List Int,
    EX n_low_level_spec : Int,
    EX X_low_level_spec : (List Int -> Unit -> Prop),
      (“ safeExec ATrue (constr_loop 0 str_low_level_spec)
          X_low_level_spec ” &&
        “ n_low_level_spec > 0 ” && “ n_low_level_spec < INT_MAX ” &&
        charArray.full patn_pre (n_low_level_spec + 1)
          (str_low_level_spec ++ [0])) **
      ((EX vnext_2 : List Int, EX retval_2 : Int,
          “ safeExec ATrue (MonadErr.ret vnext_2) X_low_level_spec ” &&
          intArray.full retval_2 n_low_level_spec vnext_2 **
            charArray.full patn_pre (n_low_level_spec + 1)
              (str_low_level_spec ++ [0])) -*
        (EX vnext : List Int, EX retval : Int,
          “ is_prefix_func vnext str_high_level_spec ” &&
          intArray.full retval n_high_level_spec vnext **
            charArray.full patn_pre (n_high_level_spec + 1)
              (str_high_level_spec ++ [0])))

noncomputable def inner_derive_bind_spec_by_low_level_spec : Prop :=
  forall (B : Type) (j_pre ch_pre vnext_pre str_pre : Int)
      (f_bind_spec : Int -> program Unit B)
      (X_bind_spec : B -> Unit -> Prop)
      (m_bind_spec n_bind_spec : Int)
      (vnext0_bind_spec str0_bind_spec : List Int),
    “ safeExec ATrue
        (MonadErr.bind
          (inner_loop 0 str0_bind_spec vnext0_bind_spec ch_pre j_pre)
          f_bind_spec) X_bind_spec ” &&
      “ m_bind_spec <= n_bind_spec ” && “ n_bind_spec < INT_MAX ” &&
      charArray.full str_pre (n_bind_spec + 1)
          (str0_bind_spec ++ [0]) **
        intArray.full vnext_pre m_bind_spec vnext0_bind_spec |--
    EX str0_low_level_spec : List Int,
    EX vnext0_low_level_spec : List Int,
    EX n_low_level_spec : Int,
    EX m_low_level_spec : Int,
    EX X_low_level_spec : (Int -> Unit -> Prop),
      (“ safeExec ATrue
          (inner_loop 0 str0_low_level_spec vnext0_low_level_spec ch_pre j_pre)
          X_low_level_spec ” &&
        “ m_low_level_spec <= n_low_level_spec ” &&
        “ n_low_level_spec < INT_MAX ” &&
        charArray.full str_pre (n_low_level_spec + 1)
            (str0_low_level_spec ++ [0]) **
          intArray.full vnext_pre m_low_level_spec vnext0_low_level_spec) **
      ((EX retval_2 : Int,
          “ safeExec ATrue (MonadErr.ret retval_2) X_low_level_spec ” &&
          “ 0 <= retval_2 ” && “ retval_2 < m_low_level_spec + 1 ” &&
          charArray.full str_pre (n_low_level_spec + 1)
              (str0_low_level_spec ++ [0]) **
            intArray.full vnext_pre m_low_level_spec vnext0_low_level_spec) -*
        (EX retval : Int,
          “ safeExec ATrue (applyf f_bind_spec retval) X_bind_spec ” &&
          “ 0 <= retval ” && “ retval < m_bind_spec + 1 ” &&
          charArray.full str_pre (n_bind_spec + 1)
              (str0_bind_spec ++ [0]) **
            intArray.full vnext_pre m_bind_spec vnext0_bind_spec))

end SimpleC.EE.kmp_rel_goal
