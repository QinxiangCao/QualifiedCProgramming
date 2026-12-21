import SimpleC.EE.LLM_bench.Algorithms.stock_trading.stock_trading_goal

namespace SimpleC.EE.LLM_bench.Algorithms.stock_trading.stock_trading_proof_manual_safety

open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC
variable [programVariables : CEnv]
local instance : SacContext := ⟨naive_C_Rules⟩
set_option maxHeartbeats 1200000

theorem proof_of_maximum_profit_safety_wit_129 : SimpleC.EE.LLM_bench.Algorithms.stock_trading.stock_trading_goal.maximum_profit_safety_wit_129 := by
  intro ap_l bp_l buy_l sell_l days max_stock wait_days ap bp buy_limit sell_limit queue_l dp_l neg_inf width i j source_day best_index head tail bid_price sell_cap sell_candidate __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49
  have hlo : 0 ≤ i * width := mul_nonneg (by omega) (by omega)
  have hhi : i * width ≤ 990 * 991 := mul_le_mul (by omega) (by omega) (by omega) (by decide)
  split_pures <;> dump_pre_spatial <;> simp only [INT_MIN, INT_MAX] <;> omega

theorem proof_of_maximum_profit_safety_wit_191 : SimpleC.EE.LLM_bench.Algorithms.stock_trading.stock_trading_goal.maximum_profit_safety_wit_191 := by
  intro ap_l bp_l buy_l sell_l days max_stock wait_days ap bp buy_limit sell_limit queue_l dp_l neg_inf width i source_day bid_price sell_cap ask_price buy_cap j best_index head tail PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50
  have hlo : 0 ≤ source_day * width := mul_nonneg (by omega) (by omega)
  have hhi : source_day * width ≤ 990 * 991 := mul_le_mul (by omega) (by omega) (by omega) (by decide)
  split_pures <;> dump_pre_spatial <;> simp only [INT_MIN, INT_MAX] <;> omega

theorem proof_of_maximum_profit_safety_wit_193 : SimpleC.EE.LLM_bench.Algorithms.stock_trading.stock_trading_goal.maximum_profit_safety_wit_193 := by
  intro ap_l bp_l buy_l sell_l days max_stock wait_days ap bp buy_limit sell_limit queue_l dp_l neg_inf width i j source_day best_index head bid_price sell_cap ask_price buy_cap tail buy_candidate __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49
  have hlo : 0 ≤ i * width := mul_nonneg (by omega) (by omega)
  have hhi : i * width ≤ 990 * 991 := mul_le_mul (by omega) (by omega) (by omega) (by decide)
  split_pures <;> dump_pre_spatial <;> simp only [INT_MIN, INT_MAX] <;> omega

theorem proof_of_maximum_profit_safety_wit_195 : SimpleC.EE.LLM_bench.Algorithms.stock_trading.stock_trading_goal.maximum_profit_safety_wit_195 := by
  intro ap_l bp_l buy_l sell_l days max_stock wait_days ap bp buy_limit sell_limit queue_l dp_l neg_inf width i j source_day best_index head bid_price sell_cap ask_price buy_cap tail buy_candidate __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50
  have hlo : 0 ≤ i * width := mul_nonneg (by omega) (by omega)
  have hhi : i * width ≤ 990 * 991 := mul_le_mul (by omega) (by omega) (by omega) (by decide)
  split_pures <;> dump_pre_spatial <;> simp only [INT_MIN, INT_MAX] <;> omega

theorem proof_of_maximum_profit_safety_wit_209 : SimpleC.EE.LLM_bench.Algorithms.stock_trading.stock_trading_goal.maximum_profit_safety_wit_209 := by
  intro ap_l bp_l buy_l sell_l days max_stock wait_days ap bp buy_limit sell_limit queue_l dp_l neg_inf width j answer PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31
  have hlo : 0 ≤ days * width := mul_nonneg (by omega) (by omega)
  have hhi : days * width ≤ 990 * 991 := mul_le_mul (by omega) (by omega) (by omega) (by decide)
  split_pures <;> dump_pre_spatial <;> simp only [INT_MIN, INT_MAX] <;> omega

theorem proof_of_maximum_profit_safety_wit_211 : SimpleC.EE.LLM_bench.Algorithms.stock_trading.stock_trading_goal.maximum_profit_safety_wit_211 := by
  intro ap_l bp_l buy_l sell_l days max_stock wait_days ap bp buy_limit sell_limit queue_l dp_l neg_inf width j answer __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32
  have hlo : 0 ≤ days * width := mul_nonneg (by omega) (by omega)
  have hhi : days * width ≤ 990 * 991 := mul_le_mul (by omega) (by omega) (by omega) (by decide)
  split_pures <;> dump_pre_spatial <;> simp only [INT_MIN, INT_MAX] <;> omega

end SimpleC.EE.LLM_bench.Algorithms.stock_trading.stock_trading_proof_manual_safety
