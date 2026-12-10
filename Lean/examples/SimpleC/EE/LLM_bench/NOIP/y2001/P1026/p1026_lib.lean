import SimpleC.SL.LeanPrinterPrelude
import SumLib.ZRange
import MaxMinLib.Interface
namespace SimpleC.EE.LLM_bench.NOIP.y2001.P1026.p1026_lib
open AUXLib MaxMinLib
set_option linter.unusedVariables false
noncomputable section
noncomputable def WordMatches
    (text words lengths : List Int) (start word_index : Int) : Prop :=
  let word_length := Znth word_index lengths 0
  0 ≤ start ∧ (0 ≤ word_index ∧ word_index < Zlength lengths) ∧
  1 ≤ word_length ∧ start + word_length ≤ Zlength text ∧
  sublist start (start + word_length) text =
    sublist (word_index * 201) (word_index * 201 + word_length) words

noncomputable def ExactPartition
    (text_length segment_count : Int) (cuts : List Int) : Prop :=
  Zlength cuts = segment_count + 1 ∧
  Znth 0 cuts 0 = 0 ∧
  Znth segment_count cuts 0 = text_length ∧
  (∀ segment_index,
     (0 ≤ segment_index ∧ segment_index < segment_count) →
     Znth segment_index cuts 0 <
       Znth (segment_index + 1) cuts 0)

noncomputable def PartitionScore
    (text words lengths : List Int)
    (segment_count : Int) (cuts : List Int) (score : Int) : Prop :=
  score =
    SumLib.sum
      (fun start_index : Int =>
         (0 ≤ start_index ∧ start_index < Zlength text) ∧
         (∃ segment_index,
           (0 ≤ segment_index ∧ segment_index < segment_count) ∧
           Znth segment_index cuts 0 ≤ start_index ∧
           (∃ word_index,
             (0 ≤ word_index ∧ word_index < Zlength lengths) ∧
             start_index + Znth word_index lengths 0 ≤
               Znth (segment_index + 1) cuts 0 ∧
             WordMatches text words lengths start_index word_index)))
      (fun _ : Int => 1)

noncomputable def ExactSegmentsValue
    (text words lengths : List Int) («prefix» segments value : Int) : Prop :=
  max_value_of_subset_with_default (· ≤ ·)
    (fun scored : List Int × Int =>
       ExactPartition «prefix» segments (Prod.fst scored) ∧
       PartitionScore text words lengths segments (Prod.fst scored) (Prod.snd scored))
    (fun scored_partition : List Int × Int => Prod.snd scored_partition)
    0 value

noncomputable def MaximumWordCount
    (text_length segment_count word_count : Int)
    (text words lengths : List Int) (answer : Int) : Prop :=
  ExactSegmentsValue text words lengths text_length segment_count answer

noncomputable def EarliestEnd
    (text words lengths ending : List Int) : Prop :=
  ∀ start_index,
    (0 ≤ start_index ∧ start_index < Zlength text) →
    (Znth start_index ending 0 = Zlength text ∧
     ∀ word_index,
       (0 ≤ word_index ∧ word_index < Zlength lengths) →
       ¬ WordMatches text words lengths start_index word_index) ∨
    (∃ chosen,
       (0 ≤ chosen ∧ chosen < Zlength lengths) ∧
       WordMatches text words lengths start_index chosen ∧
       Znth start_index ending 0 =
         start_index + Znth chosen lengths 0 - 1 ∧
       ∀ word_index,
         (0 ≤ word_index ∧ word_index < Zlength lengths) →
         WordMatches text words lengths start_index word_index →
         Znth start_index ending 0 ≤
           start_index + Znth word_index lengths 0 - 1)

noncomputable def EarliestEndPrefix
    (text words lengths ending : List Int) (positions_done : Int) : Prop :=
  ∀ start_index,
    (0 ≤ start_index ∧ start_index < positions_done) →
    (Znth start_index ending 0 = Zlength text ∧
     ∀ word_index,
       (0 ≤ word_index ∧ word_index < Zlength lengths) →
       ¬ WordMatches text words lengths start_index word_index) ∨
    (∃ chosen,
       (0 ≤ chosen ∧ chosen < Zlength lengths) ∧
       WordMatches text words lengths start_index chosen ∧
       Znth start_index ending 0 =
         start_index + Znth chosen lengths 0 - 1 ∧
       ∀ word_index,
         (0 ≤ word_index ∧ word_index < Zlength lengths) →
         WordMatches text words lengths start_index word_index →
         Znth start_index ending 0 ≤
           start_index + Znth word_index lengths 0 - 1)

noncomputable def EarliestEndScan
    (text words lengths ending : List Int)
    (start_index words_done current_end : Int) : Prop :=
  EarliestEndPrefix text words lengths ending start_index ∧
  Znth start_index ending 0 = current_end ∧
  ((current_end = Zlength text ∧
   ∀ word_index,
     (0 ≤ word_index ∧ word_index < words_done) →
     ¬ WordMatches text words lengths start_index word_index) ∨
  (∃ chosen,
     (0 ≤ chosen ∧ chosen < words_done) ∧
     WordMatches text words lengths start_index chosen ∧
     current_end = start_index + Znth chosen lengths 0 - 1 ∧
     ∀ word_index,
       (0 ≤ word_index ∧ word_index < words_done) →
       WordMatches text words lengths start_index word_index →
       current_end ≤ start_index + Znth word_index lengths 0 - 1))

noncomputable def PrefixMatchChecked
    (text words lengths : List Int)
    (start word_index checked : Int) : Prop :=
  ∀ character_index,
    (0 ≤ character_index ∧ character_index < checked) →
    Znth (start + character_index) text 0 =
      Znth (word_index * 201 + character_index) words 0

noncomputable def MixedPrefixCells
    (cells : List (Option Int)) (values : List Int) (positions : Int) : Prop :=
  ∀ index,
    (0 ≤ index ∧ index < Zlength cells) →
    (index < positions →
      Znth index cells none = some (Znth index values 0)) ∧
    (positions ≤ index → Znth index cells none = none)

noncomputable def CountZeroInit
    (cells : List (Option Int)) (row_done column_done : Int) : Prop :=
  ∀ row column,
    (0 ≤ row ∧ row < 201) → (0 ≤ column ∧ column < 201) →
    (((row < row_done) ∨ (row = row_done ∧ column < column_done)) →
      Znth (row * 201 + column) cells none = some 0) ∧
    (((row > row_done) ∨ (row = row_done ∧ column_done ≤ column)) →
      Znth (row * 201 + column) cells none = none)

noncomputable def TableCells
    (cells : List (Option Int)) (values : List Int) : Prop :=
  ∀ index,
    (0 ≤ index ∧ index < Zlength cells) →
    Znth index cells none = some (Znth index values 0)

noncomputable def DPZeroInit
    (cells : List (Option Int)) (row_done column_done : Int) : Prop :=
  ∀ row column,
    (0 ≤ row ∧ row < 201) → (0 ≤ column ∧ column < 41) →
    ((row < row_done ∨ (row = row_done ∧ column < column_done)) →
      Znth (row * 41 + column) cells none = some 0) ∧
    ((row > row_done ∨ (row = row_done ∧ column_done ≤ column)) →
      Znth (row * 41 + column) cells none = none)

noncomputable def DPCells
    (cells : List (Option Int)) (values : List Int)
    (rows_done columns_done : Int) : Prop :=
  ∀ «prefix» segments,
    (0 ≤ «prefix» ∧ «prefix» < rows_done) → (0 ≤ segments ∧ segments < columns_done) →
    Znth («prefix» * 41 + segments) cells none =
      some (Znth («prefix» * 41 + segments) values 0)

noncomputable def DPTableFutureZero
    (table : List Int) (text_length segment_count segments : Int) : Prop :=
  ∀ «prefix» column,
    (0 ≤ «prefix» ∧ «prefix» ≤ text_length) → (segments < column ∧ column ≤ segment_count) →
    Znth («prefix» * 41 + column) table 0 = 0

noncomputable def IntervalCount
    (text words lengths ending : List Int) (low high value : Int) : Prop :=
  value =
    SumLib.sum
      (fun start_index : Int =>
         (low ≤ start_index ∧ start_index < high + 1) ∧
         0 ≤ low ∧ high < Zlength text ∧
         (∃ word_index,
            (0 ≤ word_index ∧ word_index < Zlength lengths) ∧
            WordMatches text words lengths start_index word_index ∧
            start_index + Znth word_index lengths 0 - 1 =
              Znth start_index ending 0 ∧
            Znth start_index ending 0 ≤ high))
      (fun _ : Int => 1)

noncomputable def IntervalTableDone
    (text words lengths ending : List Int)
    (table : List Int) (low_done : Int) : Prop :=
  ∀ low high,
    (0 ≤ low ∧ low < Zlength text) →
    low_done < low →
    (low ≤ high ∧ high < Zlength text) →
    IntervalCount text words lengths ending low high
      (Znth (low * 201 + high) table 0)

noncomputable def IntervalTableReady
    (text words lengths ending : List Int)
    (table : List Int) (low_current : Int) : Prop :=
  IntervalTableDone text words lengths ending table low_current ∧
  ∀ high,
    0 ≤ low_current →
    (low_current ≤ high ∧ high < Zlength text) →
    IntervalCount text words lengths ending (low_current + 1) high
      (Znth ((low_current + 1) * 201 + high) table 0)

noncomputable def IntervalRowProgress
    (text words lengths ending : List Int)
    (table : List Int) (low high_done : Int) : Prop :=
  IntervalTableDone text words lengths ending table low ∧
  (∀ current_high,
    (low ≤ current_high ∧ current_high < Zlength text) →
    IntervalCount text words lengths ending (low + 1) current_high
      (Znth ((low + 1) * 201 + current_high) table 0)) ∧
  (∀ high,
    (low ≤ high ∧ high < high_done) →
    IntervalCount text words lengths ending low high
      (Znth (low * 201 + high) table 0))

noncomputable def ExactSegmentsCandidate
    (text words lengths ending : List Int)
    («prefix» segments previous_limit : Int) (candidate : Int) : Prop :=
  (segments = 1 ∧
   ∃ interval_value,
     IntervalCount text words lengths ending 0 («prefix» - 1)
       interval_value ∧ candidate = interval_value) ∨
  (2 ≤ segments ∧
   ∃ previous,
     (segments - 1 ≤ previous ∧ previous < previous_limit) ∧
     ∃ previous_value interval_value,
       ExactSegmentsValue text words lengths previous
         (segments - 1) previous_value ∧
       IntervalCount text words lengths ending previous
         («prefix» - 1) interval_value ∧
       candidate = previous_value + interval_value)

noncomputable def DPTableDone
    (text words lengths : List Int) (table : List Int)
    (segments_done prefix_limit : Int) : Prop :=
  ∀ «prefix» segments,
    0 ≤ «prefix» →
    (0 ≤ segments ∧ segments < segments_done) →
    («prefix» ≤ prefix_limit →
     ExactSegmentsValue text words lengths «prefix» segments
       (Znth («prefix» * 41 + segments) table 0)) ∧
    («prefix» < segments → Znth («prefix» * 41 + segments) table 0 = 0)

noncomputable def DPTablePrefix
    (text words lengths : List Int) (table : List Int)
    (segments prefix_done : Int) : Prop :=
  DPTableDone text words lengths table segments (Zlength text) ∧
  (∀ «prefix»,
    (0 ≤ «prefix» ∧ «prefix» < segments) →
    Znth («prefix» * 41 + segments) table 0 = 0) ∧
  ∀ «prefix»,
    (segments ≤ «prefix» ∧ «prefix» < prefix_done) →
    ExactSegmentsValue text words lengths «prefix» segments
      (Znth («prefix» * 41 + segments) table 0)

noncomputable def DPBestPrefix
    (text words lengths ending : List Int)
    («prefix» segments previous_done : Int) (table : List Int) (best : Int) : Prop :=
  max_value_of_subset_with_default (· ≤ ·)
    (ExactSegmentsCandidate text words lengths ending
       «prefix» segments previous_done)
    (fun candidate => candidate)
    0 best

end
end SimpleC.EE.LLM_bench.NOIP.y2001.P1026.p1026_lib
