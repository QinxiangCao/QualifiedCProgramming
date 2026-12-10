/*@ Import Lean import SimpleC.EE.LLM_bench.NOIP.y2001.P1026.p1026_lib */
/*@ Import Lean open SimpleC.EE.LLM_bench.NOIP.y2001.P1026.p1026_lib */
#include "noip_p1026_strategies.h"
#include "int_array_def.h"
/*@ Extern Coq
      (Forall : {A} -> (A -> Prop) -> list A -> Prop)
      (eq : {A} -> A -> A -> Prop)
      (IntArray::mixed_full : Z -> Z -> list (option Z) -> Assertion)
      (MaximumWordCount : Z -> Z -> Z -> list Z -> list Z -> list Z -> Z -> Prop)
      (WordMatches : list Z -> list Z -> list Z -> Z -> Z -> Prop)
      (MixedPrefixCells : list (option Z) -> list Z -> Z -> Prop)
      (EarliestEnd : list Z -> list Z -> list Z -> list Z -> Prop)
      (EarliestEndPrefix : list Z -> list Z -> list Z -> list Z -> Z -> Prop)
      (EarliestEndScan : list Z -> list Z -> list Z -> list Z -> Z -> Z -> Z -> Prop)
      (PrefixMatchChecked : list Z -> list Z -> list Z -> Z -> Z -> Z -> Prop)
      (CountZeroInit : list (option Z) -> Z -> Z -> Prop)
      (TableCells : list (option Z) -> list Z -> Prop)
      (IntervalTableDone : list Z -> list Z -> list Z -> list Z -> list Z -> Z -> Prop)
      (IntervalTableReady : list Z -> list Z -> list Z -> list Z -> list Z -> Z -> Prop)
      (IntervalRowProgress : list Z -> list Z -> list Z -> list Z -> list Z -> Z -> Z -> Prop)
      (ExactSegmentsCandidate : list Z -> list Z -> list Z -> list Z -> Z -> Z -> Z -> Z -> Prop)
      (DPZeroInit : list (option Z) -> Z -> Z -> Prop)
      (DPCells : list (option Z) -> list Z -> Z -> Z -> Prop)
      (DPTableDone : list Z -> list Z -> list Z -> list Z -> Z -> Z -> Prop)
      (DPTablePrefix : list Z -> list Z -> list Z -> list Z -> Z -> Z -> Prop)
      (DPTableFutureZero : list Z -> Z -> Z -> Z -> Prop)
      (DPBestPrefix : list Z -> list Z -> list Z -> list Z -> Z -> Z -> Z -> list Z -> Z -> Prop)
 */
/*@ Import Coq Require Import SimpleC.EE.LLM_bench.NOIP.y2001.P1026.p1026_lib */

int max_words(int n,int k,int s,int *text,int *words,int *lengths,int *ending,int *cnt,int *dp)
/*@ With (input_n input_k input_s input_text input_words input_lengths input_ending input_cnt input_dp : Z)
          (text_l words_l lengths_l : list Z)
          (initial_ending_cells initial_cnt_cells initial_dp_cells : list (option Z))
    Require
      n == input_n && k == input_k && s == input_s && text == input_text && words == input_words && lengths == input_lengths && ending == input_ending && cnt == input_cnt && dp == input_dp &&
      
      2 <= input_k && input_k <= 40 &&
      1 <= input_s && input_s <= 6 &&
      1 <= input_n && input_n <= 200 &&
      input_k <= input_n &&
      Zlength(text_l) == input_n &&
      Zlength(lengths_l) == input_s &&
      Zlength(words_l) == 201 * input_s &&
      (forall (character_index : Z),
         (0 <= character_index && character_index < input_n) =>
         (0 <= Znth(character_index, text_l, 0) &&
          Znth(character_index, text_l, 0) <= 25)) &&
      (forall (word_index : Z),
         (0 <= word_index && word_index < input_s) =>
         (1 <= Znth(word_index, lengths_l, 0) &&
          Znth(word_index, lengths_l, 0) <= 201 &&
          (forall (character_index : Z),
             (0 <= character_index &&
              character_index < Znth(word_index, lengths_l, 0) &&
              character_index < 200) =>
             (0 <= Znth(word_index * 201 + character_index, words_l, 0) &&
              Znth(word_index * 201 + character_index, words_l, 0) <= 25)))) &&
        Forall(eq(None), initial_ending_cells) &&
        Forall(eq(None), initial_cnt_cells) &&
        Forall(eq(None), initial_dp_cells) &&
        IntArray::full(input_text, input_n, text_l) *
        IntArray::full(input_words, 201 * input_s, words_l) *
        IntArray::full(input_lengths, input_s, lengths_l) *
        IntArray::mixed_full(input_ending, 200, initial_ending_cells) *
        IntArray::mixed_full(input_cnt, 201 * 201, initial_cnt_cells) *
        IntArray::mixed_full(input_dp, 201 * 41, initial_dp_cells)
    Ensure
      exists ending_cells ending_values cnt_cells cnt_values dp_cells dp_values,
        MaximumWordCount(input_n, input_k, input_s, text_l, words_l, lengths_l, __return) &&
        Zlength(ending_values) == input_n &&
        EarliestEnd(text_l, words_l, lengths_l, ending_values) &&
        MixedPrefixCells(ending_cells, ending_values, input_n) &&
        Zlength(cnt_values) == 201 * 201 &&
        TableCells(cnt_cells, cnt_values) &&
        Zlength(dp_values) == 201 * 41 &&
        DPCells(dp_cells, dp_values, input_n + 1, input_k + 1) &&
        IntArray::full(input_text, input_n, text_l) *
        IntArray::full(input_words, 201 * input_s, words_l) *
        IntArray::full(input_lengths, input_s, lengths_l) *
        IntArray::mixed_full(input_ending, 200, ending_cells) *
        IntArray::mixed_full(input_cnt, 201 * 201, cnt_cells) *
        IntArray::mixed_full(input_dp, 201 * 41, dp_cells)
 */
{
    int len;
    int ok;
    int best;
    int v;
    int i;
    int w;
    int j;
    int l;
    int r;
    int p;
    int q;


    /*@ Inv Assert
      exists (live_i : Z),
      n == input_n && k == input_k && s == input_s && text == input_text && words == input_words && lengths == input_lengths && ending == input_ending && cnt == input_cnt && dp == input_dp && i == live_i &&

                exists (ending_cells : list (option Z)) (ending_values : list Z)
               (cnt_cells : list (option Z)) (dp_cells : list (option Z)),
          2 <= input_k && input_k <= 40 && 1 <= input_s && input_s <= 6 &&
          1 <= input_n && input_n <= 200 && input_k <= input_n &&
          0 <= live_i && live_i <= input_n &&
          Zlength(ending_values) == live_i &&
          (forall (word_index : Z),
             (0 <= word_index && word_index < input_s) =>
             (1 <= Znth(word_index, lengths_l, 0) &&
              Znth(word_index, lengths_l, 0) <= 201)) &&
          Forall(eq(None), cnt_cells) &&
          Forall(eq(None), dp_cells) &&
          MixedPrefixCells(ending_cells, ending_values, live_i) &&
          EarliestEndPrefix(text_l, words_l, lengths_l, ending_values, live_i) &&
          IntArray::full(input_text, input_n, text_l) *
          IntArray::full(input_words, 201 * input_s, words_l) *
          IntArray::full(input_lengths, input_s, lengths_l) *
          IntArray::mixed_full(input_ending, 200, ending_cells) *
          IntArray::mixed_full(input_cnt, 201 * 201, cnt_cells) *
          IntArray::mixed_full(input_dp, 201 * 41, dp_cells) *
          has_int_permission(&len) * has_int_permission(&ok) *
          has_int_permission(&best) * has_int_permission(&v)
      *
          has_int_permission(&j) * has_int_permission(&l) * has_int_permission(&p) * has_int_permission(&q) * has_int_permission(&r) * has_int_permission(&w)
     
 */
    for(i=0;i<n;i++){
        ending[i]=n;
        /*@ Inv Assert
      exists (live_i live_w : Z),
      n == input_n && k == input_k && s == input_s && text == input_text && words == input_words && lengths == input_lengths && ending == input_ending && cnt == input_cnt && dp == input_dp && i == live_i && w == live_w &&

                    exists (ending_cells : list (option Z)) (ending_values : list Z)
                   (current_value : Z) (cnt_cells : list (option Z))
                   (dp_cells : list (option Z)),
              2 <= input_k && input_k <= 40 && 1 <= input_s && input_s <= 6 &&
              1 <= input_n && input_n <= 200 && input_k <= input_n &&
              0 <= live_i && live_i < input_n && 0 <= live_w && live_w <= input_s &&
              Zlength(ending_values) == live_i &&
              (forall (word_index : Z),
                 (0 <= word_index && word_index < input_s) =>
                 (1 <= Znth(word_index, lengths_l, 0) &&
                  Znth(word_index, lengths_l, 0) <= 201)) &&
              MixedPrefixCells(ending_cells,
                app(ending_values, cons(current_value, nil)), live_i + 1) &&
              Znth(live_i, ending_cells, None) == Some(current_value) &&
                  EarliestEndScan(text_l, words_l, lengths_l,
                app(ending_values, cons(current_value, nil)), live_i, live_w, current_value) &&
              Forall(eq(None), cnt_cells) && Forall(eq(None), dp_cells) &&
              IntArray::full(input_text, input_n, text_l) *
              IntArray::full(input_words, 201 * input_s, words_l) *
              IntArray::full(input_lengths, input_s, lengths_l) *
              store(pointer_offset(input_ending, live_i, int), int, current_value) *
                  IntArray::mixed_missing_i(input_ending, live_i, 0, 200, ending_cells) *
              IntArray::mixed_full(input_cnt, 201 * 201, cnt_cells) *
              IntArray::mixed_full(input_dp, 201 * 41, dp_cells) *
              has_int_permission(&len) * has_int_permission(&ok) *
              has_int_permission(&best) * has_int_permission(&v)
          *
          has_int_permission(&j) * has_int_permission(&l) * has_int_permission(&p) * has_int_permission(&q) * has_int_permission(&r)
     
 */
        for(w=0;w<s;w++){
            len=lengths[w];
            if(len==201 || len>n-i) continue;
            ok=1;
            /*@ Inv Assert
      exists (live_i live_w live_j live_len live_ok : Z),
      n == input_n && k == input_k && s == input_s && text == input_text && words == input_words && lengths == input_lengths && ending == input_ending && cnt == input_cnt && dp == input_dp && i == live_i && w == live_w && j == live_j && len == live_len && ok == live_ok &&

                        exists (ending_cells : list (option Z)) (ending_values : list Z)
                       (current_value : Z) (cnt_cells : list (option Z))
                       (dp_cells : list (option Z)),
                  2 <= input_k && input_k <= 40 && 1 <= input_s && input_s <= 6 &&
                  1 <= input_n && input_n <= 200 && input_k <= input_n &&
                  0 <= live_i && live_i < input_n && 0 <= live_w && live_w < input_s &&
                  Zlength(ending_values) == live_i &&
                  (forall (word_index : Z),
                    (0 <= word_index && word_index < input_s) =>
                    (1 <= Znth(word_index, lengths_l, 0) &&
                     Znth(word_index, lengths_l, 0) <= 201)) &&
                  live_len == Znth(live_w, lengths_l, 0) &&
                  1 <= live_len && live_len <= input_n - live_i && live_ok == 1 &&
                  0 <= live_j && live_j <= live_len &&
                  (live_j < live_len =>
                    (live_i + live_j < input_n && live_w * 201 + live_j < 201 * input_s)) &&
                  MixedPrefixCells(ending_cells,
                    app(ending_values, cons(current_value, nil)), live_i + 1) &&
                  Znth(live_i, ending_cells, None) == Some(current_value) &&
                  EarliestEndScan(text_l, words_l, lengths_l,
                    app(ending_values, cons(current_value, nil)), live_i, live_w, current_value) &&
                  PrefixMatchChecked(text_l, words_l, lengths_l, live_i, live_w, live_j) &&
                  Forall(eq(None), cnt_cells) && Forall(eq(None), dp_cells) &&
                  IntArray::full(input_text, input_n, text_l) *
                  IntArray::full(input_words, 201 * input_s, words_l) *
                  IntArray::full(input_lengths, input_s, lengths_l) *
                  store(pointer_offset(input_ending, live_i, int), int, current_value) *
                  IntArray::mixed_missing_i(input_ending, live_i, 0, 200, ending_cells) *
                  IntArray::mixed_full(input_cnt, 201 * 201, cnt_cells) *
                  IntArray::mixed_full(input_dp, 201 * 41, dp_cells) *
                   
                  has_int_permission(&best) * has_int_permission(&v)
              *
          has_int_permission(&l) * has_int_permission(&p) * has_int_permission(&q) * has_int_permission(&r)
     
 */
            for(j=0;j<len;j++){
                
                /*@ Assert
      exists (live_i live_w live_j live_len live_ok : Z),
      n == input_n && k == input_k && s == input_s && text == input_text && words == input_words && lengths == input_lengths && ending == input_ending && cnt == input_cnt && dp == input_dp && i == live_i && w == live_w && j == live_j && len == live_len && ok == live_ok &&

                        exists (ending_cells : list (option Z)) (ending_values : list Z)
                       (current_value : Z) (cnt_cells : list (option Z))
                       (dp_cells : list (option Z)),
                  2 <= input_k && input_k <= 40 && 1 <= input_s && input_s <= 6 &&
                  1 <= input_n && input_n <= 200 && input_k <= input_n &&
                  0 <= live_i && live_i < input_n && 0 <= live_w && live_w < input_s &&
                  Zlength(ending_values) == live_i &&
                  (forall (word_index : Z),
                    (0 <= word_index && word_index < input_s) =>
                    (1 <= Znth(word_index, lengths_l, 0) &&
                     Znth(word_index, lengths_l, 0) <= 201)) &&
                  live_len == Znth(live_w, lengths_l, 0) &&
                  1 <= live_len && live_len <= input_n - live_i && live_ok == 1 &&
                  0 <= live_j && live_j < live_len &&
                  (0 <= live_i + live_j && live_i + live_j < input_n && 0 <= live_w * 201 + live_j && live_w * 201 + live_j < 201 * input_s) &&
                  MixedPrefixCells(ending_cells,
                    app(ending_values, cons(current_value, nil)), live_i + 1) &&
                  Znth(live_i, ending_cells, None) == Some(current_value) &&
                  EarliestEndScan(text_l, words_l, lengths_l,
                    app(ending_values, cons(current_value, nil)), live_i, live_w, current_value) &&
                  PrefixMatchChecked(text_l, words_l, lengths_l, live_i, live_w, live_j) &&
                  Forall(eq(None), cnt_cells) && Forall(eq(None), dp_cells) &&
                  IntArray::full(input_text, input_n, text_l) *
                  IntArray::full(input_words, 201 * input_s, words_l) *
                  IntArray::full(input_lengths, input_s, lengths_l) *
                  store(pointer_offset(input_ending, live_i, int), int, current_value) *
                  IntArray::mixed_missing_i(input_ending, live_i, 0, 200, ending_cells) *
                  IntArray::mixed_full(input_cnt, 201 * 201, cnt_cells) *
                  IntArray::mixed_full(input_dp, 201 * 41, dp_cells) *
                   
                  has_int_permission(&best) * has_int_permission(&v)
              *
          has_int_permission(&l) * has_int_permission(&p) * has_int_permission(&q) * has_int_permission(&r)
     
 */
                if(text[i+j]!=words[w*201+j]){ ok=0; break; }
            }
            
            if(ok && i+len-1<ending[i]) ending[i]=i+len-1;
            
        }
        
    }

    /*@ Inv Assert
      exists (live_l : Z),
      n == input_n && k == input_k && s == input_s && text == input_text && words == input_words && lengths == input_lengths && ending == input_ending && cnt == input_cnt && dp == input_dp && l == live_l &&

                exists (ending_cells : list (option Z)) (ending_values : list Z)
               (cnt_cells : list (option Z)) (dp_cells : list (option Z)),
          2 <= input_k && input_k <= 40 && 1 <= input_s && input_s <= 6 &&
          1 <= input_n && input_n <= 200 && input_k <= input_n &&
          Zlength(ending_values) == input_n &&
          EarliestEnd(text_l, words_l, lengths_l, ending_values) &&
          MixedPrefixCells(ending_cells, ending_values, input_n) &&
          0 <= live_l && live_l <= 201 &&
          CountZeroInit(cnt_cells, live_l, 0) &&
          Forall(eq(None), dp_cells) &&
          IntArray::full(input_text, input_n, text_l) *
          IntArray::full(input_words, 201 * input_s, words_l) *
          IntArray::full(input_lengths, input_s, lengths_l) *
          IntArray::seg(input_ending, 0, input_n, ending_values) *
          IntArray::undef_seg(input_ending, input_n, 200) *
          IntArray::mixed_full(input_cnt, 201 * 201, cnt_cells) *
          IntArray::mixed_full(input_dp, 201 * 41, dp_cells) *
          has_int_permission(&len) * has_int_permission(&ok) *
          has_int_permission(&best) * has_int_permission(&v)
      *
          has_int_permission(&i) * has_int_permission(&j) * has_int_permission(&p) * has_int_permission(&q) * has_int_permission(&r) * has_int_permission(&w)
     
 */
    for(l=0;l<201;l++)
        /*@ Inv Assert
      exists (live_l live_r : Z),
      n == input_n && k == input_k && s == input_s && text == input_text && words == input_words && lengths == input_lengths && ending == input_ending && cnt == input_cnt && dp == input_dp && l == live_l && r == live_r &&

                    exists (ending_cells : list (option Z)) (ending_values : list Z)
                   (cnt_cells : list (option Z)) (dp_cells : list (option Z)),
              2 <= input_k && input_k <= 40 && 1 <= input_s && input_s <= 6 &&
              1 <= input_n && input_n <= 200 && input_k <= input_n &&
              Zlength(ending_values) == input_n &&
              EarliestEnd(text_l, words_l, lengths_l, ending_values) &&
              MixedPrefixCells(ending_cells, ending_values, input_n) &&
              0 <= live_l && live_l < 201 && 0 <= live_r && live_r <= 201 &&
              CountZeroInit(cnt_cells, live_l, live_r) &&
              Forall(eq(None), dp_cells) &&
              IntArray::full(input_text, input_n, text_l) *
              IntArray::full(input_words, 201 * input_s, words_l) *
              IntArray::full(input_lengths, input_s, lengths_l) *
              IntArray::seg(input_ending, 0, input_n, ending_values) *
          IntArray::undef_seg(input_ending, input_n, 200) *
              IntArray::mixed_full(input_cnt, 201 * 201, cnt_cells) *
              IntArray::mixed_full(input_dp, 201 * 41, dp_cells) *
              has_int_permission(&len) * has_int_permission(&ok) *
              has_int_permission(&best) * has_int_permission(&v)
          *
          has_int_permission(&i) * has_int_permission(&j) * has_int_permission(&p) * has_int_permission(&q) * has_int_permission(&w)
     
 */
        for(r=0;r<201;r++)
            cnt[l*201+r]=0;

    /*@ Inv Assert
      exists (live_l : Z),
      n == input_n && k == input_k && s == input_s && text == input_text && words == input_words && lengths == input_lengths && ending == input_ending && cnt == input_cnt && dp == input_dp && l == live_l &&

                exists (ending_cells : list (option Z)) (ending_values : list Z)
                (cnt_values : list Z)
               (dp_cells : list (option Z)),
          2 <= input_k && input_k <= 40 && 1 <= input_s && input_s <= 6 &&
          1 <= input_n && input_n <= 200 && input_k <= input_n &&
          Zlength(ending_values) == input_n &&
          EarliestEnd(text_l, words_l, lengths_l, ending_values) &&
          MixedPrefixCells(ending_cells, ending_values, input_n) &&
          Zlength(cnt_values) == 201 * 201 &&
          
          -1 <= live_l && live_l <= input_n - 1 &&
          IntervalTableReady(text_l, words_l, lengths_l, ending_values,
            cnt_values, live_l) &&
          (forall (row_index : Z),
            (1 <= row_index && row_index <= input_n) =>
            Znth(row_index * 201 + row_index - 1, cnt_values, 0) == 0) &&
          Forall(eq(None), dp_cells) &&
          IntArray::full(input_text, input_n, text_l) *
          IntArray::full(input_words, 201 * input_s, words_l) *
          IntArray::full(input_lengths, input_s, lengths_l) *
          IntArray::seg(input_ending, 0, input_n, ending_values) *
          IntArray::undef_seg(input_ending, input_n, 200) *
          IntArray::full(input_cnt, 201 * 201, cnt_values) *
          IntArray::mixed_full(input_dp, 201 * 41, dp_cells) *
          has_int_permission(&len) * has_int_permission(&ok) *
          has_int_permission(&best) * has_int_permission(&v)
      *
          has_int_permission(&i) * has_int_permission(&j) * has_int_permission(&p) * has_int_permission(&q) * has_int_permission(&r) * has_int_permission(&w)
     
 */
    for(l=n-1;l>=0;l--){
        /*@ Inv Assert
      exists (live_l live_r : Z),
      n == input_n && k == input_k && s == input_s && text == input_text && words == input_words && lengths == input_lengths && ending == input_ending && cnt == input_cnt && dp == input_dp && l == live_l && r == live_r &&

                    exists (ending_cells : list (option Z)) (ending_values : list Z)
                    (cnt_values : list Z)
                   (dp_cells : list (option Z)),
              2 <= input_k && input_k <= 40 && 1 <= input_s && input_s <= 6 &&
              1 <= input_n && input_n <= 200 && input_k <= input_n &&
              Zlength(ending_values) == input_n &&
              EarliestEnd(text_l, words_l, lengths_l, ending_values) &&
              MixedPrefixCells(ending_cells, ending_values, input_n) &&
              Zlength(cnt_values) == 201 * 201 &&
              
              0 <= live_l && live_l < input_n && live_l <= live_r && live_r <= input_n &&
              IntervalRowProgress(text_l, words_l, lengths_l, ending_values,
                cnt_values, live_l, live_r) &&
              (forall (row_index : Z),
                (1 <= row_index && row_index <= input_n) =>
                Znth(row_index * 201 + row_index - 1, cnt_values, 0) == 0) &&
              Forall(eq(None), dp_cells) &&
              IntArray::full(input_text, input_n, text_l) *
              IntArray::full(input_words, 201 * input_s, words_l) *
              IntArray::full(input_lengths, input_s, lengths_l) *
              IntArray::seg(input_ending, 0, input_n, ending_values) *
          IntArray::undef_seg(input_ending, input_n, 200) *
              IntArray::full(input_cnt, 201 * 201, cnt_values) *
              IntArray::mixed_full(input_dp, 201 * 41, dp_cells) *
              has_int_permission(&len) * has_int_permission(&ok) *
              has_int_permission(&best) * has_int_permission(&v)
          *
          has_int_permission(&i) * has_int_permission(&j) * has_int_permission(&p) * has_int_permission(&q) * has_int_permission(&w)
     
 */
        for(r=l;r<n;r++){
            v=cnt[(l+1)*201+r];
            if(ending[l]<=r) v++;
            cnt[l*201+r]=v;
        }
        
    }

    /*@ Inv Assert
      exists (live_i : Z),
      n == input_n && k == input_k && s == input_s && text == input_text && words == input_words && lengths == input_lengths && ending == input_ending && cnt == input_cnt && dp == input_dp && i == live_i &&

                exists (ending_cells : list (option Z)) (ending_values : list Z)
                (cnt_values : list Z)
               (dp_cells : list (option Z)),
          2 <= input_k && input_k <= 40 && 1 <= input_s && input_s <= 6 &&
          1 <= input_n && input_n <= 200 && input_k <= input_n &&
          Zlength(ending_values) == input_n &&
          EarliestEnd(text_l, words_l, lengths_l, ending_values) &&
          MixedPrefixCells(ending_cells, ending_values, input_n) &&
          Zlength(cnt_values) == 201 * 201 &&
          
          IntervalTableDone(text_l, words_l, lengths_l, ending_values,
            cnt_values, -1) &&
          0 <= live_i && live_i <= 201 &&
          DPZeroInit(dp_cells, live_i, 0) &&
          IntArray::full(input_text, input_n, text_l) *
          IntArray::full(input_words, 201 * input_s, words_l) *
          IntArray::full(input_lengths, input_s, lengths_l) *
          IntArray::seg(input_ending, 0, input_n, ending_values) *
          IntArray::undef_seg(input_ending, input_n, 200) *
          IntArray::full(input_cnt, 201 * 201, cnt_values) *
          IntArray::mixed_full(input_dp, 201 * 41, dp_cells) *
          has_int_permission(&len) * has_int_permission(&ok) *
          has_int_permission(&best) * has_int_permission(&v)
      *
          has_int_permission(&j) * has_int_permission(&l) * has_int_permission(&p) * has_int_permission(&q) * has_int_permission(&r) * has_int_permission(&w)
     
 */
    for(i=0;i<201;i++)
        /*@ Inv Assert
      exists (live_i live_j : Z),
      n == input_n && k == input_k && s == input_s && text == input_text && words == input_words && lengths == input_lengths && ending == input_ending && cnt == input_cnt && dp == input_dp && i == live_i && j == live_j &&

                    exists (ending_cells : list (option Z)) (ending_values : list Z)
                    (cnt_values : list Z)
                   (dp_cells : list (option Z)),
              2 <= input_k && input_k <= 40 && 1 <= input_s && input_s <= 6 &&
              1 <= input_n && input_n <= 200 && input_k <= input_n &&
              Zlength(ending_values) == input_n &&
              EarliestEnd(text_l, words_l, lengths_l, ending_values) &&
              MixedPrefixCells(ending_cells, ending_values, input_n) &&
              Zlength(cnt_values) == 201 * 201 &&
              
              IntervalTableDone(text_l, words_l, lengths_l, ending_values,
                cnt_values, -1) &&
              0 <= live_i && live_i < 201 && 0 <= live_j && live_j <= 41 &&
              DPZeroInit(dp_cells, live_i, live_j) &&
              IntArray::full(input_text, input_n, text_l) *
              IntArray::full(input_words, 201 * input_s, words_l) *
              IntArray::full(input_lengths, input_s, lengths_l) *
              IntArray::seg(input_ending, 0, input_n, ending_values) *
          IntArray::undef_seg(input_ending, input_n, 200) *
              IntArray::full(input_cnt, 201 * 201, cnt_values) *
              IntArray::mixed_full(input_dp, 201 * 41, dp_cells) *
              has_int_permission(&len) * has_int_permission(&ok) *
              has_int_permission(&best) * has_int_permission(&v)
          *
          has_int_permission(&l) * has_int_permission(&p) * has_int_permission(&q) * has_int_permission(&r) * has_int_permission(&w)
     
 */
        for(j=0;j<41;j++)
            dp[i*41+j]=0;

    /*@ Inv Assert
      exists (live_p : Z),
      n == input_n && k == input_k && s == input_s && text == input_text && words == input_words && lengths == input_lengths && ending == input_ending && cnt == input_cnt && dp == input_dp && p == live_p &&

                exists (ending_cells : list (option Z)) (ending_values : list Z)
                (cnt_values : list Z)
                (dp_values : list Z),
          2 <= input_k && input_k <= 40 && 1 <= input_s && input_s <= 6 &&
          1 <= input_n && input_n <= 200 && input_k <= input_n &&
          Zlength(ending_values) == input_n &&
          EarliestEnd(text_l, words_l, lengths_l, ending_values) &&
          MixedPrefixCells(ending_cells, ending_values, input_n) &&
          Zlength(cnt_values) == 201 * 201 &&
          
          IntervalTableDone(text_l, words_l, lengths_l, ending_values,
            cnt_values, -1) &&
          Zlength(dp_values) == 201 * 41 &&
          
          1 <= live_p && live_p <= input_k + 1 &&
          DPTableDone(text_l, words_l, lengths_l, dp_values, live_p, input_n) &&
          (live_p <= input_k =>
            DPTablePrefix(text_l, words_l, lengths_l, dp_values, live_p, live_p)) &&
          DPTableFutureZero(dp_values, input_n, input_k, live_p) &&
          IntArray::full(input_text, input_n, text_l) *
          IntArray::full(input_words, 201 * input_s, words_l) *
          IntArray::full(input_lengths, input_s, lengths_l) *
          IntArray::seg(input_ending, 0, input_n, ending_values) *
          IntArray::undef_seg(input_ending, input_n, 200) *
          IntArray::full(input_cnt, 201 * 201, cnt_values) *
          IntArray::full(input_dp, 201 * 41, dp_values) *
          has_int_permission(&len) * has_int_permission(&ok) *
          has_int_permission(&best) * has_int_permission(&v)
      *
          has_int_permission(&i) * has_int_permission(&j) * has_int_permission(&l) * has_int_permission(&q) * has_int_permission(&r) * has_int_permission(&w)
     
 */
    for(p=1;p<=k;p++){
        /*@ Inv Assert
      exists (live_i live_p : Z),
      n == input_n && k == input_k && s == input_s && text == input_text && words == input_words && lengths == input_lengths && ending == input_ending && cnt == input_cnt && dp == input_dp && i == live_i && p == live_p &&

                    exists (ending_cells : list (option Z)) (ending_values : list Z)
                    (cnt_values : list Z)
                    (dp_values : list Z),
              2 <= input_k && input_k <= 40 && 1 <= input_s && input_s <= 6 &&
              1 <= input_n && input_n <= 200 && input_k <= input_n &&
              Zlength(ending_values) == input_n &&
              EarliestEnd(text_l, words_l, lengths_l, ending_values) &&
              MixedPrefixCells(ending_cells, ending_values, input_n) &&
              Zlength(cnt_values) == 201 * 201 &&
              
              IntervalTableDone(text_l, words_l, lengths_l, ending_values,
                cnt_values, -1) &&
              Zlength(dp_values) == 201 * 41 &&
              
              1 <= live_p && live_p <= input_k && live_p <= live_i && live_i <= input_n + 1 &&
              DPTablePrefix(text_l, words_l, lengths_l, dp_values, live_p, live_i) &&
              DPTableFutureZero(dp_values, input_n, input_k, live_p) &&
              IntArray::full(input_text, input_n, text_l) *
              IntArray::full(input_words, 201 * input_s, words_l) *
              IntArray::full(input_lengths, input_s, lengths_l) *
              IntArray::seg(input_ending, 0, input_n, ending_values) *
          IntArray::undef_seg(input_ending, input_n, 200) *
              IntArray::full(input_cnt, 201 * 201, cnt_values) *
              IntArray::full(input_dp, 201 * 41, dp_values) *
              has_int_permission(&len) * has_int_permission(&ok) *
              has_int_permission(&best) * has_int_permission(&v)
          *
          has_int_permission(&j) * has_int_permission(&l) * has_int_permission(&q) * has_int_permission(&r) * has_int_permission(&w)
     
 */
        for(i=p;i<=n;i++){
            best=0;
            if(p==1){
                best=cnt[0*201+i-1];
            }else{
                /*@ Inv Assert
      exists (live_i live_p live_q live_best : Z),
      n == input_n && k == input_k && s == input_s && text == input_text && words == input_words && lengths == input_lengths && ending == input_ending && cnt == input_cnt && dp == input_dp && i == live_i && p == live_p && q == live_q && best == live_best &&

                            exists (ending_cells : list (option Z)) (ending_values : list Z)
                            (cnt_values : list Z)
                            (dp_values : list Z),
                      2 <= input_k && input_k <= 40 && 1 <= input_s && input_s <= 6 &&
                      1 <= input_n && input_n <= 200 && input_k <= input_n &&
                      Zlength(ending_values) == input_n &&
                      EarliestEnd(text_l, words_l, lengths_l, ending_values) &&
                      MixedPrefixCells(ending_cells, ending_values, input_n) &&
                      Zlength(cnt_values) == 201 * 201 &&
                      
                      IntervalTableDone(text_l, words_l, lengths_l,
                        ending_values, cnt_values, -1) &&
                      Zlength(dp_values) == 201 * 41 &&
                      
                      2 <= live_p && live_p <= input_k && live_p <= live_i && live_i <= input_n &&
                      live_p - 1 <= live_q && live_q <= live_i &&
                      DPTablePrefix(text_l, words_l, lengths_l, dp_values,
                        live_p, live_i) &&
                      DPTableFutureZero(dp_values, input_n, input_k, live_p) &&
                      DPBestPrefix(text_l, words_l, lengths_l, ending_values,
                        live_i, live_p, live_q, dp_values, live_best) &&
                      IntArray::full(input_text, input_n, text_l) *
                      IntArray::full(input_words, 201 * input_s, words_l) *
                      IntArray::full(input_lengths, input_s, lengths_l) *
                      IntArray::seg(input_ending, 0, input_n, ending_values) *
          IntArray::undef_seg(input_ending, input_n, 200) *
                      IntArray::full(input_cnt, 201 * 201, cnt_values) *
                      IntArray::full(input_dp, 201 * 41, dp_values) *
                      has_int_permission(&len) * has_int_permission(&ok) *
                       has_int_permission(&v)
                  *
          has_int_permission(&j) * has_int_permission(&l) * has_int_permission(&r) * has_int_permission(&w)
     
 */
                for(q=p-1;q<=i-1;q++){
                    v=dp[q*41+p-1]+cnt[q*201+i-1];
                    if(v>best) best=v;
                }
            }
            dp[i*41+p]=best;
            
        }
        
    }

    return dp[n*41+k];
}
