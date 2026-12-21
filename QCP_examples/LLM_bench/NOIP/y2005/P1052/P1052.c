/*@ Import Coq Require Import SimpleC.EE.LLM_bench.NOIP.y2005.P1052.p1052_lib */
/*@ Extern
    (mono_inc : list Z -> Prop)
    (Forall : {A} -> (A -> Prop) -> list A -> Prop)
    (Z::le : Z -> Z -> Prop)
    (Z::ge : Z -> Z -> Prop)
    (Z::min : Z -> Z -> Z)
    (sublist : {A} -> Z -> Z -> list A -> list A)
    (MinimumStoneLandings : list Z -> Z -> Z -> Z -> Z -> Prop)
    (FixedJumpHits : list Z -> Z -> Z)
    (RiverEvents : list Z -> Z -> list Z)
    (CompactCoordinate : list Z -> Z -> Z -> Z)
    (CompactStones : list Z -> Z -> Z -> list Z)
    (LandingTable : list Z -> list Z -> Z -> Z -> Prop)
    (JumpMinimum : list Z -> Z -> Z -> Z -> Z -> Prop)
    (WindowMinimum : list Z -> Z -> Z -> Z -> Prop)
*/

int min_stone_landings(int length, int min_jump, int max_jump,
                       int stone_count, int *stones, int *cost)
/*@ With (locations : list Z)
    Require 1 <= length && length <= 1000000000 &&
      1 <= min_jump && min_jump <= max_jump && max_jump <= 10 &&
      1 <= stone_count && stone_count <= 100 &&
      mono_inc(locations) &&
      Forall(Z::le(1), locations) && Forall(Z::ge(length - 1), locations) &&
      IntArray::full(stones, stone_count, locations) *
      IntArray::undef_seg(cost, 0, 9302)
    Ensure MinimumStoneLandings(locations, length, min_jump, max_jump, __return) &&
      exists (written : Z) (table : list Z),
      0 <= written && written <= 9302 &&
      IntArray::full(stones, stone_count, locations) *
      IntArray::seg(cost, 0, written, table) *
      IntArray::undef_seg(cost, written, 9302)
*/
{
    if (min_jump == max_jump) {
        int hits = 0;
        /*@ Inv Assert
          stones == stones@pre && cost == cost@pre && length == length@pre &&
          min_jump == min_jump@pre && max_jump == max_jump@pre &&
          stone_count == stone_count@pre &&
          1 <= length && length <= 1000000000 &&
          1 <= min_jump && min_jump == max_jump && max_jump <= 10 &&
          1 <= stone_count && stone_count <= 100 && 0 <= i && i <= stone_count &&
          mono_inc(locations) &&
          Forall(Z::le(1), locations) && Forall(Z::ge(length - 1), locations) &&
          0 <= hits && hits <= i && hits == FixedJumpHits(sublist(0, i, locations), min_jump) &&
          IntArray::full(stones, stone_count, locations) *
          IntArray::undef_seg(cost, 0, 9302)
        */
        for (int i = 0; i < stone_count; ++i) {
            if (stones[i] % min_jump == 0)
                ++hits;
        }
        return hits;
    }

    int previous = 0;
    int end = 0;
    int gap_limit = min_jump * (min_jump - 1) + 2 * max_jump;
    cost[0] = 0;

    /*@ Inv Assert exists (table : list Z),
      stones == stones@pre && cost == cost@pre && length == length@pre &&
      min_jump == min_jump@pre && max_jump == max_jump@pre &&
      stone_count == stone_count@pre &&
      1 <= length && length <= 1000000000 &&
      1 <= min_jump && min_jump < max_jump && max_jump <= 10 &&
      1 <= stone_count && stone_count <= 100 && 0 <= i && i <= stone_count + 1 &&
      mono_inc(locations) &&
      Forall(Z::le(1), locations) && Forall(Z::ge(length - 1), locations) &&
      gap_limit == min_jump * (min_jump - 1) + 2 * max_jump && 1 <= gap_limit && gap_limit <= 92 &&
      0 <= previous && previous <= length && 0 <= end && end < 9302 &&
      previous == Znth(i, RiverEvents(locations, length), 0) &&
      ((i <= stone_count &&
        end <= 92 * i &&
        end == CompactCoordinate(RiverEvents(locations, length), gap_limit, i)) ||
       (i == stone_count + 1 && max_jump <= end &&
        end == CompactCoordinate(RiverEvents(locations, length), gap_limit, i) + max_jump - 1)) &&
      LandingTable(CompactStones(locations, length, gap_limit), table, min_jump, max_jump) &&
      IntArray::full(stones, stone_count, locations) *
      IntArray::seg(cost, 0, end + 1, table) *
      IntArray::undef_seg(cost, end + 1, 9302)
    */
    for (int i = 0; i <= stone_count; ++i) {
        int site = length;
        if (i < stone_count)
            site = stones[i];
        int gap = site - previous;
        if (gap > gap_limit)
            gap = gap_limit;
        int target = end + gap;
        if (i == stone_count)
            target += max_jump - 1;
        /*@ Inv Assert exists (table : list Z),
          stones == stones@pre && cost == cost@pre && length == length@pre &&
          min_jump == min_jump@pre && max_jump == max_jump@pre &&
          stone_count == stone_count@pre &&
          1 <= length && length <= 1000000000 &&
          1 <= min_jump && min_jump < max_jump && max_jump <= 10 &&
          1 <= stone_count && stone_count <= 100 && 0 <= i && i <= stone_count &&
          mono_inc(locations) &&
          Forall(Z::le(1), locations) && Forall(Z::ge(length - 1), locations) &&
          gap_limit == min_jump * (min_jump - 1) + 2 * max_jump && 1 <= gap_limit && gap_limit <= 92 &&
          0 <= previous && previous < site && site <= length &&
          previous == Znth(i, RiverEvents(locations, length), 0) &&
          site == Znth(i + 1, RiverEvents(locations, length), 0) && gap == Z::min(gap_limit, site - previous) &&
          0 <= end && end <= 92 * i && end < target && target < 9302 &&
          end == CompactCoordinate(RiverEvents(locations, length), gap_limit, i) &&
          ((i < stone_count && target <= 92 * (i + 1) &&
            target == CompactCoordinate(RiverEvents(locations, length), gap_limit, i + 1)) ||
           (i == stone_count && max_jump <= target &&
            target == CompactCoordinate(RiverEvents(locations, length), gap_limit, i + 1) + max_jump - 1)) &&
          end + 1 <= position && position <= target + 1 &&
          LandingTable(CompactStones(locations, length, gap_limit), table, min_jump, max_jump) &&
          IntArray::full(stones, stone_count, locations) *
          IntArray::seg(cost, 0, position, table) *
          IntArray::undef_seg(cost, position, 9302)
        */
        for (int position = end + 1; position <= target; ++position) {
            int best = 101;
            /*@ Inv Assert exists (table : list Z),
              stones == stones@pre && cost == cost@pre && length == length@pre &&
              min_jump == min_jump@pre && max_jump == max_jump@pre &&
              stone_count == stone_count@pre &&
              1 <= length && length <= 1000000000 &&
              1 <= min_jump && min_jump < max_jump && max_jump <= 10 &&
              1 <= stone_count && stone_count <= 100 && 0 <= i && i <= stone_count &&
              mono_inc(locations) &&
              Forall(Z::le(1), locations) && Forall(Z::ge(length - 1), locations) &&
              gap_limit == min_jump * (min_jump - 1) + 2 * max_jump && 1 <= gap_limit && gap_limit <= 92 &&
              0 <= previous && previous < site && site <= length &&
              previous == Znth(i, RiverEvents(locations, length), 0) &&
              site == Znth(i + 1, RiverEvents(locations, length), 0) && gap == Z::min(gap_limit, site - previous) &&
              0 <= end && end <= 92 * i && end < target && target < 9302 &&
              end == CompactCoordinate(RiverEvents(locations, length), gap_limit, i) &&
              ((i < stone_count && target <= 92 * (i + 1) &&
                target == CompactCoordinate(RiverEvents(locations, length), gap_limit, i + 1)) ||
               (i == stone_count && max_jump <= target &&
                target == CompactCoordinate(RiverEvents(locations, length), gap_limit, i + 1) + max_jump - 1)) &&
              end + 1 <= position && position <= target &&
              min_jump <= jump && jump <= max_jump + 1 &&
              0 <= best && best <= 101 &&
              JumpMinimum(table, position, min_jump, jump, best) &&
              LandingTable(CompactStones(locations, length, gap_limit), table, min_jump, max_jump) &&
              IntArray::full(stones, stone_count, locations) *
              IntArray::seg(cost, 0, position, table) *
              IntArray::undef_seg(cost, position, 9302)
            */
            for (int jump = min_jump; jump <= max_jump && jump <= position; ++jump) {
                int candidate = cost[position - jump];
                if (candidate < best)
                    best = candidate;
            }
            if (i < stone_count && position == target && best != 101)
                ++best;
            cost[position] = best;
        }
        previous = site;
        end = target;
    }

    int answer = 101;
    /*@ Inv Assert exists (table : list Z),
      stones == stones@pre && cost == cost@pre && length == length@pre &&
      min_jump == min_jump@pre && max_jump == max_jump@pre &&
      stone_count == stone_count@pre &&
      1 <= length && length <= 1000000000 &&
      1 <= min_jump && min_jump < max_jump && max_jump <= 10 &&
      1 <= stone_count && stone_count <= 100 &&
      mono_inc(locations) &&
      Forall(Z::le(1), locations) && Forall(Z::ge(length - 1), locations) &&
      gap_limit == min_jump * (min_jump - 1) + 2 * max_jump &&
      previous == length && max_jump <= end && end < 9302 &&
      end == CompactCoordinate(RiverEvents(locations, length), gap_limit, stone_count + 1) + max_jump - 1 &&
      end - max_jump + 1 <= position && position <= end + 1 && 0 <= answer && answer <= 101 &&
      WindowMinimum(table, end - max_jump + 1, position, answer) &&
      LandingTable(CompactStones(locations, length, gap_limit), table, min_jump, max_jump) &&
      IntArray::full(stones, stone_count, locations) *
      IntArray::seg(cost, 0, end + 1, table) *
      IntArray::undef_seg(cost, end + 1, 9302)
    */
    for (int position = end - max_jump + 1; position <= end; ++position) {
        if (cost[position] < answer)
            answer = cost[position];
    }
    return answer;
}
