/*@ Import Coq Require Import SimpleC.EE.LLM_bench.NOIP.y2013.P1966.p1966_lib */
/*@ Extern
    (IndexValues : list Z -> Z -> Prop)
    (HeightValues : list Z -> Prop)
    (IdentityPrefix : list Z -> Z -> Prop)
    (SliceInversions : list Z -> list Z -> Z -> Z -> Z)
    (SortResult : list Z -> list Z -> list Z -> Z -> Z -> Prop)
    (SortedHalves : list Z -> list Z -> list Z -> Z -> Z -> Z -> Prop)
    (CrossPrefix : list Z -> list Z -> Z -> Z -> Z -> Z)
    (MergePrefix : list Z -> list Z -> list Z -> Z -> Z -> Z -> Z -> Z -> Z -> Prop)
    (CopyPrefix : list Z -> list Z -> list Z -> Z -> Z -> Prop)
    (RankPrefix : list Z -> list Z -> list Z -> Z -> Prop)
    (SortedRanking : list Z -> list Z -> Prop)
    (RankPairing : list Z -> list Z -> list Z -> Prop)
    (MinimumMatchstickSwapsModulo : list Z -> list Z -> Z -> Prop)
    (DistinctHeights : list Z -> Prop)
    */
int sort_count(int *keys, int *order, int *scratch, int count, int begin, int finish)
/*@ With (key_values original_order original_scratch : list Z)
    Require 1<=count && count<=100000 && 0<=begin && begin<=finish && finish<=count &&
    Zlength(key_values)==count && Zlength(original_order)==count && Zlength(original_scratch)==count &&
    HeightValues(key_values) && IndexValues(original_order,count) && IndexValues(original_scratch,count) &&
    IntArray::full(keys,count,key_values) * IntArray::full(order,count,original_order) * IntArray::full(scratch,count,original_scratch)
    Ensure exists (order_values scratch_values : list Z),
    Zlength(order_values)==count && Zlength(scratch_values)==count &&
    IndexValues(order_values,count) && IndexValues(scratch_values,count) &&
    SortResult(key_values,original_order,order_values,begin,finish) &&
    0<=__return && __return<99999997 && __return==SliceInversions(key_values,original_order,begin,finish)%99999997 &&
    IntArray::full(keys,count,key_values) * IntArray::full(order,count,order_values) * IntArray::full(scratch,count,scratch_values)
    */
{
    if (finish - begin <= 1)
        return 0;
    int middle = begin + (finish - begin) / 2;
    int left_count = sort_count(keys, order, scratch, count, begin, middle);
    int right_count = sort_count(keys, order, scratch, count, middle, finish);
    int answer = (left_count + right_count) % 99999997;
    int left = begin;
    int right = middle;
    int output = begin;
    /*@ Inv Assert exists (order_values scratch_values : list Z),
        keys==keys@pre && order==order@pre && scratch==scratch@pre && count==count@pre &&
        begin==begin@pre && finish==finish@pre &&
        1<=count && count<=100000 && 0<=begin && begin<=finish && finish<=count &&
        Zlength(key_values)==count && Zlength(original_order)==count && HeightValues(key_values) &&
        Zlength(order_values)==count && Zlength(scratch_values)==count &&
        IndexValues(order_values,count) && IndexValues(scratch_values,count) &&
        begin<middle && middle<finish && middle==begin+(finish-begin)/2 &&
        SortedHalves(key_values,original_order,order_values,begin,middle,finish) &&
        0<=answer && answer<99999997 &&
        answer==(SliceInversions(key_values,original_order,begin,middle)+SliceInversions(key_values,
            original_order,middle,finish)+CrossPrefix(key_values,order_values,begin,middle,right))%99999997 &&
        begin<=left && left<=middle && middle<=right && right<=finish &&
        begin<=output && output<=finish &&
        output==left+right-middle &&
        MergePrefix(key_values,order_values,scratch_values,begin,middle,finish,left,right,output) &&
        IntArray::full(keys,count,key_values) *
        IntArray::full(order,count,order_values) *
        IntArray::full(scratch,count,scratch_values) *
        has_int_permission(&left_count) *
        has_int_permission(&right_count)
    */
    while (output < finish) {
        if (left >= middle) {
            scratch[output] = order[right];
            right++;
        } else if (right >= finish) {
            scratch[output] = order[left];
            left++;
        } else {
            int left_position = order[left];
            int right_position = order[right];
            /*@ Assert exists (order_values scratch_values : list Z), keys==keys@pre && order==order@pre && scratch==scratch@pre && count==count@pre && begin==begin@pre && finish==finish@pre &&
                1<=count && count<=100000 && 0<=begin && begin<=finish && finish<=count &&
                Zlength(key_values)==count && Zlength(original_order)==count && HeightValues(key_values) &&
                Zlength(order_values)==count && Zlength(scratch_values)==count &&
                IndexValues(order_values,count) && IndexValues(scratch_values,count) &&
                begin<middle && middle<finish && middle==begin+(finish-begin)/2 &&
                SortedHalves(key_values,original_order,order_values,begin,middle,finish) &&
                0<=answer && answer<99999997 &&
                answer==(SliceInversions(key_values,original_order,begin,middle)+SliceInversions(key_values,original_order,middle,finish)+CrossPrefix(key_values,order_values,begin,middle,right))%99999997 &&
                begin<=left && left<middle && middle<=right && right<finish && begin<=output && output<finish &&
                output==left+right-middle && MergePrefix(key_values,order_values,scratch_values,begin,middle,finish,left,right,output) &&
                0<=left_position && left_position<count && 0<=right_position && right_position<count && left_position==Znth(left,order_values,0) && right_position==Znth(right,order_values,0) &&
                IntArray::full(keys,count,key_values) * IntArray::full(order,count,order_values) * IntArray::full(scratch,count,scratch_values) * has_int_permission(&left_count) * has_int_permission(&right_count) */
            if (keys[left_position] <= keys[right_position]) {
                scratch[output] = left_position;
                left++;
            } else {
                scratch[output] = right_position;
                right++;
                answer = (answer + middle - left) % 99999997;
            }
        }
        output++;
    }
    output = begin;
    /*@ Inv Assert exists (order_values scratch_values merged_order : list Z),
        keys==keys@pre && order==order@pre && scratch==scratch@pre && count==count@pre &&
        begin==begin@pre && finish==finish@pre &&
        1<=count && count<=100000 && 0<=begin && begin<=finish && finish<=count &&
        Zlength(key_values)==count && Zlength(original_order)==count && HeightValues(key_values) &&
        Zlength(order_values)==count && Zlength(merged_order)==count && Zlength(scratch_values)==count &&
        IndexValues(order_values,count) && IndexValues(merged_order,count) &&
        IndexValues(scratch_values,count) &&
        begin<middle && middle<finish && middle==begin+(finish-begin)/2 &&
        SortedHalves(key_values,original_order,merged_order,begin,middle,finish) &&
        MergePrefix(key_values,merged_order,scratch_values,begin,middle,finish,middle,finish,finish) &&
        CopyPrefix(merged_order,scratch_values,order_values,begin,output) &&
        begin<=output && output<=finish && 0<=answer && answer<99999997 &&
        answer==(SliceInversions(key_values,original_order,begin,middle)+SliceInversions(key_values,
            original_order,middle,finish)+CrossPrefix(key_values,merged_order,begin,middle,finish))%99999997 &&
        IntArray::full(keys,count,key_values) *
        IntArray::full(order,count,order_values) *
        IntArray::full(scratch,count,scratch_values) *
        has_int_permission(&left_count) *
        has_int_permission(&right_count) *
        has_int_permission(&left) *
        has_int_permission(&right)
    */
    while (output < finish) {
        order[output] = scratch[output];
        output++;
    }
    return answer;
}
void build_identity(int *order, int count)
/*@ With (before : list Z)
    Require 1<=count && count<=100000 && Zlength(before)==count && IndexValues(before,count) && IntArray::full(order,count,before)
    Ensure exists (after : list Z), Zlength(after)==count && IndexValues(after,count) && IdentityPrefix(after,count) && IntArray::full(order,count,after)
    */
{
    int index;
    /*@ Inv Assert exists (values : list Z),
        order==order@pre && count==count@pre &&
        1<=count && count<=100000 && 0<=index && index<=count && Zlength(values)==count &&
        IndexValues(values,count) && IdentityPrefix(values,index) &&
        IntArray::full(order,count,values)
    */
    for (index = 0; index < count; index++)
        order[index] = index;
}
int matchsticks(int *first, int *second, int *first_order, int *second_order, int *paired, int *scratch, int count)
/*@ With (first_values second_values initial_first_order initial_second_order initial_paired initial_scratch : list Z)
    Require 1<=count && count<=100000 && Zlength(first_values)==count && Zlength(second_values)==count &&
    HeightValues(first_values) && HeightValues(second_values) && DistinctHeights(first_values) && DistinctHeights(second_values) &&
    Zlength(initial_first_order)==count && Zlength(initial_second_order)==count && Zlength(initial_paired)==count && Zlength(initial_scratch)==count &&
    IndexValues(initial_first_order,count) && IndexValues(initial_second_order,count) && IndexValues(initial_paired,count) && IndexValues(initial_scratch,count) &&
    IntArray::full(first,count,first_values) * IntArray::full(second,count,second_values) *
    IntArray::full(first_order,count,initial_first_order) * IntArray::full(second_order,count,initial_second_order) *
    IntArray::full(paired,count,initial_paired) * IntArray::full(scratch,count,initial_scratch)
    Ensure exists (first_indices second_indices paired_values scratch_values : list Z),
    Zlength(first_indices)==count && Zlength(second_indices)==count && Zlength(paired_values)==count && Zlength(scratch_values)==count &&
    IndexValues(first_indices,count) && IndexValues(second_indices,count) && IndexValues(paired_values,count) && IndexValues(scratch_values,count) &&
    RankPairing(first_values,second_values,paired_values) && MinimumMatchstickSwapsModulo(first_values,second_values,__return) &&
    IntArray::full(first,count,first_values) * IntArray::full(second,count,second_values) *
    IntArray::full(first_order,count,first_indices) * IntArray::full(second_order,count,second_indices) *
    IntArray::full(paired,count,paired_values) * IntArray::full(scratch,count,scratch_values)
    */
{
    build_identity(first_order, count);
    build_identity(second_order, count);
    sort_count(first, first_order, scratch, count, 0, count);
    sort_count(second, second_order, scratch, count, 0, count);
    int rank;
    /*@ Inv Assert exists (first_indices second_indices paired_values scratch_values : list Z),
        first==first@pre && second==second@pre && first_order==first_order@pre &&
        second_order==second_order@pre &&
        paired==paired@pre && scratch==scratch@pre && count==count@pre && 1<=count && count<=100000 &&
        Zlength(first_values)==count && Zlength(second_values)==count &&
        HeightValues(first_values) && HeightValues(second_values) && DistinctHeights(first_values) &&
        DistinctHeights(second_values) &&
        Zlength(first_indices)==count && Zlength(second_indices)==count &&
        Zlength(paired_values)==count && Zlength(scratch_values)==count &&
        IndexValues(first_indices,count) && IndexValues(second_indices,count) &&
        IndexValues(paired_values,count) && IndexValues(scratch_values,count) &&
        SortedRanking(first_values,first_indices) && SortedRanking(second_values,second_indices) &&
        0<=rank && rank<=count && RankPrefix(first_indices,second_indices,paired_values,rank) &&
        IntArray::full(first,count,first_values) *
        IntArray::full(second,count,second_values) *
        IntArray::full(first_order,count,first_indices) *
        IntArray::full(second_order,count,second_indices) *
        IntArray::full(paired,count,paired_values) *
        IntArray::full(scratch,count,scratch_values)
    */
    for (rank = 0; rank < count; rank++) {
        int first_position = first_order[rank];
        int second_position = second_order[rank];
        /*@ Assert exists (first_indices second_indices paired_values scratch_values : list Z),
            first==first@pre && second==second@pre && first_order==first_order@pre && second_order==second_order@pre &&
            paired==paired@pre && scratch==scratch@pre && count==count@pre && 1<=count && count<=100000 &&
            Zlength(first_values)==count && Zlength(second_values)==count &&
            HeightValues(first_values) && HeightValues(second_values) && DistinctHeights(first_values) && DistinctHeights(second_values) &&
            Zlength(first_indices)==count && Zlength(second_indices)==count && Zlength(paired_values)==count && Zlength(scratch_values)==count &&
            IndexValues(first_indices,count) && IndexValues(second_indices,count) && IndexValues(paired_values,count) && IndexValues(scratch_values,count) &&
            SortedRanking(first_values,first_indices) && SortedRanking(second_values,second_indices) &&
            0<=rank && rank<count && RankPrefix(first_indices,second_indices,paired_values,rank) &&
            0<=first_position && first_position<count && 0<=second_position && second_position<count && first_position==Znth(rank,first_indices,0) && second_position==Znth(rank,second_indices,0) &&
            IntArray::full(first,count,first_values) * IntArray::full(second,count,second_values) *
            IntArray::full(first_order,count,first_indices) * IntArray::full(second_order,count,second_indices) *
            IntArray::full(paired,count,paired_values) * IntArray::full(scratch,count,scratch_values) */
        paired[first_position] = second_position;
    }
    build_identity(first_order, count);
    return sort_count(paired, first_order, scratch, count, 0, count);
}
