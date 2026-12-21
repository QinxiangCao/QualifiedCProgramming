/*@ Extern
      (Forall : {A} -> (A -> Prop) -> list A -> Prop)
      (Z::le : Z -> Z -> Prop)
      (Z::ge : Z -> Z -> Prop)
      (Permutation : {A} -> list A -> list A -> Prop)
      (FruitHeap : list Z -> Prop)
      (FruitHeapUp : list Z -> Z -> Prop)
      (FruitHeapDown : list Z -> Z -> Prop)
      (FruitHeapRemove : list Z -> list Z -> Z -> Prop)
      (HuffmanOptimalCost : list Z -> Z -> Prop)
      (HuffmanResidualOptimum : list Z -> list Z -> Z -> Prop)
 */
/*@ Import Coq Require Import SimpleC.EE.LLM_bench.NOIP.y2004.P1090.P1090_lib */

static void heap_push(int heap[10001], int size, int weight)
/*@ With (before : list Z) (end : Z)
    Require
      0 <= size && size < 10000 &&
      end == size + 1 &&
      FruitHeap(before) &&
      IntArray::seg(heap, 1, end, before) *
      IntArray::undef_seg(heap, end, 10001)
    Ensure
      exists after,
      FruitHeap(after) &&
      Permutation(cons(weight, before), after) &&
      IntArray::seg(heap, 1, size + 2, after) *
      IntArray::undef_seg(heap, size + 2, 10001)
 */
{
    int i = size + 1;
    /*@ Inv Assert
        heap == heap@pre && size == size@pre && weight == weight@pre &&
        0 <= size && size < 10000 &&
        i == size + 1 &&
        (i == 1 || 1 <= i / 2 && i / 2 <= size) &&
        FruitHeap(before) &&
        IntArray::seg(heap, 1, size + 1, before) *
        IntArray::undef_seg(heap, size + 1, 10001)
        ||
        exists stored candidate,
        heap == heap@pre && size == size@pre && weight == weight@pre &&
        0 <= size && size < 10000 &&
        1 <= i && i <= size &&
        (i == 1 || 1 <= i / 2 && i / 2 <= size) &&
        candidate == replace_Znth(i - 1, weight, stored) &&
        FruitHeapUp(candidate, i) &&
        Permutation(cons(weight, before), candidate) &&
        IntArray::seg(heap, 1, size + 2, stored) *
        IntArray::undef_seg(heap, size + 2, 10001)
     */
    while (i > 1 && heap[i / 2] > weight) {
        heap[i] = heap[i / 2];
        i /= 2;
    }
    heap[i] = weight;
}

static int heap_pop(int heap[10001], int size)
/*@ With (before : list Z) (end : Z)
    Require
      1 <= size && size <= 10000 &&
      end == size + 1 &&
      FruitHeap(before) &&
      IntArray::seg(heap, 1, end, before) *
      IntArray::undef_seg(heap, end, 10001)
    Ensure
      exists after,
      FruitHeap(after) &&
      FruitHeapRemove(before, after, __return) &&
      IntArray::seg(heap, 1, size, after) *
      IntArray::undef_seg(heap, size, 10001)
 */
{
    int minimum = heap[1];
    int weight = heap[size];
    int i = 1;
    /*@ Inv Assert
        exists stored candidate,
        heap == heap@pre && size == size@pre &&
        1 <= size && size <= 10000 &&
        1 <= i && i <= size && (i == 1 || i < size) &&
        minimum == Znth(0, before, 0) &&
        weight == Znth(size - 1, before, 0) &&
        candidate == sublist(0, size - 1, replace_Znth(i - 1, weight, stored)) &&
        FruitHeapDown(candidate, i) &&
        FruitHeapRemove(before, candidate, minimum) &&
        IntArray::seg(heap, 1, size + 1, stored) *
        IntArray::undef_seg(heap, size + 1, 10001)
     */
    while (i * 2 < size) {
        int child = i * 2;
        if (child + 1 < size && heap[child + 1] < heap[child]) {
            ++child;
        }
        if (heap[child] >= weight) {
            break;
        }
        heap[i] = heap[child];
        i = child;
    }
    heap[i] = weight;
    return minimum;
}

int merge_fruits(const int *weights, int n)
/*@ With (input : list Z)
    Require
      exists best,
      1 <= n && n <= 10000 &&
      Forall(Z::le(1), input) && Forall(Z::ge(20000), input) &&
      0 <= best && best <= 2147483647 &&
      HuffmanOptimalCost(input, best) &&
      IntArray::full(weights, n, input)
    Ensure
      HuffmanOptimalCost(input, __return) &&
      IntArray::full(weights, n, input)
 */
{
    int heap[10001];
    int size = 0;
    /*@ Inv Assert
        exists live best,
        weights == weights@pre && n == n@pre &&
        1 <= n && n <= 10000 &&
        Forall(Z::le(1), input) && Forall(Z::ge(20000), input) &&
        0 <= best && best <= 2147483647 &&
        HuffmanOptimalCost(input, best) &&
        0 <= size && size <= n &&
        FruitHeap(live) &&
        Permutation(sublist(0, size, input), live) &&
        IntArray::full(weights, n, input) *
        IntArray::undef_seg(pointer_offset(heap, 0, int), 0, 1) *
        IntArray::seg(pointer_offset(heap, 0, int), 1, size + 1, live) *
        IntArray::undef_seg(pointer_offset(heap, 0, int), size + 1, 10001)
     */
    while (size < n) {
        heap_push(heap, size, weights[size]);
        ++size;
    }
    long long cost = 0;
    /*@ Inv Assert
        exists live best,
        weights == weights@pre && n == n@pre &&
        1 <= n && n <= 10000 &&
        Forall(Z::le(1), input) && Forall(Z::ge(20000), input) &&
        0 <= best && best <= 2147483647 &&
        HuffmanOptimalCost(input, best) &&
        2 <= size && size <= n &&
        0 <= cost && cost <= 200000000 * (n - size) &&
        Forall(Z::le(1), live) &&
        FruitHeap(live) &&
        HuffmanResidualOptimum(input, live, cost) &&
        IntArray::full(weights, n, input) *
        IntArray::undef_seg(pointer_offset(heap, 0, int), 0, 1) *
        IntArray::seg(pointer_offset(heap, 0, int), 1, size + 1, live) *
        IntArray::undef_seg(pointer_offset(heap, 0, int), size + 1, 10001)
        ||
        weights == weights@pre && n == n@pre &&
        1 <= n && n <= 10000 && size == 1 &&
        0 <= cost && cost <= 2147483647 &&
        HuffmanOptimalCost(input, cost) &&
        IntArray::full(weights, n, input) *
        IntArray::undef_full(heap, 10001)
     */
    while (size > 1) {
        int first = heap_pop(heap, size);
        --size;
        /*@ Assert
            exists live remaining best,
            weights == weights@pre && n == n@pre &&
            1 <= n && n <= 10000 && 1 <= size && size < n &&
            0 <= cost && cost <= 200000000 * (n - size - 1) &&
            Forall(Z::le(1), input) && Forall(Z::ge(20000), input) &&
            0 <= best && best <= 2147483647 &&
            HuffmanOptimalCost(input, best) &&
            Forall(Z::le(1), live) &&
            HuffmanResidualOptimum(input, live, cost) &&
            FruitHeap(remaining) &&
            FruitHeapRemove(live, remaining, first) &&
            IntArray::full(weights, n, input) *
            IntArray::undef_seg(pointer_offset(heap, 0, int), 0, 1) *
            IntArray::seg(pointer_offset(heap, 0, int), 1, size + 1, remaining) *
            IntArray::undef_seg(pointer_offset(heap, 0, int), size + 1, 10001)
         */
        int second = heap_pop(heap, size);
        --size;
        /*@ Assert
            exists live remaining rest best,
            weights == weights@pre && n == n@pre &&
            1 <= n && n <= 10000 && 0 <= size && size < n - 1 &&
            0 <= cost && cost <= 200000000 * (n - size - 2) &&
            Forall(Z::le(1), input) && Forall(Z::ge(20000), input) &&
            0 <= best && best <= 2147483647 &&
            HuffmanOptimalCost(input, best) &&
            Forall(Z::le(1), live) &&
            HuffmanResidualOptimum(input, live, cost) &&
            FruitHeap(rest) &&
            FruitHeapRemove(live, remaining, first) &&
            FruitHeapRemove(remaining, rest, second) &&
            1 <= first && 1 <= second && first + second <= 200000000 &&
            IntArray::full(weights, n, input) *
            IntArray::undef_seg(pointer_offset(heap, 0, int), 0, 1) *
            IntArray::seg(pointer_offset(heap, 0, int), 1, size + 1, rest) *
            IntArray::undef_seg(pointer_offset(heap, 0, int), size + 1, 10001)
         */
        int weight = first + second;
        cost += weight;
        heap_push(heap, size, weight);
        ++size;
    }
    return (int)cost;
}
