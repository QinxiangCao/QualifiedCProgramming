/*@ Import Coq Require Import SimpleC.EE.LLM_bench.NOIP.y2010.P1514.water_city_lib */
/*@ Extern
 (sum : list Z -> Z)
 (CityNeighbor : Z -> Z -> Z -> Z -> Z)
 (CityDownhill : list Z -> Z -> Z -> Z -> Z -> Prop)
 (WaterCitySpec : list Z -> Z -> Z -> Z -> Prop)
 (CityAllMissing : list Z -> Z -> Z -> Z)
 (CityMaskFeasible : list Z -> list Z -> Z -> Z -> Prop)
 (CityFloodResult : list Z -> list Z -> list Z -> Z -> Z -> Z -> Z -> Prop)
 (CitySeeded : list Z -> list Z -> list Z -> Z -> Z -> Z -> Prop)
 (CityFloodProgress : list Z -> list Z -> list Z -> list Z -> Z -> Z -> Z -> Z -> Z -> Z -> Prop)
 (CityCellBounds : list Z -> Z -> Z -> Z -> Z -> Z -> Prop)
 (CityBoundsBelow : list Z -> list Z -> list Z -> Z -> Z -> Z -> Prop)
 (CityBoundsTable : list Z -> list Z -> list Z -> Z -> Z -> Prop)
 (CityBoundsPartial : list Z -> Z -> Z -> Z -> Z -> Z -> Z -> Prop)
 (CityBuckets : list Z -> list Z -> list Z -> Z -> Z -> Z -> Prop)
 (CityIntervalAvailable : list Z -> list Z -> Z -> Prop)
 (CityGreedyFrontier : list Z -> list Z -> list Z -> Z -> Z -> Z -> Prop)
 (CityIntervalSolution : list Z -> list Z -> list Z -> Z -> Z -> Prop)
 (CityMaskRank : list Z -> Z)
 (CityMaskLimit : Z -> Z)
 (CityEnumerationBest : list Z -> list Z -> Z -> Z -> Z -> Prop)
 (CityMinimum : list Z -> Z -> Z -> Z -> Prop)
 */
/* declaration delimiter; */

void city_fill_selection(int *selected, int cols, int value)
/*@ With (old: list Z)
    Require 1 <= cols && cols <= 500 && 0 <= value && value <= 1 && IntArray::full(selected, cols, old)
    Ensure exists mask, (forall i, 0 <= i && i < cols => Znth(i, mask, 0) == value) &&
    IntArray::full(selected, cols, mask)
 */
{
    int source = 0;
    /*@ Inv Assert
        selected == selected@pre && cols == cols@pre && value == value@pre && 1 <= cols && cols <= 500 &&
        0 <= value && value <= 1 && 0 <= source && source <= cols && exists mask, (forall i, 0 <= i &&
        i < source => Znth(i, mask, 0) == value) && IntArray::full(selected, cols, mask)
        by array_length
     */
    while (source < cols) {
        selected[source] = value;
        source = source + 1;
    }
}

int city_neighbor(int vertex, int direction, int rows, int cols)
    /*@ Require 1 <= rows && rows <= 500 && 1 <= cols && cols <= 500 && 0 <= vertex && vertex < rows *
    cols && 0 <= direction && direction < 4 && emp
    Ensure __return == CityNeighbor(rows, cols, vertex, direction) && -1 <= __return && __return < rows *
    cols && emp
 */
{
    int cells = rows * cols;
    if (direction == 0) {
        if (vertex >= cols) {
            return vertex - cols;
        }
        return -1;
    }
    if (direction == 1) {
        if (vertex + cols < cells) {
            return vertex + cols;
        }
        return -1;
    }
    if (direction == 2) {
        if (vertex % cols > 0) {
            return vertex - 1;
        }
        return -1;
    }
    if (vertex % cols + 1 < cols) {
        return vertex + 1;
    }
    return -1;
}

int city_flood(int *height, int rows, int cols, int *selected, int *seen, int *queue)
/*@ With (h mask s0 q0: list Z)
    Require 1 <= rows && rows <= 500 && 1 <= cols && cols <= 500 && (forall i, 0 <= i &&
    i < cols => (Znth(i, mask, 0) == 0 || Znth(i, mask, 0) == 1)) && IntArray::full(height, rows *
    cols, h) *
      IntArray::full(selected, cols, mask) *
      IntArray::full(seen, rows * cols, s0) *
      IntArray::full(queue, rows * cols, q0)
    Ensure exists s q, 0 <= __return && __return <= cols &&
    CityFloodResult(h, mask, s, rows, cols, cols, __return) && IntArray::full(height, rows * cols, h) *
      IntArray::full(selected, cols, mask) *
      IntArray::full(seen, rows * cols, s) *
      IntArray::full(queue, rows * cols, q)
 */
{
    int cells = rows * cols;
    int vertex = 0;
    /*@ Inv Assert
        height == height@pre && rows == rows@pre && cols == cols@pre && selected == selected@pre &&
        seen == seen@pre && queue == queue@pre && 1 <= rows && rows <= 500 && 1 <= cols && cols <= 500 &&
        cells == rows * cols && (forall i, 0 <= i &&
        i < cols => (Znth(i, mask, 0) == 0 || Znth(i, mask, 0) == 1)) && 0 <= vertex && vertex <= cells &&
        exists s, (forall i, 0 <= i && i < vertex => Znth(i, s, 0) == 0) && IntArray::full(height, rows *
        cols, h) *
              IntArray::full(selected, cols, mask) *
              IntArray::full(seen, rows * cols, s) *
              IntArray::full(queue, rows * cols, q0)
        by array_length
     */
    while (vertex < cells) {
        seen[vertex] = 0;
        vertex = vertex + 1;
    }
    int tail = 0;
    int source = 0;
    /*@ Inv Assert
        height == height@pre && rows == rows@pre && cols == cols@pre && selected == selected@pre &&
        seen == seen@pre && queue == queue@pre && 1 <= rows && rows <= 500 && 1 <= cols && cols <= 500 &&
        cells == rows * cols && (forall i, 0 <= i &&
        i < cols => (Znth(i, mask, 0) == 0 || Znth(i, mask, 0) == 1)) && vertex == cells && 0 <= source &&
        source <= cols && 0 <= tail && tail <= source &&
        exists s q, CitySeeded(mask, s, q, cols, source, tail) && IntArray::full(height, rows * cols, h) *
              IntArray::full(selected, cols, mask) *
              IntArray::full(seen, rows * cols, s) *
              IntArray::full(queue, rows * cols, q)
        by array_length
     */
    while (source < cols) {
        if (selected[source] != 0) {
            seen[source] = 1;
            queue[tail] = source;
            tail = tail + 1;
        }
        source = source + 1;
    }
    int head = 0;
    /*@ Inv Assert
        height == height@pre && rows == rows@pre && cols == cols@pre && selected == selected@pre &&
        seen == seen@pre && queue == queue@pre && 1 <= rows && rows <= 500 && 1 <= cols && cols <= 500 &&
        cells == rows * cols && (forall i, 0 <= i &&
        i < cols => (Znth(i, mask, 0) == 0 || Znth(i, mask, 0) == 1)) && source == cols && 0 <= vertex &&
        vertex <= cells && 0 <= head && head <= tail && tail <= cells &&
        exists s q, CityFloodProgress(h, mask, s, q, rows, cols, head, tail, -1, 0) &&
        IntArray::full(height, rows * cols, h) *
              IntArray::full(selected, cols, mask) *
              IntArray::full(seen, rows * cols, s) *
              IntArray::full(queue, rows * cols, q)
        by array_length
     */
    while (head < tail) {
        vertex = queue[head];
        head = head + 1;
        int direction = 0;
        /*@ Inv Assert
            height == height@pre && rows == rows@pre && cols == cols@pre && selected == selected@pre &&
            seen == seen@pre && queue == queue@pre && 1 <= rows && rows <= 500 && 1 <= cols &&
            cols <= 500 && cells == rows * cols && (forall i, 0 <= i &&
            i < cols => (Znth(i, mask, 0) == 0 || Znth(i, mask, 0) == 1)) && source == cols && 1 <= head &&
            head <= tail && tail <= cells && 0 <= vertex && vertex < cells && 0 <= direction &&
            direction <= 4 && exists s q, vertex == Znth(head - 1, q, 0) &&
            CityFloodProgress(h, mask, s, q, rows, cols, head - 1, tail, vertex, direction) &&
            IntArray::full(height, rows * cols, h) *
                  IntArray::full(selected, cols, mask) *
                  IntArray::full(seen, rows * cols, s) *
                  IntArray::full(queue, rows * cols, q)
        by array_length
         */
        while (direction < 4) {
            int neighbor = city_neighbor(vertex, direction, rows, cols);
            if (neighbor >= 0) {
                if (height[neighbor] < height[vertex]) {
                    if (seen[neighbor] == 0) {
                        /*@ Assert exists s q,
                            height == height@pre && rows == rows@pre && cols == cols@pre &&
                            selected == selected@pre && seen == seen@pre && queue == queue@pre &&
                            1 <= rows && rows <= 500 && 1 <= cols && cols <= 500 &&
                            cells == rows * cols && source == cols &&
                            1 <= head && head <= tail && 0 <= tail && tail < cells &&
                            0 <= vertex && vertex < cells && 0 <= direction && direction < 4 &&
                            0 <= neighbor && neighbor < cells &&
                            neighbor == CityNeighbor(rows, cols, vertex, direction) &&
                            Znth(neighbor, h, 0) < Znth(vertex, h, 0) &&
                            Znth(neighbor, s, 0) == 0 && vertex == Znth(head - 1, q, 0) &&
                            (forall i, 0 <= i &&
                            i < cols => (Znth(i, mask, 0) == 0 || Znth(i, mask, 0) == 1)) &&
                            CityFloodProgress(h, mask, s, q, rows, cols, head - 1, tail, vertex, direction) &&
                            IntArray::full(height, rows * cols, h) *
                            IntArray::full(selected, cols, mask) *
                            IntArray::full(seen, rows * cols, s) *
                            IntArray::full(queue, rows * cols, q)
        by array_length
                         */
                        seen[neighbor] = 1;
                        queue[tail] = neighbor;
                        tail = tail + 1;
                    }
                }
            }
            direction = direction + 1;
        }
    }
    int missing = 0;
    int column = 0;
    /*@ Inv Assert
        height == height@pre && rows == rows@pre && cols == cols@pre && selected == selected@pre &&
        seen == seen@pre && queue == queue@pre && 1 <= rows && rows <= 500 && 1 <= cols && cols <= 500 &&
        cells == rows * cols && (forall i, 0 <= i &&
        i < cols => (Znth(i, mask, 0) == 0 || Znth(i, mask, 0) == 1)) && source == cols && head == tail &&
        0 <= tail && tail <= cells && 0 <= vertex && vertex <= cells && 0 <= column && column <= cols &&
        0 <= missing && missing <= column &&
        exists s q, CityFloodResult(h, mask, s, rows, cols, column, missing) &&
        IntArray::full(height, rows * cols, h) *
              IntArray::full(selected, cols, mask) *
              IntArray::full(seen, rows * cols, s) *
              IntArray::full(queue, rows * cols, q)
        by array_length
     */
    while (column < cols) {
        if (seen[cells - cols + column] == 0) {
            missing = missing + 1;
        }
        column = column + 1;
    }
    return missing /*@ by array_length */;
}

void city_make_buckets(int *height, int cells, int max_height,
                       int *bucket_head, int *previous)
/*@ With (h b0 p0: list Z)
    Require 1 <= cells && cells <= 250000 && 1 <= max_height && max_height <= 1000000 &&
    (forall i, 0 <= i && i < cells => 1 <= Znth(i, h, 0) && Znth(i, h, 0) <= max_height) &&
    IntArray::full(height, cells, h) *
      IntArray::full(bucket_head, max_height + 1, b0) *
      IntArray::full(previous, cells, p0)
    Ensure exists b p, CityBuckets(h, b, p, cells, max_height, cells) && IntArray::full(height, cells, h) *
      IntArray::full(bucket_head, max_height + 1, b) *
      IntArray::full(previous, cells, p)
 */
{
    int level = 0;
    /*@ Inv Assert
        height == height@pre && cells == cells@pre && max_height == max_height@pre &&
        bucket_head == bucket_head@pre && previous == previous@pre && 1 <= cells && cells <= 250000 &&
        1 <= max_height && max_height <= 1000000 && (forall i, 0 <= i && i < cells => 1 <= Znth(i, h, 0) &&
        Znth(i, h, 0) <= max_height) && 0 <= level && level <= max_height + 1 &&
        exists b, (forall i, 0 <= i && i < level => Znth(i, b, 0) == -1) &&
        IntArray::full(height, cells, h) *
              IntArray::full(bucket_head, max_height + 1, b) *
              IntArray::full(previous, cells, p0)
        by array_length
     */
    while (level <= max_height) {
        bucket_head[level] = -1;
        level = level + 1;
    }
    int vertex = 0;
    /*@ Inv Assert
        height == height@pre && cells == cells@pre && max_height == max_height@pre &&
        bucket_head == bucket_head@pre && previous == previous@pre && 1 <= cells && cells <= 250000 &&
        1 <= max_height && max_height <= 1000000 && (forall i, 0 <= i && i < cells => 1 <= Znth(i, h, 0) &&
        Znth(i, h, 0) <= max_height) && level == max_height + 1 && 0 <= vertex && vertex <= cells &&
        exists b p, CityBuckets(h, b, p, cells, max_height, vertex) && IntArray::full(height, cells, h) *
              IntArray::full(bucket_head, max_height + 1, b) *
              IntArray::full(previous, cells, p)
        by array_length
     */
    while (vertex < cells) {
        int value = height[vertex];
        /*@ Assert exists b p,
            height == height@pre && cells == cells@pre && max_height == max_height@pre &&
            bucket_head == bucket_head@pre && previous == previous@pre &&
            1 <= cells && cells <= 250000 && 1 <= max_height && max_height <= 1000000 &&
            level == max_height + 1 && 0 <= vertex && vertex < cells &&
            value == Znth(vertex, h, 0) && 1 <= value && value <= max_height &&
            (forall i, 0 <= i && i < cells => 1 <= Znth(i, h, 0) && Znth(i, h, 0) <= max_height) &&
            CityBuckets(h, b, p, cells, max_height, vertex) &&
            IntArray::full(height, cells, h) * IntArray::full(bucket_head, max_height + 1, b) *
            IntArray::full(previous, cells, p)
        by array_length
         */
        previous[vertex] = bucket_head[value];
        bucket_head[value] = vertex;
        vertex = vertex + 1;
    }
}

void city_cell_bounds(int *height, int rows, int cols, int vertex,
                      int *left, int *right)
/*@ With (h l0 r0: list Z)
    Require 1 <= rows && rows <= 500 && 1 <= cols && cols <= 500 && 0 <= vertex && vertex < rows * cols &&
    CityBoundsBelow(h, l0, r0, rows, cols, Znth(vertex, h, 0)) && IntArray::full(height, rows * cols, h) *
      IntArray::full(left, rows * cols, l0) *
      IntArray::full(right, rows * cols, r0)
    Ensure exists l r, CityCellBounds(h, rows, cols, vertex, Znth(vertex, l, 0), Znth(vertex, r, 0)) &&
    (forall i, 0 <= i && i < rows * cols && i != vertex => Znth(i, l, 0) == Znth(i, l0, 0) &&
    Znth(i, r, 0) == Znth(i, r0, 0)) && IntArray::full(height, rows * cols, h) *
      IntArray::full(left, rows * cols, l) *
      IntArray::full(right, rows * cols, r)
 */
{
    int cells = rows * cols;
    int low = cols;
    int high = 0;
    if (vertex >= cells - cols) {
        low = vertex % cols;
        high = low + 1;
    }
    int direction = 0;
    /*@ Inv Assert
        height == height@pre && rows == rows@pre && cols == cols@pre && vertex == vertex@pre &&
        left == left@pre && right == right@pre && 1 <= rows && rows <= 500 && 1 <= cols && cols <= 500 &&
        cells == rows * cols && Zlength(l0) == cells && Zlength(r0) == cells && 0 <= vertex &&
        vertex < cells && CityBoundsBelow(h, l0, r0, rows, cols, Znth(vertex, h, 0)) && 0 <= direction &&
        direction <= 4 && CityBoundsPartial(h, rows, cols, vertex, direction, low, high) &&
        IntArray::full(height, rows * cols, h) *
              IntArray::full(left, rows * cols, l0) *
              IntArray::full(right, rows * cols, r0)
        by array_length
     */
    while (direction < 4) {
        int neighbor = city_neighbor(vertex, direction, rows, cols);
        if (neighbor >= 0) {
            if (height[neighbor] < height[vertex]) {
                if (left[neighbor] < low) {
                    low = left[neighbor];
                }
                if (right[neighbor] > high) {
                    high = right[neighbor];
                }
            }
        }
        direction = direction + 1;
    }
    left[vertex] = low;
    right[vertex] = high;
}

void city_bounds(int *height, int rows, int cols, int max_height,
                 int *left, int *right, int *bucket_head, int *previous)
/*@ With (h l0 r0 b0 p0: list Z)
    Require 1 <= rows && rows <= 500 && 1 <= cols && cols <= 500 && 1 <= max_height &&
    max_height <= 1000000 && (forall i, 0 <= i && i < rows * cols => 1 <= Znth(i, h, 0) &&
    Znth(i, h, 0) <= max_height) && IntArray::full(height, rows * cols, h) *
      IntArray::full(left, rows * cols, l0) *
      IntArray::full(right, rows * cols, r0) *
      IntArray::full(bucket_head, max_height + 1, b0) *
      IntArray::full(previous, rows * cols, p0)
    Ensure exists l r b p, CityBoundsTable(h, l, r, rows, cols) && IntArray::full(height, rows * cols, h) *
      IntArray::full(left, rows * cols, l) *
      IntArray::full(right, rows * cols, r) *
      IntArray::full(bucket_head, max_height + 1, b) *
      IntArray::full(previous, rows * cols, p)
 */
{
    int cells = rows * cols;
    city_make_buckets(height, cells, max_height, bucket_head, previous);
    int level = 0;
    /*@ Inv Assert
        height == height@pre && rows == rows@pre && cols == cols@pre && max_height == max_height@pre &&
        left == left@pre && right == right@pre && bucket_head == bucket_head@pre &&
        previous == previous@pre && 1 <= rows && rows <= 500 && 1 <= cols && cols <= 500 && cells == rows *
        cols && 1 <= max_height && max_height <= 1000000 && (forall i, 0 <= i && i < rows *
        cols => 1 <= Znth(i, h, 0) && Znth(i, h, 0) <= max_height) && 0 <= level &&
        level <= max_height + 1 && exists l r b p, CityBuckets(h, b, p, cells, max_height, cells) &&
        CityBoundsBelow(h, l, r, rows, cols, level) && IntArray::full(height, rows * cols, h) *
              IntArray::full(left, rows * cols, l) *
              IntArray::full(right, rows * cols, r) *
              IntArray::full(bucket_head, max_height + 1, b) *
              IntArray::full(previous, rows * cols, p)
        by array_length
     */
    while (level <= max_height) {
        int vertex = bucket_head[level];
        /*@ Inv Assert
            height == height@pre && rows == rows@pre && cols == cols@pre && max_height == max_height@pre &&
            left == left@pre && right == right@pre && bucket_head == bucket_head@pre &&
            previous == previous@pre && 1 <= rows && rows <= 500 && 1 <= cols && cols <= 500 &&
            cells == rows * cols && 1 <= max_height && max_height <= 1000000 && (forall i, 0 <= i &&
            i < rows * cols => 1 <= Znth(i, h, 0) && Znth(i, h, 0) <= max_height) && 0 <= level &&
            level <= max_height && -1 <= vertex && vertex < cells &&
            exists l r b p, CityBuckets(h, b, p, cells, max_height, cells) &&
            (vertex >= 0 => Znth(vertex, h, 0) == level) && (forall i, 0 <= i && i < cells &&
            (Znth(i, h, 0) < level || (Znth(i, h, 0) == level &&
            vertex < i)) => CityCellBounds(h, rows, cols, i, Znth(i, l, 0), Znth(i, r, 0))) &&
            IntArray::full(height, rows * cols, h) *
                  IntArray::full(left, rows * cols, l) *
                  IntArray::full(right, rows * cols, r) *
                  IntArray::full(bucket_head, max_height + 1, b) *
                  IntArray::full(previous, rows * cols, p)
        by array_length
         */
        while (vertex >= 0) {
            city_cell_bounds(height, rows, cols, vertex, left, right);
            vertex = previous[vertex];
        }
        level = level + 1;
    }
}

int city_interval_cover(int *left, int *right, int cells, int cols, int *selected)
/*@ With (l r old: list Z)
    Require 1 <= cols && cols <= 500 && cols <= cells && cells <= 250000 && (forall i, 0 <= i &&
    i < cols => 0 <= Znth(i, l, 0) && Znth(i, l, 0) <= cols && 0 <= Znth(i, r, 0) &&
    Znth(i, r, 0) <= cols) && CityIntervalAvailable(l, r, cols) && IntArray::full(left, cells, l) *
      IntArray::full(right, cells, r) *
      IntArray::full(selected, cols, old)
    Ensure exists mask, 1 <= __return && __return <= cols &&
    CityIntervalSolution(l, r, mask, cols, __return) && IntArray::full(left, cells, l) *
      IntArray::full(right, cells, r) *
      IntArray::full(selected, cols, mask)
 */
{
    city_fill_selection(selected, cols, 0);
    int covered = 0;
    int factories = 0;
    /*@ Inv Assert
        left == left@pre && right == right@pre && cells == cells@pre && cols == cols@pre &&
        selected == selected@pre && 1 <= cols && cols <= 500 && cols <= cells && cells <= 250000 &&
        (forall i, 0 <= i && i < cols => 0 <= Znth(i, l, 0) && Znth(i, l, 0) <= cols &&
        0 <= Znth(i, r, 0) && Znth(i, r, 0) <= cols) && CityIntervalAvailable(l, r, cols) && 0 <= covered &&
        covered <= cols && 0 <= factories && factories <= covered &&
        exists mask, CityGreedyFrontier(l, r, mask, cols, covered, factories) &&
        IntArray::full(left, cells, l) *
              IntArray::full(right, cells, r) *
              IntArray::full(selected, cols, mask)
        by array_length
     */
    while (covered < cols) {
        int best = covered;
        int best_source = 0;
        int source = 0;
        /*@ Inv Assert
            left == left@pre && right == right@pre && cells == cells@pre && cols == cols@pre &&
            selected == selected@pre && 1 <= cols && cols <= 500 && cols <= cells && cells <= 250000 &&
            (forall i, 0 <= i && i < cols => 0 <= Znth(i, l, 0) && Znth(i, l, 0) <= cols &&
            0 <= Znth(i, r, 0) && Znth(i, r, 0) <= cols) && CityIntervalAvailable(l, r, cols) &&
            0 <= covered && covered < cols && 0 <= factories && factories <= covered && 0 <= source &&
            source <= cols && covered <= best && best <= cols && 0 <= best_source && best_source < cols &&
            (best > covered => best_source < source && Znth(best_source, l, 0) <= covered &&
            Znth(best_source, r, 0) == best) && (forall i, 0 <= i && i < source &&
            Znth(i, l, 0) <= covered => Znth(i, r, 0) <= best) &&
            exists mask, CityGreedyFrontier(l, r, mask, cols, covered, factories) &&
            IntArray::full(left, cells, l) *
                  IntArray::full(right, cells, r) *
                  IntArray::full(selected, cols, mask)
        by array_length
         */
        while (source < cols) {
            if (left[source] <= covered) {
                if (right[source] > best) {
                    best = right[source];
                    best_source = source;
                }
            }
            source = source + 1;
        }
        selected[best_source] = 1;
        factories = factories + 1;
        covered = best;
    }
    return factories /*@ by array_length */;
}

int city_count_selected(int *selected, int cols)
/*@ With (mask: list Z)
    Require 1 <= cols && cols <= 500 && (forall i, 0 <= i &&
    i < cols => (Znth(i, mask, 0) == 0 || Znth(i, mask, 0) == 1)) && IntArray::full(selected, cols, mask)
    Ensure __return == sum(mask) && 0 <= __return && __return <= cols &&
    IntArray::full(selected, cols, mask)
 */
{
    int count = 0;
    int source = 0;
    /*@ Inv Assert
        selected == selected@pre && cols == cols@pre && 1 <= cols && cols <= 500 && 0 <= source &&
        source <= cols && 0 <= count && count <= source && count == sum(sublist(0, source, mask)) &&
        (forall i, 0 <= i && i < cols => (Znth(i, mask, 0) == 0 || Znth(i, mask, 0) == 1)) &&
        IntArray::full(selected, cols, mask)
        by array_length
     */
    while (source < cols) {
        count = count + selected[source];
        source = source + 1;
    }
    return count /*@ by array_length */;
}

int city_next_selection(int *selected, int cols)
/*@ With (old: list Z)
    Require 1 <= cols && cols <= 500 && (forall i, 0 <= i &&
    i < cols => (Znth(i, old, 0) == 0 || Znth(i, old, 0) == 1)) && IntArray::full(selected, cols, old)
    Ensure exists mask, (forall i, 0 <= i &&
    i < cols => (Znth(i, mask, 0) == 0 || Znth(i, mask, 0) == 1)) && ((__return == 1 &&
    CityMaskRank(mask) == CityMaskRank(old) + 1) || (__return == 0 &&
    CityMaskRank(old) == CityMaskLimit(cols) - 1 && CityMaskRank(mask) == 0)) &&
    IntArray::full(selected, cols, mask)
 */
{
    int position = 0;
    /*@ Inv Assert
        selected == selected@pre && cols == cols@pre && 1 <= cols && cols <= 500 && 0 <= position &&
        position <= cols && Zlength(old) == cols && exists mask, (forall i, 0 <= i &&
        i < cols => (Znth(i, mask, 0) == 0 || Znth(i, mask, 0) == 1)) && (forall i, 0 <= i &&
        i < position => Znth(i, old, 0) == 1 && Znth(i, mask, 0) == 0) && (forall i, position <= i &&
        i < cols => Znth(i, mask, 0) == Znth(i, old, 0)) && IntArray::full(selected, cols, mask)
        by array_length
     */
    while (position < cols && selected[position] != 0) {
        selected[position] = 0;
        position = position + 1;
    }
    if (position == cols) {
        return 0 /*@ by array_length */;
    }
    selected[position] = 1;
    return 1 /*@ by array_length */;
}

int city_exhaustive(int *height, int rows, int cols,
                    int *selected, int *seen, int *queue)
/*@ With (h mask0 s0 q0: list Z)
    Require 1 <= rows && rows <= 500 && 1 <= cols && cols <= 500 && CityAllMissing(h, rows, cols) == 0 &&
    IntArray::full(height, rows * cols, h) *
      IntArray::full(selected, cols, mask0) *
      IntArray::full(seen, rows * cols, s0) *
      IntArray::full(queue, rows * cols, q0)
    Ensure exists mask s q, 1 <= __return && __return <= cols && CityMinimum(h, rows, cols, __return) &&
    IntArray::full(height, rows * cols, h) *
      IntArray::full(selected, cols, mask) *
      IntArray::full(seen, rows * cols, s) *
      IntArray::full(queue, rows * cols, q)
 */
{
    city_fill_selection(selected, cols, 0);
    int best = cols;
    int more = 1;
    /*@ Inv Assert
        height == height@pre && rows == rows@pre && cols == cols@pre && selected == selected@pre &&
        seen == seen@pre && queue == queue@pre && 1 <= rows && rows <= 500 && 1 <= cols && cols <= 500 &&
        CityAllMissing(h, rows, cols) == 0 && 1 <= best && best <= cols && (more == 0 || more == 1) &&
        exists mask s q, (forall i, 0 <= i &&
        i < cols => (Znth(i, mask, 0) == 0 || Znth(i, mask, 0) == 1)) &&
        (more == 1 => CityEnumerationBest(h, mask, rows, cols, best)) &&
        (more == 0 => CityMinimum(h, rows, cols, best)) && IntArray::full(height, rows * cols, h) *
              IntArray::full(selected, cols, mask) *
              IntArray::full(seen, rows * cols, s) *
              IntArray::full(queue, rows * cols, q)
        by array_length
     */
    while (more != 0) {
        int count = city_count_selected(selected, cols);
        if (count < best) {
            int missing = city_flood(height, rows, cols, selected, seen, queue);
            if (missing == 0) {
                best = count;
            }
        }
        more = city_next_selection(selected, cols);
    }
    return best /*@ by array_length */;
}

int water_to_city(int *height, int rows, int cols, int max_height,
                  int *seen, int *queue, int *left, int *right,
                  int *bucket_head, int *previous, int *selected)
/*@ With (h s0 q0 l0 r0 b0 p0 mask0: list Z)
    Require 1 <= rows && rows <= 500 && 1 <= cols && cols <= 500 && 1 <= max_height &&
    max_height <= 1000000 && (forall i, 0 <= i && i < rows * cols => 1 <= Znth(i, h, 0) &&
    Znth(i, h, 0) <= max_height) && IntArray::full(height, rows * cols, h) *
      IntArray::full(seen, rows * cols, s0) *
      IntArray::full(queue, rows * cols, q0) *
      IntArray::full(left, rows * cols, l0) *
      IntArray::full(right, rows * cols, r0) *
      IntArray::full(bucket_head, max_height + 1, b0) *
      IntArray::full(previous, rows * cols, p0) *
      IntArray::full(selected, cols, mask0)
    Ensure exists s q l r b p mask, WaterCitySpec(h, rows, cols, __return) && ((-cols <= __return &&
    __return < 0) || (1 <= __return && __return <= cols)) && IntArray::full(height, rows * cols, h) *
      IntArray::full(seen, rows * cols, s) *
      IntArray::full(queue, rows * cols, q) *
      IntArray::full(left, rows * cols, l) *
      IntArray::full(right, rows * cols, r) *
      IntArray::full(bucket_head, max_height + 1, b) *
      IntArray::full(previous, rows * cols, p) *
      IntArray::full(selected, cols, mask)
 */
{
    int cells = rows * cols;
    city_fill_selection(selected, cols, 1);
    int missing = city_flood(height, rows, cols, selected, seen, queue);
    if (missing > 0) {
        return -missing /*@ by array_length */;
    }
    city_bounds(height, rows, cols, max_height, left, right, bucket_head, previous);
    int factories = city_interval_cover(left, right, cells, cols, selected);
    missing = city_flood(height, rows, cols, selected, seen, queue);
    if (missing == 0) {
        return factories /*@ by array_length */;
    }
    return city_exhaustive(height, rows, cols, selected, seen, queue) /*@ by array_length */;
}
