#include "../../../../verification/verification_stdlib.h"
#include "../../../../verification/verification_list.h"
#include "../../../../verification/int_array_def.h"
#include "../../../../verification/array2_def.h"
/*@ Extern
 (CubePixel : Z -> Z -> Z)
 (SpriteOverlaySized : list Z -> list Z -> Z -> Z -> Z -> Z -> Z -> Prop)
 (SceneHeight : list (list Z) -> Z -> Z -> Z -> Z -> Prop)
 (SceneCanvasSized : list (list Z) -> list Z -> Z -> Z -> Z -> Z -> Z -> Z -> Prop)
 (StereogramSized : list (list Z) -> list Z -> Z -> Z -> Z -> Prop)
 */
/*@ Import Coq Require Import SimpleC.EE.LLM_bench.NOIP.y2008.P1058.stereogram_lib */
/* Function contract boundary; */
/* NOIP 2008 Junior P1058; coordinates increase rightwards and upwards. */
int cube_pixel(int y, int x)
/*@ Require 0 <= y && y < 6 && 0 <= x && x < 7
    Ensure __return == CubePixel(y, x)
 */
{
    if (y == 0) {
        if (x > 4) return 0;
        if (x == 0 || x == 4) return 43;
        return 45;
    }
    if (y == 1) {
        if (x > 5) return 0;
        if (x == 0 || x == 4) return 124;
        if (x == 5) return 47;
        return 32;
    }
    if (y == 2) {
        if (x == 0 || x == 4) return 124;
        if (x == 6) return 43;
        return 32;
    }
    if (y == 3) {
        if (x == 0 || x == 4) return 43;
        if (x < 4) return 45;
        if (x == 6) return 124;
        return 32;
    }
    if (y == 4) {
        if (x == 0) return 0;
        if (x == 1 || x == 5) return 47;
        if (x == 6) return 124;
        return 32;
    }
    if (x < 2) return 0;
    if (x == 2 || x == 6) return 43;
    return 45;
}

void stereo_cube(int width, int height, int x, int y, int *canvas)
/*@ With (old : list Z)
    Require 7 <= width && width <= 301 && 6 <= height && height <= 401 &&
      0 <= x && x + 6 < width && 0 <= y && y + 5 < height &&
      Zlength(old) == width * height && IntArray::full(canvas, width * height, old)
    Ensure exists out,
      Zlength(out) == width * height && SpriteOverlaySized(old, out, width * height, width, x, y, 42) &&
      IntArray::full(canvas, width * height, out)
 */
{
    (void)height;
    int dy = 0;
    /*@ Inv Assert exists out,
      width == width@pre && height == height@pre && x == x@pre && y == y@pre && canvas == canvas@pre &&
      7 <= width && width <= 301 && 6 <= height && height <= 401 && 0 <= x && x + 6 < width &&
      0 <= y && y + 5 < height && 0 <= dy && dy <= 6 &&
      Zlength(old) == width * height && Zlength(out) == width * height &&
      SpriteOverlaySized(old, out, width * height, width, x, y, 7 * dy) &&
      IntArray::full(canvas, width * height, out)
    */
    while (dy < 6) {
        int dx = 0;
        /*@ Inv Assert exists out,
          width == width@pre && height == height@pre && x == x@pre && y == y@pre && canvas == canvas@pre &&
          7 <= width && width <= 301 && 6 <= height && height <= 401 && 0 <= x && x + 6 < width &&
          0 <= y && y + 5 < height && 0 <= dy && dy < 6 && 0 <= dx && dx <= 7 &&
          Zlength(old) == width * height && Zlength(out) == width * height &&
          SpriteOverlaySized(old, out, width * height, width, x, y, 7 * dy + dx) &&
          IntArray::full(canvas, width * height, out)
        */
        while (dx < 7) {
            int pixel = cube_pixel(dy, dx);
            /*@ Assert exists out,
              width == width@pre && height == height@pre && x == x@pre && y == y@pre && canvas == canvas@pre &&
              7 <= width && width <= 301 && 6 <= height && height <= 401 &&
              0 <= x && x + 6 < width && 0 <= y && y + 5 < height &&
              0 <= dy && dy < 6 && 0 <= dx && dx < 7 &&
              0 <= (y + dy) * width + x + dx && (y + dy) * width + x + dx < width * height &&
              pixel == CubePixel(dy, dx) &&
              Zlength(old) == width * height && Zlength(out) == width * height &&
              SpriteOverlaySized(old, out, width * height, width, x, y, 7 * dy + dx) &&
              IntArray::full(canvas, width * height, out)
            */
            if (pixel != 0) canvas[(y + dy) * width + x + dx] = pixel;
            dx = dx + 1;
        }
        dy = dy + 1;
    }
}

/* Exact minimal row count, obtained before the caller allocates the canvas. */
int stereo_height(int m, int n, int *heights)
/*@ With (hs : list (list Z))
    Require 1 <= m && m <= 50 && 1 <= n && n <= 50 &&
      Zlength(hs) == m &&
      (forall r, 0 <= r && r < m => Zlength(Znth(r, hs, nil)) == n) &&
      (forall r c, 0 <= r && r < m && 0 <= c && c < n =>
        1 <= Znth(c, Znth(r, hs, nil), 0) && Znth(c, Znth(r, hs, nil), 0) <= 100) &&
      IntArray2::full(heights, m, n, hs)
    Ensure 6 <= __return && __return <= 401 &&
      SceneHeight(hs, m, n, m * n, __return) &&
      IntArray2::full(heights, m, n, hs)
 */
{
    int height = 0;
    int i = 0;
    /*@ Inv Assert
      m == m@pre && n == n@pre && heights == heights@pre &&
      1 <= m && m <= 50 && 1 <= n && n <= 50 &&
      Zlength(hs) == m &&
      (forall r, 0 <= r && r < m => Zlength(Znth(r, hs, nil)) == n) &&
      (forall r c, 0 <= r && r < m && 0 <= c && c < n =>
        1 <= Znth(c, Znth(r, hs, nil), 0) && Znth(c, Znth(r, hs, nil), 0) <= 100) &&
      0 <= i && i <= m && 0 <= height && height <= 401 &&
      SceneHeight(hs, m, n, i * n, height) &&
      IntArray2::full(heights, m, n, hs)
    */
    while (i < m) {
        int j = 0;
        /*@ Inv Assert
      m == m@pre && n == n@pre && heights == heights@pre &&
      1 <= m && m <= 50 && 1 <= n && n <= 50 &&
      Zlength(hs) == m &&
      (forall r, 0 <= r && r < m => Zlength(Znth(r, hs, nil)) == n) &&
      (forall r c, 0 <= r && r < m && 0 <= c && c < n =>
        1 <= Znth(c, Znth(r, hs, nil), 0) && Znth(c, Znth(r, hs, nil), 0) <= 100) &&
      0 <= i && i < m && 0 <= j && j <= n && 0 <= height && height <= 401 &&
      SceneHeight(hs, m, n, i * n + j, height) &&
      IntArray2::full(heights, m, n, hs)
        */
        while (j < n) {
            int top = 3 * heights[i * n + j] + 2 * (m - 1 - i) + 3;
            if (top > height) height = top;
            j = j + 1;
        }
        i = i + 1;
    }
    return height;
}

/* The caller owns exactly width * height cells, with width = 4*n+2*m+1. */
int stereo_render(int m, int n, int *heights, int height, int *canvas)
/*@ With (hs : list (list Z))
    Require 1 <= m && m <= 50 && 1 <= n && n <= 50 &&
      6 <= height && height <= 401 && SceneHeight(hs, m, n, m * n, height) &&
      Zlength(hs) == m &&
      (forall r, 0 <= r && r < m => Zlength(Znth(r, hs, nil)) == n) &&
      (forall r c, 0 <= r && r < m && 0 <= c && c < n =>
        1 <= Znth(c, Znth(r, hs, nil), 0) && Znth(c, Znth(r, hs, nil), 0) <= 100) &&
      IntArray2::full(heights, m, n, hs) * IntArray::undef_full(canvas, (4 * n + 2 * m + 1) * height)
    Ensure exists out,
      __return == height &&
      StereogramSized(hs, out, m, n, __return) &&
      Zlength(out) == (4 * n + 2 * m + 1) * height &&
      IntArray2::full(heights, m, n, hs) * IntArray::full(canvas, (4 * n + 2 * m + 1) * height, out)
 */
{
    int width = 4 * n + 2 * m + 1;
    int i = 0;
    /*@ Inv Assert exists done,
      height == height@pre && m == m@pre && n == n@pre && heights == heights@pre && canvas == canvas@pre &&
      1 <= m && m <= 50 && 1 <= n && n <= 50 && width == 4 * n + 2 * m + 1 &&
      Zlength(hs) == m &&
      (forall r, 0 <= r && r < m => Zlength(Znth(r, hs, nil)) == n) &&
      (forall r c, 0 <= r && r < m && 0 <= c && c < n =>
        1 <= Znth(c, Znth(r, hs, nil), 0) && Znth(c, Znth(r, hs, nil), 0) <= 100) &&
      0 <= i && i <= width * height && 6 <= height && height <= 401 &&
      SceneHeight(hs, m, n, m * n, height) &&
      Zlength(done) == i &&
      (forall q, 0 <= q && q < i => Znth(q, done, 0) == 46) &&
      IntArray2::full(heights, m, n, hs) *
      IntArray::seg(canvas, 0, i, done) * IntArray::undef_seg(canvas, i, width * height)
    */
    while (i < width * height) {
        canvas[i] = 46;
        i = i + 1;
    }
    i = 0;
    /*@ Inv Assert exists out,
      height == height@pre && m == m@pre && n == n@pre && heights == heights@pre && canvas == canvas@pre &&
      1 <= m && m <= 50 && 1 <= n && n <= 50 && width == 4 * n + 2 * m + 1 &&
      Zlength(hs) == m &&
      (forall r, 0 <= r && r < m => Zlength(Znth(r, hs, nil)) == n) &&
      (forall r c, 0 <= r && r < m && 0 <= c && c < n =>
        1 <= Znth(c, Znth(r, hs, nil), 0) && Znth(c, Znth(r, hs, nil), 0) <= 100) &&
      0 <= i && i <= m && 6 <= height && height <= 401 &&
      SceneHeight(hs, m, n, m * n, height) && Zlength(out) == width * height &&
      SceneCanvasSized(hs, out, width * height, m, n, i, 0, 0) &&
      IntArray2::full(heights, m, n, hs) * IntArray::full(canvas, width * height, out)
    */
    while (i < m) {
        int j = 0;
        /*@ Inv Assert exists out,
      height == height@pre && m == m@pre && n == n@pre && heights == heights@pre && canvas == canvas@pre &&
      1 <= m && m <= 50 && 1 <= n && n <= 50 && width == 4 * n + 2 * m + 1 &&
      Zlength(hs) == m &&
      (forall r, 0 <= r && r < m => Zlength(Znth(r, hs, nil)) == n) &&
      (forall r c, 0 <= r && r < m && 0 <= c && c < n =>
        1 <= Znth(c, Znth(r, hs, nil), 0) && Znth(c, Znth(r, hs, nil), 0) <= 100) &&
      0 <= i && i < m && 0 <= j && j <= n && 6 <= height && height <= 401 &&
      SceneHeight(hs, m, n, m * n, height) && Zlength(out) == width * height &&
      SceneCanvasSized(hs, out, width * height, m, n, i, j, 0) &&
      IntArray2::full(heights, m, n, hs) * IntArray::full(canvas, width * height, out)
        */
        while (j < n) {
            int z = 0;
            /*@ Inv Assert exists out,
      height == height@pre && m == m@pre && n == n@pre && heights == heights@pre && canvas == canvas@pre &&
      1 <= m && m <= 50 && 1 <= n && n <= 50 && width == 4 * n + 2 * m + 1 &&
      Zlength(hs) == m &&
      (forall r, 0 <= r && r < m => Zlength(Znth(r, hs, nil)) == n) &&
      (forall r c, 0 <= r && r < m && 0 <= c && c < n =>
        1 <= Znth(c, Znth(r, hs, nil), 0) && Znth(c, Znth(r, hs, nil), 0) <= 100) &&
      0 <= i && i < m && 0 <= j && j < n &&
      0 <= z && z <= Znth(j, Znth(i, hs, nil), 0) &&
      6 <= height && height <= 401 &&
      SceneHeight(hs, m, n, m * n, height) && Zlength(out) == width * height &&
      SceneCanvasSized(hs, out, width * height, m, n, i, j, z) &&
      IntArray2::full(heights, m, n, hs) * IntArray::full(canvas, width * height, out)
            */
            while (z < heights[i * n + j]) {
                stereo_cube(width, height, 2 * (m - 1 - i) + 4 * j,
                            2 * (m - 1 - i) + 3 * z, canvas);
                z = z + 1;
            }
            j = j + 1;
        }
        i = i + 1;
    }
    return height;
}
