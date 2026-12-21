# P1003 [NOIP 2011 提高组] 铺地毯

Official source: https://www.luogu.com.cn/problem/P1003

Carpets are axis-aligned closed rectangles, laid in increasing order of their one-based identifiers. Given a query point, output the largest identifier of a rectangle containing the point, or -1 if none. Boundaries and corners count as covered. The official ranges include 0<=n<=10000 and 0<=left,bottom,width,height<=100000, including zero dimensions.

The core accepts four separate arrays (left coordinates, bottom coordinates, widths, heights), preserves all of them, and scans backwards. The query point is an arbitrary machine int; the implementation only compares it, without arithmetic on the query. Rectangle endpoint sums are bounded by 200000. The postcondition states both coverage by the returned carpet and absence of coverage by every later carpet; -1 is exactly absence of any covering carpet. The loop invariant records that the already examined suffix does not cover the point.
