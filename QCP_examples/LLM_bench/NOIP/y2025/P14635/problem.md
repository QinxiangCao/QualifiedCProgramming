# P14635 [NOIP2025] 糖果店

Official source: https://www.luogu.com.cn/problem/P14635

There are n kinds of candy, with unlimited quantities of each kind. The first, third, fifth and subsequent odd-numbered purchases of kind i cost x_i each; the second, fourth and subsequent even-numbered purchases cost y_i each. Purchases of different kinds have independent counters. With budget m, maximize the total number of candies.

Full domain:1<=n<=100000,1<=m<=10^18,1<=x_i,y_i<=10^9. The result is a nonnegative integer. The intended mathematical contract quantifies over ALL vectors of nonnegative integer purchase counts. A vector q has cost sum(floor(q_i/2)*(x_i+y_i)+(q_i mod2)*x_i) and quantity sum(q_i). The returned answer must be achieved by an affordable vector and bound every affordable vector's quantity.

The implementation first computes the cheapest repeatable two-candy pair in original paired input. It merge-sorts odd prices alone, then enumerates prefixes of distinct odd purchases. For k singles, remaining money buys pairs at the cheapest pair cost. Choosing singles and pairs from the same kind is allowed and gives exactly its required alternating prices. The empty prefix is included. Integer-only O(n log n) time and O(n) scratch storage. Full input is consumed before sorting; even-price association is not used after the cheapest original pair is computed. Amounts and answers use signed long long. Pair-price sums<=2000000000 fit int, prefix sums<=10^14, candidate<=10^18, so signed64 intermediates are safe.

Official explanation1: buying4of the first kind costs4+1+4+1=10. Official explanation2: buy1of kind1,1of kind2,and6of kind3 for total15. Attached sample3..7files are referenced by the official statement but are not provided by this fetched page; no invented sample inputs are claimed.

This initial raw C is for controller annotation handoff. Formal specification and invariants will be supplied within the annotation role. No manual proof, remote action, or completed formal-verification claim.
