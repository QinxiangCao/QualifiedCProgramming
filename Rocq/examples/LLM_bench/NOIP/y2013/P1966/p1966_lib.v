From Stdlib Require Import ZArith List Sorting.Permutation.
From AUXLib Require Import ListLib.
Import ListNotations.
Local Open Scope Z_scope.
Definition Modulus : Z := 99999997.
Definition IndexValues (order : list Z) (count : Z) : Prop :=
 forall position, 0 <= position < Zlength order -> 0 <= Znth position order 0 < count.
Definition HeightValues (heights : list Z) : Prop :=
 forall position, 0 <= position < Zlength heights -> 0 <= Znth position heights 0 <= 2147483647.
Definition IdentityPrefix (order : list Z) (limit : Z) : Prop :=
 forall position, 0 <= position < limit -> Znth position order 0 = position.
Definition IdentityOrder (count : Z) : list Z := map Z.of_nat (seq 0 (Z.to_nat count)).
Definition KeySequence (keys order : list Z) : list Z := map (fun index => Znth index keys 0) order.
Fixpoint InversionCount (values : list Z) : Z :=
 match values with
 | [] => 0
 | head :: tail => Z.of_nat (length (filter (fun value => Z.ltb value head) tail)) + InversionCount tail
 end.
Definition SliceInversions (keys order : list Z) (begin finish : Z) : Z :=
 InversionCount (KeySequence keys (sublist begin finish order)).
Definition SortedSlice (keys order : list Z) (begin finish : Z) : Prop :=
 forall earlier later, begin <= earlier < later -> later < finish ->
 Znth (Znth earlier order 0) keys 0 <= Znth (Znth later order 0) keys 0.
Definition SlicePermutation (original current : list Z) (begin finish : Z) : Prop :=
 Permutation (sublist begin finish original) (sublist begin finish current).
Definition OutsideUnchanged (original current : list Z) (begin finish : Z) : Prop :=
 forall position, 0 <= position < Zlength original ->
 (position < begin \/ finish <= position) -> Znth position current 0 = Znth position original 0.
Definition SortResult (keys original current : list Z) (begin finish : Z) : Prop :=
 SortedSlice keys current begin finish /\ SlicePermutation original current begin finish /\
 OutsideUnchanged original current begin finish.
Definition SortedHalves (keys original current : list Z) (begin middle finish : Z) : Prop :=
 SortedSlice keys current begin middle /\ SortedSlice keys current middle finish /\
 SlicePermutation original current begin middle /\ SlicePermutation original current middle finish /\
 OutsideUnchanged original current begin finish.
Definition CrossPrefix (keys order : list Z) (begin middle right : Z) : Z :=
 fold_right (fun left_index total => total +
  Z.of_nat (length (filter (fun right_index =>
   Z.ltb (Znth (Znth right_index order 0) keys 0) (Znth (Znth left_index order 0) keys 0))
   (map Z.of_nat (seq (Z.to_nat middle) (Z.to_nat (right-middle)))))))
  0 (map Z.of_nat (seq (Z.to_nat begin) (Z.to_nat (middle-begin)))).
Definition MergePrefix (keys order scratch : list Z) (begin middle finish left right output : Z) : Prop :=
 output = begin + (left-begin) + (right-middle) /\
 SortedSlice keys scratch begin output /\
 Permutation ((sublist begin left order) ++ (sublist middle right order)) (sublist begin output scratch) /\
 (forall position pending, begin <= position < output ->
  ((left <= pending < middle) \/ (right <= pending < finish)) ->
  Znth (Znth position scratch 0) keys 0 <= Znth (Znth pending order 0) keys 0).
Definition CopyPrefix (before scratch current : list Z) (begin output : Z) : Prop :=
 forall position, 0 <= position < Zlength before ->
 Znth position current 0 = if (Z.leb begin position && Z.ltb position output)%bool
 then Znth position scratch 0 else Znth position before 0.
Definition RankPairing (first second paired : list Z) : Prop :=
 Zlength paired = Zlength first /\
 Permutation paired (IdentityOrder (Zlength first)) /\
 (forall left right, 0 <= left < Zlength first -> 0 <= right < Zlength first ->
  (Znth left first 0 < Znth right first 0 <->
   Znth (Znth left paired 0) second 0 < Znth (Znth right paired 0) second 0)).
Definition RankPrefix (first_order second_order paired : list Z) (limit : Z) : Prop :=
 forall rank, 0 <= rank < limit ->
 Znth (Znth rank first_order 0) paired 0 = Znth rank second_order 0.
Definition SortedRanking (keys order : list Z) : Prop :=
 Permutation order (IdentityOrder (Zlength keys)) /\ SortedSlice keys order 0 (Zlength keys).
Fixpoint SquaredDistance (first second : list Z) : Z :=
 match first,second with
 | a::rest_a,b::rest_b => (a-b)*(a-b)+SquaredDistance rest_a rest_b
 | _,_ => 0
 end.
Definition AdjacentSwap (before after : list Z) : Prop :=
 exists prefix suffix left right,
 before = prefix ++ left :: right :: suffix /\ after = prefix ++ right :: left :: suffix.
Inductive SwapReach : nat -> list Z -> list Z -> list Z -> list Z -> Prop :=
| SwapReach_zero : forall first second, SwapReach O first second first second
| SwapReach_first : forall steps first second current_first current_second next_first,
 SwapReach steps first second current_first current_second -> AdjacentSwap current_first next_first ->
 SwapReach (S steps) first second next_first current_second
| SwapReach_second : forall steps first second current_first current_second next_second,
 SwapReach steps first second current_first current_second -> AdjacentSwap current_second next_second ->
 SwapReach (S steps) first second current_first next_second.
Definition MinimumDistance (first second arranged_first arranged_second : list Z) : Prop :=
 Permutation first arranged_first /\ Permutation second arranged_second /\
 (forall other_first other_second, Permutation first other_first -> Permutation second other_second ->
  SquaredDistance arranged_first arranged_second <= SquaredDistance other_first other_second).
Definition MinimumAdjacentSwaps (first second : list Z) (swaps : Z) : Prop :=
 (exists arranged_first arranged_second steps,
  swaps = Z.of_nat steps /\ SwapReach steps first second arranged_first arranged_second /\
  MinimumDistance first second arranged_first arranged_second) /\
 (forall arranged_first arranged_second steps,
  SwapReach steps first second arranged_first arranged_second ->
  MinimumDistance first second arranged_first arranged_second -> swaps <= Z.of_nat steps).
Definition MinimumMatchstickSwapsModulo (first second : list Z) (answer : Z) : Prop :=
 exists paired swaps, RankPairing first second paired /\ swaps = InversionCount paired /\
 MinimumAdjacentSwaps first second swaps /\ answer = swaps mod Modulus /\ 0 <= answer < Modulus.

Definition DistinctHeights (heights : list Z) : Prop := NoDup heights.
