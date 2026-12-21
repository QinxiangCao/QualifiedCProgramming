From Stdlib Require Import ZArith.
Local Open Scope Z_scope.
Definition Payable (first second price : Z) : Prop :=
 exists first_count second_count : Z,
  0 <= first_count /\ 0 <= second_count /\ price = first*first_count + second*second_count.
Definition ValidCoins (first second : Z) : Prop :=
 1 <= first <= 1000000000 /\ 1 <= second <= 1000000000 /\
 Z.gcd first second = 1 /\ exists price, 0 < price /\ ~ Payable first second price.
Definition LargestUnpayable (first second answer : Z) : Prop :=
 0 < answer /\ ~ Payable first second answer /\
 forall price, answer < price -> Payable first second price.
