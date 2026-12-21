From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2012.P1079 Require Import vigenere_cipher_c_program.
From SimpleC.EE.LLM_bench.NOIP.y2012.P1079 Require Import vigenere_cipher_c_program_spec.
Import vigenere_cipher_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2012.P1079.vigenere_cipher_lib.
Local Open Scope sac_scope.

(*----- Function vigenere_decrypt -----*)

Definition vigenere_decrypt_safety_wit_1 :=
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z)  (PreH1 : (1 <= key_len)) (PreH2 : (key_len <= 100)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Z) (ks)) = key_len)) (PreH6 : (((@Zlength Z) (cs)) = n)) (PreH7 : (Letters ks )) (PreH8 : (Letters cs )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "key_len" ) )) # Int  |-> key_len)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cipher" ) )) # Ptr  |-> cipher)
  **  ((( &( "plain" ) )) # Ptr  |-> plain)
  **  (IntArray.full key key_len ks )
  **  (IntArray.full cipher n cs )
  **  (IntArray.undef_full plain n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition vigenere_decrypt_safety_wit_2 :=
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z) (ps: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= key_len)) (PreH3 : (key_len <= 100)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Z) (ks)) = key_len)) (PreH9 : (((@Zlength Z) (cs)) = n)) (PreH10 : (((@Zlength Z) (ps)) = i)) (PreH11 : (0 <= (i % ( key_len ) ))) (PreH12 : ((i % ( key_len ) ) < key_len)) (PreH13 : (Letters ks )) (PreH14 : (Letters cs )) (PreH15 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  ((( &( "kc" ) )) # Int  |->_)
  **  ((( &( "key_len" ) )) # Int  |-> key_len)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cipher" ) )) # Ptr  |-> cipher)
  **  ((( &( "plain" ) )) # Ptr  |-> plain)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full key key_len ks )
  **  (IntArray.full cipher n cs )
  **  (IntArray.seg plain 0 i ps )
  **  (IntArray.undef_seg plain i n )
|--
  “ ((i <> (INT_MIN)) \/ (key_len <> (-1))) ”
  &&  “ (key_len <> 0) ”
.

Definition vigenere_decrypt_safety_wit_3 :=
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z) (ps: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= key_len)) (PreH3 : (key_len <= 100)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Z) (ks)) = key_len)) (PreH9 : (((@Zlength Z) (cs)) = n)) (PreH10 : (((@Zlength Z) (ps)) = i)) (PreH11 : (0 <= (i % ( key_len ) ))) (PreH12 : ((i % ( key_len ) ) < key_len)) (PreH13 : (Letters ks )) (PreH14 : (Letters cs )) (PreH15 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  ((( &( "shift" ) )) # Int  |->_)
  **  (IntArray.full key key_len ks )
  **  ((( &( "kc" ) )) # Int  |-> (Znth (i % ( key_len ) ) ks 0))
  **  ((( &( "key_len" ) )) # Int  |-> key_len)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cipher" ) )) # Ptr  |-> cipher)
  **  ((( &( "plain" ) )) # Ptr  |-> plain)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full cipher n cs )
  **  (IntArray.seg plain 0 i ps )
  **  (IntArray.undef_seg plain i n )
|--
  “ (97 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 97) ”
.

Definition vigenere_decrypt_safety_wit_4 :=
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth (i % ( key_len ) ) ks 0) >= 97)) (PreH2 : (i < n)) (PreH3 : (1 <= key_len)) (PreH4 : (key_len <= 100)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (ks)) = key_len)) (PreH10 : (((@Zlength Z) (cs)) = n)) (PreH11 : (((@Zlength Z) (ps)) = i)) (PreH12 : (0 <= (i % ( key_len ) ))) (PreH13 : ((i % ( key_len ) ) < key_len)) (PreH14 : (Letters ks )) (PreH15 : (Letters cs )) (PreH16 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  ((( &( "shift" ) )) # Int  |->_)
  **  (IntArray.full key key_len ks )
  **  ((( &( "kc" ) )) # Int  |-> (Znth (i % ( key_len ) ) ks 0))
  **  ((( &( "key_len" ) )) # Int  |-> key_len)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cipher" ) )) # Ptr  |-> cipher)
  **  ((( &( "plain" ) )) # Ptr  |-> plain)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full cipher n cs )
  **  (IntArray.seg plain 0 i ps )
  **  (IntArray.undef_seg plain i n )
|--
  “ (((Znth (i % ( key_len ) ) ks 0) - 97 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth (i % ( key_len ) ) ks 0) - 97 )) ”
.

Definition vigenere_decrypt_safety_wit_5 :=
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth (i % ( key_len ) ) ks 0) >= 97)) (PreH2 : (i < n)) (PreH3 : (1 <= key_len)) (PreH4 : (key_len <= 100)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (ks)) = key_len)) (PreH10 : (((@Zlength Z) (cs)) = n)) (PreH11 : (((@Zlength Z) (ps)) = i)) (PreH12 : (0 <= (i % ( key_len ) ))) (PreH13 : ((i % ( key_len ) ) < key_len)) (PreH14 : (Letters ks )) (PreH15 : (Letters cs )) (PreH16 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  ((( &( "shift" ) )) # Int  |->_)
  **  (IntArray.full key key_len ks )
  **  ((( &( "kc" ) )) # Int  |-> (Znth (i % ( key_len ) ) ks 0))
  **  ((( &( "key_len" ) )) # Int  |-> key_len)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cipher" ) )) # Ptr  |-> cipher)
  **  ((( &( "plain" ) )) # Ptr  |-> plain)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full cipher n cs )
  **  (IntArray.seg plain 0 i ps )
  **  (IntArray.undef_seg plain i n )
|--
  “ (97 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 97) ”
.

Definition vigenere_decrypt_safety_wit_6 :=
(
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth (i % ( key_len ) ) ks 0) < 97)) (PreH2 : (i < n)) (PreH3 : (1 <= key_len)) (PreH4 : (key_len <= 100)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (ks)) = key_len)) (PreH10 : (((@Zlength Z) (cs)) = n)) (PreH11 : (((@Zlength Z) (ps)) = i)) (PreH12 : (0 <= (i % ( key_len ) ))) (PreH13 : ((i % ( key_len ) ) < key_len)) (PreH14 : (Letters ks )) (PreH15 : (Letters cs )) (PreH16 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  ((( &( "shift" ) )) # Int  |->_)
  **  (IntArray.full key key_len ks )
  **  ((( &( "kc" ) )) # Int  |-> (Znth (i % ( key_len ) ) ks 0))
  **  ((( &( "key_len" ) )) # Int  |-> key_len)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cipher" ) )) # Ptr  |-> cipher)
  **  ((( &( "plain" ) )) # Ptr  |-> plain)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full cipher n cs )
  **  (IntArray.seg plain 0 i ps )
  **  (IntArray.undef_seg plain i n )
|--
  “ (((Znth (i % ( key_len ) ) ks 0) - 65 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth (i % ( key_len ) ) ks 0) - 65 )) ”
) \/
(
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth (i % ( key_len ) ) ks 0) < 97)) (PreH2 : (i < n)) (PreH3 : (1 <= key_len)) (PreH4 : (key_len <= 100)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (ks)) = key_len)) (PreH10 : (((@Zlength Z) (cs)) = n)) (PreH11 : (((@Zlength Z) (ps)) = i)) (PreH12 : (0 <= (i % ( key_len ) ))) (PreH13 : ((i % ( key_len ) ) < key_len)) (PreH14 : (Letters ks )) (PreH15 : (Letters cs )) (PreH16 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  ((( &( "shift" ) )) # Int  |->_)
  **  (IntArray.full key key_len ks )
  **  ((( &( "kc" ) )) # Int  |-> (Znth (i % ( key_len ) ) ks 0))
  **  ((( &( "key_len" ) )) # Int  |-> key_len)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cipher" ) )) # Ptr  |-> cipher)
  **  ((( &( "plain" ) )) # Ptr  |-> plain)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full cipher n cs )
  **  (IntArray.seg plain 0 i ps )
  **  (IntArray.undef_seg plain i n )
|--
  “ (((Znth (i % ( key_len ) ) ks 0) - 65 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth (i % ( key_len ) ) ks 0) - 65 )) ”
).

Definition vigenere_decrypt_safety_wit_6_split_goal_1 :=
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth (i % ( key_len ) ) ks 0) < 97)) (PreH2 : (i < n)) (PreH3 : (1 <= key_len)) (PreH4 : (key_len <= 100)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (ks)) = key_len)) (PreH10 : (((@Zlength Z) (cs)) = n)) (PreH11 : (((@Zlength Z) (ps)) = i)) (PreH12 : (0 <= (i % ( key_len ) ))) (PreH13 : ((i % ( key_len ) ) < key_len)) (PreH14 : (Letters ks )) (PreH15 : (Letters cs )) (PreH16 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  ((( &( "shift" ) )) # Int  |->_)
  **  (IntArray.full key key_len ks )
  **  ((( &( "kc" ) )) # Int  |-> (Znth (i % ( key_len ) ) ks 0))
  **  ((( &( "key_len" ) )) # Int  |-> key_len)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cipher" ) )) # Ptr  |-> cipher)
  **  ((( &( "plain" ) )) # Ptr  |-> plain)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full cipher n cs )
  **  (IntArray.seg plain 0 i ps )
  **  (IntArray.undef_seg plain i n )
|--
  “ (((Znth (i % ( key_len ) ) ks 0) - 65 ) <= INT_MAX) ”
.

Definition vigenere_decrypt_safety_wit_6_split_goal_2 :=
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth (i % ( key_len ) ) ks 0) < 97)) (PreH2 : (i < n)) (PreH3 : (1 <= key_len)) (PreH4 : (key_len <= 100)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (ks)) = key_len)) (PreH10 : (((@Zlength Z) (cs)) = n)) (PreH11 : (((@Zlength Z) (ps)) = i)) (PreH12 : (0 <= (i % ( key_len ) ))) (PreH13 : ((i % ( key_len ) ) < key_len)) (PreH14 : (Letters ks )) (PreH15 : (Letters cs )) (PreH16 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  ((( &( "shift" ) )) # Int  |->_)
  **  (IntArray.full key key_len ks )
  **  ((( &( "kc" ) )) # Int  |-> (Znth (i % ( key_len ) ) ks 0))
  **  ((( &( "key_len" ) )) # Int  |-> key_len)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cipher" ) )) # Ptr  |-> cipher)
  **  ((( &( "plain" ) )) # Ptr  |-> plain)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full cipher n cs )
  **  (IntArray.seg plain 0 i ps )
  **  (IntArray.undef_seg plain i n )
|--
  “ ((INT_MIN) <= ((Znth (i % ( key_len ) ) ks 0) - 65 )) ”
.

Definition vigenere_decrypt_safety_wit_7 :=
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth (i % ( key_len ) ) ks 0) < 97)) (PreH2 : (i < n)) (PreH3 : (1 <= key_len)) (PreH4 : (key_len <= 100)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (ks)) = key_len)) (PreH10 : (((@Zlength Z) (cs)) = n)) (PreH11 : (((@Zlength Z) (ps)) = i)) (PreH12 : (0 <= (i % ( key_len ) ))) (PreH13 : ((i % ( key_len ) ) < key_len)) (PreH14 : (Letters ks )) (PreH15 : (Letters cs )) (PreH16 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  ((( &( "shift" ) )) # Int  |->_)
  **  (IntArray.full key key_len ks )
  **  ((( &( "kc" ) )) # Int  |-> (Znth (i % ( key_len ) ) ks 0))
  **  ((( &( "key_len" ) )) # Int  |-> key_len)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cipher" ) )) # Ptr  |-> cipher)
  **  ((( &( "plain" ) )) # Ptr  |-> plain)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full cipher n cs )
  **  (IntArray.seg plain 0 i ps )
  **  (IntArray.undef_seg plain i n )
|--
  “ (65 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 65) ”
.

Definition vigenere_decrypt_safety_wit_8 :=
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth (i % ( key_len ) ) ks 0) >= 97)) (PreH2 : (i < n)) (PreH3 : (1 <= key_len)) (PreH4 : (key_len <= 100)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (ks)) = key_len)) (PreH10 : (((@Zlength Z) (cs)) = n)) (PreH11 : (((@Zlength Z) (ps)) = i)) (PreH12 : (0 <= (i % ( key_len ) ))) (PreH13 : ((i % ( key_len ) ) < key_len)) (PreH14 : (Letters ks )) (PreH15 : (Letters cs )) (PreH16 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  ((( &( "base" ) )) # Int  |->_)
  **  (IntArray.full cipher n cs )
  **  ((( &( "cc" ) )) # Int  |-> (Znth i cs 0))
  **  ((( &( "shift" ) )) # Int  |-> ((Znth (i % ( key_len ) ) ks 0) - 97 ))
  **  (IntArray.full key key_len ks )
  **  ((( &( "kc" ) )) # Int  |-> (Znth (i % ( key_len ) ) ks 0))
  **  ((( &( "key_len" ) )) # Int  |-> key_len)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cipher" ) )) # Ptr  |-> cipher)
  **  ((( &( "plain" ) )) # Ptr  |-> plain)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg plain 0 i ps )
  **  (IntArray.undef_seg plain i n )
|--
  “ (97 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 97) ”
.

Definition vigenere_decrypt_safety_wit_9 :=
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth (i % ( key_len ) ) ks 0) < 97)) (PreH2 : (i < n)) (PreH3 : (1 <= key_len)) (PreH4 : (key_len <= 100)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (ks)) = key_len)) (PreH10 : (((@Zlength Z) (cs)) = n)) (PreH11 : (((@Zlength Z) (ps)) = i)) (PreH12 : (0 <= (i % ( key_len ) ))) (PreH13 : ((i % ( key_len ) ) < key_len)) (PreH14 : (Letters ks )) (PreH15 : (Letters cs )) (PreH16 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  ((( &( "base" ) )) # Int  |->_)
  **  (IntArray.full cipher n cs )
  **  ((( &( "cc" ) )) # Int  |-> (Znth i cs 0))
  **  ((( &( "shift" ) )) # Int  |-> ((Znth (i % ( key_len ) ) ks 0) - 65 ))
  **  (IntArray.full key key_len ks )
  **  ((( &( "kc" ) )) # Int  |-> (Znth (i % ( key_len ) ) ks 0))
  **  ((( &( "key_len" ) )) # Int  |-> key_len)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cipher" ) )) # Ptr  |-> cipher)
  **  ((( &( "plain" ) )) # Ptr  |-> plain)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg plain 0 i ps )
  **  (IntArray.undef_seg plain i n )
|--
  “ (97 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 97) ”
.

Definition vigenere_decrypt_safety_wit_10 :=
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) >= 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) >= 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  ((( &( "base" ) )) # Int  |->_)
  **  (IntArray.full cipher n cs )
  **  ((( &( "cc" ) )) # Int  |-> (Znth i cs 0))
  **  ((( &( "shift" ) )) # Int  |-> ((Znth (i % ( key_len ) ) ks 0) - 97 ))
  **  (IntArray.full key key_len ks )
  **  ((( &( "kc" ) )) # Int  |-> (Znth (i % ( key_len ) ) ks 0))
  **  ((( &( "key_len" ) )) # Int  |-> key_len)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cipher" ) )) # Ptr  |-> cipher)
  **  ((( &( "plain" ) )) # Ptr  |-> plain)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg plain 0 i ps )
  **  (IntArray.undef_seg plain i n )
|--
  “ (97 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 97) ”
.

Definition vigenere_decrypt_safety_wit_11 :=
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) >= 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) < 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  ((( &( "base" ) )) # Int  |->_)
  **  (IntArray.full cipher n cs )
  **  ((( &( "cc" ) )) # Int  |-> (Znth i cs 0))
  **  ((( &( "shift" ) )) # Int  |-> ((Znth (i % ( key_len ) ) ks 0) - 65 ))
  **  (IntArray.full key key_len ks )
  **  ((( &( "kc" ) )) # Int  |-> (Znth (i % ( key_len ) ) ks 0))
  **  ((( &( "key_len" ) )) # Int  |-> key_len)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cipher" ) )) # Ptr  |-> cipher)
  **  ((( &( "plain" ) )) # Ptr  |-> plain)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg plain 0 i ps )
  **  (IntArray.undef_seg plain i n )
|--
  “ (97 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 97) ”
.

Definition vigenere_decrypt_safety_wit_12 :=
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) < 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) >= 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  ((( &( "base" ) )) # Int  |->_)
  **  (IntArray.full cipher n cs )
  **  ((( &( "cc" ) )) # Int  |-> (Znth i cs 0))
  **  ((( &( "shift" ) )) # Int  |-> ((Znth (i % ( key_len ) ) ks 0) - 97 ))
  **  (IntArray.full key key_len ks )
  **  ((( &( "kc" ) )) # Int  |-> (Znth (i % ( key_len ) ) ks 0))
  **  ((( &( "key_len" ) )) # Int  |-> key_len)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cipher" ) )) # Ptr  |-> cipher)
  **  ((( &( "plain" ) )) # Ptr  |-> plain)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg plain 0 i ps )
  **  (IntArray.undef_seg plain i n )
|--
  “ (65 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 65) ”
.

Definition vigenere_decrypt_safety_wit_13 :=
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) < 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) < 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  ((( &( "base" ) )) # Int  |->_)
  **  (IntArray.full cipher n cs )
  **  ((( &( "cc" ) )) # Int  |-> (Znth i cs 0))
  **  ((( &( "shift" ) )) # Int  |-> ((Znth (i % ( key_len ) ) ks 0) - 65 ))
  **  (IntArray.full key key_len ks )
  **  ((( &( "kc" ) )) # Int  |-> (Znth (i % ( key_len ) ) ks 0))
  **  ((( &( "key_len" ) )) # Int  |-> key_len)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cipher" ) )) # Ptr  |-> cipher)
  **  ((( &( "plain" ) )) # Ptr  |-> plain)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg plain 0 i ps )
  **  (IntArray.undef_seg plain i n )
|--
  “ (65 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 65) ”
.

Definition vigenere_decrypt_safety_wit_14 :=
(
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) >= 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) >= 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  ((( &( "base" ) )) # Int  |-> 97)
  **  (IntArray.full cipher n cs )
  **  ((( &( "cc" ) )) # Int  |-> (Znth i cs 0))
  **  ((( &( "shift" ) )) # Int  |-> ((Znth (i % ( key_len ) ) ks 0) - 97 ))
  **  (IntArray.full key key_len ks )
  **  ((( &( "kc" ) )) # Int  |-> (Znth (i % ( key_len ) ) ks 0))
  **  ((( &( "key_len" ) )) # Int  |-> key_len)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cipher" ) )) # Ptr  |-> cipher)
  **  ((( &( "plain" ) )) # Ptr  |-> plain)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg plain 0 i ps )
  **  (IntArray.undef_seg plain i n )
|--
  “ (((((((Znth i cs 0) - 97 ) - ((Znth (i % ( key_len ) ) ks 0) - 97 ) ) + 26 ) % ( 26 ) ) + 97 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((((((Znth i cs 0) - 97 ) - ((Znth (i % ( key_len ) ) ks 0) - 97 ) ) + 26 ) % ( 26 ) ) + 97 )) ”
) \/
(
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) >= 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) >= 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  ((( &( "base" ) )) # Int  |-> 97)
  **  (IntArray.full cipher n cs )
  **  ((( &( "cc" ) )) # Int  |-> (Znth i cs 0))
  **  ((( &( "shift" ) )) # Int  |-> ((Znth (i % ( key_len ) ) ks 0) - 97 ))
  **  (IntArray.full key key_len ks )
  **  ((( &( "kc" ) )) # Int  |-> (Znth (i % ( key_len ) ) ks 0))
  **  ((( &( "key_len" ) )) # Int  |-> key_len)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cipher" ) )) # Ptr  |-> cipher)
  **  ((( &( "plain" ) )) # Ptr  |-> plain)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg plain 0 i ps )
  **  (IntArray.undef_seg plain i n )
|--
  “ (((((((Znth i cs 0) - 97 ) - ((Znth (i % ( key_len ) ) ks 0) - 97 ) ) + 26 ) % ( 26 ) ) + 97 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((((((Znth i cs 0) - 97 ) - ((Znth (i % ( key_len ) ) ks 0) - 97 ) ) + 26 ) % ( 26 ) ) + 97 )) ”
).

Definition vigenere_decrypt_safety_wit_14_split_goal_1 :=
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) >= 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) >= 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  ((( &( "base" ) )) # Int  |-> 97)
  **  (IntArray.full cipher n cs )
  **  ((( &( "cc" ) )) # Int  |-> (Znth i cs 0))
  **  ((( &( "shift" ) )) # Int  |-> ((Znth (i % ( key_len ) ) ks 0) - 97 ))
  **  (IntArray.full key key_len ks )
  **  ((( &( "kc" ) )) # Int  |-> (Znth (i % ( key_len ) ) ks 0))
  **  ((( &( "key_len" ) )) # Int  |-> key_len)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cipher" ) )) # Ptr  |-> cipher)
  **  ((( &( "plain" ) )) # Ptr  |-> plain)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg plain 0 i ps )
  **  (IntArray.undef_seg plain i n )
|--
  “ (((((((Znth i cs 0) - 97 ) - ((Znth (i % ( key_len ) ) ks 0) - 97 ) ) + 26 ) % ( 26 ) ) + 97 ) <= INT_MAX) ”
.

Definition vigenere_decrypt_safety_wit_14_split_goal_2 :=
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) >= 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) >= 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  ((( &( "base" ) )) # Int  |-> 97)
  **  (IntArray.full cipher n cs )
  **  ((( &( "cc" ) )) # Int  |-> (Znth i cs 0))
  **  ((( &( "shift" ) )) # Int  |-> ((Znth (i % ( key_len ) ) ks 0) - 97 ))
  **  (IntArray.full key key_len ks )
  **  ((( &( "kc" ) )) # Int  |-> (Znth (i % ( key_len ) ) ks 0))
  **  ((( &( "key_len" ) )) # Int  |-> key_len)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cipher" ) )) # Ptr  |-> cipher)
  **  ((( &( "plain" ) )) # Ptr  |-> plain)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg plain 0 i ps )
  **  (IntArray.undef_seg plain i n )
|--
  “ ((INT_MIN) <= ((((((Znth i cs 0) - 97 ) - ((Znth (i % ( key_len ) ) ks 0) - 97 ) ) + 26 ) % ( 26 ) ) + 97 )) ”
.

Definition vigenere_decrypt_safety_wit_15 :=
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) >= 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) >= 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  ((( &( "base" ) )) # Int  |-> 97)
  **  (IntArray.full cipher n cs )
  **  ((( &( "cc" ) )) # Int  |-> (Znth i cs 0))
  **  ((( &( "shift" ) )) # Int  |-> ((Znth (i % ( key_len ) ) ks 0) - 97 ))
  **  (IntArray.full key key_len ks )
  **  ((( &( "kc" ) )) # Int  |-> (Znth (i % ( key_len ) ) ks 0))
  **  ((( &( "key_len" ) )) # Int  |-> key_len)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cipher" ) )) # Ptr  |-> cipher)
  **  ((( &( "plain" ) )) # Ptr  |-> plain)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg plain 0 i ps )
  **  (IntArray.undef_seg plain i n )
|--
  “ ((((((Znth i cs 0) - 97 ) - ((Znth (i % ( key_len ) ) ks 0) - 97 ) ) + 26 ) <> (INT_MIN)) \/ (26 <> (-1))) ”
  &&  “ (26 <> 0) ”
.

Definition vigenere_decrypt_safety_wit_16 :=
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) >= 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) >= 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  ((( &( "base" ) )) # Int  |-> 97)
  **  (IntArray.full cipher n cs )
  **  ((( &( "cc" ) )) # Int  |-> (Znth i cs 0))
  **  ((( &( "shift" ) )) # Int  |-> ((Znth (i % ( key_len ) ) ks 0) - 97 ))
  **  (IntArray.full key key_len ks )
  **  ((( &( "kc" ) )) # Int  |-> (Znth (i % ( key_len ) ) ks 0))
  **  ((( &( "key_len" ) )) # Int  |-> key_len)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cipher" ) )) # Ptr  |-> cipher)
  **  ((( &( "plain" ) )) # Ptr  |-> plain)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg plain 0 i ps )
  **  (IntArray.undef_seg plain i n )
|--
  “ (((((Znth i cs 0) - 97 ) - ((Znth (i % ( key_len ) ) ks 0) - 97 ) ) + 26 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((((Znth i cs 0) - 97 ) - ((Znth (i % ( key_len ) ) ks 0) - 97 ) ) + 26 )) ”
.

Definition vigenere_decrypt_safety_wit_17 :=
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) >= 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) >= 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  ((( &( "base" ) )) # Int  |-> 97)
  **  (IntArray.full cipher n cs )
  **  ((( &( "cc" ) )) # Int  |-> (Znth i cs 0))
  **  ((( &( "shift" ) )) # Int  |-> ((Znth (i % ( key_len ) ) ks 0) - 97 ))
  **  (IntArray.full key key_len ks )
  **  ((( &( "kc" ) )) # Int  |-> (Znth (i % ( key_len ) ) ks 0))
  **  ((( &( "key_len" ) )) # Int  |-> key_len)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cipher" ) )) # Ptr  |-> cipher)
  **  ((( &( "plain" ) )) # Ptr  |-> plain)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg plain 0 i ps )
  **  (IntArray.undef_seg plain i n )
|--
  “ ((((Znth i cs 0) - 97 ) - ((Znth (i % ( key_len ) ) ks 0) - 97 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((Znth i cs 0) - 97 ) - ((Znth (i % ( key_len ) ) ks 0) - 97 ) )) ”
.

Definition vigenere_decrypt_safety_wit_18 :=
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) >= 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) >= 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  ((( &( "base" ) )) # Int  |-> 97)
  **  (IntArray.full cipher n cs )
  **  ((( &( "cc" ) )) # Int  |-> (Znth i cs 0))
  **  ((( &( "shift" ) )) # Int  |-> ((Znth (i % ( key_len ) ) ks 0) - 97 ))
  **  (IntArray.full key key_len ks )
  **  ((( &( "kc" ) )) # Int  |-> (Znth (i % ( key_len ) ) ks 0))
  **  ((( &( "key_len" ) )) # Int  |-> key_len)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cipher" ) )) # Ptr  |-> cipher)
  **  ((( &( "plain" ) )) # Ptr  |-> plain)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg plain 0 i ps )
  **  (IntArray.undef_seg plain i n )
|--
  “ (((Znth i cs 0) - 97 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth i cs 0) - 97 )) ”
.

Definition vigenere_decrypt_safety_wit_19 :=
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) >= 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) >= 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  ((( &( "base" ) )) # Int  |-> 97)
  **  (IntArray.full cipher n cs )
  **  ((( &( "cc" ) )) # Int  |-> (Znth i cs 0))
  **  ((( &( "shift" ) )) # Int  |-> ((Znth (i % ( key_len ) ) ks 0) - 97 ))
  **  (IntArray.full key key_len ks )
  **  ((( &( "kc" ) )) # Int  |-> (Znth (i % ( key_len ) ) ks 0))
  **  ((( &( "key_len" ) )) # Int  |-> key_len)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cipher" ) )) # Ptr  |-> cipher)
  **  ((( &( "plain" ) )) # Ptr  |-> plain)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg plain 0 i ps )
  **  (IntArray.undef_seg plain i n )
|--
  “ (26 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 26) ”
.

Definition vigenere_decrypt_safety_wit_20 :=
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) >= 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) >= 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  ((( &( "base" ) )) # Int  |-> 97)
  **  (IntArray.full cipher n cs )
  **  ((( &( "cc" ) )) # Int  |-> (Znth i cs 0))
  **  ((( &( "shift" ) )) # Int  |-> ((Znth (i % ( key_len ) ) ks 0) - 97 ))
  **  (IntArray.full key key_len ks )
  **  ((( &( "kc" ) )) # Int  |-> (Znth (i % ( key_len ) ) ks 0))
  **  ((( &( "key_len" ) )) # Int  |-> key_len)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cipher" ) )) # Ptr  |-> cipher)
  **  ((( &( "plain" ) )) # Ptr  |-> plain)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg plain 0 i ps )
  **  (IntArray.undef_seg plain i n )
|--
  “ (26 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 26) ”
.

Definition vigenere_decrypt_safety_wit_21 :=
(
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) >= 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) < 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  ((( &( "base" ) )) # Int  |-> 97)
  **  (IntArray.full cipher n cs )
  **  ((( &( "cc" ) )) # Int  |-> (Znth i cs 0))
  **  ((( &( "shift" ) )) # Int  |-> ((Znth (i % ( key_len ) ) ks 0) - 65 ))
  **  (IntArray.full key key_len ks )
  **  ((( &( "kc" ) )) # Int  |-> (Znth (i % ( key_len ) ) ks 0))
  **  ((( &( "key_len" ) )) # Int  |-> key_len)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cipher" ) )) # Ptr  |-> cipher)
  **  ((( &( "plain" ) )) # Ptr  |-> plain)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg plain 0 i ps )
  **  (IntArray.undef_seg plain i n )
|--
  “ (((((((Znth i cs 0) - 97 ) - ((Znth (i % ( key_len ) ) ks 0) - 65 ) ) + 26 ) % ( 26 ) ) + 97 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((((((Znth i cs 0) - 97 ) - ((Znth (i % ( key_len ) ) ks 0) - 65 ) ) + 26 ) % ( 26 ) ) + 97 )) ”
) \/
(
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) >= 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) < 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  ((( &( "base" ) )) # Int  |-> 97)
  **  (IntArray.full cipher n cs )
  **  ((( &( "cc" ) )) # Int  |-> (Znth i cs 0))
  **  ((( &( "shift" ) )) # Int  |-> ((Znth (i % ( key_len ) ) ks 0) - 65 ))
  **  (IntArray.full key key_len ks )
  **  ((( &( "kc" ) )) # Int  |-> (Znth (i % ( key_len ) ) ks 0))
  **  ((( &( "key_len" ) )) # Int  |-> key_len)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cipher" ) )) # Ptr  |-> cipher)
  **  ((( &( "plain" ) )) # Ptr  |-> plain)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg plain 0 i ps )
  **  (IntArray.undef_seg plain i n )
|--
  “ (((((((Znth i cs 0) - 97 ) - ((Znth (i % ( key_len ) ) ks 0) - 65 ) ) + 26 ) % ( 26 ) ) + 97 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((((((Znth i cs 0) - 97 ) - ((Znth (i % ( key_len ) ) ks 0) - 65 ) ) + 26 ) % ( 26 ) ) + 97 )) ”
).

Definition vigenere_decrypt_safety_wit_21_split_goal_1 :=
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) >= 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) < 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  ((( &( "base" ) )) # Int  |-> 97)
  **  (IntArray.full cipher n cs )
  **  ((( &( "cc" ) )) # Int  |-> (Znth i cs 0))
  **  ((( &( "shift" ) )) # Int  |-> ((Znth (i % ( key_len ) ) ks 0) - 65 ))
  **  (IntArray.full key key_len ks )
  **  ((( &( "kc" ) )) # Int  |-> (Znth (i % ( key_len ) ) ks 0))
  **  ((( &( "key_len" ) )) # Int  |-> key_len)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cipher" ) )) # Ptr  |-> cipher)
  **  ((( &( "plain" ) )) # Ptr  |-> plain)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg plain 0 i ps )
  **  (IntArray.undef_seg plain i n )
|--
  “ (((((((Znth i cs 0) - 97 ) - ((Znth (i % ( key_len ) ) ks 0) - 65 ) ) + 26 ) % ( 26 ) ) + 97 ) <= INT_MAX) ”
.

Definition vigenere_decrypt_safety_wit_21_split_goal_2 :=
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) >= 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) < 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  ((( &( "base" ) )) # Int  |-> 97)
  **  (IntArray.full cipher n cs )
  **  ((( &( "cc" ) )) # Int  |-> (Znth i cs 0))
  **  ((( &( "shift" ) )) # Int  |-> ((Znth (i % ( key_len ) ) ks 0) - 65 ))
  **  (IntArray.full key key_len ks )
  **  ((( &( "kc" ) )) # Int  |-> (Znth (i % ( key_len ) ) ks 0))
  **  ((( &( "key_len" ) )) # Int  |-> key_len)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cipher" ) )) # Ptr  |-> cipher)
  **  ((( &( "plain" ) )) # Ptr  |-> plain)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg plain 0 i ps )
  **  (IntArray.undef_seg plain i n )
|--
  “ ((INT_MIN) <= ((((((Znth i cs 0) - 97 ) - ((Znth (i % ( key_len ) ) ks 0) - 65 ) ) + 26 ) % ( 26 ) ) + 97 )) ”
.

Definition vigenere_decrypt_safety_wit_22 :=
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) >= 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) < 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  ((( &( "base" ) )) # Int  |-> 97)
  **  (IntArray.full cipher n cs )
  **  ((( &( "cc" ) )) # Int  |-> (Znth i cs 0))
  **  ((( &( "shift" ) )) # Int  |-> ((Znth (i % ( key_len ) ) ks 0) - 65 ))
  **  (IntArray.full key key_len ks )
  **  ((( &( "kc" ) )) # Int  |-> (Znth (i % ( key_len ) ) ks 0))
  **  ((( &( "key_len" ) )) # Int  |-> key_len)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cipher" ) )) # Ptr  |-> cipher)
  **  ((( &( "plain" ) )) # Ptr  |-> plain)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg plain 0 i ps )
  **  (IntArray.undef_seg plain i n )
|--
  “ ((((((Znth i cs 0) - 97 ) - ((Znth (i % ( key_len ) ) ks 0) - 65 ) ) + 26 ) <> (INT_MIN)) \/ (26 <> (-1))) ”
  &&  “ (26 <> 0) ”
.

Definition vigenere_decrypt_safety_wit_23 :=
(
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) >= 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) < 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  ((( &( "base" ) )) # Int  |-> 97)
  **  (IntArray.full cipher n cs )
  **  ((( &( "cc" ) )) # Int  |-> (Znth i cs 0))
  **  ((( &( "shift" ) )) # Int  |-> ((Znth (i % ( key_len ) ) ks 0) - 65 ))
  **  (IntArray.full key key_len ks )
  **  ((( &( "kc" ) )) # Int  |-> (Znth (i % ( key_len ) ) ks 0))
  **  ((( &( "key_len" ) )) # Int  |-> key_len)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cipher" ) )) # Ptr  |-> cipher)
  **  ((( &( "plain" ) )) # Ptr  |-> plain)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg plain 0 i ps )
  **  (IntArray.undef_seg plain i n )
|--
  “ (((((Znth i cs 0) - 97 ) - ((Znth (i % ( key_len ) ) ks 0) - 65 ) ) + 26 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((((Znth i cs 0) - 97 ) - ((Znth (i % ( key_len ) ) ks 0) - 65 ) ) + 26 )) ”
) \/
(
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) >= 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) < 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  ((( &( "base" ) )) # Int  |-> 97)
  **  (IntArray.full cipher n cs )
  **  ((( &( "cc" ) )) # Int  |-> (Znth i cs 0))
  **  ((( &( "shift" ) )) # Int  |-> ((Znth (i % ( key_len ) ) ks 0) - 65 ))
  **  (IntArray.full key key_len ks )
  **  ((( &( "kc" ) )) # Int  |-> (Znth (i % ( key_len ) ) ks 0))
  **  ((( &( "key_len" ) )) # Int  |-> key_len)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cipher" ) )) # Ptr  |-> cipher)
  **  ((( &( "plain" ) )) # Ptr  |-> plain)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg plain 0 i ps )
  **  (IntArray.undef_seg plain i n )
|--
  “ (((((Znth i cs 0) - 97 ) - ((Znth (i % ( key_len ) ) ks 0) - 65 ) ) + 26 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((((Znth i cs 0) - 97 ) - ((Znth (i % ( key_len ) ) ks 0) - 65 ) ) + 26 )) ”
).

Definition vigenere_decrypt_safety_wit_23_split_goal_1 :=
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) >= 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) < 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  ((( &( "base" ) )) # Int  |-> 97)
  **  (IntArray.full cipher n cs )
  **  ((( &( "cc" ) )) # Int  |-> (Znth i cs 0))
  **  ((( &( "shift" ) )) # Int  |-> ((Znth (i % ( key_len ) ) ks 0) - 65 ))
  **  (IntArray.full key key_len ks )
  **  ((( &( "kc" ) )) # Int  |-> (Znth (i % ( key_len ) ) ks 0))
  **  ((( &( "key_len" ) )) # Int  |-> key_len)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cipher" ) )) # Ptr  |-> cipher)
  **  ((( &( "plain" ) )) # Ptr  |-> plain)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg plain 0 i ps )
  **  (IntArray.undef_seg plain i n )
|--
  “ (((((Znth i cs 0) - 97 ) - ((Znth (i % ( key_len ) ) ks 0) - 65 ) ) + 26 ) <= INT_MAX) ”
.

Definition vigenere_decrypt_safety_wit_23_split_goal_2 :=
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) >= 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) < 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  ((( &( "base" ) )) # Int  |-> 97)
  **  (IntArray.full cipher n cs )
  **  ((( &( "cc" ) )) # Int  |-> (Znth i cs 0))
  **  ((( &( "shift" ) )) # Int  |-> ((Znth (i % ( key_len ) ) ks 0) - 65 ))
  **  (IntArray.full key key_len ks )
  **  ((( &( "kc" ) )) # Int  |-> (Znth (i % ( key_len ) ) ks 0))
  **  ((( &( "key_len" ) )) # Int  |-> key_len)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cipher" ) )) # Ptr  |-> cipher)
  **  ((( &( "plain" ) )) # Ptr  |-> plain)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg plain 0 i ps )
  **  (IntArray.undef_seg plain i n )
|--
  “ ((INT_MIN) <= ((((Znth i cs 0) - 97 ) - ((Znth (i % ( key_len ) ) ks 0) - 65 ) ) + 26 )) ”
.

Definition vigenere_decrypt_safety_wit_24 :=
(
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) >= 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) < 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  ((( &( "base" ) )) # Int  |-> 97)
  **  (IntArray.full cipher n cs )
  **  ((( &( "cc" ) )) # Int  |-> (Znth i cs 0))
  **  ((( &( "shift" ) )) # Int  |-> ((Znth (i % ( key_len ) ) ks 0) - 65 ))
  **  (IntArray.full key key_len ks )
  **  ((( &( "kc" ) )) # Int  |-> (Znth (i % ( key_len ) ) ks 0))
  **  ((( &( "key_len" ) )) # Int  |-> key_len)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cipher" ) )) # Ptr  |-> cipher)
  **  ((( &( "plain" ) )) # Ptr  |-> plain)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg plain 0 i ps )
  **  (IntArray.undef_seg plain i n )
|--
  “ ((((Znth i cs 0) - 97 ) - ((Znth (i % ( key_len ) ) ks 0) - 65 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((Znth i cs 0) - 97 ) - ((Znth (i % ( key_len ) ) ks 0) - 65 ) )) ”
) \/
(
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) >= 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) < 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  ((( &( "base" ) )) # Int  |-> 97)
  **  (IntArray.full cipher n cs )
  **  ((( &( "cc" ) )) # Int  |-> (Znth i cs 0))
  **  ((( &( "shift" ) )) # Int  |-> ((Znth (i % ( key_len ) ) ks 0) - 65 ))
  **  (IntArray.full key key_len ks )
  **  ((( &( "kc" ) )) # Int  |-> (Znth (i % ( key_len ) ) ks 0))
  **  ((( &( "key_len" ) )) # Int  |-> key_len)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cipher" ) )) # Ptr  |-> cipher)
  **  ((( &( "plain" ) )) # Ptr  |-> plain)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg plain 0 i ps )
  **  (IntArray.undef_seg plain i n )
|--
  “ ((((Znth i cs 0) - 97 ) - ((Znth (i % ( key_len ) ) ks 0) - 65 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((Znth i cs 0) - 97 ) - ((Znth (i % ( key_len ) ) ks 0) - 65 ) )) ”
).

Definition vigenere_decrypt_safety_wit_24_split_goal_1 :=
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) >= 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) < 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  ((( &( "base" ) )) # Int  |-> 97)
  **  (IntArray.full cipher n cs )
  **  ((( &( "cc" ) )) # Int  |-> (Znth i cs 0))
  **  ((( &( "shift" ) )) # Int  |-> ((Znth (i % ( key_len ) ) ks 0) - 65 ))
  **  (IntArray.full key key_len ks )
  **  ((( &( "kc" ) )) # Int  |-> (Znth (i % ( key_len ) ) ks 0))
  **  ((( &( "key_len" ) )) # Int  |-> key_len)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cipher" ) )) # Ptr  |-> cipher)
  **  ((( &( "plain" ) )) # Ptr  |-> plain)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg plain 0 i ps )
  **  (IntArray.undef_seg plain i n )
|--
  “ ((((Znth i cs 0) - 97 ) - ((Znth (i % ( key_len ) ) ks 0) - 65 ) ) <= INT_MAX) ”
.

Definition vigenere_decrypt_safety_wit_24_split_goal_2 :=
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) >= 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) < 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  ((( &( "base" ) )) # Int  |-> 97)
  **  (IntArray.full cipher n cs )
  **  ((( &( "cc" ) )) # Int  |-> (Znth i cs 0))
  **  ((( &( "shift" ) )) # Int  |-> ((Znth (i % ( key_len ) ) ks 0) - 65 ))
  **  (IntArray.full key key_len ks )
  **  ((( &( "kc" ) )) # Int  |-> (Znth (i % ( key_len ) ) ks 0))
  **  ((( &( "key_len" ) )) # Int  |-> key_len)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cipher" ) )) # Ptr  |-> cipher)
  **  ((( &( "plain" ) )) # Ptr  |-> plain)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg plain 0 i ps )
  **  (IntArray.undef_seg plain i n )
|--
  “ ((INT_MIN) <= (((Znth i cs 0) - 97 ) - ((Znth (i % ( key_len ) ) ks 0) - 65 ) )) ”
.

Definition vigenere_decrypt_safety_wit_25 :=
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) >= 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) < 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  ((( &( "base" ) )) # Int  |-> 97)
  **  (IntArray.full cipher n cs )
  **  ((( &( "cc" ) )) # Int  |-> (Znth i cs 0))
  **  ((( &( "shift" ) )) # Int  |-> ((Znth (i % ( key_len ) ) ks 0) - 65 ))
  **  (IntArray.full key key_len ks )
  **  ((( &( "kc" ) )) # Int  |-> (Znth (i % ( key_len ) ) ks 0))
  **  ((( &( "key_len" ) )) # Int  |-> key_len)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cipher" ) )) # Ptr  |-> cipher)
  **  ((( &( "plain" ) )) # Ptr  |-> plain)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg plain 0 i ps )
  **  (IntArray.undef_seg plain i n )
|--
  “ (((Znth i cs 0) - 97 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth i cs 0) - 97 )) ”
.

Definition vigenere_decrypt_safety_wit_26 :=
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) >= 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) < 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  ((( &( "base" ) )) # Int  |-> 97)
  **  (IntArray.full cipher n cs )
  **  ((( &( "cc" ) )) # Int  |-> (Znth i cs 0))
  **  ((( &( "shift" ) )) # Int  |-> ((Znth (i % ( key_len ) ) ks 0) - 65 ))
  **  (IntArray.full key key_len ks )
  **  ((( &( "kc" ) )) # Int  |-> (Znth (i % ( key_len ) ) ks 0))
  **  ((( &( "key_len" ) )) # Int  |-> key_len)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cipher" ) )) # Ptr  |-> cipher)
  **  ((( &( "plain" ) )) # Ptr  |-> plain)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg plain 0 i ps )
  **  (IntArray.undef_seg plain i n )
|--
  “ (26 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 26) ”
.

Definition vigenere_decrypt_safety_wit_27 :=
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) >= 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) < 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  ((( &( "base" ) )) # Int  |-> 97)
  **  (IntArray.full cipher n cs )
  **  ((( &( "cc" ) )) # Int  |-> (Znth i cs 0))
  **  ((( &( "shift" ) )) # Int  |-> ((Znth (i % ( key_len ) ) ks 0) - 65 ))
  **  (IntArray.full key key_len ks )
  **  ((( &( "kc" ) )) # Int  |-> (Znth (i % ( key_len ) ) ks 0))
  **  ((( &( "key_len" ) )) # Int  |-> key_len)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cipher" ) )) # Ptr  |-> cipher)
  **  ((( &( "plain" ) )) # Ptr  |-> plain)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg plain 0 i ps )
  **  (IntArray.undef_seg plain i n )
|--
  “ (26 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 26) ”
.

Definition vigenere_decrypt_safety_wit_28 :=
(
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) < 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) >= 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  ((( &( "base" ) )) # Int  |-> 65)
  **  (IntArray.full cipher n cs )
  **  ((( &( "cc" ) )) # Int  |-> (Znth i cs 0))
  **  ((( &( "shift" ) )) # Int  |-> ((Znth (i % ( key_len ) ) ks 0) - 97 ))
  **  (IntArray.full key key_len ks )
  **  ((( &( "kc" ) )) # Int  |-> (Znth (i % ( key_len ) ) ks 0))
  **  ((( &( "key_len" ) )) # Int  |-> key_len)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cipher" ) )) # Ptr  |-> cipher)
  **  ((( &( "plain" ) )) # Ptr  |-> plain)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg plain 0 i ps )
  **  (IntArray.undef_seg plain i n )
|--
  “ (((((((Znth i cs 0) - 65 ) - ((Znth (i % ( key_len ) ) ks 0) - 97 ) ) + 26 ) % ( 26 ) ) + 65 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((((((Znth i cs 0) - 65 ) - ((Znth (i % ( key_len ) ) ks 0) - 97 ) ) + 26 ) % ( 26 ) ) + 65 )) ”
) \/
(
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) < 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) >= 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  ((( &( "base" ) )) # Int  |-> 65)
  **  (IntArray.full cipher n cs )
  **  ((( &( "cc" ) )) # Int  |-> (Znth i cs 0))
  **  ((( &( "shift" ) )) # Int  |-> ((Znth (i % ( key_len ) ) ks 0) - 97 ))
  **  (IntArray.full key key_len ks )
  **  ((( &( "kc" ) )) # Int  |-> (Znth (i % ( key_len ) ) ks 0))
  **  ((( &( "key_len" ) )) # Int  |-> key_len)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cipher" ) )) # Ptr  |-> cipher)
  **  ((( &( "plain" ) )) # Ptr  |-> plain)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg plain 0 i ps )
  **  (IntArray.undef_seg plain i n )
|--
  “ (((((((Znth i cs 0) - 65 ) - ((Znth (i % ( key_len ) ) ks 0) - 97 ) ) + 26 ) % ( 26 ) ) + 65 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((((((Znth i cs 0) - 65 ) - ((Znth (i % ( key_len ) ) ks 0) - 97 ) ) + 26 ) % ( 26 ) ) + 65 )) ”
).

Definition vigenere_decrypt_safety_wit_28_split_goal_1 :=
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) < 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) >= 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  ((( &( "base" ) )) # Int  |-> 65)
  **  (IntArray.full cipher n cs )
  **  ((( &( "cc" ) )) # Int  |-> (Znth i cs 0))
  **  ((( &( "shift" ) )) # Int  |-> ((Znth (i % ( key_len ) ) ks 0) - 97 ))
  **  (IntArray.full key key_len ks )
  **  ((( &( "kc" ) )) # Int  |-> (Znth (i % ( key_len ) ) ks 0))
  **  ((( &( "key_len" ) )) # Int  |-> key_len)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cipher" ) )) # Ptr  |-> cipher)
  **  ((( &( "plain" ) )) # Ptr  |-> plain)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg plain 0 i ps )
  **  (IntArray.undef_seg plain i n )
|--
  “ (((((((Znth i cs 0) - 65 ) - ((Znth (i % ( key_len ) ) ks 0) - 97 ) ) + 26 ) % ( 26 ) ) + 65 ) <= INT_MAX) ”
.

Definition vigenere_decrypt_safety_wit_28_split_goal_2 :=
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) < 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) >= 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  ((( &( "base" ) )) # Int  |-> 65)
  **  (IntArray.full cipher n cs )
  **  ((( &( "cc" ) )) # Int  |-> (Znth i cs 0))
  **  ((( &( "shift" ) )) # Int  |-> ((Znth (i % ( key_len ) ) ks 0) - 97 ))
  **  (IntArray.full key key_len ks )
  **  ((( &( "kc" ) )) # Int  |-> (Znth (i % ( key_len ) ) ks 0))
  **  ((( &( "key_len" ) )) # Int  |-> key_len)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cipher" ) )) # Ptr  |-> cipher)
  **  ((( &( "plain" ) )) # Ptr  |-> plain)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg plain 0 i ps )
  **  (IntArray.undef_seg plain i n )
|--
  “ ((INT_MIN) <= ((((((Znth i cs 0) - 65 ) - ((Znth (i % ( key_len ) ) ks 0) - 97 ) ) + 26 ) % ( 26 ) ) + 65 )) ”
.

Definition vigenere_decrypt_safety_wit_29 :=
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) < 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) >= 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  ((( &( "base" ) )) # Int  |-> 65)
  **  (IntArray.full cipher n cs )
  **  ((( &( "cc" ) )) # Int  |-> (Znth i cs 0))
  **  ((( &( "shift" ) )) # Int  |-> ((Znth (i % ( key_len ) ) ks 0) - 97 ))
  **  (IntArray.full key key_len ks )
  **  ((( &( "kc" ) )) # Int  |-> (Znth (i % ( key_len ) ) ks 0))
  **  ((( &( "key_len" ) )) # Int  |-> key_len)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cipher" ) )) # Ptr  |-> cipher)
  **  ((( &( "plain" ) )) # Ptr  |-> plain)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg plain 0 i ps )
  **  (IntArray.undef_seg plain i n )
|--
  “ ((((((Znth i cs 0) - 65 ) - ((Znth (i % ( key_len ) ) ks 0) - 97 ) ) + 26 ) <> (INT_MIN)) \/ (26 <> (-1))) ”
  &&  “ (26 <> 0) ”
.

Definition vigenere_decrypt_safety_wit_30 :=
(
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) < 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) >= 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  ((( &( "base" ) )) # Int  |-> 65)
  **  (IntArray.full cipher n cs )
  **  ((( &( "cc" ) )) # Int  |-> (Znth i cs 0))
  **  ((( &( "shift" ) )) # Int  |-> ((Znth (i % ( key_len ) ) ks 0) - 97 ))
  **  (IntArray.full key key_len ks )
  **  ((( &( "kc" ) )) # Int  |-> (Znth (i % ( key_len ) ) ks 0))
  **  ((( &( "key_len" ) )) # Int  |-> key_len)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cipher" ) )) # Ptr  |-> cipher)
  **  ((( &( "plain" ) )) # Ptr  |-> plain)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg plain 0 i ps )
  **  (IntArray.undef_seg plain i n )
|--
  “ (((((Znth i cs 0) - 65 ) - ((Znth (i % ( key_len ) ) ks 0) - 97 ) ) + 26 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((((Znth i cs 0) - 65 ) - ((Znth (i % ( key_len ) ) ks 0) - 97 ) ) + 26 )) ”
) \/
(
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) < 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) >= 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  ((( &( "base" ) )) # Int  |-> 65)
  **  (IntArray.full cipher n cs )
  **  ((( &( "cc" ) )) # Int  |-> (Znth i cs 0))
  **  ((( &( "shift" ) )) # Int  |-> ((Znth (i % ( key_len ) ) ks 0) - 97 ))
  **  (IntArray.full key key_len ks )
  **  ((( &( "kc" ) )) # Int  |-> (Znth (i % ( key_len ) ) ks 0))
  **  ((( &( "key_len" ) )) # Int  |-> key_len)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cipher" ) )) # Ptr  |-> cipher)
  **  ((( &( "plain" ) )) # Ptr  |-> plain)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg plain 0 i ps )
  **  (IntArray.undef_seg plain i n )
|--
  “ (((((Znth i cs 0) - 65 ) - ((Znth (i % ( key_len ) ) ks 0) - 97 ) ) + 26 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((((Znth i cs 0) - 65 ) - ((Znth (i % ( key_len ) ) ks 0) - 97 ) ) + 26 )) ”
).

Definition vigenere_decrypt_safety_wit_30_split_goal_1 :=
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) < 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) >= 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  ((( &( "base" ) )) # Int  |-> 65)
  **  (IntArray.full cipher n cs )
  **  ((( &( "cc" ) )) # Int  |-> (Znth i cs 0))
  **  ((( &( "shift" ) )) # Int  |-> ((Znth (i % ( key_len ) ) ks 0) - 97 ))
  **  (IntArray.full key key_len ks )
  **  ((( &( "kc" ) )) # Int  |-> (Znth (i % ( key_len ) ) ks 0))
  **  ((( &( "key_len" ) )) # Int  |-> key_len)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cipher" ) )) # Ptr  |-> cipher)
  **  ((( &( "plain" ) )) # Ptr  |-> plain)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg plain 0 i ps )
  **  (IntArray.undef_seg plain i n )
|--
  “ (((((Znth i cs 0) - 65 ) - ((Znth (i % ( key_len ) ) ks 0) - 97 ) ) + 26 ) <= INT_MAX) ”
.

Definition vigenere_decrypt_safety_wit_30_split_goal_2 :=
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) < 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) >= 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  ((( &( "base" ) )) # Int  |-> 65)
  **  (IntArray.full cipher n cs )
  **  ((( &( "cc" ) )) # Int  |-> (Znth i cs 0))
  **  ((( &( "shift" ) )) # Int  |-> ((Znth (i % ( key_len ) ) ks 0) - 97 ))
  **  (IntArray.full key key_len ks )
  **  ((( &( "kc" ) )) # Int  |-> (Znth (i % ( key_len ) ) ks 0))
  **  ((( &( "key_len" ) )) # Int  |-> key_len)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cipher" ) )) # Ptr  |-> cipher)
  **  ((( &( "plain" ) )) # Ptr  |-> plain)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg plain 0 i ps )
  **  (IntArray.undef_seg plain i n )
|--
  “ ((INT_MIN) <= ((((Znth i cs 0) - 65 ) - ((Znth (i % ( key_len ) ) ks 0) - 97 ) ) + 26 )) ”
.

Definition vigenere_decrypt_safety_wit_31 :=
(
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) < 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) >= 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  ((( &( "base" ) )) # Int  |-> 65)
  **  (IntArray.full cipher n cs )
  **  ((( &( "cc" ) )) # Int  |-> (Znth i cs 0))
  **  ((( &( "shift" ) )) # Int  |-> ((Znth (i % ( key_len ) ) ks 0) - 97 ))
  **  (IntArray.full key key_len ks )
  **  ((( &( "kc" ) )) # Int  |-> (Znth (i % ( key_len ) ) ks 0))
  **  ((( &( "key_len" ) )) # Int  |-> key_len)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cipher" ) )) # Ptr  |-> cipher)
  **  ((( &( "plain" ) )) # Ptr  |-> plain)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg plain 0 i ps )
  **  (IntArray.undef_seg plain i n )
|--
  “ ((((Znth i cs 0) - 65 ) - ((Znth (i % ( key_len ) ) ks 0) - 97 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((Znth i cs 0) - 65 ) - ((Znth (i % ( key_len ) ) ks 0) - 97 ) )) ”
) \/
(
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) < 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) >= 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  ((( &( "base" ) )) # Int  |-> 65)
  **  (IntArray.full cipher n cs )
  **  ((( &( "cc" ) )) # Int  |-> (Znth i cs 0))
  **  ((( &( "shift" ) )) # Int  |-> ((Znth (i % ( key_len ) ) ks 0) - 97 ))
  **  (IntArray.full key key_len ks )
  **  ((( &( "kc" ) )) # Int  |-> (Znth (i % ( key_len ) ) ks 0))
  **  ((( &( "key_len" ) )) # Int  |-> key_len)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cipher" ) )) # Ptr  |-> cipher)
  **  ((( &( "plain" ) )) # Ptr  |-> plain)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg plain 0 i ps )
  **  (IntArray.undef_seg plain i n )
|--
  “ ((((Znth i cs 0) - 65 ) - ((Znth (i % ( key_len ) ) ks 0) - 97 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((Znth i cs 0) - 65 ) - ((Znth (i % ( key_len ) ) ks 0) - 97 ) )) ”
).

Definition vigenere_decrypt_safety_wit_31_split_goal_1 :=
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) < 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) >= 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  ((( &( "base" ) )) # Int  |-> 65)
  **  (IntArray.full cipher n cs )
  **  ((( &( "cc" ) )) # Int  |-> (Znth i cs 0))
  **  ((( &( "shift" ) )) # Int  |-> ((Znth (i % ( key_len ) ) ks 0) - 97 ))
  **  (IntArray.full key key_len ks )
  **  ((( &( "kc" ) )) # Int  |-> (Znth (i % ( key_len ) ) ks 0))
  **  ((( &( "key_len" ) )) # Int  |-> key_len)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cipher" ) )) # Ptr  |-> cipher)
  **  ((( &( "plain" ) )) # Ptr  |-> plain)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg plain 0 i ps )
  **  (IntArray.undef_seg plain i n )
|--
  “ ((((Znth i cs 0) - 65 ) - ((Znth (i % ( key_len ) ) ks 0) - 97 ) ) <= INT_MAX) ”
.

Definition vigenere_decrypt_safety_wit_31_split_goal_2 :=
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) < 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) >= 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  ((( &( "base" ) )) # Int  |-> 65)
  **  (IntArray.full cipher n cs )
  **  ((( &( "cc" ) )) # Int  |-> (Znth i cs 0))
  **  ((( &( "shift" ) )) # Int  |-> ((Znth (i % ( key_len ) ) ks 0) - 97 ))
  **  (IntArray.full key key_len ks )
  **  ((( &( "kc" ) )) # Int  |-> (Znth (i % ( key_len ) ) ks 0))
  **  ((( &( "key_len" ) )) # Int  |-> key_len)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cipher" ) )) # Ptr  |-> cipher)
  **  ((( &( "plain" ) )) # Ptr  |-> plain)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg plain 0 i ps )
  **  (IntArray.undef_seg plain i n )
|--
  “ ((INT_MIN) <= (((Znth i cs 0) - 65 ) - ((Znth (i % ( key_len ) ) ks 0) - 97 ) )) ”
.

Definition vigenere_decrypt_safety_wit_32 :=
(
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) < 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) >= 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  ((( &( "base" ) )) # Int  |-> 65)
  **  (IntArray.full cipher n cs )
  **  ((( &( "cc" ) )) # Int  |-> (Znth i cs 0))
  **  ((( &( "shift" ) )) # Int  |-> ((Znth (i % ( key_len ) ) ks 0) - 97 ))
  **  (IntArray.full key key_len ks )
  **  ((( &( "kc" ) )) # Int  |-> (Znth (i % ( key_len ) ) ks 0))
  **  ((( &( "key_len" ) )) # Int  |-> key_len)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cipher" ) )) # Ptr  |-> cipher)
  **  ((( &( "plain" ) )) # Ptr  |-> plain)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg plain 0 i ps )
  **  (IntArray.undef_seg plain i n )
|--
  “ (((Znth i cs 0) - 65 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth i cs 0) - 65 )) ”
) \/
(
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) < 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) >= 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  ((( &( "base" ) )) # Int  |-> 65)
  **  (IntArray.full cipher n cs )
  **  ((( &( "cc" ) )) # Int  |-> (Znth i cs 0))
  **  ((( &( "shift" ) )) # Int  |-> ((Znth (i % ( key_len ) ) ks 0) - 97 ))
  **  (IntArray.full key key_len ks )
  **  ((( &( "kc" ) )) # Int  |-> (Znth (i % ( key_len ) ) ks 0))
  **  ((( &( "key_len" ) )) # Int  |-> key_len)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cipher" ) )) # Ptr  |-> cipher)
  **  ((( &( "plain" ) )) # Ptr  |-> plain)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg plain 0 i ps )
  **  (IntArray.undef_seg plain i n )
|--
  “ (((Znth i cs 0) - 65 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth i cs 0) - 65 )) ”
).

Definition vigenere_decrypt_safety_wit_32_split_goal_1 :=
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) < 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) >= 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  ((( &( "base" ) )) # Int  |-> 65)
  **  (IntArray.full cipher n cs )
  **  ((( &( "cc" ) )) # Int  |-> (Znth i cs 0))
  **  ((( &( "shift" ) )) # Int  |-> ((Znth (i % ( key_len ) ) ks 0) - 97 ))
  **  (IntArray.full key key_len ks )
  **  ((( &( "kc" ) )) # Int  |-> (Znth (i % ( key_len ) ) ks 0))
  **  ((( &( "key_len" ) )) # Int  |-> key_len)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cipher" ) )) # Ptr  |-> cipher)
  **  ((( &( "plain" ) )) # Ptr  |-> plain)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg plain 0 i ps )
  **  (IntArray.undef_seg plain i n )
|--
  “ (((Znth i cs 0) - 65 ) <= INT_MAX) ”
.

Definition vigenere_decrypt_safety_wit_32_split_goal_2 :=
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) < 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) >= 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  ((( &( "base" ) )) # Int  |-> 65)
  **  (IntArray.full cipher n cs )
  **  ((( &( "cc" ) )) # Int  |-> (Znth i cs 0))
  **  ((( &( "shift" ) )) # Int  |-> ((Znth (i % ( key_len ) ) ks 0) - 97 ))
  **  (IntArray.full key key_len ks )
  **  ((( &( "kc" ) )) # Int  |-> (Znth (i % ( key_len ) ) ks 0))
  **  ((( &( "key_len" ) )) # Int  |-> key_len)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cipher" ) )) # Ptr  |-> cipher)
  **  ((( &( "plain" ) )) # Ptr  |-> plain)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg plain 0 i ps )
  **  (IntArray.undef_seg plain i n )
|--
  “ ((INT_MIN) <= ((Znth i cs 0) - 65 )) ”
.

Definition vigenere_decrypt_safety_wit_33 :=
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) < 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) >= 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  ((( &( "base" ) )) # Int  |-> 65)
  **  (IntArray.full cipher n cs )
  **  ((( &( "cc" ) )) # Int  |-> (Znth i cs 0))
  **  ((( &( "shift" ) )) # Int  |-> ((Znth (i % ( key_len ) ) ks 0) - 97 ))
  **  (IntArray.full key key_len ks )
  **  ((( &( "kc" ) )) # Int  |-> (Znth (i % ( key_len ) ) ks 0))
  **  ((( &( "key_len" ) )) # Int  |-> key_len)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cipher" ) )) # Ptr  |-> cipher)
  **  ((( &( "plain" ) )) # Ptr  |-> plain)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg plain 0 i ps )
  **  (IntArray.undef_seg plain i n )
|--
  “ (26 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 26) ”
.

Definition vigenere_decrypt_safety_wit_34 :=
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) < 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) >= 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  ((( &( "base" ) )) # Int  |-> 65)
  **  (IntArray.full cipher n cs )
  **  ((( &( "cc" ) )) # Int  |-> (Znth i cs 0))
  **  ((( &( "shift" ) )) # Int  |-> ((Znth (i % ( key_len ) ) ks 0) - 97 ))
  **  (IntArray.full key key_len ks )
  **  ((( &( "kc" ) )) # Int  |-> (Znth (i % ( key_len ) ) ks 0))
  **  ((( &( "key_len" ) )) # Int  |-> key_len)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cipher" ) )) # Ptr  |-> cipher)
  **  ((( &( "plain" ) )) # Ptr  |-> plain)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg plain 0 i ps )
  **  (IntArray.undef_seg plain i n )
|--
  “ (26 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 26) ”
.

Definition vigenere_decrypt_safety_wit_35 :=
(
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) < 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) < 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  ((( &( "base" ) )) # Int  |-> 65)
  **  (IntArray.full cipher n cs )
  **  ((( &( "cc" ) )) # Int  |-> (Znth i cs 0))
  **  ((( &( "shift" ) )) # Int  |-> ((Znth (i % ( key_len ) ) ks 0) - 65 ))
  **  (IntArray.full key key_len ks )
  **  ((( &( "kc" ) )) # Int  |-> (Znth (i % ( key_len ) ) ks 0))
  **  ((( &( "key_len" ) )) # Int  |-> key_len)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cipher" ) )) # Ptr  |-> cipher)
  **  ((( &( "plain" ) )) # Ptr  |-> plain)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg plain 0 i ps )
  **  (IntArray.undef_seg plain i n )
|--
  “ (((((((Znth i cs 0) - 65 ) - ((Znth (i % ( key_len ) ) ks 0) - 65 ) ) + 26 ) % ( 26 ) ) + 65 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((((((Znth i cs 0) - 65 ) - ((Znth (i % ( key_len ) ) ks 0) - 65 ) ) + 26 ) % ( 26 ) ) + 65 )) ”
) \/
(
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) < 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) < 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  ((( &( "base" ) )) # Int  |-> 65)
  **  (IntArray.full cipher n cs )
  **  ((( &( "cc" ) )) # Int  |-> (Znth i cs 0))
  **  ((( &( "shift" ) )) # Int  |-> ((Znth (i % ( key_len ) ) ks 0) - 65 ))
  **  (IntArray.full key key_len ks )
  **  ((( &( "kc" ) )) # Int  |-> (Znth (i % ( key_len ) ) ks 0))
  **  ((( &( "key_len" ) )) # Int  |-> key_len)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cipher" ) )) # Ptr  |-> cipher)
  **  ((( &( "plain" ) )) # Ptr  |-> plain)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg plain 0 i ps )
  **  (IntArray.undef_seg plain i n )
|--
  “ (((((((Znth i cs 0) - 65 ) - ((Znth (i % ( key_len ) ) ks 0) - 65 ) ) + 26 ) % ( 26 ) ) + 65 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((((((Znth i cs 0) - 65 ) - ((Znth (i % ( key_len ) ) ks 0) - 65 ) ) + 26 ) % ( 26 ) ) + 65 )) ”
).

Definition vigenere_decrypt_safety_wit_35_split_goal_1 :=
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) < 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) < 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  ((( &( "base" ) )) # Int  |-> 65)
  **  (IntArray.full cipher n cs )
  **  ((( &( "cc" ) )) # Int  |-> (Znth i cs 0))
  **  ((( &( "shift" ) )) # Int  |-> ((Znth (i % ( key_len ) ) ks 0) - 65 ))
  **  (IntArray.full key key_len ks )
  **  ((( &( "kc" ) )) # Int  |-> (Znth (i % ( key_len ) ) ks 0))
  **  ((( &( "key_len" ) )) # Int  |-> key_len)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cipher" ) )) # Ptr  |-> cipher)
  **  ((( &( "plain" ) )) # Ptr  |-> plain)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg plain 0 i ps )
  **  (IntArray.undef_seg plain i n )
|--
  “ (((((((Znth i cs 0) - 65 ) - ((Znth (i % ( key_len ) ) ks 0) - 65 ) ) + 26 ) % ( 26 ) ) + 65 ) <= INT_MAX) ”
.

Definition vigenere_decrypt_safety_wit_35_split_goal_2 :=
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) < 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) < 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  ((( &( "base" ) )) # Int  |-> 65)
  **  (IntArray.full cipher n cs )
  **  ((( &( "cc" ) )) # Int  |-> (Znth i cs 0))
  **  ((( &( "shift" ) )) # Int  |-> ((Znth (i % ( key_len ) ) ks 0) - 65 ))
  **  (IntArray.full key key_len ks )
  **  ((( &( "kc" ) )) # Int  |-> (Znth (i % ( key_len ) ) ks 0))
  **  ((( &( "key_len" ) )) # Int  |-> key_len)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cipher" ) )) # Ptr  |-> cipher)
  **  ((( &( "plain" ) )) # Ptr  |-> plain)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg plain 0 i ps )
  **  (IntArray.undef_seg plain i n )
|--
  “ ((INT_MIN) <= ((((((Znth i cs 0) - 65 ) - ((Znth (i % ( key_len ) ) ks 0) - 65 ) ) + 26 ) % ( 26 ) ) + 65 )) ”
.

Definition vigenere_decrypt_safety_wit_36 :=
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) < 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) < 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  ((( &( "base" ) )) # Int  |-> 65)
  **  (IntArray.full cipher n cs )
  **  ((( &( "cc" ) )) # Int  |-> (Znth i cs 0))
  **  ((( &( "shift" ) )) # Int  |-> ((Znth (i % ( key_len ) ) ks 0) - 65 ))
  **  (IntArray.full key key_len ks )
  **  ((( &( "kc" ) )) # Int  |-> (Znth (i % ( key_len ) ) ks 0))
  **  ((( &( "key_len" ) )) # Int  |-> key_len)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cipher" ) )) # Ptr  |-> cipher)
  **  ((( &( "plain" ) )) # Ptr  |-> plain)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg plain 0 i ps )
  **  (IntArray.undef_seg plain i n )
|--
  “ ((((((Znth i cs 0) - 65 ) - ((Znth (i % ( key_len ) ) ks 0) - 65 ) ) + 26 ) <> (INT_MIN)) \/ (26 <> (-1))) ”
  &&  “ (26 <> 0) ”
.

Definition vigenere_decrypt_safety_wit_37 :=
(
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) < 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) < 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  ((( &( "base" ) )) # Int  |-> 65)
  **  (IntArray.full cipher n cs )
  **  ((( &( "cc" ) )) # Int  |-> (Znth i cs 0))
  **  ((( &( "shift" ) )) # Int  |-> ((Znth (i % ( key_len ) ) ks 0) - 65 ))
  **  (IntArray.full key key_len ks )
  **  ((( &( "kc" ) )) # Int  |-> (Znth (i % ( key_len ) ) ks 0))
  **  ((( &( "key_len" ) )) # Int  |-> key_len)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cipher" ) )) # Ptr  |-> cipher)
  **  ((( &( "plain" ) )) # Ptr  |-> plain)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg plain 0 i ps )
  **  (IntArray.undef_seg plain i n )
|--
  “ (((((Znth i cs 0) - 65 ) - ((Znth (i % ( key_len ) ) ks 0) - 65 ) ) + 26 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((((Znth i cs 0) - 65 ) - ((Znth (i % ( key_len ) ) ks 0) - 65 ) ) + 26 )) ”
) \/
(
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) < 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) < 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  ((( &( "base" ) )) # Int  |-> 65)
  **  (IntArray.full cipher n cs )
  **  ((( &( "cc" ) )) # Int  |-> (Znth i cs 0))
  **  ((( &( "shift" ) )) # Int  |-> ((Znth (i % ( key_len ) ) ks 0) - 65 ))
  **  (IntArray.full key key_len ks )
  **  ((( &( "kc" ) )) # Int  |-> (Znth (i % ( key_len ) ) ks 0))
  **  ((( &( "key_len" ) )) # Int  |-> key_len)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cipher" ) )) # Ptr  |-> cipher)
  **  ((( &( "plain" ) )) # Ptr  |-> plain)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg plain 0 i ps )
  **  (IntArray.undef_seg plain i n )
|--
  “ (((((Znth i cs 0) - 65 ) - ((Znth (i % ( key_len ) ) ks 0) - 65 ) ) + 26 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((((Znth i cs 0) - 65 ) - ((Znth (i % ( key_len ) ) ks 0) - 65 ) ) + 26 )) ”
).

Definition vigenere_decrypt_safety_wit_37_split_goal_1 :=
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) < 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) < 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  ((( &( "base" ) )) # Int  |-> 65)
  **  (IntArray.full cipher n cs )
  **  ((( &( "cc" ) )) # Int  |-> (Znth i cs 0))
  **  ((( &( "shift" ) )) # Int  |-> ((Znth (i % ( key_len ) ) ks 0) - 65 ))
  **  (IntArray.full key key_len ks )
  **  ((( &( "kc" ) )) # Int  |-> (Znth (i % ( key_len ) ) ks 0))
  **  ((( &( "key_len" ) )) # Int  |-> key_len)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cipher" ) )) # Ptr  |-> cipher)
  **  ((( &( "plain" ) )) # Ptr  |-> plain)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg plain 0 i ps )
  **  (IntArray.undef_seg plain i n )
|--
  “ (((((Znth i cs 0) - 65 ) - ((Znth (i % ( key_len ) ) ks 0) - 65 ) ) + 26 ) <= INT_MAX) ”
.

Definition vigenere_decrypt_safety_wit_37_split_goal_2 :=
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) < 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) < 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  ((( &( "base" ) )) # Int  |-> 65)
  **  (IntArray.full cipher n cs )
  **  ((( &( "cc" ) )) # Int  |-> (Znth i cs 0))
  **  ((( &( "shift" ) )) # Int  |-> ((Znth (i % ( key_len ) ) ks 0) - 65 ))
  **  (IntArray.full key key_len ks )
  **  ((( &( "kc" ) )) # Int  |-> (Znth (i % ( key_len ) ) ks 0))
  **  ((( &( "key_len" ) )) # Int  |-> key_len)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cipher" ) )) # Ptr  |-> cipher)
  **  ((( &( "plain" ) )) # Ptr  |-> plain)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg plain 0 i ps )
  **  (IntArray.undef_seg plain i n )
|--
  “ ((INT_MIN) <= ((((Znth i cs 0) - 65 ) - ((Znth (i % ( key_len ) ) ks 0) - 65 ) ) + 26 )) ”
.

Definition vigenere_decrypt_safety_wit_38 :=
(
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) < 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) < 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  ((( &( "base" ) )) # Int  |-> 65)
  **  (IntArray.full cipher n cs )
  **  ((( &( "cc" ) )) # Int  |-> (Znth i cs 0))
  **  ((( &( "shift" ) )) # Int  |-> ((Znth (i % ( key_len ) ) ks 0) - 65 ))
  **  (IntArray.full key key_len ks )
  **  ((( &( "kc" ) )) # Int  |-> (Znth (i % ( key_len ) ) ks 0))
  **  ((( &( "key_len" ) )) # Int  |-> key_len)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cipher" ) )) # Ptr  |-> cipher)
  **  ((( &( "plain" ) )) # Ptr  |-> plain)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg plain 0 i ps )
  **  (IntArray.undef_seg plain i n )
|--
  “ ((((Znth i cs 0) - 65 ) - ((Znth (i % ( key_len ) ) ks 0) - 65 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((Znth i cs 0) - 65 ) - ((Znth (i % ( key_len ) ) ks 0) - 65 ) )) ”
) \/
(
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) < 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) < 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  ((( &( "base" ) )) # Int  |-> 65)
  **  (IntArray.full cipher n cs )
  **  ((( &( "cc" ) )) # Int  |-> (Znth i cs 0))
  **  ((( &( "shift" ) )) # Int  |-> ((Znth (i % ( key_len ) ) ks 0) - 65 ))
  **  (IntArray.full key key_len ks )
  **  ((( &( "kc" ) )) # Int  |-> (Znth (i % ( key_len ) ) ks 0))
  **  ((( &( "key_len" ) )) # Int  |-> key_len)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cipher" ) )) # Ptr  |-> cipher)
  **  ((( &( "plain" ) )) # Ptr  |-> plain)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg plain 0 i ps )
  **  (IntArray.undef_seg plain i n )
|--
  “ ((((Znth i cs 0) - 65 ) - ((Znth (i % ( key_len ) ) ks 0) - 65 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((Znth i cs 0) - 65 ) - ((Znth (i % ( key_len ) ) ks 0) - 65 ) )) ”
).

Definition vigenere_decrypt_safety_wit_38_split_goal_1 :=
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) < 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) < 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  ((( &( "base" ) )) # Int  |-> 65)
  **  (IntArray.full cipher n cs )
  **  ((( &( "cc" ) )) # Int  |-> (Znth i cs 0))
  **  ((( &( "shift" ) )) # Int  |-> ((Znth (i % ( key_len ) ) ks 0) - 65 ))
  **  (IntArray.full key key_len ks )
  **  ((( &( "kc" ) )) # Int  |-> (Znth (i % ( key_len ) ) ks 0))
  **  ((( &( "key_len" ) )) # Int  |-> key_len)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cipher" ) )) # Ptr  |-> cipher)
  **  ((( &( "plain" ) )) # Ptr  |-> plain)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg plain 0 i ps )
  **  (IntArray.undef_seg plain i n )
|--
  “ ((((Znth i cs 0) - 65 ) - ((Znth (i % ( key_len ) ) ks 0) - 65 ) ) <= INT_MAX) ”
.

Definition vigenere_decrypt_safety_wit_38_split_goal_2 :=
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) < 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) < 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  ((( &( "base" ) )) # Int  |-> 65)
  **  (IntArray.full cipher n cs )
  **  ((( &( "cc" ) )) # Int  |-> (Znth i cs 0))
  **  ((( &( "shift" ) )) # Int  |-> ((Znth (i % ( key_len ) ) ks 0) - 65 ))
  **  (IntArray.full key key_len ks )
  **  ((( &( "kc" ) )) # Int  |-> (Znth (i % ( key_len ) ) ks 0))
  **  ((( &( "key_len" ) )) # Int  |-> key_len)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cipher" ) )) # Ptr  |-> cipher)
  **  ((( &( "plain" ) )) # Ptr  |-> plain)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg plain 0 i ps )
  **  (IntArray.undef_seg plain i n )
|--
  “ ((INT_MIN) <= (((Znth i cs 0) - 65 ) - ((Znth (i % ( key_len ) ) ks 0) - 65 ) )) ”
.

Definition vigenere_decrypt_safety_wit_39 :=
(
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) < 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) < 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  ((( &( "base" ) )) # Int  |-> 65)
  **  (IntArray.full cipher n cs )
  **  ((( &( "cc" ) )) # Int  |-> (Znth i cs 0))
  **  ((( &( "shift" ) )) # Int  |-> ((Znth (i % ( key_len ) ) ks 0) - 65 ))
  **  (IntArray.full key key_len ks )
  **  ((( &( "kc" ) )) # Int  |-> (Znth (i % ( key_len ) ) ks 0))
  **  ((( &( "key_len" ) )) # Int  |-> key_len)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cipher" ) )) # Ptr  |-> cipher)
  **  ((( &( "plain" ) )) # Ptr  |-> plain)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg plain 0 i ps )
  **  (IntArray.undef_seg plain i n )
|--
  “ (((Znth i cs 0) - 65 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth i cs 0) - 65 )) ”
) \/
(
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) < 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) < 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  ((( &( "base" ) )) # Int  |-> 65)
  **  (IntArray.full cipher n cs )
  **  ((( &( "cc" ) )) # Int  |-> (Znth i cs 0))
  **  ((( &( "shift" ) )) # Int  |-> ((Znth (i % ( key_len ) ) ks 0) - 65 ))
  **  (IntArray.full key key_len ks )
  **  ((( &( "kc" ) )) # Int  |-> (Znth (i % ( key_len ) ) ks 0))
  **  ((( &( "key_len" ) )) # Int  |-> key_len)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cipher" ) )) # Ptr  |-> cipher)
  **  ((( &( "plain" ) )) # Ptr  |-> plain)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg plain 0 i ps )
  **  (IntArray.undef_seg plain i n )
|--
  “ (((Znth i cs 0) - 65 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth i cs 0) - 65 )) ”
).

Definition vigenere_decrypt_safety_wit_39_split_goal_1 :=
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) < 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) < 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  ((( &( "base" ) )) # Int  |-> 65)
  **  (IntArray.full cipher n cs )
  **  ((( &( "cc" ) )) # Int  |-> (Znth i cs 0))
  **  ((( &( "shift" ) )) # Int  |-> ((Znth (i % ( key_len ) ) ks 0) - 65 ))
  **  (IntArray.full key key_len ks )
  **  ((( &( "kc" ) )) # Int  |-> (Znth (i % ( key_len ) ) ks 0))
  **  ((( &( "key_len" ) )) # Int  |-> key_len)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cipher" ) )) # Ptr  |-> cipher)
  **  ((( &( "plain" ) )) # Ptr  |-> plain)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg plain 0 i ps )
  **  (IntArray.undef_seg plain i n )
|--
  “ (((Znth i cs 0) - 65 ) <= INT_MAX) ”
.

Definition vigenere_decrypt_safety_wit_39_split_goal_2 :=
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) < 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) < 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  ((( &( "base" ) )) # Int  |-> 65)
  **  (IntArray.full cipher n cs )
  **  ((( &( "cc" ) )) # Int  |-> (Znth i cs 0))
  **  ((( &( "shift" ) )) # Int  |-> ((Znth (i % ( key_len ) ) ks 0) - 65 ))
  **  (IntArray.full key key_len ks )
  **  ((( &( "kc" ) )) # Int  |-> (Znth (i % ( key_len ) ) ks 0))
  **  ((( &( "key_len" ) )) # Int  |-> key_len)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cipher" ) )) # Ptr  |-> cipher)
  **  ((( &( "plain" ) )) # Ptr  |-> plain)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg plain 0 i ps )
  **  (IntArray.undef_seg plain i n )
|--
  “ ((INT_MIN) <= ((Znth i cs 0) - 65 )) ”
.

Definition vigenere_decrypt_safety_wit_40 :=
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) < 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) < 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  ((( &( "base" ) )) # Int  |-> 65)
  **  (IntArray.full cipher n cs )
  **  ((( &( "cc" ) )) # Int  |-> (Znth i cs 0))
  **  ((( &( "shift" ) )) # Int  |-> ((Znth (i % ( key_len ) ) ks 0) - 65 ))
  **  (IntArray.full key key_len ks )
  **  ((( &( "kc" ) )) # Int  |-> (Znth (i % ( key_len ) ) ks 0))
  **  ((( &( "key_len" ) )) # Int  |-> key_len)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cipher" ) )) # Ptr  |-> cipher)
  **  ((( &( "plain" ) )) # Ptr  |-> plain)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg plain 0 i ps )
  **  (IntArray.undef_seg plain i n )
|--
  “ (26 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 26) ”
.

Definition vigenere_decrypt_safety_wit_41 :=
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) < 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) < 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  ((( &( "base" ) )) # Int  |-> 65)
  **  (IntArray.full cipher n cs )
  **  ((( &( "cc" ) )) # Int  |-> (Znth i cs 0))
  **  ((( &( "shift" ) )) # Int  |-> ((Znth (i % ( key_len ) ) ks 0) - 65 ))
  **  (IntArray.full key key_len ks )
  **  ((( &( "kc" ) )) # Int  |-> (Znth (i % ( key_len ) ) ks 0))
  **  ((( &( "key_len" ) )) # Int  |-> key_len)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cipher" ) )) # Ptr  |-> cipher)
  **  ((( &( "plain" ) )) # Ptr  |-> plain)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg plain 0 i ps )
  **  (IntArray.undef_seg plain i n )
|--
  “ (26 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 26) ”
.

Definition vigenere_decrypt_safety_wit_42 :=
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) >= 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) >= 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  (IntArray.seg plain 0 (i + 1 ) ((@app Z) (ps) (((@cons Z) (((((((Znth i cs 0) - 97 ) - ((Znth (i % ( key_len ) ) ks 0) - 97 ) ) + 26 ) % ( 26 ) ) + 97 )) ((@nil Z))))) )
  **  (IntArray.undef_seg plain (i + 1 ) n )
  **  ((( &( "base" ) )) # Int  |-> 97)
  **  (IntArray.full cipher n cs )
  **  ((( &( "cc" ) )) # Int  |-> (Znth i cs 0))
  **  ((( &( "shift" ) )) # Int  |-> ((Znth (i % ( key_len ) ) ks 0) - 97 ))
  **  (IntArray.full key key_len ks )
  **  ((( &( "kc" ) )) # Int  |-> (Znth (i % ( key_len ) ) ks 0))
  **  ((( &( "key_len" ) )) # Int  |-> key_len)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cipher" ) )) # Ptr  |-> cipher)
  **  ((( &( "plain" ) )) # Ptr  |-> plain)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition vigenere_decrypt_safety_wit_43 :=
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) >= 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) >= 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  (IntArray.seg plain 0 (i + 1 ) ((@app Z) (ps) (((@cons Z) (((((((Znth i cs 0) - 97 ) - ((Znth (i % ( key_len ) ) ks 0) - 97 ) ) + 26 ) % ( 26 ) ) + 97 )) ((@nil Z))))) )
  **  (IntArray.undef_seg plain (i + 1 ) n )
  **  ((( &( "base" ) )) # Int  |-> 97)
  **  (IntArray.full cipher n cs )
  **  ((( &( "cc" ) )) # Int  |-> (Znth i cs 0))
  **  ((( &( "shift" ) )) # Int  |-> ((Znth (i % ( key_len ) ) ks 0) - 97 ))
  **  (IntArray.full key key_len ks )
  **  ((( &( "kc" ) )) # Int  |-> (Znth (i % ( key_len ) ) ks 0))
  **  ((( &( "key_len" ) )) # Int  |-> key_len)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cipher" ) )) # Ptr  |-> cipher)
  **  ((( &( "plain" ) )) # Ptr  |-> plain)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition vigenere_decrypt_safety_wit_44 :=
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) >= 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) < 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  (IntArray.seg plain 0 (i + 1 ) ((@app Z) (ps) (((@cons Z) (((((((Znth i cs 0) - 97 ) - ((Znth (i % ( key_len ) ) ks 0) - 65 ) ) + 26 ) % ( 26 ) ) + 97 )) ((@nil Z))))) )
  **  (IntArray.undef_seg plain (i + 1 ) n )
  **  ((( &( "base" ) )) # Int  |-> 97)
  **  (IntArray.full cipher n cs )
  **  ((( &( "cc" ) )) # Int  |-> (Znth i cs 0))
  **  ((( &( "shift" ) )) # Int  |-> ((Znth (i % ( key_len ) ) ks 0) - 65 ))
  **  (IntArray.full key key_len ks )
  **  ((( &( "kc" ) )) # Int  |-> (Znth (i % ( key_len ) ) ks 0))
  **  ((( &( "key_len" ) )) # Int  |-> key_len)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cipher" ) )) # Ptr  |-> cipher)
  **  ((( &( "plain" ) )) # Ptr  |-> plain)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition vigenere_decrypt_safety_wit_45 :=
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) >= 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) < 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  (IntArray.seg plain 0 (i + 1 ) ((@app Z) (ps) (((@cons Z) (((((((Znth i cs 0) - 97 ) - ((Znth (i % ( key_len ) ) ks 0) - 65 ) ) + 26 ) % ( 26 ) ) + 97 )) ((@nil Z))))) )
  **  (IntArray.undef_seg plain (i + 1 ) n )
  **  ((( &( "base" ) )) # Int  |-> 97)
  **  (IntArray.full cipher n cs )
  **  ((( &( "cc" ) )) # Int  |-> (Znth i cs 0))
  **  ((( &( "shift" ) )) # Int  |-> ((Znth (i % ( key_len ) ) ks 0) - 65 ))
  **  (IntArray.full key key_len ks )
  **  ((( &( "kc" ) )) # Int  |-> (Znth (i % ( key_len ) ) ks 0))
  **  ((( &( "key_len" ) )) # Int  |-> key_len)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cipher" ) )) # Ptr  |-> cipher)
  **  ((( &( "plain" ) )) # Ptr  |-> plain)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition vigenere_decrypt_safety_wit_46 :=
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) < 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) >= 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  (IntArray.seg plain 0 (i + 1 ) ((@app Z) (ps) (((@cons Z) (((((((Znth i cs 0) - 65 ) - ((Znth (i % ( key_len ) ) ks 0) - 97 ) ) + 26 ) % ( 26 ) ) + 65 )) ((@nil Z))))) )
  **  (IntArray.undef_seg plain (i + 1 ) n )
  **  ((( &( "base" ) )) # Int  |-> 65)
  **  (IntArray.full cipher n cs )
  **  ((( &( "cc" ) )) # Int  |-> (Znth i cs 0))
  **  ((( &( "shift" ) )) # Int  |-> ((Znth (i % ( key_len ) ) ks 0) - 97 ))
  **  (IntArray.full key key_len ks )
  **  ((( &( "kc" ) )) # Int  |-> (Znth (i % ( key_len ) ) ks 0))
  **  ((( &( "key_len" ) )) # Int  |-> key_len)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cipher" ) )) # Ptr  |-> cipher)
  **  ((( &( "plain" ) )) # Ptr  |-> plain)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition vigenere_decrypt_safety_wit_47 :=
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) < 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) >= 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  (IntArray.seg plain 0 (i + 1 ) ((@app Z) (ps) (((@cons Z) (((((((Znth i cs 0) - 65 ) - ((Znth (i % ( key_len ) ) ks 0) - 97 ) ) + 26 ) % ( 26 ) ) + 65 )) ((@nil Z))))) )
  **  (IntArray.undef_seg plain (i + 1 ) n )
  **  ((( &( "base" ) )) # Int  |-> 65)
  **  (IntArray.full cipher n cs )
  **  ((( &( "cc" ) )) # Int  |-> (Znth i cs 0))
  **  ((( &( "shift" ) )) # Int  |-> ((Znth (i % ( key_len ) ) ks 0) - 97 ))
  **  (IntArray.full key key_len ks )
  **  ((( &( "kc" ) )) # Int  |-> (Znth (i % ( key_len ) ) ks 0))
  **  ((( &( "key_len" ) )) # Int  |-> key_len)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cipher" ) )) # Ptr  |-> cipher)
  **  ((( &( "plain" ) )) # Ptr  |-> plain)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition vigenere_decrypt_safety_wit_48 :=
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) < 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) < 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  (IntArray.seg plain 0 (i + 1 ) ((@app Z) (ps) (((@cons Z) (((((((Znth i cs 0) - 65 ) - ((Znth (i % ( key_len ) ) ks 0) - 65 ) ) + 26 ) % ( 26 ) ) + 65 )) ((@nil Z))))) )
  **  (IntArray.undef_seg plain (i + 1 ) n )
  **  ((( &( "base" ) )) # Int  |-> 65)
  **  (IntArray.full cipher n cs )
  **  ((( &( "cc" ) )) # Int  |-> (Znth i cs 0))
  **  ((( &( "shift" ) )) # Int  |-> ((Znth (i % ( key_len ) ) ks 0) - 65 ))
  **  (IntArray.full key key_len ks )
  **  ((( &( "kc" ) )) # Int  |-> (Znth (i % ( key_len ) ) ks 0))
  **  ((( &( "key_len" ) )) # Int  |-> key_len)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cipher" ) )) # Ptr  |-> cipher)
  **  ((( &( "plain" ) )) # Ptr  |-> plain)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition vigenere_decrypt_safety_wit_49 :=
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) < 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) < 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  (IntArray.seg plain 0 (i + 1 ) ((@app Z) (ps) (((@cons Z) (((((((Znth i cs 0) - 65 ) - ((Znth (i % ( key_len ) ) ks 0) - 65 ) ) + 26 ) % ( 26 ) ) + 65 )) ((@nil Z))))) )
  **  (IntArray.undef_seg plain (i + 1 ) n )
  **  ((( &( "base" ) )) # Int  |-> 65)
  **  (IntArray.full cipher n cs )
  **  ((( &( "cc" ) )) # Int  |-> (Znth i cs 0))
  **  ((( &( "shift" ) )) # Int  |-> ((Znth (i % ( key_len ) ) ks 0) - 65 ))
  **  (IntArray.full key key_len ks )
  **  ((( &( "kc" ) )) # Int  |-> (Znth (i % ( key_len ) ) ks 0))
  **  ((( &( "key_len" ) )) # Int  |-> key_len)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cipher" ) )) # Ptr  |-> cipher)
  **  ((( &( "plain" ) )) # Ptr  |-> plain)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition vigenere_decrypt_entail_wit_1 :=
(
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z)  (PreH1 : (1 <= key_len)) (PreH2 : (key_len <= 100)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Z) (ks)) = key_len)) (PreH6 : (((@Zlength Z) (cs)) = n)) (PreH7 : (Letters ks )) (PreH8 : (Letters cs )),
  (IntArray.full key key_len ks )
  **  (IntArray.full cipher n cs )
  **  (IntArray.undef_full plain n )
|--
  EX (ps: (@list Z)) ,
  “ (1 <= key_len) ”
  &&  “ (key_len <= 100) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (((@Zlength Z) (ks)) = key_len) ”
  &&  “ (((@Zlength Z) (cs)) = n) ”
  &&  “ (((@Zlength Z) (ps)) = 0) ”
  &&  “ (0 <= (0 % ( key_len ) )) ”
  &&  “ ((0 % ( key_len ) ) < key_len) ”
  &&  “ (Letters ks ) ”
  &&  “ (Letters cs ) ”
  &&  “ (VigenerePlaintext ks ((@sublist Z) (0) (0) (cs)) ps ) ”
  &&  (IntArray.full key key_len ks )
  **  (IntArray.full cipher n cs )
  **  (IntArray.seg plain 0 0 ps )
  **  (IntArray.undef_seg plain 0 n )
) \/
(
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z)  (PreH1 : (1 <= key_len)) (PreH2 : (key_len <= 100)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Z) (ks)) = key_len)) (PreH6 : (((@Zlength Z) (cs)) = n)) (PreH7 : (Letters ks )) (PreH8 : (Letters cs )),
  TT && emp 
|--
  “ (VigenerePlaintext ks ((@sublist Z) (0) (0) (cs)) (@nil Z) ) ”
  &&  “ ((0 % ( key_len ) ) < key_len) ”
  &&  “ (0 <= (0 % ( key_len ) )) ”
  &&  “ (((@Zlength Z) ((@nil Z))) = 0) ”
  &&  emp
).

Definition vigenere_decrypt_entail_wit_1_split_goal_1 :=
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z)  (PreH1 : (1 <= key_len)) (PreH2 : (key_len <= 100)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Z) (ks)) = key_len)) (PreH6 : (((@Zlength Z) (cs)) = n)) (PreH7 : (Letters ks )) (PreH8 : (Letters cs )),
  (VigenerePlaintext ks ((@sublist Z) (0) (0) (cs)) (@nil Z) )
.

Definition vigenere_decrypt_entail_wit_1_split_goal_2 :=
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z)  (PreH1 : (1 <= key_len)) (PreH2 : (key_len <= 100)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Z) (ks)) = key_len)) (PreH6 : (((@Zlength Z) (cs)) = n)) (PreH7 : (Letters ks )) (PreH8 : (Letters cs )),
  ((0 % ( key_len ) ) < key_len)
.

Definition vigenere_decrypt_entail_wit_1_split_goal_3 :=
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z)  (PreH1 : (1 <= key_len)) (PreH2 : (key_len <= 100)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Z) (ks)) = key_len)) (PreH6 : (((@Zlength Z) (cs)) = n)) (PreH7 : (Letters ks )) (PreH8 : (Letters cs )),
  (0 <= (0 % ( key_len ) ))
.

Definition vigenere_decrypt_entail_wit_1_split_goal_4 :=
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z)  (PreH1 : (1 <= key_len)) (PreH2 : (key_len <= 100)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Z) (ks)) = key_len)) (PreH6 : (((@Zlength Z) (cs)) = n)) (PreH7 : (Letters ks )) (PreH8 : (Letters cs )),
  (((@Zlength Z) ((@nil Z))) = 0)
.

Definition vigenere_decrypt_entail_wit_2_1 :=
(
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) >= 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) >= 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  (IntArray.seg plain 0 (i + 1 ) ((@app Z) (ps) (((@cons Z) (((((((Znth i cs 0) - 97 ) - ((Znth (i % ( key_len ) ) ks 0) - 97 ) ) + 26 ) % ( 26 ) ) + 97 )) ((@nil Z))))) )
  **  (IntArray.undef_seg plain (i + 1 ) n )
  **  (IntArray.full cipher n cs )
  **  (IntArray.full key key_len ks )
|--
  EX (ps_2: (@list Z)) ,
  “ (1 <= key_len) ”
  &&  “ (key_len <= 100) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (((@Zlength Z) (ks)) = key_len) ”
  &&  “ (((@Zlength Z) (cs)) = n) ”
  &&  “ (((@Zlength Z) (ps_2)) = (i + 1 )) ”
  &&  “ (0 <= ((i + 1 ) % ( key_len ) )) ”
  &&  “ (((i + 1 ) % ( key_len ) ) < key_len) ”
  &&  “ (Letters ks ) ”
  &&  “ (Letters cs ) ”
  &&  “ (VigenerePlaintext ks ((@sublist Z) (0) ((i + 1 )) (cs)) ps_2 ) ”
  &&  (IntArray.full key key_len ks )
  **  (IntArray.full cipher n cs )
  **  (IntArray.seg plain 0 (i + 1 ) ps_2 )
  **  (IntArray.undef_seg plain (i + 1 ) n )
) \/
(
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) >= 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) >= 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  TT && emp 
|--
  “ (VigenerePlaintext ks ((@sublist Z) (0) ((i + 1 )) (cs)) ((@app Z) (ps) (((@cons Z) (((((((Znth i cs 0) - 97 ) - ((Znth (i % ( key_len ) ) ks 0) - 97 ) ) + 26 ) % ( 26 ) ) + 97 )) ((@nil Z))))) ) ”
  &&  “ (((i + 1 ) % ( key_len ) ) < key_len) ”
  &&  “ (0 <= ((i + 1 ) % ( key_len ) )) ”
  &&  “ (((@Zlength Z) (((@app Z) (ps) (((@cons Z) (((((((Znth i cs 0) - 97 ) - ((Znth (i % ( key_len ) ) ks 0) - 97 ) ) + 26 ) % ( 26 ) ) + 97 )) ((@nil Z))))))) = (i + 1 )) ”
  &&  emp
).

Definition vigenere_decrypt_entail_wit_2_1_split_goal_1 :=
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) >= 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) >= 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  (VigenerePlaintext ks ((@sublist Z) (0) ((i + 1 )) (cs)) ((@app Z) (ps) (((@cons Z) (((((((Znth i cs 0) - 97 ) - ((Znth (i % ( key_len ) ) ks 0) - 97 ) ) + 26 ) % ( 26 ) ) + 97 )) ((@nil Z))))) )
.

Definition vigenere_decrypt_entail_wit_2_1_split_goal_2 :=
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) >= 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) >= 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  (((i + 1 ) % ( key_len ) ) < key_len)
.

Definition vigenere_decrypt_entail_wit_2_1_split_goal_3 :=
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) >= 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) >= 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  (0 <= ((i + 1 ) % ( key_len ) ))
.

Definition vigenere_decrypt_entail_wit_2_1_split_goal_4 :=
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) >= 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) >= 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  (((@Zlength Z) (((@app Z) (ps) (((@cons Z) (((((((Znth i cs 0) - 97 ) - ((Znth (i % ( key_len ) ) ks 0) - 97 ) ) + 26 ) % ( 26 ) ) + 97 )) ((@nil Z))))))) = (i + 1 ))
.

Definition vigenere_decrypt_entail_wit_2_2 :=
(
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) >= 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) < 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  (IntArray.seg plain 0 (i + 1 ) ((@app Z) (ps) (((@cons Z) (((((((Znth i cs 0) - 97 ) - ((Znth (i % ( key_len ) ) ks 0) - 65 ) ) + 26 ) % ( 26 ) ) + 97 )) ((@nil Z))))) )
  **  (IntArray.undef_seg plain (i + 1 ) n )
  **  (IntArray.full cipher n cs )
  **  (IntArray.full key key_len ks )
|--
  EX (ps_2: (@list Z)) ,
  “ (1 <= key_len) ”
  &&  “ (key_len <= 100) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (((@Zlength Z) (ks)) = key_len) ”
  &&  “ (((@Zlength Z) (cs)) = n) ”
  &&  “ (((@Zlength Z) (ps_2)) = (i + 1 )) ”
  &&  “ (0 <= ((i + 1 ) % ( key_len ) )) ”
  &&  “ (((i + 1 ) % ( key_len ) ) < key_len) ”
  &&  “ (Letters ks ) ”
  &&  “ (Letters cs ) ”
  &&  “ (VigenerePlaintext ks ((@sublist Z) (0) ((i + 1 )) (cs)) ps_2 ) ”
  &&  (IntArray.full key key_len ks )
  **  (IntArray.full cipher n cs )
  **  (IntArray.seg plain 0 (i + 1 ) ps_2 )
  **  (IntArray.undef_seg plain (i + 1 ) n )
) \/
(
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) >= 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) < 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  TT && emp 
|--
  “ (VigenerePlaintext ks ((@sublist Z) (0) ((i + 1 )) (cs)) ((@app Z) (ps) (((@cons Z) (((((((Znth i cs 0) - 97 ) - ((Znth (i % ( key_len ) ) ks 0) - 65 ) ) + 26 ) % ( 26 ) ) + 97 )) ((@nil Z))))) ) ”
  &&  “ (((i + 1 ) % ( key_len ) ) < key_len) ”
  &&  “ (0 <= ((i + 1 ) % ( key_len ) )) ”
  &&  “ (((@Zlength Z) (((@app Z) (ps) (((@cons Z) (((((((Znth i cs 0) - 97 ) - ((Znth (i % ( key_len ) ) ks 0) - 65 ) ) + 26 ) % ( 26 ) ) + 97 )) ((@nil Z))))))) = (i + 1 )) ”
  &&  emp
).

Definition vigenere_decrypt_entail_wit_2_2_split_goal_1 :=
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) >= 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) < 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  (VigenerePlaintext ks ((@sublist Z) (0) ((i + 1 )) (cs)) ((@app Z) (ps) (((@cons Z) (((((((Znth i cs 0) - 97 ) - ((Znth (i % ( key_len ) ) ks 0) - 65 ) ) + 26 ) % ( 26 ) ) + 97 )) ((@nil Z))))) )
.

Definition vigenere_decrypt_entail_wit_2_2_split_goal_2 :=
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) >= 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) < 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  (((i + 1 ) % ( key_len ) ) < key_len)
.

Definition vigenere_decrypt_entail_wit_2_2_split_goal_3 :=
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) >= 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) < 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  (0 <= ((i + 1 ) % ( key_len ) ))
.

Definition vigenere_decrypt_entail_wit_2_2_split_goal_4 :=
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) >= 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) < 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  (((@Zlength Z) (((@app Z) (ps) (((@cons Z) (((((((Znth i cs 0) - 97 ) - ((Znth (i % ( key_len ) ) ks 0) - 65 ) ) + 26 ) % ( 26 ) ) + 97 )) ((@nil Z))))))) = (i + 1 ))
.

Definition vigenere_decrypt_entail_wit_2_3 :=
(
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) < 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) >= 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  (IntArray.seg plain 0 (i + 1 ) ((@app Z) (ps) (((@cons Z) (((((((Znth i cs 0) - 65 ) - ((Znth (i % ( key_len ) ) ks 0) - 97 ) ) + 26 ) % ( 26 ) ) + 65 )) ((@nil Z))))) )
  **  (IntArray.undef_seg plain (i + 1 ) n )
  **  (IntArray.full cipher n cs )
  **  (IntArray.full key key_len ks )
|--
  EX (ps_2: (@list Z)) ,
  “ (1 <= key_len) ”
  &&  “ (key_len <= 100) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (((@Zlength Z) (ks)) = key_len) ”
  &&  “ (((@Zlength Z) (cs)) = n) ”
  &&  “ (((@Zlength Z) (ps_2)) = (i + 1 )) ”
  &&  “ (0 <= ((i + 1 ) % ( key_len ) )) ”
  &&  “ (((i + 1 ) % ( key_len ) ) < key_len) ”
  &&  “ (Letters ks ) ”
  &&  “ (Letters cs ) ”
  &&  “ (VigenerePlaintext ks ((@sublist Z) (0) ((i + 1 )) (cs)) ps_2 ) ”
  &&  (IntArray.full key key_len ks )
  **  (IntArray.full cipher n cs )
  **  (IntArray.seg plain 0 (i + 1 ) ps_2 )
  **  (IntArray.undef_seg plain (i + 1 ) n )
) \/
(
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) < 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) >= 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  TT && emp 
|--
  “ (VigenerePlaintext ks ((@sublist Z) (0) ((i + 1 )) (cs)) ((@app Z) (ps) (((@cons Z) (((((((Znth i cs 0) - 65 ) - ((Znth (i % ( key_len ) ) ks 0) - 97 ) ) + 26 ) % ( 26 ) ) + 65 )) ((@nil Z))))) ) ”
  &&  “ (((i + 1 ) % ( key_len ) ) < key_len) ”
  &&  “ (0 <= ((i + 1 ) % ( key_len ) )) ”
  &&  “ (((@Zlength Z) (((@app Z) (ps) (((@cons Z) (((((((Znth i cs 0) - 65 ) - ((Znth (i % ( key_len ) ) ks 0) - 97 ) ) + 26 ) % ( 26 ) ) + 65 )) ((@nil Z))))))) = (i + 1 )) ”
  &&  emp
).

Definition vigenere_decrypt_entail_wit_2_3_split_goal_1 :=
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) < 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) >= 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  (VigenerePlaintext ks ((@sublist Z) (0) ((i + 1 )) (cs)) ((@app Z) (ps) (((@cons Z) (((((((Znth i cs 0) - 65 ) - ((Znth (i % ( key_len ) ) ks 0) - 97 ) ) + 26 ) % ( 26 ) ) + 65 )) ((@nil Z))))) )
.

Definition vigenere_decrypt_entail_wit_2_3_split_goal_2 :=
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) < 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) >= 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  (((i + 1 ) % ( key_len ) ) < key_len)
.

Definition vigenere_decrypt_entail_wit_2_3_split_goal_3 :=
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) < 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) >= 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  (0 <= ((i + 1 ) % ( key_len ) ))
.

Definition vigenere_decrypt_entail_wit_2_3_split_goal_4 :=
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) < 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) >= 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  (((@Zlength Z) (((@app Z) (ps) (((@cons Z) (((((((Znth i cs 0) - 65 ) - ((Znth (i % ( key_len ) ) ks 0) - 97 ) ) + 26 ) % ( 26 ) ) + 65 )) ((@nil Z))))))) = (i + 1 ))
.

Definition vigenere_decrypt_entail_wit_2_4 :=
(
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) < 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) < 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  (IntArray.seg plain 0 (i + 1 ) ((@app Z) (ps) (((@cons Z) (((((((Znth i cs 0) - 65 ) - ((Znth (i % ( key_len ) ) ks 0) - 65 ) ) + 26 ) % ( 26 ) ) + 65 )) ((@nil Z))))) )
  **  (IntArray.undef_seg plain (i + 1 ) n )
  **  (IntArray.full cipher n cs )
  **  (IntArray.full key key_len ks )
|--
  EX (ps_2: (@list Z)) ,
  “ (1 <= key_len) ”
  &&  “ (key_len <= 100) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (((@Zlength Z) (ks)) = key_len) ”
  &&  “ (((@Zlength Z) (cs)) = n) ”
  &&  “ (((@Zlength Z) (ps_2)) = (i + 1 )) ”
  &&  “ (0 <= ((i + 1 ) % ( key_len ) )) ”
  &&  “ (((i + 1 ) % ( key_len ) ) < key_len) ”
  &&  “ (Letters ks ) ”
  &&  “ (Letters cs ) ”
  &&  “ (VigenerePlaintext ks ((@sublist Z) (0) ((i + 1 )) (cs)) ps_2 ) ”
  &&  (IntArray.full key key_len ks )
  **  (IntArray.full cipher n cs )
  **  (IntArray.seg plain 0 (i + 1 ) ps_2 )
  **  (IntArray.undef_seg plain (i + 1 ) n )
) \/
(
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) < 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) < 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  TT && emp 
|--
  “ (VigenerePlaintext ks ((@sublist Z) (0) ((i + 1 )) (cs)) ((@app Z) (ps) (((@cons Z) (((((((Znth i cs 0) - 65 ) - ((Znth (i % ( key_len ) ) ks 0) - 65 ) ) + 26 ) % ( 26 ) ) + 65 )) ((@nil Z))))) ) ”
  &&  “ (((i + 1 ) % ( key_len ) ) < key_len) ”
  &&  “ (0 <= ((i + 1 ) % ( key_len ) )) ”
  &&  “ (((@Zlength Z) (((@app Z) (ps) (((@cons Z) (((((((Znth i cs 0) - 65 ) - ((Znth (i % ( key_len ) ) ks 0) - 65 ) ) + 26 ) % ( 26 ) ) + 65 )) ((@nil Z))))))) = (i + 1 )) ”
  &&  emp
).

Definition vigenere_decrypt_entail_wit_2_4_split_goal_1 :=
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) < 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) < 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  (VigenerePlaintext ks ((@sublist Z) (0) ((i + 1 )) (cs)) ((@app Z) (ps) (((@cons Z) (((((((Znth i cs 0) - 65 ) - ((Znth (i % ( key_len ) ) ks 0) - 65 ) ) + 26 ) % ( 26 ) ) + 65 )) ((@nil Z))))) )
.

Definition vigenere_decrypt_entail_wit_2_4_split_goal_2 :=
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) < 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) < 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  (((i + 1 ) % ( key_len ) ) < key_len)
.

Definition vigenere_decrypt_entail_wit_2_4_split_goal_3 :=
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) < 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) < 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  (0 <= ((i + 1 ) % ( key_len ) ))
.

Definition vigenere_decrypt_entail_wit_2_4_split_goal_4 :=
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) < 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) < 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  (((@Zlength Z) (((@app Z) (ps) (((@cons Z) (((((((Znth i cs 0) - 65 ) - ((Znth (i % ( key_len ) ) ks 0) - 65 ) ) + 26 ) % ( 26 ) ) + 65 )) ((@nil Z))))))) = (i + 1 ))
.

Definition vigenere_decrypt_return_wit_1 :=
(
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z) (ps: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= key_len)) (PreH3 : (key_len <= 100)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Z) (ks)) = key_len)) (PreH9 : (((@Zlength Z) (cs)) = n)) (PreH10 : (((@Zlength Z) (ps)) = i)) (PreH11 : (0 <= (i % ( key_len ) ))) (PreH12 : ((i % ( key_len ) ) < key_len)) (PreH13 : (Letters ks )) (PreH14 : (Letters cs )) (PreH15 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  (IntArray.full key key_len ks )
  **  (IntArray.full cipher n cs )
  **  (IntArray.seg plain 0 i ps )
  **  (IntArray.undef_seg plain i n )
|--
  EX (ps_2: (@list Z)) ,
  “ (VigenerePlaintext ks cs ps_2 ) ”
  &&  (IntArray.full key key_len ks )
  **  (IntArray.full cipher n cs )
  **  (IntArray.full plain n ps_2 )
) \/
(
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (ps: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= key_len)) (PreH3 : (key_len <= 100)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Z) (ks)) = key_len)) (PreH9 : (((@Zlength Z) (cs)) = n)) (PreH10 : (((@Zlength Z) (ps)) = i)) (PreH11 : (0 <= (i % ( key_len ) ))) (PreH12 : ((i % ( key_len ) ) < key_len)) (PreH13 : (Letters ks )) (PreH14 : (Letters cs )) (PreH15 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  TT && emp 
|--
  “ (VigenerePlaintext ks cs ps ) ”
  &&  emp
).

Definition vigenere_decrypt_return_wit_1_split_goal_1 :=
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (ps: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= key_len)) (PreH3 : (key_len <= 100)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Z) (ks)) = key_len)) (PreH9 : (((@Zlength Z) (cs)) = n)) (PreH10 : (((@Zlength Z) (ps)) = i)) (PreH11 : (0 <= (i % ( key_len ) ))) (PreH12 : ((i % ( key_len ) ) < key_len)) (PreH13 : (Letters ks )) (PreH14 : (Letters cs )) (PreH15 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  (VigenerePlaintext ks cs ps )
.

Definition vigenere_decrypt_partial_solve_wit_1 :=
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z) (ps: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= key_len)) (PreH3 : (key_len <= 100)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Z) (ks)) = key_len)) (PreH9 : (((@Zlength Z) (cs)) = n)) (PreH10 : (((@Zlength Z) (ps)) = i)) (PreH11 : (0 <= (i % ( key_len ) ))) (PreH12 : ((i % ( key_len ) ) < key_len)) (PreH13 : (Letters ks )) (PreH14 : (Letters cs )) (PreH15 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  (IntArray.full key key_len ks )
  **  (IntArray.full cipher n cs )
  **  (IntArray.seg plain 0 i ps )
  **  (IntArray.undef_seg plain i n )
|--
  “ (i < n) ”
  &&  “ (1 <= key_len) ”
  &&  “ (key_len <= 100) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (ks)) = key_len) ”
  &&  “ (((@Zlength Z) (cs)) = n) ”
  &&  “ (((@Zlength Z) (ps)) = i) ”
  &&  “ (0 <= (i % ( key_len ) )) ”
  &&  “ ((i % ( key_len ) ) < key_len) ”
  &&  “ (Letters ks ) ”
  &&  “ (Letters cs ) ”
  &&  “ (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps ) ”
  &&  (((key + ((i % ( key_len ) ) * sizeof(INT)))) # Int  |-> (Znth (i % ( key_len ) ) ks 0))
  **  (IntArray.missing_i key (i % ( key_len ) ) 0 key_len ks )
  **  (IntArray.full cipher n cs )
  **  (IntArray.seg plain 0 i ps )
  **  (IntArray.undef_seg plain i n )
.

Definition vigenere_decrypt_partial_solve_wit_2 :=
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth (i % ( key_len ) ) ks 0) >= 97)) (PreH2 : (i < n)) (PreH3 : (1 <= key_len)) (PreH4 : (key_len <= 100)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (ks)) = key_len)) (PreH10 : (((@Zlength Z) (cs)) = n)) (PreH11 : (((@Zlength Z) (ps)) = i)) (PreH12 : (0 <= (i % ( key_len ) ))) (PreH13 : ((i % ( key_len ) ) < key_len)) (PreH14 : (Letters ks )) (PreH15 : (Letters cs )) (PreH16 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  (IntArray.full key key_len ks )
  **  (IntArray.full cipher n cs )
  **  (IntArray.seg plain 0 i ps )
  **  (IntArray.undef_seg plain i n )
|--
  “ ((Znth (i % ( key_len ) ) ks 0) >= 97) ”
  &&  “ (i < n) ”
  &&  “ (1 <= key_len) ”
  &&  “ (key_len <= 100) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (ks)) = key_len) ”
  &&  “ (((@Zlength Z) (cs)) = n) ”
  &&  “ (((@Zlength Z) (ps)) = i) ”
  &&  “ (0 <= (i % ( key_len ) )) ”
  &&  “ ((i % ( key_len ) ) < key_len) ”
  &&  “ (Letters ks ) ”
  &&  “ (Letters cs ) ”
  &&  “ (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps ) ”
  &&  (((cipher + (i * sizeof(INT)))) # Int  |-> (Znth i cs 0))
  **  (IntArray.missing_i cipher i 0 n cs )
  **  (IntArray.full key key_len ks )
  **  (IntArray.seg plain 0 i ps )
  **  (IntArray.undef_seg plain i n )
.

Definition vigenere_decrypt_partial_solve_wit_3 :=
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth (i % ( key_len ) ) ks 0) < 97)) (PreH2 : (i < n)) (PreH3 : (1 <= key_len)) (PreH4 : (key_len <= 100)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (ks)) = key_len)) (PreH10 : (((@Zlength Z) (cs)) = n)) (PreH11 : (((@Zlength Z) (ps)) = i)) (PreH12 : (0 <= (i % ( key_len ) ))) (PreH13 : ((i % ( key_len ) ) < key_len)) (PreH14 : (Letters ks )) (PreH15 : (Letters cs )) (PreH16 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  (IntArray.full key key_len ks )
  **  (IntArray.full cipher n cs )
  **  (IntArray.seg plain 0 i ps )
  **  (IntArray.undef_seg plain i n )
|--
  “ ((Znth (i % ( key_len ) ) ks 0) < 97) ”
  &&  “ (i < n) ”
  &&  “ (1 <= key_len) ”
  &&  “ (key_len <= 100) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (ks)) = key_len) ”
  &&  “ (((@Zlength Z) (cs)) = n) ”
  &&  “ (((@Zlength Z) (ps)) = i) ”
  &&  “ (0 <= (i % ( key_len ) )) ”
  &&  “ ((i % ( key_len ) ) < key_len) ”
  &&  “ (Letters ks ) ”
  &&  “ (Letters cs ) ”
  &&  “ (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps ) ”
  &&  (((cipher + (i * sizeof(INT)))) # Int  |-> (Znth i cs 0))
  **  (IntArray.missing_i cipher i 0 n cs )
  **  (IntArray.full key key_len ks )
  **  (IntArray.seg plain 0 i ps )
  **  (IntArray.undef_seg plain i n )
.

Definition vigenere_decrypt_partial_solve_wit_4 :=
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) >= 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) >= 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  (IntArray.full cipher n cs )
  **  (IntArray.full key key_len ks )
  **  (IntArray.seg plain 0 i ps )
  **  (IntArray.undef_seg plain i n )
|--
  “ ((Znth i cs 0) >= 97) ”
  &&  “ ((Znth (i % ( key_len ) ) ks 0) >= 97) ”
  &&  “ (i < n) ”
  &&  “ (1 <= key_len) ”
  &&  “ (key_len <= 100) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (ks)) = key_len) ”
  &&  “ (((@Zlength Z) (cs)) = n) ”
  &&  “ (((@Zlength Z) (ps)) = i) ”
  &&  “ (0 <= (i % ( key_len ) )) ”
  &&  “ ((i % ( key_len ) ) < key_len) ”
  &&  “ (Letters ks ) ”
  &&  “ (Letters cs ) ”
  &&  “ (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps ) ”
  &&  (((plain + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg plain (i + 1 ) n )
  **  (IntArray.full cipher n cs )
  **  (IntArray.full key key_len ks )
  **  (IntArray.seg plain 0 i ps )
.

Definition vigenere_decrypt_partial_solve_wit_5 :=
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) >= 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) < 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  (IntArray.full cipher n cs )
  **  (IntArray.full key key_len ks )
  **  (IntArray.seg plain 0 i ps )
  **  (IntArray.undef_seg plain i n )
|--
  “ ((Znth i cs 0) >= 97) ”
  &&  “ ((Znth (i % ( key_len ) ) ks 0) < 97) ”
  &&  “ (i < n) ”
  &&  “ (1 <= key_len) ”
  &&  “ (key_len <= 100) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (ks)) = key_len) ”
  &&  “ (((@Zlength Z) (cs)) = n) ”
  &&  “ (((@Zlength Z) (ps)) = i) ”
  &&  “ (0 <= (i % ( key_len ) )) ”
  &&  “ ((i % ( key_len ) ) < key_len) ”
  &&  “ (Letters ks ) ”
  &&  “ (Letters cs ) ”
  &&  “ (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps ) ”
  &&  (((plain + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg plain (i + 1 ) n )
  **  (IntArray.full cipher n cs )
  **  (IntArray.full key key_len ks )
  **  (IntArray.seg plain 0 i ps )
.

Definition vigenere_decrypt_partial_solve_wit_6 :=
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) < 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) >= 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  (IntArray.full cipher n cs )
  **  (IntArray.full key key_len ks )
  **  (IntArray.seg plain 0 i ps )
  **  (IntArray.undef_seg plain i n )
|--
  “ ((Znth i cs 0) < 97) ”
  &&  “ ((Znth (i % ( key_len ) ) ks 0) >= 97) ”
  &&  “ (i < n) ”
  &&  “ (1 <= key_len) ”
  &&  “ (key_len <= 100) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (ks)) = key_len) ”
  &&  “ (((@Zlength Z) (cs)) = n) ”
  &&  “ (((@Zlength Z) (ps)) = i) ”
  &&  “ (0 <= (i % ( key_len ) )) ”
  &&  “ ((i % ( key_len ) ) < key_len) ”
  &&  “ (Letters ks ) ”
  &&  “ (Letters cs ) ”
  &&  “ (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps ) ”
  &&  (((plain + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg plain (i + 1 ) n )
  **  (IntArray.full cipher n cs )
  **  (IntArray.full key key_len ks )
  **  (IntArray.seg plain 0 i ps )
.

Definition vigenere_decrypt_partial_solve_wit_7 :=
forall (ks: (@list Z)) (cs: (@list Z)) (key_len: Z) (n: Z) (key: Z) (cipher: Z) (plain: Z) (ps: (@list Z)) (i: Z)  (PreH1 : ((Znth i cs 0) < 97)) (PreH2 : ((Znth (i % ( key_len ) ) ks 0) < 97)) (PreH3 : (i < n)) (PreH4 : (1 <= key_len)) (PreH5 : (key_len <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (ks)) = key_len)) (PreH11 : (((@Zlength Z) (cs)) = n)) (PreH12 : (((@Zlength Z) (ps)) = i)) (PreH13 : (0 <= (i % ( key_len ) ))) (PreH14 : ((i % ( key_len ) ) < key_len)) (PreH15 : (Letters ks )) (PreH16 : (Letters cs )) (PreH17 : (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps )),
  (IntArray.full cipher n cs )
  **  (IntArray.full key key_len ks )
  **  (IntArray.seg plain 0 i ps )
  **  (IntArray.undef_seg plain i n )
|--
  “ ((Znth i cs 0) < 97) ”
  &&  “ ((Znth (i % ( key_len ) ) ks 0) < 97) ”
  &&  “ (i < n) ”
  &&  “ (1 <= key_len) ”
  &&  “ (key_len <= 100) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (ks)) = key_len) ”
  &&  “ (((@Zlength Z) (cs)) = n) ”
  &&  “ (((@Zlength Z) (ps)) = i) ”
  &&  “ (0 <= (i % ( key_len ) )) ”
  &&  “ ((i % ( key_len ) ) < key_len) ”
  &&  “ (Letters ks ) ”
  &&  “ (Letters cs ) ”
  &&  “ (VigenerePlaintext ks ((@sublist Z) (0) (i) (cs)) ps ) ”
  &&  (((plain + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg plain (i + 1 ) n )
  **  (IntArray.full cipher n cs )
  **  (IntArray.full key key_len ks )
  **  (IntArray.seg plain 0 i ps )
.

Module Type VC_Correct.


Axiom proof_of_vigenere_decrypt_safety_wit_1 : vigenere_decrypt_safety_wit_1.
Axiom proof_of_vigenere_decrypt_safety_wit_2 : vigenere_decrypt_safety_wit_2.
Axiom proof_of_vigenere_decrypt_safety_wit_3 : vigenere_decrypt_safety_wit_3.
Axiom proof_of_vigenere_decrypt_safety_wit_4 : vigenere_decrypt_safety_wit_4.
Axiom proof_of_vigenere_decrypt_safety_wit_5 : vigenere_decrypt_safety_wit_5.
Axiom proof_of_vigenere_decrypt_safety_wit_6 : vigenere_decrypt_safety_wit_6.
Axiom proof_of_vigenere_decrypt_safety_wit_7 : vigenere_decrypt_safety_wit_7.
Axiom proof_of_vigenere_decrypt_safety_wit_8 : vigenere_decrypt_safety_wit_8.
Axiom proof_of_vigenere_decrypt_safety_wit_9 : vigenere_decrypt_safety_wit_9.
Axiom proof_of_vigenere_decrypt_safety_wit_10 : vigenere_decrypt_safety_wit_10.
Axiom proof_of_vigenere_decrypt_safety_wit_11 : vigenere_decrypt_safety_wit_11.
Axiom proof_of_vigenere_decrypt_safety_wit_12 : vigenere_decrypt_safety_wit_12.
Axiom proof_of_vigenere_decrypt_safety_wit_13 : vigenere_decrypt_safety_wit_13.
Axiom proof_of_vigenere_decrypt_safety_wit_14 : vigenere_decrypt_safety_wit_14.
Axiom proof_of_vigenere_decrypt_safety_wit_15 : vigenere_decrypt_safety_wit_15.
Axiom proof_of_vigenere_decrypt_safety_wit_16 : vigenere_decrypt_safety_wit_16.
Axiom proof_of_vigenere_decrypt_safety_wit_17 : vigenere_decrypt_safety_wit_17.
Axiom proof_of_vigenere_decrypt_safety_wit_18 : vigenere_decrypt_safety_wit_18.
Axiom proof_of_vigenere_decrypt_safety_wit_19 : vigenere_decrypt_safety_wit_19.
Axiom proof_of_vigenere_decrypt_safety_wit_20 : vigenere_decrypt_safety_wit_20.
Axiom proof_of_vigenere_decrypt_safety_wit_21 : vigenere_decrypt_safety_wit_21.
Axiom proof_of_vigenere_decrypt_safety_wit_22 : vigenere_decrypt_safety_wit_22.
Axiom proof_of_vigenere_decrypt_safety_wit_23 : vigenere_decrypt_safety_wit_23.
Axiom proof_of_vigenere_decrypt_safety_wit_24 : vigenere_decrypt_safety_wit_24.
Axiom proof_of_vigenere_decrypt_safety_wit_25 : vigenere_decrypt_safety_wit_25.
Axiom proof_of_vigenere_decrypt_safety_wit_26 : vigenere_decrypt_safety_wit_26.
Axiom proof_of_vigenere_decrypt_safety_wit_27 : vigenere_decrypt_safety_wit_27.
Axiom proof_of_vigenere_decrypt_safety_wit_28 : vigenere_decrypt_safety_wit_28.
Axiom proof_of_vigenere_decrypt_safety_wit_29 : vigenere_decrypt_safety_wit_29.
Axiom proof_of_vigenere_decrypt_safety_wit_30 : vigenere_decrypt_safety_wit_30.
Axiom proof_of_vigenere_decrypt_safety_wit_31 : vigenere_decrypt_safety_wit_31.
Axiom proof_of_vigenere_decrypt_safety_wit_32 : vigenere_decrypt_safety_wit_32.
Axiom proof_of_vigenere_decrypt_safety_wit_33 : vigenere_decrypt_safety_wit_33.
Axiom proof_of_vigenere_decrypt_safety_wit_34 : vigenere_decrypt_safety_wit_34.
Axiom proof_of_vigenere_decrypt_safety_wit_35 : vigenere_decrypt_safety_wit_35.
Axiom proof_of_vigenere_decrypt_safety_wit_36 : vigenere_decrypt_safety_wit_36.
Axiom proof_of_vigenere_decrypt_safety_wit_37 : vigenere_decrypt_safety_wit_37.
Axiom proof_of_vigenere_decrypt_safety_wit_38 : vigenere_decrypt_safety_wit_38.
Axiom proof_of_vigenere_decrypt_safety_wit_39 : vigenere_decrypt_safety_wit_39.
Axiom proof_of_vigenere_decrypt_safety_wit_40 : vigenere_decrypt_safety_wit_40.
Axiom proof_of_vigenere_decrypt_safety_wit_41 : vigenere_decrypt_safety_wit_41.
Axiom proof_of_vigenere_decrypt_safety_wit_42 : vigenere_decrypt_safety_wit_42.
Axiom proof_of_vigenere_decrypt_safety_wit_43 : vigenere_decrypt_safety_wit_43.
Axiom proof_of_vigenere_decrypt_safety_wit_44 : vigenere_decrypt_safety_wit_44.
Axiom proof_of_vigenere_decrypt_safety_wit_45 : vigenere_decrypt_safety_wit_45.
Axiom proof_of_vigenere_decrypt_safety_wit_46 : vigenere_decrypt_safety_wit_46.
Axiom proof_of_vigenere_decrypt_safety_wit_47 : vigenere_decrypt_safety_wit_47.
Axiom proof_of_vigenere_decrypt_safety_wit_48 : vigenere_decrypt_safety_wit_48.
Axiom proof_of_vigenere_decrypt_safety_wit_49 : vigenere_decrypt_safety_wit_49.
Axiom proof_of_vigenere_decrypt_entail_wit_1 : vigenere_decrypt_entail_wit_1.
Axiom proof_of_vigenere_decrypt_entail_wit_2_1 : vigenere_decrypt_entail_wit_2_1.
Axiom proof_of_vigenere_decrypt_entail_wit_2_2 : vigenere_decrypt_entail_wit_2_2.
Axiom proof_of_vigenere_decrypt_entail_wit_2_3 : vigenere_decrypt_entail_wit_2_3.
Axiom proof_of_vigenere_decrypt_entail_wit_2_4 : vigenere_decrypt_entail_wit_2_4.
Axiom proof_of_vigenere_decrypt_return_wit_1 : vigenere_decrypt_return_wit_1.
Axiom proof_of_vigenere_decrypt_partial_solve_wit_1 : vigenere_decrypt_partial_solve_wit_1.
Axiom proof_of_vigenere_decrypt_partial_solve_wit_2 : vigenere_decrypt_partial_solve_wit_2.
Axiom proof_of_vigenere_decrypt_partial_solve_wit_3 : vigenere_decrypt_partial_solve_wit_3.
Axiom proof_of_vigenere_decrypt_partial_solve_wit_4 : vigenere_decrypt_partial_solve_wit_4.
Axiom proof_of_vigenere_decrypt_partial_solve_wit_5 : vigenere_decrypt_partial_solve_wit_5.
Axiom proof_of_vigenere_decrypt_partial_solve_wit_6 : vigenere_decrypt_partial_solve_wit_6.
Axiom proof_of_vigenere_decrypt_partial_solve_wit_7 : vigenere_decrypt_partial_solve_wit_7.

End VC_Correct.
