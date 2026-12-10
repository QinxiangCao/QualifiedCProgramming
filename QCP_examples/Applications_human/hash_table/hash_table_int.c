#include "hash_table.h"

/*@ Import Coq From SimpleC.EE.Applications_human.hash_table Require Import hash_table_int_lib */
/*@ Extern Coq (ht_int_map : Z -> (Z -> option Z) -> Assertion) */

void ht_init(struct hashtbl *h, uint capacity, ht_hash_fn hash,
             ht_equal_fn equal, ht_free_fn key_free, ht_free_fn value_free)
/*@ int_map <= key_eq_is_eq
    Require 0 < capacity && key_free == 0 && value_free == 0 &&
            hash == ht_int_hash && equal == ht_ptr_equal &&
            FnPtrSpec::ht_int_hash::default && FnPtrSpec::ht_ptr_equal::default &&
            undef_data_at(h)
    Ensure ht_int_map(h, empty_mapping{Z,Z})
 */;

void ht_add(struct hashtbl *h, void *key, void *val)
/*@ int_map <= key_eq_is_eq
    With (m : Z -> option Z)
    Require INT_MIN <= key && key <= INT_MAX &&
            INT_MIN <= val && val <= INT_MAX && ht_int_map(h, m)
    Ensure exists new_m,
      map_insert(eq{Z}, key, val, m, new_m) &&
      ht_int_map(h, new_m)
 */;

void *ht_remove(struct hashtbl *h, void *key, int *removed)
/*@ int_map <= key_eq_is_eq
    With (m : Z -> option Z)
    Require INT_MIN <= key && key <= INT_MAX &&
            ht_int_map(h, m) * has_permission(removed)
    Ensure
      (exists v new_m,
        m(key) == Some(v) &&
        map_remove(eq{Z}, key, m, new_m) &&
        __return == v && INT_MIN <= v && v <= INT_MAX &&
        ht_int_map(h, new_m) * store(removed, 1)) ||
      (m(key) == None && __return == 0 &&
        ht_int_map(h, m) * store(removed, 0))
 */;

/* Store sign-extended ints in void * slots on a 64-bit target. */
int ht_int_round_trip(struct hashtbl *h, uint capacity, int key, int input_value,
                      int *removed)
/*@ Require 0 < capacity &&
            INT_MIN <= key && key <= INT_MAX &&
            INT_MIN <= input_value && input_value <= INT_MAX &&
            undef_data_at(h) * has_permission(removed)
    Ensure __return == input_value &&
      ht_int_map(h, empty_mapping{Z,Z}) *
      store(removed, 1)
 */
{
  void *key_slot = (void *)(long long)key;
  ht_init(h, capacity, ht_int_hash, ht_ptr_equal, 0, 0) /*@ where (int_map) */;
  ht_add(h, key_slot, (void *)(long long)input_value) /*@ where (int_map) */;
  void *result = ht_remove(h, key_slot, removed) /*@ where (int_map) */;
  return (int)(unsigned long long)result;
}
