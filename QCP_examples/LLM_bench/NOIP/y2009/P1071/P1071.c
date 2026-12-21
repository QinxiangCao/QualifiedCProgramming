/*@ Import Coq Require Import SimpleC.EE.LLM_bench.NOIP.y2009.P1071.p1071_lib */
/*@ Extern
 (Uppercase : list Z -> Prop)
 (PairAgrees : list Z -> list Z -> Z -> Z -> Prop)
 (ConsistentPrefix : list Z -> list Z -> Z -> Prop)
 (EarlierAgreement : list Z -> list Z -> Z -> Z -> Prop)
 (CoveredPrefix : list Z -> Z -> Prop)
 (ValidTraining : list Z -> list Z -> Prop)
 (SeenLetter : list Z -> Z -> Z -> Z -> Prop)
 (DecodedPrefix : list Z -> list Z -> list Z -> list Z -> Z -> Prop)
 (CandidatePrefix : list Z -> list Z -> Z -> Z -> Z -> Prop)
*/
int decode_message(int training_size, int message_size, int *known_cipher, int *known_plain, int *message, int *decoded)
/*@ With (cipher_letters plain_letters message_letters original_output : list Z)
 Require 1<=training_size && training_size<=100 && 1<=message_size && message_size<=100 &&
 Zlength(cipher_letters)==training_size && Zlength(plain_letters)==training_size &&
 Zlength(message_letters)==message_size && Zlength(original_output)==message_size &&
 Uppercase(cipher_letters) && Uppercase(plain_letters) && Uppercase(message_letters) &&
 IntArray::full(known_cipher,training_size,cipher_letters) * IntArray::full(known_plain,training_size,plain_letters) *
 IntArray::full(message,message_size,message_letters) * IntArray::full(decoded,message_size,original_output)
 Ensure ((__return==0 && !ValidTraining(cipher_letters,plain_letters) && IntArray::full(decoded,message_size,original_output)) ||
 (exists (output_values : list Z), __return==1 && ValidTraining(cipher_letters,plain_letters) &&
 Zlength(output_values)==message_size && DecodedPrefix(cipher_letters,plain_letters,message_letters,output_values,message_size) &&
 IntArray::full(decoded,message_size,output_values))) &&
 IntArray::full(known_cipher,training_size,cipher_letters) * IntArray::full(known_plain,training_size,plain_letters) * IntArray::full(message,message_size,message_letters)
*/
{
 int training_index; int earlier_index; int plain_letter; int search_index; int seen; int position; int candidate;
/*@ Inv Assert
    training_size==training_size@pre && message_size==message_size@pre &&
    known_cipher==known_cipher@pre && known_plain==known_plain@pre &&
    message==message@pre && decoded==decoded@pre &&
    1<=training_size && training_size<=100 && 1<=message_size && message_size<=100 &&
    Zlength(cipher_letters)==training_size && Zlength(plain_letters)==training_size &&
    Zlength(message_letters)==message_size && Uppercase(cipher_letters) && Uppercase(plain_letters) &&
    Uppercase(message_letters) &&
    0<=training_index && training_index<=training_size &&
    ConsistentPrefix(cipher_letters,plain_letters,training_index) &&
    Zlength(original_output)==message_size &&
    IntArray::full(known_cipher,training_size,cipher_letters) *
    IntArray::full(known_plain,training_size,plain_letters) *
    IntArray::full(message,message_size,message_letters) *
    IntArray::full(decoded,message_size,original_output) *
    has_int_permission(&earlier_index) *
    has_int_permission(&plain_letter) *
    has_int_permission(&search_index) *
    has_int_permission(&seen) *
    has_int_permission(&position) *
    has_int_permission(&candidate)
*/
 for(training_index=0;training_index<training_size;training_index++){
/*@ Inv Assert
    training_size==training_size@pre && message_size==message_size@pre &&
    known_cipher==known_cipher@pre && known_plain==known_plain@pre &&
    message==message@pre && decoded==decoded@pre &&
    1<=training_size && training_size<=100 && 1<=message_size && message_size<=100 &&
    Zlength(cipher_letters)==training_size && Zlength(plain_letters)==training_size &&
    Zlength(message_letters)==message_size && Uppercase(cipher_letters) && Uppercase(plain_letters) &&
    Uppercase(message_letters) &&
    0<=training_index && training_index<training_size &&
    0<=earlier_index && earlier_index<=training_index &&
    ConsistentPrefix(cipher_letters,plain_letters,training_index) &&
    EarlierAgreement(cipher_letters,plain_letters,training_index,earlier_index) &&
    Zlength(original_output)==message_size &&
    IntArray::full(known_cipher,training_size,cipher_letters) *
    IntArray::full(known_plain,training_size,plain_letters) *
    IntArray::full(message,message_size,message_letters) *
    IntArray::full(decoded,message_size,original_output) *
    has_int_permission(&plain_letter) *
    has_int_permission(&search_index) *
    has_int_permission(&seen) *
    has_int_permission(&position) *
    has_int_permission(&candidate)
*/
 for(earlier_index=0;earlier_index<training_index;earlier_index++){
  if(known_cipher[training_index]==known_cipher[earlier_index]){
   if(known_plain[training_index]!=known_plain[earlier_index])return 0;
  }else{
   if(known_plain[training_index]==known_plain[earlier_index])return 0;
  }
 }
 }
/*@ Inv Assert
    training_size==training_size@pre && message_size==message_size@pre &&
    known_cipher==known_cipher@pre && known_plain==known_plain@pre &&
    message==message@pre && decoded==decoded@pre &&
    1<=training_size && training_size<=100 && 1<=message_size && message_size<=100 &&
    Zlength(cipher_letters)==training_size && Zlength(plain_letters)==training_size &&
    Zlength(message_letters)==message_size && Uppercase(cipher_letters) && Uppercase(plain_letters) &&
    Uppercase(message_letters) &&
    ConsistentPrefix(cipher_letters,plain_letters,training_size) &&
    65<=plain_letter && plain_letter<=91 && CoveredPrefix(plain_letters,plain_letter) &&
    Zlength(original_output)==message_size &&
    IntArray::full(known_cipher,training_size,cipher_letters) *
    IntArray::full(known_plain,training_size,plain_letters) *
    IntArray::full(message,message_size,message_letters) *
    IntArray::full(decoded,message_size,original_output) *
    has_int_permission(&training_index) *
    has_int_permission(&earlier_index) *
    has_int_permission(&search_index) *
    has_int_permission(&seen) *
    has_int_permission(&position) *
    has_int_permission(&candidate)
*/
 for(plain_letter=65;plain_letter<=90;plain_letter++){
 seen=0;
/*@ Inv Assert
    training_size==training_size@pre && message_size==message_size@pre &&
    known_cipher==known_cipher@pre && known_plain==known_plain@pre &&
    message==message@pre && decoded==decoded@pre &&
    1<=training_size && training_size<=100 && 1<=message_size && message_size<=100 &&
    Zlength(cipher_letters)==training_size && Zlength(plain_letters)==training_size &&
    Zlength(message_letters)==message_size && Uppercase(cipher_letters) && Uppercase(plain_letters) &&
    Uppercase(message_letters) &&
    ConsistentPrefix(cipher_letters,plain_letters,training_size) &&
    65<=plain_letter && plain_letter<=90 && CoveredPrefix(plain_letters,plain_letter) &&
    0<=search_index && search_index<=training_size &&
    SeenLetter(plain_letters,plain_letter,search_index,seen) && Zlength(original_output)==message_size &&
    IntArray::full(known_cipher,training_size,cipher_letters) *
    IntArray::full(known_plain,training_size,plain_letters) *
    IntArray::full(message,message_size,message_letters) *
    IntArray::full(decoded,message_size,original_output) *
    has_int_permission(&training_index) *
    has_int_permission(&earlier_index) *
    has_int_permission(&position) *
    has_int_permission(&candidate)
*/
 for(search_index=0;search_index<training_size;search_index++){
  if(known_plain[search_index]==plain_letter)seen=1;
 }
 if(seen==0)return 0;
 }
/*@ Inv Assert exists (output_values : list Z),
    training_size==training_size@pre && message_size==message_size@pre &&
    known_cipher==known_cipher@pre && known_plain==known_plain@pre &&
    message==message@pre && decoded==decoded@pre &&
    1<=training_size && training_size<=100 && 1<=message_size && message_size<=100 &&
    Zlength(cipher_letters)==training_size && Zlength(plain_letters)==training_size &&
    Zlength(message_letters)==message_size && Uppercase(cipher_letters) && Uppercase(plain_letters) &&
    Uppercase(message_letters) &&
    ValidTraining(cipher_letters,plain_letters) && 0<=position && position<=message_size &&
    DecodedPrefix(cipher_letters,plain_letters,message_letters,output_values,position) &&
    Zlength(output_values)==message_size &&
    IntArray::full(known_cipher,training_size,cipher_letters) *
    IntArray::full(known_plain,training_size,plain_letters) *
    IntArray::full(message,message_size,message_letters) *
    IntArray::full(decoded,message_size,output_values) *
    has_int_permission(&training_index) *
    has_int_permission(&earlier_index) *
    has_int_permission(&plain_letter) *
    has_int_permission(&search_index) *
    has_int_permission(&seen) *
    has_int_permission(&candidate)
*/
 for(position=0;position<message_size;position++){
 candidate=65;
/*@ Inv Assert exists (output_values : list Z),
    training_size==training_size@pre && message_size==message_size@pre &&
    known_cipher==known_cipher@pre && known_plain==known_plain@pre &&
    message==message@pre && decoded==decoded@pre &&
    1<=training_size && training_size<=100 && 1<=message_size && message_size<=100 &&
    Zlength(cipher_letters)==training_size && Zlength(plain_letters)==training_size &&
    Zlength(message_letters)==message_size && Uppercase(cipher_letters) && Uppercase(plain_letters) &&
    Uppercase(message_letters) &&
    ValidTraining(cipher_letters,plain_letters) && 0<=position && position<message_size &&
    0<=search_index && search_index<=training_size &&
    DecodedPrefix(cipher_letters,plain_letters,message_letters,output_values,position) &&
    CandidatePrefix(cipher_letters,plain_letters,Znth(position,message_letters,0),search_index,
        candidate) && Zlength(output_values)==message_size &&
    IntArray::full(known_cipher,training_size,cipher_letters) *
    IntArray::full(known_plain,training_size,plain_letters) *
    IntArray::full(message,message_size,message_letters) *
    IntArray::full(decoded,message_size,output_values) *
    has_int_permission(&training_index) *
    has_int_permission(&earlier_index) *
    has_int_permission(&plain_letter) *
    has_int_permission(&seen)
*/
 for(search_index=0;search_index<training_size;search_index++){
  if(known_cipher[search_index]==message[position])candidate=known_plain[search_index];
 }
 decoded[position]=candidate;
 }
 return 1;
}
