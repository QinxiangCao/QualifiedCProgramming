#include "qsort.h"

/*@ Import Coq Require Import SimpleC.EE.Applications_human.klibc_qsort.sort_jobs_lib */

typedef unsigned int uint32_t;

struct Job {
  uint32_t priority;
  uint32_t id;
};

/*@ Extern Coq
    (job_le : RecordJob -> RecordJob -> Prop)
    (compare_job : RecordJob -> RecordJob -> Z)
    (job_layout : Prop)
*/

static int cmp_job_priority(const void *p, const void *q)
/*@ With (a : RecordJob) (b : RecordJob)
    Require StructPredJob(p, a) * StructPredJob(q, b)
    Ensure __return == compare_job(a, b) &&
           StructPredJob(p, a) * StructPredJob(q, b)
*/
{
  const uint32_t left = ((const struct Job *)p)->priority;
  const uint32_t right = ((const struct Job *)q)->priority;
  return (left < right) - (left > right);
}

void qsort(void *base, size_t nmemb, size_t size,
           int (*compar)(const void *, const void *))
/*@ job_priority_descending <= pure_bytes
    With (original : list RecordJob)
    Require size == 8 &&
            nmemb == Zlength(original) &&
            nmemb <= (UINT64_MAX / 10) &&
            compar == cmp_job_priority && FnPtrSpec::cmp_job_priority::default &&
            job_layout && StructJobArray::full(base, nmemb, original)
    Ensure exists result,
      Permutation(original, result) && Sorted(job_le, result) &&
      StructJobArray::full(base, nmemb, result)
*/;
