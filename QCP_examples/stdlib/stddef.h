#ifndef QCP_STDDEF_H
#define QCP_STDDEF_H

/* The QCP C model gives sizeof the type unsigned int (T_UINT).
 * Keep the public size type consistent with that model, independently of
 * the host compiler used to build symexec. */
typedef unsigned int size_t;

#endif
