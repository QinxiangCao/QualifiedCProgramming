(lang dune 3.21)

(using rocq 0.11)

(package
 (name qcp-binary-democases)
 (allow_empty)
 (depends
  (dune (>= 3.21))
  (rocq-core (= 9.1.0))
  (rocq-stdlib (= 9.0.0))))
