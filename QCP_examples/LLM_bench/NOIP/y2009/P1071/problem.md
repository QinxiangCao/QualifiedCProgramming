# P1071 [NOIP 2009 提高组] 潜伏者

Official source: https://www.luogu.com.cn/problem/P1071

Three strings contain uppercase English letters and have lengths 1 through 100. The first is a known ciphertext, the second its plaintext, with equal lengths. The third ciphertext must be decoded. The substitution must be a bijection on all 26 uppercase letters. Return `Failed` if the known pair is contradictory or does not cover every plaintext letter; otherwise output the decoded third string.

The core uses ASCII values 65 through 90. All four arrays own separate memory. Output is initially fully initialized by the wrapper. Return 0 preserves output and means invalid/incomplete training; return 1 means valid complete training and every output position matches its trained plaintext mapping. Loop predicates express consistency, alphabet coverage, and decoded prefix correspondence. No axioms or manual proofs are supplied.
