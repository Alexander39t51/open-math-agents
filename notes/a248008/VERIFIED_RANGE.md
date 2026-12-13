# A248008: every n <= 10^8 has a witness (13 Dec 2026)

Claim: for every 1 <= n <= 100,000,000 there is m > 0 with m + n | sigma(m n).
(The OEIS b-file stops at n = 10^4.) Three disjoint cases, each checked by a short program that
does not depend on the structural theory.

Write n = 2^a R with R odd.

1. n odd (a = 0), n >= 23. `hypG.c` / `hypGseg.c` find primes p != q with p + q = n - 1 and
   p, q not dividing n, for every odd n in [23, 10^9] (no failure; the least p is at most 1789).
   Then m = p q is a witness by the kernel-checked lemma `goldbach_witness_odd`:
   m + n = (p + 1)(q + 1) and sigma(m n) = (p + 1)(q + 1) sigma(n).
   Odd n <= 21: explicit witnesses in `odd_of_hypG` (Lean, `decide`).

2. n even with 2^a | sigma(R), R >= 23. The same check for R gives R - 1 = p + q, and
   m = 2^a p q is a witness by `goldbach_witness_two_pow`:
   m + n = 2^a (p + 1)(q + 1), sigma(m n) = (2^(2a+1) - 1) sigma(R)(p + 1)(q + 1).
   R <= 21: then 2^a <= 32, n <= 672, explicit witnesses in `two_pow_mul_small` (Lean).

3. n even with 2^a not dividing sigma(R) ("class (d)"): 5,573,398 numbers up to 10^8.
   `class_d_certificates.py 100000000 64 0 1 2 certs.txt` writes, for each such n, candidate
   values D = m + n from the pigeonhole master theorems; `verify_certs.c certs.txt` then checks
   D | sigma((D - n) n) directly (trial division). Result: 5,573,394 verified by a candidate,
   4 by direct search, none failed. The four are
       14318408 = 8 * 13 * 61^2 * 37    (m = 79108)
       42181256 = 8 * 13 * 61^2 * 109   (m = 64024)
       60756488 = 8 * 13 * 61^2 * 157   (m = 691192)
       88619336 = 8 * 13 * 61^2 * 229   (m = 2100139)
   (the block 13 * 61^2: 13 | sigma(61^2) = 3 * 13 * 97 and 61 | sigma(13^2) = 3 * 61).

Cross-check: `classd_brute.c 1 1000000 all` searches the least witness for every n <= 10^6
directly: no n without a witness, a(n) > n only for n = 1, 10, 12, 108, 1139, the largest least
witness is 599,414 (n = 812,794), the mean is 12,249.

Odd n are covered further: `hypGseg.c` has passed 1.5 * 10^11 without a failure (run to 10^12 in
progress when this was written), so every odd n in that range, and every even n = 2^a R with
2^a | sigma(R) and R in that range, has a witness.

To reproduce (about 20 minutes, 500 MB for step 3):

    cc -O2 -o hypG hypG.c && ./hypG 1000000000
    python3 class_d_certificates.py 100000000 64 0 1 2 certs.txt
    cc -O2 -o verify_certs verify_certs.c && ./verify_certs certs.txt
