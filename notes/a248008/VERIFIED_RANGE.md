# A248008: every n <= 10^9 has a witness (13 Dec 2026)

Claim: for every 1 <= n <= 1,000,000,000 there is m > 0 with m + n | sigma(m n).
(The OEIS b-file stops at n = 10^4.) Three disjoint cases. Write n = 2^a R with R odd.

1. n odd (a = 0), n >= 23. `hypG.c` / `hypGseg.c` find primes p != q with p + q = n - 1 and
   p, q not dividing n, for every odd n in [23, 10^9] (no failure; the least p is at most 1789).
   Then m = p q is a witness by the kernel-checked lemma `goldbach_witness_odd`:
   m + n = (p + 1)(q + 1) and sigma(m n) = (p + 1)(q + 1) sigma(n).
   Odd n <= 21: explicit witnesses in `odd_of_hypG` (Lean, `decide`).

2. n even with 2^a | sigma(R), R >= 23. The same check for R gives R - 1 = p + q, and
   m = 2^a p q is a witness by `goldbach_witness_two_pow`:
   m + n = 2^a (p + 1)(q + 1), sigma(m n) = (2^(2a+1) - 1) sigma(R)(p + 1)(q + 1).
   R <= 21: then 2^a <= 32, n <= 672, explicit witnesses in `two_pow_mul_small` (Lean).

3. n even with 2^a not dividing sigma(R) ("class (d)"): 50,662,961 numbers up to 10^9
   (5,573,398 up to 10^8 and 45,089,563 in (10^8, 10^9]). Three stages:

   a. `classd_fast.c` (7 seconds for 10^9): the simplest certificate. With b = v_2(sigma(R)) < a
      and some 0 <= j <= b put D = 2^j [(2^(a+j+1) - 1) sigma(R) / 2^b] with every prime of R
      removed. If D > n then m = D - n is a witness: v_2(m) = j because j < a, gcd(m, R) = 1, so
      sigma(m n) = (2^(a+j+1) - 1) sigma(R) sigma(m / 2^j), a multiple of D (this is the Lean
      theorem `under_merge_g` with K = 1). It settles 46,174,368 of the 50,662,961 numbers
      (j = b in 97 % of them). Every 50th (up to 10^8) or 200th (above) of these pairs (n, D) was
      also checked directly: 306,901 pairs, all correct.

   b. `hard_certs.py` (5.5 minutes): for the other 4,488,593 numbers the pigeonhole master
      theorems give candidate values D = m + n (plain 3,002,784; pigeonhole 1,484,279; boosted
      849; two-class 640). `verify_certs2.c` then checks D | sigma((D - n) n) directly, factoring
      m and n completely (trial division, Miller-Rabin, Pollard rho): 4,488,552 verified.

   c. The 41 numbers with no candidate all have the form n = 8 * 13 * 61^2 * q with q prime,
      q = 1 (mod 12) (not every such q): q = 37, 109, 157, 229, 277, 349, ..., 2557
      (13 | sigma(61^2) = 3 * 13 * 97
      and 61 | sigma(13^2) = 3 * 61). Direct search finds a witness for each (the largest least
      witness is m = 13,702,804 for q = 2269); each is also an instance of the exact merge theorem
      (l = 2, c = 4; `class_coverage_exact.py`).

Cross-check: `classd_brute.c 1 1000000 all` searches the least witness for every n <= 10^6
directly: no n without a witness, a(n) > n only for n = 1, 10, 12, 108, 1139, the largest least
witness is 599,414 (n = 812,794), the mean is 12,249.

Odd n are covered much further by `hypGseg.c`; see the end of this file.

To reproduce (about 15 minutes, a few MB of memory, 300 MB of disk):

    cc -O2 -o hypG hypG.c && ./hypG 1000000000
    cc -O2 -o classd_fast classd_fast.c && ./classd_fast 1000000000 hard.txt 1 200
    cc -O2 -o verify_certs2 verify_certs2.c && ./verify_certs2 hard.txt.sample 10
    python3 hard_certs.py hard.txt certs.txt          # needs gencov_lib.py
    ./verify_certs2 certs.txt 30000000

## Odd n up to 10^12

`hypGseg.c` (segmented, a few MB) confirms Hypothesis G for every odd n in [23, 10^12]: n - 1 = p + q
with primes p != q not dividing n; no failure, and the least prime p needed is at most 3457
(at n = 599,533,546,359). The run was done in two parts, 10^9 .. 584,847,116,800 and
584,847,116,801 .. 10^12 (`hypG_1e12_result.txt`; about 2.5 hours in all). So:

- every odd n <= 10^12 has a witness m = p q;
- every even n = 2^a R with 2^a | sigma(R) and R <= 10^12 has a witness m = 2^a p q.

Only the class (d) numbers between 10^9 and 10^12 are not covered by a computation.

