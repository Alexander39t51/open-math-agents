# A248008: state of the problem (14 Dec 2026)

Conjecture (Z.-W. Sun, OEIS A248008): for every n >= 1 there is m > 0 with m + n | sigma(m n).

Status: **open**. No full proof here or anywhere we could find. This folder holds partial
results: Lean-checked theorems (standard axioms, no sorry), paper proofs, and computations.
Start with this page, then MODULES.md (every Lean file, in build order), DENSITY_ONE.md (the
paper proofs), VERIFIED_RANGE.md (the computation) and the newest HANDOFF file (history).

## The picture

Write n = 2^a R with R odd and b = v_2(sigma(R)).

1. **Goldbach side: b >= a** (all odd n, all squarefree n > 2, about 93 % of all n up to 10^6).
   If R - 1 = p + q with primes p != q not dividing R, then m = 2^a p q is a witness, because
   m + n = 2^a (p + 1)(q + 1) and sigma(m n) = (2^(2a+1) - 1) sigma(R)(p + 1)(q + 1).
   Lean: `goldbach_witness`, `goldbach_witness_odd`, `goldbach_witness_two_pow` (Aliquot).
   So a weak Goldbach hypothesis `HypG` (every even N >= 22 is p + q with p != q not dividing
   N + 1) implies the conjecture on this side. Lean: `odd_of_hypG`, `two_pow_mul_odd_of_hypG`
   (GoldbachCond), `squarefree_of_hypG`, `two_pow_mul_of_hypG_of_card` (GoldbachCor),
   `prime_power_mul_two_pow_of_hypG` (every n = 2^a p^k, PPGoldbach).
   `HypG` is checked for every N < 10^12 (`hypG.c`, `hypGseg.c`).

2. **Structural side: b < a** ("class (d)": 2^a, 4p with p = 1 mod 4, 2 * square, ...; about
   0.39 x / (log x)^(2/3) numbers up to x). No Goldbach family reaches these (parity: the only
   linear two-prime family needs n / K = p + q + 1 odd). They are handled by certificates:
   m + n = D for an explicit divisor D of the part of sigma(m n) that is known in advance. Each
   prime power of n gets a role (unmerged, low, saturated, critical, under-merged 2) and critical
   primes are settled by a pigeonhole over several D. Lean: `under_merge_g`, `exact_merge_fam`,
   `unified_fam`, `two_crit_fam` and the boosted versions `unified_famb`, ... (ClassUnder,
   ClassCrit, ClassMulti, ClassBoost). Every class (d) number up to 10^9 (50,662,961 numbers) is an
   instance; so are about 9,000 random or adversarial ones up to 10^25 and 2,000 pairs of
   Mersenne-type primes. There is no proof that this always works.

3. The two sides overlap: the structural theorems alone cover every n <= 10^6 except 69
   (1016 q and similar, all on the Goldbach side).

## Results

Unconditional, Lean-checked families (see MODULES.md for the exact statements):
- every n = 2^a p; every n = 2 p^k and 4 p^k; every n = 2^a p^(2j); every n = 2^a p^k outside
  one thin family (k odd, p | 2^(2a+1) - 1, 2^(a+1) | sigma(p^k));
- every squarefree n > 1 whose primes are all 2 mod 3 (and variants with 3); n = 18 p (p > 5);
  n = 124 p; n = 2^a R with gcd(R, sigma(R)) = 1 under explicit conditions;
- the general switching, merge and pigeonhole theorems listed above.
- the window theorem (`window`, ClassWindow): n = 2^a K V with enough 2-adic room (more usable
  exponents j than primes that can spoil them) always has a witness, for any number of primes.

Conditional on `HypG`, Lean-checked: every odd n; every n = 2^a R with 2^a | sigma(R); every
squarefree n; every n = 2^a p^k.

Paper proof (TWO_PRIMES.md, please check; its case tree is a program tested on 21 million cases):
- every n = 2^a p q, p < q odd primes, with a > v_2((p+1)(q+1)) (class (d) with two odd primes).

Paper proofs (DENSITY_ONE.md, please check):
- the n without a witness have density 0, with W(x) = O(x (log_3 x)^2 / log_2 x) by the
  structural route (Parts I and II; the deterministic step is Lean-checked, `density_step`);
- by the Goldbach route (Part III): odd n without a witness up to x are O_A(x / (log x)^A), and
  W(x) = O_eps(x / (log x)^(2/3 - eps)).

Computation (VERIFIED_RANGE.md): **every n <= 10^9 has a witness** (the OEIS b-file stops at
10^4). Direct search for n <= 10^6: a(n) > n only for n = 1, 10, 12, 108, 1139.
Every odd n <= 10^12 has a witness, and every even n = 2^a R with 2^a | sigma(R), R <= 10^12.

## What a proof would need

- Side 1 is as hard as binary Goldbach with this method. An unconditional proof for all odd n
  needs a different idea (the structural certificates do cover almost all odd n, not all).
- Side 2 needs a proof that a consistent choice of roles always exists. The hard cases are
  interlocked odd parts (13 | sigma(61^2), 61 | sigma(13^2): n = 8 * 13 * 61^2 * q needed the
  exact merge) and Mersenne-type primes (x | 2^N - 1, y | 2^(N-1) - 1). For two odd primes this
  is now proved (TWO_PRIMES.md): a single "row" m + n = 2^j (2^(a+j+1) - 1) u always exists, using
  the free factors 2, 4, 8, 3 of sigma of the unknown part of m. (The earlier statement that these
  cases need the boosted pigeonhole theorems was wrong.)
- Smaller open steps: the same for three odd primes (more merged primes at once), and n = 2^a p q
  with a <= b without Goldbach; a Lean version of TWO_PRIMES.md (needs the row lemma with a merged
  prime that divides only the Mersenne factor); a better exponent
  than 2/3 in Part III by treating typical class (d) numbers (saturate the small primes of R,
  remove the interlocked large ones; the pure removal certificate already fails only when the
  interlocked part exceeds 2^(b+1)).

## Reproduce

Lean: MODULES.md (one module at a time, 15 to 50 s each). Range: VERIFIED_RANGE.md. Coverage:
`class_coverage_general.py`, `class_d_certificates.py`, `class_d_stress_*.py`,
`goldbach_witness.py`.
