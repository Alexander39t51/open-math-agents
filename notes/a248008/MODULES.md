# A248008 Lean files: module names and build order

The files import each other by module name. To compile, copy each file to `<Module>.lean` in one
directory `B` and build in the order below, one module at a time, from a checkout of
formal-conjectures (for Mathlib):

    lake env zsh -c "LEAN_PATH=\"\$LEAN_PATH:$B\" lean -j1 --root=\"$B\" -o \"$B/<Module>.olean\" \"$B/<Module>.lean\""

| Module | File |
|---|---|
| A248Old | A248008_old_core.lean |
| A248TwoAP | A248008_two_ap_core.lean |
| Master | A248008_saturated_merge.lean |
| Merge | A248008_general_merge.lean |
| ThreeP | A248008_three_primes.lean |
| ClassMerge | A248008_class_merge.lean |
| ClassHelp | A248008_class_helpers.lean |
| PQRCore | A248008_pqr_core.lean |
| Switch | A248008_switch.lean |
| SwitchH | A248008_switch_H.lean |
| ClassSwitch | A248008_class_switch.lean |
| ClassTotal | A248008_class_total.lean |
| ClassSat | A248008_class_saturated.lean |
| ClassChain | A248008_class_no_chain.lean |
| ClassAll | A248008_class_all.lean |
| TwoPQ | A248008_two_p_q.lean |
| ClassTwoMod3 | A248008_class_two_mod_three.lean |
| Boost | A248008_boost_and_mersenne.lean |
| MersenneAll | A248008_two_pow_mul_prime_complete.lean |
| MersenneFull | A248008_mersenne_full.lean |
| Block | A248008_mersenne_block.lean |
| FourP, FiveP, SixP | A248008_four_primes.lean, A248008_five_primes.lean, A248008_six_primes.lean |
| B124 | A248008_124_mul_prime.lean |
| PQR | A248008_three_odd_primes.lean |
| ClassGen | A248008_class_general_V.lean |
| TwoR | A248008_two_R.lean |
| Ex | A248008_merge_example.lean |
| PPEven | A248008_prime_power_even.lean |
| PPOdd | A248008_prime_power_odd.lean |
| PPAll | A248008_prime_power_all.lean |
| ClassFree | A248008_class_free.lean |
| ClassFree2 | A248008_class_free_odd.lean |
| ClassPP | A248008_class_prime_powers.lean |
| ClassUnder | A248008_under_merge.lean |
| ClassCrit | A248008_critical_pair.lean |
| ClassMulti | A248008_pigeonhole_master.lean |
| ClassBoost | A248008_pigeonhole_boost.lean |
| ClassWindow | A248008_window.lean |
| TwoPowCoprime | A248008_two_pow_mul_coprime.lean |
| B18 | A248008_18_mul_prime.lean |
| PigeonSat | A248008_pigeon_two_pow_merge.lean |
| PP24 | A248008_two_four_mul_prime_pow.lean |
| DensityStep | A248008_density_step.lean |
| Aliquot | A248008_goldbach_witness.lean |
| GoldbachCond | A248008_goldbach_conditional.lean |
| PPGoldbach | A248008_two_pow_prime_pow_goldbach.lean |
| GoldbachCor | A248008_goldbach_corollaries.lean |

Chains:
- `class_two_mod_three` (every squarefree n > 1 with all prime factors = 2 mod 3):
  A248Old, Master, Merge, ThreeP, ClassMerge, ClassHelp, PQRCore, Switch, SwitchH, ClassSwitch,
  ClassTotal, ClassSat, ClassChain, ClassAll, TwoPQ, ClassTwoMod3.
- `class_odd_three` (every odd squarefree n > 1 whose prime factors are 3 or = 2 mod 3) and
  `class_three_full` (n = 3 * prod P): the chain above plus PQR, all in ClassTwoMod3.
- `two_pow_mul_prime` (every n = 2^a p): A248TwoAP, Boost, MersenneAll, MersenneFull.
- `PP.two_pow_mul_prime_even_pow_all` (every n = 2^a p^(2j)) and `PP.two_pow_mul_prime_pow_all`
  (every n = 2^a p^k unless k is odd, p | 2^(2a+1) - 1 and 2^(a+1) | sigma(p^k)):
  A248TwoAP, Boost, Master, TwoR, PPEven, PPOdd, PPAll (13 Dec 2026).
- `class_free_kernel`, `class_free`, `class_free_nat` (squarefree n with no condition mod 3: kernel
  T of the collision graph, 4 | sigma(prod T), 2 and 3 saturated, no prime of n dividing x^2+x+1
  for a non-kernel prime x) and `class_free_kernel_odd` (same with L = 2: odd number of critical
  primes, 3 may be critical): the `class_two_mod_three` chain up to ClassAll, then ClassFree,
  ClassFree2 (13 Dec 2026). `class_free_coverage.py` counts what the two theorems cover: 86.6 % of
  the squarefree n <= 3e6 with at least two prime factors, 99.2 % of those coprime to 6.

`A248Old` and `A248TwoAP` both define `powModAux`, so the two chains cannot be imported into one
module.
- Update 13 Dec 2026 (later the same day): ClassFree and ClassFree2 now carry a free cofactor `E`
  and the general forms `class_free_V` / `class_free_V_odd`: n = E (prod Q) V with V ANY number
  coprime to sigma(V) (prime powers allowed; no kernel needed), Q primes dividing sigma(V),
  E <= Pi (product of the saturated primes) and 4E <= x Pi (2E <= x Pi in the odd variant) for a
  critical x, or, with one or two critical primes, just 4E <= (their product) Pi. The hypothesis
  on x^2 + x + 1 is only needed for primes of V and critical primes.
- `class_free_V_pp` (ClassPP, imports ClassFree): the merged part may contain a saturated block J
  of prime powers, n = E (prod Q) J V with J p | sigma(V) for every prime p | J (4 J p | sigma(V)
  when Q has a critical prime). Built on `switch_merge_pp`, the switch theorem for a merged part
  K that need not be squarefree (saturated means K p | D0).
- `under_merge` (ClassUnder, imports ClassPP): n = E l^a K V, D' | sigma(K^2) sigma(V), K | D',
  l^b || D' with b < a; then m = sigma(l^(a+b)) D' - n is a witness when K p | D for the primes
  of K, gcd(D, V) = 1 and n < D (D = sigma(l^(a+b)) D'). This is `exact_merge` with the valuation
  forced to be b.
- `exact_merge_g`, `under_merge_g` (ClassUnder): Lemma D with a removed factor. Only a cofactor
  T' of sigma(l^(a+c)) = g T' is used, D = T' D', and the valuation condition becomes
  l^c || D' + g (l - 1) n. This removes Mersenne-type collisions (a prime of V dividing
  sigma(l^(a+c))). Example n = 45: l = 3, a = 2, c = 1, V = 5, sigma(27) = 40 = 5 * 8, D' = 6,
  D = 48, m = 3.
- `class_coverage_all_n.py N [GMAX] [GREM]` counts what `class_free_V_pp`, `class_free_V_odd`
  and `under_merge_g` cover over ALL n <= N (best split of n; D' = sigma(K^2) sigma(V) / d,
  d <= GMAX; GREM = 1 removes the primes of V from sigma(l^(a+b))). N = 300000: 85.7 % with
  GMAX 1 GREM 0; 91.6 % with GMAX 64 GREM 0; 92.1 % with GMAX 64 GREM 1 (prime powers 100 %,
  squarefree 89.8 %, other non-squarefree 93.3 %); 94.4 % when n = 2^a p^k (PPAll) is added.
  1274 of the `under_merge` witnesses were re-verified directly. With the valuation of
  `exact_merge_g` computed from n (b = a allowed) the certificates reach 99.7 % (846 n left: 14,
  18, 42, 70, 117, 124, 180, 196, 297, 372, 450, 720, ...). The structural gap is the critical
  prime power l^a || n, l^a || D' (valuation depends on n); the n left by every certificate
  have least witnesses with a NEW prime in m (n = 14: m = 10; n = 42: m = 22).
- `critical_odd_g`, `critical_two_g`, `critical_pair_odd(_gg)`, `critical_pair_two(_gg)` (ClassCrit,
  imports ClassUnder): the critical prime power l^a || n, l^a || D' = l^a u. Target exponent of l
  in m: a (l odd) or a + 1 (l = 2), sigma(l^(a+c)) = g T', D = T' D'. One option works iff
  l does not divide u + g (l - 1) E K V (l odd), resp. u + g E K V = 2 mod 4 (l = 2). Two options
  decide it: u1 g2 != u2 g1 mod l, resp. u1 + g1 + u2 + g2 = 2 mod 4. For l = 2 the pair g = 1,
  g = 3 on the same D' always qualifies (3 | 2^(2a+2) - 1). Corollary on paper: n = 2^a R, R odd,
  gcd(R, sigma(R)) = 1, 2^a || sigma(R), gcd(R, 2^(2a+2) - 1) = 1 has a witness.
- `exact_merge_x`, `exact_merge_fam`, `unified_fam`, `two_crit_fam` (ClassMulti, imports
  ClassCrit): the pigeonhole master theorems. One decomposition n = E l^a (k t) V, a finite
  family O of options (c i, D' i, g i, T' i), m + n = T' i D' i. Every prime of K = k t is low
  (p | t, k p does not divide D), saturated (k p | D) or in a set X of critical numbers; if
  |X| < |O| and the values T' i D' i are pairwise incongruent mod k x for every x in X, some
  option is a witness. Critical primes may divide n to any power. `unified_fam`: no exact prime.
  `two_crit_fam`: l = 2 critical together with critical odd primes: the options split into the
  classes u i g i = 1, 3 mod 4, exactly one class has 2^(a+1) || m, so both classes need more
  than |X| options.
- `class_coverage_general.py N [GMAX] [VERIFY_UP_TO]`: structural coverage of the switching
  theorems (ClassPP, ClassFree2) plus the master theorems over ALL n <= N. N = 300000, GMAX 64:
  99.2 % (2400 n left; 297599 covered: switching 212317, no critical prime 50573, pigeonhole
  27021, critical power of two 7688). All 8977 master-theorem cases below 30000 were re-verified
  as true witnesses. Left: 10, 12, 14, 18, 42, 70, 117, 124, 147, 234, 238, 266, 297, ... (many
  are 2pq or 124q, proved elsewhere; then 18p with p = 1 mod 12, 50p, ...).
- `class_witness_check.py N`: every n counted for the switching theorems has a real witness of
  the predicted shape (105385 cases up to 150000).
- `exact_merge_xb`, `exact_merge_famb`, `unified_famb`, `two_crit_famb`, `boost_of_mod`
  (ClassBoost, imports ClassMulti and Boost): the master theorems where each option may carry a
  boost tau: D' | tau sigma(k K) sigma(V), provided tau | sigma(E w) for the cofactor w of
  m = l^c k w. By the pairing lemma E w = -1 mod tau, tau in {3, 4, 6, 8, 12, 24}, is enough.
- `two_pow_mul_coprime_under`, `_crit`, `_sat` (TwoPowCoprime, imports ClassMulti): n = 2^a R,
  R odd, gcd(R, sigma(R)) = 1, 2^b || sigma(R). Witness if R is coprime to sigma(2^(a+b))
  (b < a), to sigma(2^(2a+1)) (b = a), to sigma(2^(2a)) (b > a).
- `a248008_18_mul_prime` (B18, imports ClassBoost): every n = 18 p, p > 5 prime. Worked test of
  the master theorems: p = 1 mod 3 by boost (m = 6 (p + 4)); p = 2 mod 3 with 3 || p + 1 or
  9 || p + 1 (3 low); 27 | p + 1 and p = 3 mod 4 (saturated); 27 | p + 1 and p = 1 mod 4
  (critical power of two, `critical_pair_two_gg`).
- `class_coverage_general.py N [GMAX] [VERIFY_UP_TO] [BOOST]` (replaces the first version):
  with BOOST = 1 the options D = tau D0 / d are added. N = 300000: 24 n left (1016, 5080, 13208,
  37592, 49784, 61976, 66040, 74168, 98552, 103292, 110744, 122936, 153125, 159512, 171704,
  183896, 187960, 196088, 232664, 241865, 244856, 248920, 269240, 281432), all 87658
  master-theorem cases re-verified as true witnesses. N = 1000000: 69 left, mostly 1016 q
  (the Mersenne block 8 * 127) and 524224 = 2^6 * 8191.
- `DENSITY_ONE.md` (paper proof, not formalised): the conjecture holds for almost all n. The
  number of n <= x without a witness is O(x log_4 x / log_3 x). Algebra: `saturated_merge`
  (Master) with K = the part of n made of primes below (log log x)^(1 - eps); counting: Mertens,
  Turan's variance bound, Siegel-Walfisz, Brun-Titchmarsh. `density_check.py N` measures how
  often such a split works (60.8 % at 10^6: the convergence is very slow).
- `pigeon_two_pow_merge` (PigeonSat, imports ClassMulti): n = K V, sigma(K^2) sigma(V) = K 2^(r+1) Q
  prime to V, every prime of K is 2, divides Q, or lies in a set X of r primes with x not dividing Q
  and x > 2^r, and V < 2 Q. Then one of sigma(K^2) sigma(V) / 2^i - n, i <= r, is a witness.
  Used in `DENSITY_ONE.md`, Part II: the number of n <= x without a witness is
  O(x (log_3 x)^2 / log_2 x). `density_check2.py N` measures both criteria (72.3 % at 10^6).
- `class_coverage_exact.py CMAX left.pkl NEWMAX`: second pass over the numbers left by
  `class_coverage_general.py`, with the exponent c of one prime l chosen from n (hval1/hval2 of
  `exact_merge_famb`) and optionally one new prime l < NEWMAX. Of the 69 numbers left below 10^6,
  66 are covered with c from n (mostly l = 2, c = a + 1 ... a + 10) and the last three
  (5080, 74168, 153125) with a new prime (7, 3, 2). So every n <= 10^6 is an instance of a
  kernel-checked theorem, and every instance was re-verified as a true witness.
- Families n = c p (script `cp_fam.py` in the handoff): for every c <= 3000 except c = 1016 = 8 * 127
  all 150 sampled primes p > 20000 are covered by the structural theorems with boost.
- `PP.two_mul_prime_pow_all`, `PP.four_mul_prime_pow_all` (PP24, imports ClassBoost and PPAll; the two
  import chains are compatible): every n = 2 p^k and every n = 4 p^k (p odd prime, k >= 1). The
  cases left by PPAll are 2 * 7^k and 4 * 31^k with k odd: `two_mul_seven_pow_odd`
  (m = 3 sigma(7^k) - n, w = m/2 = 2 mod 3) and `four_mul_31_pow_odd` (m = 6 sigma(31^k) - n,
  w = m/4 = 5 mod 6), both by `unified_famb`.
  For a = 3 the open case is 8 * 127^k, k odd: no boost works (the size needs tau >= 8, but
  w = 1 mod 8 or the 2-part of D drops below 2^4). For general a the thin family of PPAll shrinks
  further (not in Lean): with M = 2^(2a+1) - 1 = p^j M', p not dividing M', 2^b || sigma(p^k):
  M' >= 2^a gives m = M' sigma(p^k) - n; (2^(2a) - 1) sigma(p^k) > 2^(b+1) p^k gives
  m = (2^(2a) - 1) sigma(p^k) / 2^(b-a+1) - n (2 under-merged with c = a - 1; p cannot divide
  2^(2a) - 1 because it divides 2^(2a+1) - 1).
- `witness_count.py M n1 n2 ...`: number of witnesses m <= M. It grows like a constant times
  log M for every n tried (n = 1016: 1, 9, 22, 50, 64 witnesses up to 10^2 ... 10^6;
  n = 14: 4, 7, 15, 26, 33), so heuristically every n has infinitely many witnesses, about a
  fixed number per decade.
- `density_step` (DensityStep, imports PigeonSat): the deterministic step of the density estimate
  (DENSITY_ONE.md, Part II, Step 2) for arbitrary finite prime sets S, TK, U, G: if y <= z,
  2^R <= y, |TK| <= R, every p in S divides q + 1 for at least e p + R + 1 primes q in G, and the
  three non-divisibility conditions (B5)-(B7) hold, then n = prod_{S, TK} p^(e p) * prod_{U, G} q
  has a witness. Proved from `pigeon_two_pow_merge` with X = {u in TK : u^2 does not divide
  sigma(K^2) sigma(V)}. With this, the only part of the density-one theorem not checked by Lean
  is the analytic counting (Mertens, Turan variance, Siegel-Walfisz, Brun-Titchmarsh,
  Hall-Tenenbaum).
- **Goldbach reduction** (Aliquot, imports only Mathlib): `aliquot_witness` (n = K s(w),
  gcd(w, K n) = 1, K | sigma(K n): m = K w), `goldbach_witness` (n = K (p + q + 1), p != q primes
  not dividing n, K | sigma(K n): m = K p q), `goldbach_witness_odd` (K = 1: n - 1 = p + q),
  `goldbach_witness_two_pow` (n = 2^a n', 2^a | sigma(n'), n' - 1 = p + q), `prime_sq_witness`.
  Consequences (DENSITY_ONE.md, Part III): under a weak Goldbach hypothesis the conjecture holds
  for every odd n and every n = 2^a n' with 2^a | sigma(n'); unconditionally the exceptions up to
  x are O(x / (log x)^(2/3 - eps)), among odd n O(x / (log x)^A). `goldbach_witness.py N`: 93.47 %
  of n <= 10^6, every odd n except 1, 3, 5, 7, 9, 15, 21.
- `HypG` (every even N >= 22 is p + q with primes p != q not dividing N + 1), `odd_of_hypG`
  (HypG implies a witness for every odd n), `two_pow_mul_odd_of_hypG` (HypG implies a witness for
  every n = 2^a n' with n' odd and 2^a | sigma(n')): GoldbachCond, imports Aliquot, small cases by
  `decide +kernel`. `hypG.c L`: HypG holds for every N < 10^9 (cc -O2, 8 s, 62 MB).
- `prime_power_mul_two_pow_of_hypG` (PPGoldbach, imports PP24 and GoldbachCond): under HypG every
  n = 2^a p^k (p prime, all a, k >= 0) has a witness. The thin family left by PPAll (k odd,
  p | 2^(2a+1) - 1, 2^(a+1) | sigma(p^k)) has 2^a | sigma(p^k), so the Goldbach witness applies:
  p^k - 1 = q1 + q2, m = 2^a q1 q2. Example 1016 = 8 * 127: 126 = 13 + 113, m = 8 * 13 * 113.
  Also `two_pow_witness` (n = 2^j, m = 2^j - 1).
- The two certificate types are complementary below 10^6: none of the 69 numbers left by the
  structural theorems (class_coverage_general.py) has v_2(sigma(n')) < v_2(n); all 69 have a
  Goldbach witness m = 2^a p q (verified directly). Conversely the even n the Goldbach witness
  cannot reach are covered by the structural theorems there.
- Class (d) = even n = 2^a R (R odd) with 2^a not dividing sigma(R): the n the Goldbach witness
  cannot reach. Tools:
  `class_d_simple.py N`: the simplest certificate (`under_merge_g`, K = 1: D = sigma(R) and
  2^(a+b+1) - 1 without the primes of R, b = v_2(sigma(R))) covers 62,566 of the 71,221 class (d)
  numbers below 10^6.
  `class_d_certificates.py N 64 0 1 LO out.txt`: the pigeonhole master theorems with boost on
  class (d) only, writing the candidate values D = m + n. Up to 2 * 10^7: 1,202,703 numbers, all
  covered except 14318408 = 8 * 13 * 37 * 61^2 (covered by exact merge, l = 2, c = 4).
  `verify_certs.c out.txt`: independent check that D | sigma((D - n) n) for one candidate per n
  (trial division, no theory), with a direct search as fallback.
  `classd_brute.c lo hi [all]`: least witness by direct search. It reproduces the OEIS remark
  (a(n) > n only for n = 1, 10, 12, 108, 1139 up to 20000); in class (d) below 10^6 the least
  witness has mean 16,750 and maximum 516,192 (n = 935048).
- **VERIFIED_RANGE.md: every n <= 10^8 has a witness** (Goldbach check for odd n and for even n
  with 2^a | sigma(R); certificates plus direct check for the 5,573,398 class (d) numbers, of
  which only 8 * 13 * 61^2 * q, q = 37, 109, 157, 229, needed a direct search). Direct search for
  every n <= 10^6 agrees.
- GoldbachCor (imports GoldbachCond; 43 s, standard axioms): `two_pow_card_dvd_sigma` (if every
  prime of S is odd and divides R exactly once, 2^|S| | sigma(R)), `two_pow_mul_of_hypG_of_card`
  (HypG gives a witness for n = 2^a R, R odd, when a distinct odd primes divide R exactly once),
  `squarefree_of_hypG` (HypG gives a witness for every squarefree n). So class (d) contains no
  squarefree number > 2, and v_2(n) there exceeds the number of primes p || n.
- Stress tests of class (d) beyond the verified range (`class_d_stress_pq.py`,
  `class_d_stress_random.py`, both use `gencov_lib.py`): n = 2^a p q with p | q + 1, p up to 10^6
  (1,200 numbers), and random n = 2^a R with 3 to 7 odd prime powers from small primes (many
  interlocks), a = v_2(sigma(R)) + 1..3 (about 7,750 numbers, n up to about 10^25): all covered
  by switch / plain / pigeon certificates. With one critical prime x the pigeonhole needs only two
  divisors d, d' of D0 with d != d' mod x, which the saturation gain x always pays for.
- README.md: one-page state of the problem (Goldbach side b >= a, structural side b < a, results,
  what a proof would need).
- `pq_scheme.py PMAX e1,e2,...`: n = 2^a p q in class (d), restricted scheme (p, q unmerged or
  merged once, 2 under-merged, plain or pigeonhole with divisors d <= 40): covers all 133,590
  cases with p < q < 2500, a - b in {1, 2}, and all with p < q < 150, a - b up to 30.
  `pq_mers.py` (NMAX in the environment): the adversarial pairs x | 2^N - 1, y | 2^(N-1) - 1,
  N = a + b + 1 <= 130 (1,922 pairs): the restricted scheme fails for (N, x, y) =
  (48, 673, 13264529) and (100, 1801, 73), which need the boosted theorems; the full machinery
  covers all. So even n = 2^a p q has no short uniform certificate.
- **Every n <= 10^9 has a witness** (VERIFIED_RANGE.md, rewritten). Pipeline for class (d):
  `classd_fast.c LIM OUT [LO [SAMPLE]]` (simplest certificate, segmented, 7 s for 10^9; writes the
  rest as "a p1 e1 ..."), `hard_certs.py IN OUT` (master theorems, candidates D), `verify_certs2.c`
  (direct check with complete factoring by Pollard rho; replaces verify_certs.c). Up to 10^9:
  50,662,961 numbers, 46,174,368 simple, 4,488,552 by candidates, 41 = 8 * 13 * 61^2 * q by direct
  search and exact merge. `tier2_probe.py`: unmerged / fully merged roles only cover 91.5 % of the
  rest, so low merges are needed for about 0.75 % of class (d).
- HypG checked for every N < 10^12 (`hypGseg.c`, result in `hypG_1e12_result.txt`): every odd
  n <= 10^12 has a witness; largest least prime 3457 at n = 599533546359.
- `window` (ClassWindow, imports ClassMulti; 14 Dec 2026): the window theorem. n = 2^a K V, K odd
  squarefree, sigma(K^2) sigma(V) = 2^b C' with C' odd, K | C', gcd(C', V) = 1, b < a. For a window
  j0 <= j < j0 + w inside [0, b] with 2^b <= 4^j0 K, such that no prime of K V divides 2^i - 1 for
  1 <= i < w: if w > omega(V) + 2 #{x | K : x^2 does not divide C'} then n has a witness
  (m + n = sigma(2^(a+j)) 2^j C' for some j of the window). A prime of V divides at most one of the
  Mersenne numbers 2^(a+j+1) - 1 of the window, and a critical prime of K is unlucky for at most
  two j (a quadratic in 2^j). Numerical test: `window_check.py`.
- Two odd primes (paper proof, TWO_PRIMES.md): every n = 2^a p q with a > v_2((p+1)(q+1)).
  Programs: `pq_proof.py` (the case tree), `pq_mod.py` (evaluator), `pq_tree.py`, `pq_truth.py`,
  `pq_truth2.py` (real witnesses), `pq_locked_mersenne.py`, `pq_adv.py`, `pq_adv2.py` (stress).
