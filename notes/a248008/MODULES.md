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
