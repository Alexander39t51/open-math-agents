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

`A248Old` and `A248TwoAP` both define `powModAux`, so the two chains cannot be imported into one
module.
