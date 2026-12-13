import ClassPP

/-!
# A248008: one under-saturated prime power

`under_merge`: `n = E ℓ^a K V` (pairwise coprime, `ℓ` prime), `D' ∣ σ(K²) σ(V)` with `K ∣ D'`,
and `ℓ^b ∥ D'` with `b < a`.  Then `m = σ(ℓ^(a+b)) D' - n` is exactly divisible by `ℓ^b`, and it
is a witness as soon as every prime of `K` is saturated for `D = σ(ℓ^(a+b)) D'`
(`K p ∣ D`), `gcd(D, V) = 1` and `n < D`.  Here `m n = ℓ^(a+b) K² V w`.

This is the case `c = b` of `exact_merge` (Lemma D): the valuation `c` of `D' + (ℓ - 1) n` is
forced to be `b` because `b < a`.  `b = 0` says that `ℓ^a` is unmerged; `b ≥ 1` is the new case
(e.g. `4 ∥ n` with `2 ∥ σ(V)`: then `m n` contains `2³`, `D = 15 D'`).  The case `b = a`
(a critical prime power) is not covered: there `c` depends on `n`.
-/

open ArithmeticFunction

namespace A248008

theorem under_merge {E l a b K V D' : ℕ} (hl : l.Prime) (hK : 0 < K) (hb : b < a)
    (hlE : ¬ l ∣ E) (hlK : ¬ l ∣ K) (hlV : ¬ l ∣ V)
    (hKV : Nat.Coprime K V) (hKE : Nat.Coprime K E) (hVE : Nat.Coprime V E)
    (hDd : D' ∣ sigma 1 (K ^ 2) * sigma 1 V) (hKD : K ∣ D')
    (hb1 : l ^ b ∣ D') (hb2 : ¬ l ^ (b + 1) ∣ D')
    (hsat : ∀ p : ℕ, p.Prime → p ∣ K → K * p ∣ sigma 1 (l ^ (a + b)) * D')
    (hcop : Nat.Coprime (sigma 1 (l ^ (a + b)) * D') V)
    (hsize : E * l ^ a * K * V < sigma 1 (l ^ (a + b)) * D') :
    ∃ m : ℕ, 0 < m ∧ m + E * l ^ a * K * V ∣ sigma 1 (m * (E * l ^ a * K * V)) := by
  have hn : ∀ j, j ≤ a → l ^ j ∣ (l - 1) * (E * l ^ a * K * V) := fun j hj =>
    dvd_mul_of_dvd_right
      (((dvd_mul_of_dvd_right (pow_dvd_pow l hj) E).mul_right K).mul_right V) _
  have h := exact_merge (E := E) (l := l) (a := a) (c := b) (k := K) (t := 1) (V := V)
    (D' := D') hl hK hlE (by rwa [mul_one]) hlV (by rwa [mul_one]) (by rwa [mul_one]) hVE
    (by rw [mul_one, ← pow_two]; exact hDd) hKD
    (by rw [mul_one]; exact dvd_add hb1 (hn b hb.le))
    (by
      rw [mul_one]
      intro h
      have h1 := Nat.dvd_sub h (hn (b + 1) hb)
      rw [Nat.add_sub_cancel] at h1
      exact hb2 h1)
    (by
      intro p hp hpK
      rw [mul_one] at hpK
      exact Or.inr ⟨fun h1 => hp.one_lt.ne' (Nat.dvd_one.1 h1), hsat p hp hpK⟩)
    hcop (by rw [mul_one]; exact hsize)
  rwa [mul_one] at h

end A248008

#print axioms A248008.under_merge
