import GoldbachCond

/-!
# A248008: corollaries of the conditional theorem

Under Hypothesis G (`HypG`):
* `two_pow_mul_of_hypG_of_card`: `n = 2^a R` with `R` odd has a witness as soon as `a` distinct odd
  primes divide `R` exactly once (then `2^a ∣ σ(R)`);
* `squarefree_of_hypG`: every squarefree `n` has a witness.
-/

open ArithmeticFunction

namespace A248008

/-- If `p` is an odd prime with `p ∥ R`, then `R = p k` with `p ∤ k` and `σ(R) = (p + 1) σ(k)`. -/
theorem sigma_of_exact_prime {R p : ℕ} (hp : p.Prime) (hpR : p ∣ R) (hpp : ¬ p ^ 2 ∣ R) :
    ∃ k, R = p * k ∧ ¬ p ∣ k ∧ sigma 1 R = (p + 1) * sigma 1 k := by
  obtain ⟨k, rfl⟩ := hpR
  have hk : ¬ p ∣ k := by
    intro h
    obtain ⟨t, rfl⟩ := h
    exact hpp ⟨t, by ring⟩
  refine ⟨k, rfl, hk, ?_⟩
  have hc : Nat.Coprime p k := (Nat.Prime.coprime_iff_not_dvd hp).2 hk
  rw [isMultiplicative_sigma.map_mul_of_coprime hc, sigma_one_prime hp]

/-- If every prime of the finite set `S` is odd and divides `R` exactly once, then
`2^|S| ∣ σ(R)`. -/
theorem two_pow_card_dvd_sigma (S : Finset ℕ) :
    ∀ R : ℕ, (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ∣ R ∧ ¬ p ^ 2 ∣ R) → 2 ^ S.card ∣ sigma 1 R := by
  induction S using Finset.induction_on with
  | empty => intro R _; simp
  | insert p T hpT ih =>
    intro R h
    obtain ⟨hp, hp2, hpR, hpp⟩ := h p (Finset.mem_insert_self p T)
    obtain ⟨k, rfl, hk, hs⟩ := sigma_of_exact_prime hp hpR hpp
    have hT : ∀ q ∈ T, q.Prime ∧ q ≠ 2 ∧ q ∣ k ∧ ¬ q ^ 2 ∣ k := by
      intro q hq
      obtain ⟨hq1, hq2, hqR, hqq⟩ := h q (Finset.mem_insert_of_mem hq)
      have hne : q ≠ p := fun e => hpT (e ▸ hq)
      refine ⟨hq1, hq2, ?_, fun hd => hqq (Dvd.dvd.mul_left hd p)⟩
      rcases (Nat.Prime.dvd_mul hq1).1 hqR with h1 | h1
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hq1 hp).1 h1) hne
      · exact h1
    have h1 : 2 ^ T.card ∣ sigma 1 k := ih k hT
    have h2 : 2 ∣ p + 1 := by
      rcases Nat.Prime.eq_two_or_odd hp with h | h
      · exact absurd h hp2
      · omega
    rw [Finset.card_insert_of_notMem hpT, hs, pow_succ, mul_comm (2 ^ T.card) 2]
    exact Nat.mul_dvd_mul h2 h1

/-- Under Hypothesis G: `n = 2^a R`, `R` odd, has a witness as soon as `a` distinct odd primes
divide `R` exactly once. -/
theorem two_pow_mul_of_hypG_of_card (hG : HypG) {a R : ℕ} (hodd : Odd R) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p ∣ R ∧ ¬ p ^ 2 ∣ R) (hcard : a ≤ S.card) :
    ∃ m : ℕ, 0 < m ∧ m + 2 ^ a * R ∣ sigma 1 (m * (2 ^ a * R)) := by
  apply two_pow_mul_odd_of_hypG hG hodd
  have h : 2 ^ S.card ∣ sigma 1 R := by
    apply two_pow_card_dvd_sigma S R
    intro p hp
    obtain ⟨h1, h2, h3⟩ := hS p hp
    refine ⟨h1, ?_, h2, h3⟩
    rintro rfl
    obtain ⟨t, rfl⟩ := hodd
    omega
  exact dvd_trans (pow_dvd_pow 2 hcard) h

/-- Under Hypothesis G every squarefree `n` has a witness. -/
theorem squarefree_of_hypG (hG : HypG) {n : ℕ} (hn : Squarefree n) :
    ∃ m : ℕ, 0 < m ∧ m + n ∣ sigma 1 (m * n) := by
  rcases Nat.even_or_odd n with he | ho
  · obtain ⟨R, rfl⟩ := even_iff_two_dvd.1 he
    have hR : Odd R := by
      rcases Nat.even_or_odd R with h | h
      · obtain ⟨t, rfl⟩ := even_iff_two_dvd.1 h
        have : IsUnit 2 := hn 2 ⟨t, by ring⟩
        simp at this
      · exact h
    by_cases h1 : R = 1
    · subst h1
      exact ⟨1, by norm_num, by decide +kernel⟩
    · have hp : (R.minFac).Prime := Nat.minFac_prime h1
      have hpR : R.minFac ∣ R := Nat.minFac_dvd R
      have hpp : ¬ R.minFac ^ 2 ∣ R := by
        intro hd
        have : IsUnit R.minFac := hn R.minFac (by
          rw [← pow_two]; exact Dvd.dvd.mul_left hd 2)
        exact hp.ne_one (Nat.isUnit_iff.1 this)
      have := two_pow_mul_of_hypG_of_card hG (a := 1) hR {R.minFac}
        (by intro p hp'; rw [Finset.mem_singleton] at hp'; subst hp'; exact ⟨hp, hpR, hpp⟩)
        (by simp)
      simpa using this
  · exact odd_of_hypG hG ho

end A248008
