import ClassMulti

/-!
# A248008: saturated merge with critical primes resolved by powers of two

`n = K V`, `gcd(K, V) = 1`, `σ(K²) σ(V) = K · 2^(r+1) · Q` prime to `V`.  Every prime of `K`
is 2, or divides `Q` (saturated), or lies in a set `X` of `r` primes (critical: `x ∤ Q`), each
`> 2^r`.  Then one of the `r + 1` numbers `m = σ(K²) σ(V) / 2^i - n`, `0 ≤ i ≤ r`, is a witness.

This is the algebraic input of the refined density estimate (`DENSITY_ONE.md`, part II).
For `X = ∅` it is `saturated_merge` (with `σ(K²) σ(V) / K` even).
-/

open ArithmeticFunction

namespace A248008

theorem pigeon_two_pow_merge {K V Q : ℕ} (X : Finset ℕ) (hK : 0 < K) (hV : 0 < V)
    (hKV : Nat.Coprime K V)
    (hQ : sigma 1 (K ^ 2) * sigma 1 V = K * (2 ^ (X.card + 1) * Q))
    (hprimes : ∀ p : ℕ, p.Prime → p ∣ K → p = 2 ∨ p ∣ Q ∨ p ∈ X)
    (hX : ∀ x ∈ X, x.Prime ∧ ¬ x ∣ Q ∧ 2 ^ X.card < x)
    (hcop : Nat.Coprime (sigma 1 (K ^ 2) * sigma 1 V) V)
    (hsize : V < 2 * Q) :
    ∃ m : ℕ, 0 < m ∧ m + K * V ∣ sigma 1 (m * (K * V)) := by
  set r := X.card with hr
  have hQpos : 0 < Q := by omega
  have hsplit : ∀ i ∈ Finset.range (r + 1),
      K * (2 ^ (r + 1) * Q) = K * (2 ^ (r + 1 - i) * Q) * 2 ^ i := by
    intro i hi
    have hi' : i ≤ r := by simpa [Nat.lt_succ_iff] using hi
    have : 2 ^ (r + 1) = 2 ^ (r + 1 - i) * 2 ^ i := by
      rw [← pow_add]; congr 1; omega
    rw [this]; ring
  have h := unified_fam (E := 1) (k := K) (t := 1) (V := V) X (Finset.range (r + 1))
    (fun i => K * (2 ^ (r + 1 - i) * Q)) hK
    (by positivity)
    (by rw [mul_one]; exact hKV) (Nat.coprime_one_right _) (Nat.coprime_one_right V)
    (by simp [hr])
    (by
      intro i hi
      rw [mul_one, ← pow_two, hQ, hsplit i hi]
      exact Dvd.intro _ rfl)
    (by intro i _; exact Dvd.intro _ rfl)
    (by
      intro i hi p hp hpK
      rw [mul_one] at hpK
      have hi' : i ≤ r := by simpa [Nat.lt_succ_iff] using hi
      rcases hprimes p hp hpK with rfl | hpQ | hpX
      · refine Or.inr (Or.inl ⟨by norm_num, ?_⟩)
        refine Nat.mul_dvd_mul_left K ?_
        have : (2 : ℕ) ∣ 2 ^ (r + 1 - i) := dvd_pow_self 2 (by omega)
        exact Dvd.dvd.mul_right this Q
      · refine Or.inr (Or.inl ⟨fun h => hp.one_lt.ne' (Nat.dvd_one.1 h), ?_⟩)
        exact Nat.mul_dvd_mul_left K (Dvd.dvd.mul_left hpQ _)
      · exact Or.inr (Or.inr hpX))
    (by
      -- two options are never congruent modulo K x
      have key : ∀ x ∈ X, ∀ i j : ℕ, i < j → j ≤ r →
          ¬ K * (2 ^ (r + 1 - i) * Q) ≡ K * (2 ^ (r + 1 - j) * Q) [MOD K * x] := by
        intro x hx i j hij hjr hmod
        obtain ⟨hxp, hxQ, hxbig⟩ := hX x hx
        have e : 2 ^ (r + 1 - i) = 2 ^ (r + 1 - j) * 2 ^ (j - i) := by
          rw [← pow_add]; congr 1; omega
        have hle : K * (2 ^ (r + 1 - j) * Q) ≤ K * (2 ^ (r + 1 - i) * Q) := by
          rw [e]
          have : 1 ≤ 2 ^ (j - i) := Nat.one_le_two_pow
          nlinarith [Nat.zero_le (K * (2 ^ (r + 1 - j) * Q))]
        have hd := (Nat.modEq_iff_dvd' hle).1 hmod.symm
        have hpos : 1 ≤ 2 ^ (j - i) := Nat.one_le_two_pow
        have e2 : K * (2 ^ (r + 1 - i) * Q) - K * (2 ^ (r + 1 - j) * Q)
            = K * (2 ^ (r + 1 - j) * Q * (2 ^ (j - i) - 1)) := by
          rw [e, Nat.mul_sub, Nat.mul_sub, mul_one]; congr 1; ring
        rw [e2] at hd
        have hd' : x ∣ 2 ^ (r + 1 - j) * Q * (2 ^ (j - i) - 1) :=
          Nat.dvd_of_mul_dvd_mul_left hK hd
        have hx2 : 2 < x := by
          have : 2 ^ 1 ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        rcases (Nat.Prime.dvd_mul hxp).1 hd' with h1 | h1
        · rcases (Nat.Prime.dvd_mul hxp).1 h1 with h2 | h2
          · have := (Nat.prime_dvd_prime_iff_eq hxp Nat.prime_two).1 (hxp.dvd_of_dvd_pow h2)
            omega
          · exact hxQ h2
        · have hlt : 2 ^ (j - i) ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) (by omega)
          have h1lt : 1 < 2 ^ (j - i) := Nat.one_lt_two_pow (by omega)
          have := Nat.le_of_dvd (by omega) h1
          omega
      intro x hx i hi j hj hne
      have hi' : i ≤ r := by simpa [Nat.lt_succ_iff] using hi
      have hj' : j ≤ r := by simpa [Nat.lt_succ_iff] using hj
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · exact key x hx i j hlt hj'
      · exact fun h => key x hx j i hlt hi' h.symm)
    (by
      intro i hi
      refine Nat.Coprime.coprime_dvd_left ?_ hcop
      rw [hQ, hsplit i hi]
      exact Dvd.intro _ rfl)
    (by
      intro i hi
      have hi' : i ≤ r := by simpa [Nat.lt_succ_iff] using hi
      have h2 : 2 ^ 1 ≤ 2 ^ (r + 1 - i) := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [one_mul, mul_one]
      refine Nat.mul_lt_mul_of_pos_left ?_ hK
      calc V < 2 * Q := hsize
        _ ≤ 2 ^ (r + 1 - i) * Q := Nat.mul_le_mul_right Q (by simpa using h2))
  simpa using h

end A248008

#print axioms A248008.pigeon_two_pow_merge
