import ThreeP

/-!
# A248008: the class "primes ≡ 2 (mod 3)" with any number of merged primes

`class_merge`: `n = E · K · V`, where `K = ∏ x ∈ X` is a product of distinct primes
`≡ 2 (mod 3)`, every prime of `V` is `≡ 2 (mod 3)`, `gcd(V, σ(V)) = 1`, `σ(V) = L u` with
`K ∣ u`, `H` is a set of more than `|X|` divisors of `L` such that no `x ∈ X` divides a
difference of two of them, and `L E ≤ K`.  Then `D₀ h - n` is a witness for some `h ∈ H`, with
`D₀ = σ(K²) u`.  The cofactor `E` is arbitrary.
-/

open ArithmeticFunction

namespace A248008

/-- A prime `y ≡ 2 (mod 3)` does not divide `σ(K²)` when `K` is a product of distinct primes. -/
lemma not_dvd_sigma_sq_prod {y : ℕ} (hy : y.Prime) (hy3 : y % 3 = 2) (X : Finset ℕ)
    (hX : ∀ x ∈ X, x.Prime) : ¬ y ∣ sigma 1 ((∏ x ∈ X, x) ^ 2) := by
  induction X using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, one_pow]
    intro h
    have h1 : sigma 1 1 = 1 := isMultiplicative_sigma.map_one
    rw [h1] at h
    exact hy.one_lt.ne' (Nat.dvd_one.1 h)
  | insert a X' ha ih =>
    have hap : a.Prime := hX a (Finset.mem_insert_self a X')
    have hX' : ∀ x ∈ X', x.Prime := fun x hx => hX x (Finset.mem_insert_of_mem hx)
    rw [Finset.prod_insert ha, mul_pow]
    have hcop : Nat.Coprime a (∏ x ∈ X', x) := by
      refine (hap.coprime_iff_not_dvd).2 ?_
      intro hd
      obtain ⟨b, hb, hab⟩ := (Prime.dvd_finset_prod_iff (Nat.prime_iff.1 hap) _).1 hd
      have : a = b := (Nat.prime_dvd_prime_iff_eq hap (hX' b hb)).1 hab
      rw [this] at ha
      exact ha hb
    rw [isMultiplicative_sigma.map_mul_of_coprime (Nat.Coprime.pow _ _ hcop), sigma_prime_sq' hap]
    intro h
    rcases (hy.dvd_mul).1 h with h1 | h1
    · exact not_dvd_cyclo_three hy hy3 h1
    · exact ih hX' h1

set_option maxHeartbeats 2000000 in
/-- **Class merge theorem.** -/
theorem class_merge {E V u L : ℕ} (X H : Finset ℕ)
    (hXp : ∀ x ∈ X, x.Prime) (hXne : X.Nonempty) (hcard : X.card < H.card)
    (hHL : ∀ h ∈ H, h ∣ L) (hHpos : ∀ h ∈ H, 0 < h)
    (hHX : ∀ x ∈ X, ∀ h ∈ H, ∀ h' ∈ H, h < h' → ¬ x ∣ h' - h)
    (hV : 0 < V) (hKV : Nat.Coprime (∏ x ∈ X, x) V) (hKE : Nat.Coprime (∏ x ∈ X, x) E)
    (hVE : Nat.Coprime V E) (hVs : Nat.Coprime V (sigma 1 V))
    (hcl : ∀ y : ℕ, y.Prime → y ∣ V → y % 3 = 2)
    (hu : sigma 1 V = L * u) (hKu : (∏ x ∈ X, x) ∣ u) (hsz : L * E ≤ ∏ x ∈ X, x) :
    ∃ m : ℕ, 0 < m ∧
      m + E * ((∏ x ∈ X, x) * V) ∣ sigma 1 (m * (E * ((∏ x ∈ X, x) * V))) := by
  set K := ∏ x ∈ X, x with hK
  have hKpos : 0 < K := Finset.prod_pos (fun x hx => (hXp x hx).pos)
  obtain ⟨x0, hx0⟩ := hXne
  have hx0K : x0 ∣ K := Finset.dvd_prod_of_mem _ hx0
  have hK2 : 2 ≤ K := le_trans (hXp x0 hx0).two_le (Nat.le_of_dvd hKpos hx0K)
  have hsV : 0 < sigma 1 V := lt_of_lt_of_le hV (self_le_sigma hV)
  have hL : 0 < L := by
    rcases Nat.eq_zero_or_pos L with h | h
    · rw [h, zero_mul] at hu; omega
    · exact h
  have hKK : K * (K * 1) = K ^ 2 := by ring
  have hVcop : Nat.Coprime V (sigma 1 (K * (K * 1))) := by
    rw [hKK]
    refine Nat.coprime_of_dvd ?_
    intro y hy hyV hys
    exact not_dvd_sigma_sq_prod hy (hcl y hy hyV) X hXp hys
  -- a prime of X divides K exactly once and nothing else in n
  have hmem : ∀ p : ℕ, p.Prime → p ∣ K → p ∈ X := by
    intro p hp hpd
    obtain ⟨b, hb, hpb⟩ := (Prime.dvd_finset_prod_iff (Nat.prime_iff.1 hp) _).1 hpd
    have : p = b := (Nat.prime_dvd_prime_iff_eq hp (hXp b hb)).1 hpb
    rw [this]; exact hb
  have hres := unified_merge_H (E := E) (k := K) (t := 1) (V := V)
    (D0 := sigma 1 (K * (K * 1)) * u) (L := L) X H hcard hKpos hHL hHpos hHX
    (by rw [mul_one]; exact hKV) (by rw [mul_one]; exact hKE) hVE hXp
    (by
      intro x hx hd
      have hxp := hXp x hx
      -- K = x * K', with x ∤ K'
      have hsplit : K = x * ∏ y ∈ X.erase x, y := by
        rw [hK, ← Finset.mul_prod_erase X (fun y => y) hx]
      have hxK' : ¬ x ∣ ∏ y ∈ X.erase x, y := by
        intro h
        obtain ⟨b, hb, hxb⟩ := (Prime.dvd_finset_prod_iff (Nat.prime_iff.1 hxp) _).1 h
        have hbX : b ∈ X := Finset.mem_of_mem_erase hb
        have : x = b := (Nat.prime_dvd_prime_iff_eq hxp (hXp b hbX)).1 hxb
        rw [← this] at hb
        exact (Finset.notMem_erase x X) hb
      have h' : x * x ∣ x * (E * (∏ y ∈ X.erase x, y) * V) := by
        have e : x * (E * (∏ y ∈ X.erase x, y) * V) = E * (K * 1) * V := by
          rw [hsplit]; ring
        rw [← pow_two, e]; exact hd
      have h'' : x ∣ E * (∏ y ∈ X.erase x, y) * V := Nat.dvd_of_mul_dvd_mul_left hxp.pos h'
      have hxKd : x ∣ K := Finset.dvd_prod_of_mem _ hx
      rcases (hxp.dvd_mul).1 h'' with h3 | h3
      · rcases (hxp.dvd_mul).1 h3 with h4 | h4
        · have := Nat.dvd_gcd hxKd h4
          rw [hKE] at this
          exact hxp.one_lt.ne' (Nat.dvd_one.1 this)
        · exact hxK' h4
      · have := Nat.dvd_gcd hxKd h3
        rw [hKV] at this
        exact hxp.one_lt.ne' (Nat.dvd_one.1 this))
    (by rw [hu]; exact dvd_of_eq (by ring))
    (Dvd.dvd.mul_left hKu _)
    (by
      intro p hp hpd
      right
      refine ⟨fun h => hp.one_lt.ne' (Nat.dvd_one.1 h), Or.inl ?_⟩
      rw [mul_one] at hpd
      exact hmem p hp hpd)
    (by
      have e : sigma 1 (K * (K * 1)) * u * L = sigma 1 (K * (K * 1)) * sigma 1 V := by
        rw [hu]; ring
      rw [e]
      exact (Nat.Coprime.mul_right hVcop hVs).symm)
    (by
      -- E K V < σ(K²) u
      have hlt : K * (K * 1) < sigma 1 (K * (K * 1)) := lt_sigma (by nlinarith)
      have hVle : V ≤ sigma 1 V := self_le_sigma hV
      have h1 : L * (E * (K * 1) * V) ≤ K * (K * 1) * V := by
        calc L * (E * (K * 1) * V) = L * E * (K * V) := by ring
          _ ≤ K * (K * V) := Nat.mul_le_mul_right _ hsz
          _ = K * (K * 1) * V := by ring
      have h2 : K * (K * 1) * V < sigma 1 (K * (K * 1)) * V := Nat.mul_lt_mul_of_pos_right hlt hV
      have h3 : sigma 1 (K * (K * 1)) * V ≤ sigma 1 (K * (K * 1)) * sigma 1 V :=
        Nat.mul_le_mul_left _ hVle
      have h4 : sigma 1 (K * (K * 1)) * sigma 1 V = L * (sigma 1 (K * (K * 1)) * u) := by
        rw [hu]; ring
      have h5 : L * (E * (K * 1) * V) < L * (sigma 1 (K * (K * 1)) * u) := by
        rw [← h4]; exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h3)
      exact Nat.lt_of_mul_lt_mul_left h5)
  obtain ⟨m, hm0, hm⟩ := hres
  refine ⟨m, hm0, ?_⟩
  have e : E * (K * 1) * V = E * (K * V) := by ring
  rw [e] at hm
  exact hm

end A248008

#print axioms A248008.class_merge
