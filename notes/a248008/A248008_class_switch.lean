import SwitchH
import ClassMerge

/-!
# A248008: total collision in the class `≡ 5 (mod 6)`, any number of merged primes

`class_switch`: `n = R̄ · K · r`, all primes `≡ 5 (mod 6)`, `K = ∏ X`, `R̄ = ∏ R`, every prime of
`X ∪ R` divides `r + 1` (those of `R` exactly once), every prime of `R` is smaller than every
prime of `X`, `|X| ≤ |R| + 1` and `2 R̄ ≤ K`.  Then `n` has a witness.

Options: `m + n = σ(K²)(r+1)`, `σ(K²)(r+1)/2`, and `σ(K²)(r+1)(y+1)/y` for `y ∈ R`
(`|R| + 2` options against `|X|` critical primes).  Splitting the merged primes into an upper
half `X` and a lower half `R` always satisfies the hypotheses, so the number of merged primes is
unbounded.
-/

open ArithmeticFunction

namespace A248008

open PQR in
set_option maxHeartbeats 4000000 in
theorem class_switch {r u : ℕ} (X R : Finset ℕ) (hr : r.Prime) (hr3 : r % 3 = 2)
    (hXp : ∀ x ∈ X, x.Prime) (hRp : ∀ y ∈ R, y.Prime)
    (hX6 : ∀ x ∈ X, x % 6 = 5) (hR6 : ∀ y ∈ R, y % 6 = 5)
    (hXR : ∀ x ∈ X, ∀ y ∈ R, y < x)
    (hu : r + 1 = 2 * ((∏ y ∈ R, y) * u))
    (hXu : (∏ x ∈ X, x) ∣ u) (hRu : ∀ y ∈ R, ¬ y ∣ u)
    (hcard : X.card ≤ R.card + 1)
    (hsize : 2 * ∏ y ∈ R, y ≤ ∏ x ∈ X, x) :
    ∃ m : ℕ, 0 < m ∧
      m + (∏ y ∈ R, y) * (∏ x ∈ X, x) * r ∣ sigma 1 (m * ((∏ y ∈ R, y) * (∏ x ∈ X, x) * r)) := by
  obtain ⟨K, hK⟩ : ∃ K, K = ∏ x ∈ X, x := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = ∏ y ∈ R, y := ⟨_, rfl⟩
  rw [← hK] at hXu hsize ⊢
  have hKpos : 0 < K := by rw [hK]; exact Finset.prod_pos (fun x hx => (hXp x hx).pos)
  have hPpos : 0 < P := by rw [hP]; exact Finset.prod_pos (fun y hy => (hRp y hy).pos)
  have hupos : 0 < u := by
    rcases Nat.eq_zero_or_pos u with h | h
    · rw [h] at hu; simp at hu
    · exact h
  have hr5 : 5 ≤ r := by
    have := hr.two_le
    by_contra hlt
    have hr4 : r ≤ 4 := by omega
    interval_cases r
    · omega
    · omega
    · omega
  have hmem : ∀ p : ℕ, p.Prime → p ∣ K → p ∈ X := by
    intro p hp hpd
    rw [hK] at hpd
    obtain ⟨b, hb, hpb⟩ := (Prime.dvd_finset_prod_iff (Nat.prime_iff.1 hp) _).1 hpd
    have : p = b := (Nat.prime_dvd_prime_iff_eq hp (hXp b hb)).1 hpb
    rw [this]; exact hb
  have hxK : ∀ x ∈ X, x ∣ K := fun x hx => by rw [hK]; exact Finset.dvd_prod_of_mem _ hx
  have hyP : ∀ y ∈ R, y ∣ P := fun y hy => by rw [hP]; exact Finset.dvd_prod_of_mem _ hy
  -- every prime of `X ∪ R` divides `r + 1`, hence differs from `r`
  have hx_r1 : ∀ x ∈ X, x ∣ r + 1 := fun x hx => by
    rw [hu, ← hP]; exact (((hxK x hx).trans hXu).mul_left P).mul_left 2
  have hy_r1 : ∀ y ∈ R, y ∣ r + 1 := fun y hy => by
    rw [hu, ← hP]; exact ((hyP y hy).mul_right u).mul_left 2
  have rr := not_dvd_succ_self hr.two_le
  have hxr : ∀ x ∈ X, x ≠ r := fun x hx e => rr (e ▸ hx_r1 x hx)
  have hyr : ∀ y ∈ R, y ≠ r := fun y hy e => rr (e ▸ hy_r1 y hy)
  have cKr : Nat.Coprime K r := by
    rw [hK]
    exact Nat.Coprime.prod_left (fun x hx => (Nat.coprime_primes (hXp x hx) hr).2 (hxr x hx))
  have hsK : ¬ r ∣ sigma 1 (K ^ 2) := by rw [hK]; exact not_dvd_sigma_sq_prod hr hr3 X hXp
  have hKsq : K ^ 2 < sigma 1 (K ^ 2) := by
    have hK2 : 2 ≤ K := by
      have : 2 * P ≤ K := by rw [hP]; exact hsize
      omega
    exact lt_sigma (by nlinarith)
  have hres := switch_merge_H (E := 1) (K := K) (V := r) (U := sigma 1 (K ^ 2) * (2 * u))
    (D0 := sigma 1 (K ^ 2) * (P * u)) (L := 2) X R ({1, 2} : Finset ℕ) hRp hXp
    (by rw [Finset.card_pair (by norm_num)]; omega) (by norm_num)
    (by
      intro h hh
      simp only [Finset.mem_insert, Finset.mem_singleton] at hh
      rcases hh with rfl | rfl <;> norm_num)
    (by
      intro h hh
      simp only [Finset.mem_insert, Finset.mem_singleton] at hh
      rcases hh with rfl | rfl <;> norm_num)
    cKr (Nat.coprime_one_right _) (Nat.coprime_one_right _)
    (by
      intro y hy
      rw [hK]
      refine Nat.Coprime.prod_right (fun x hx => ?_)
      exact (Nat.coprime_primes (hRp y hy) (hXp x hx)).2 (by have := hXR x hx y hy; omega))
    (fun y hy => (Nat.coprime_primes (hRp y hy) hr).2 (hyr y hy))
    (fun y hy => Nat.coprime_one_right _)
    (by
      intro y hy
      refine (cop hr ?_).symm
      intro hd
      have h1 := Nat.le_of_dvd (Nat.succ_pos y) hd
      have h2 : y ≤ P := Nat.le_of_dvd hPpos (hyP y hy)
      have h3 : P ≤ P * u := Nat.le_mul_of_pos_right P hupos
      rw [← hP] at hu
      omega)
    (by
      intro y hy
      have hyp := hRp y hy
      have h6 := hR6 y hy
      refine ndvd_mul hyp ?_ (ndvd_mul hyp ?_ (hRu y hy))
      · rw [hK]; exact not_dvd_sigma_sq_prod hyp (by omega) X hXp
      · exact ndvd_prime hyp Nat.prime_two (by omega))
    (by rw [← hP]; ring)
    (by
      rw [sigma_p hr, hu, ← hP]
      exact dvd_of_eq (by ring))
    (hXu.mul_left P |>.mul_left _)
    (by
      have e : sigma 1 (K ^ 2) * (P * u) * 2 = sigma 1 (K ^ 2) * (r + 1) := by
        rw [hu, ← hP]; ring
      rw [e]
      exact (cop hr (ndvd_mul hr hsK rr)).symm)
    (by
      -- `n < D₀`
      rw [← hP]
      have h1 : 2 * (1 * P * K * r) ≤ K ^ 2 * r := by
        have : 2 * P ≤ K := by rw [hP]; exact hsize
        calc 2 * (1 * P * K * r) = (2 * P) * (K * r) := by ring
          _ ≤ K * (K * r) := Nat.mul_le_mul_right _ this
          _ = K ^ 2 * r := by ring
      have h2 : K ^ 2 * r < sigma 1 (K ^ 2) * (r + 1) :=
        Nat.mul_lt_mul_of_lt_of_le hKsq (Nat.le_succ r) (Nat.succ_pos r)
      have e : sigma 1 (K ^ 2) * (r + 1) = 2 * (sigma 1 (K ^ 2) * (P * u)) := by
        rw [hu, ← hP]; ring
      rw [e] at h2
      omega)
    (fun p hp hpK => Or.inl (hmem p hp hpK))
    (by
      intro x hxp hxd
      have hx := hmem x hxp hxd
      have hsplit : K = x * ∏ z ∈ X.erase x, z := by
        rw [hK, ← Finset.mul_prod_erase X (fun z => z) hx]
      have hxK' : ¬ x ∣ ∏ z ∈ X.erase x, z := by
        intro h
        obtain ⟨b, hb, hxb⟩ := (Prime.dvd_finset_prod_iff (Nat.prime_iff.1 hxp) _).1 h
        have hbX : b ∈ X := Finset.mem_of_mem_erase hb
        have : x = b := (Nat.prime_dvd_prime_iff_eq hxp (hXp b hbX)).1 hxb
        rw [← this] at hb
        exact (Finset.notMem_erase x X) hb
      have hxP : ¬ x ∣ ∏ y ∈ R, y := by
        intro h
        obtain ⟨b, hb, hxb⟩ := (Prime.dvd_finset_prod_iff (Nat.prime_iff.1 hxp) _).1 h
        have : x = b := (Nat.prime_dvd_prime_iff_eq hxp (hRp b hb)).1 hxb
        have := hXR x hx b hb
        omega
      have e : 1 * (∏ y ∈ R, y) * K * r = x * ((∏ y ∈ R, y) * (∏ z ∈ X.erase x, z) * r) := by
        rw [hsplit]; ring
      rw [e]
      exact not_sq hxp (ndvd_mul hxp (ndvd_mul hxp hxP hxK') (ndvd_prime hxp hr (hxr x hx))))
    hxK
    (by
      intro x hx h hh h' hh' hlt hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hh hh'
      have hx6 := hX6 x hx
      have hle := Nat.le_of_dvd (by omega) hd
      rcases hh with rfl | rfl <;> rcases hh' with rfl | rfl <;> omega)
    (by
      intro x hx y hy y' hy' hlt hd
      have := hXR x hx y' hy'
      have hle := Nat.le_of_dvd (by omega) hd
      omega)
    (by
      intro x hx h hh y hy hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hh
      have hx6 := hX6 x hx
      have hy6 := hR6 y hy
      have hlt := hXR x hx y hy
      rcases hh with rfl | rfl
      · -- `x ∣ y + 2`
        have e : 2 * (y + 1) - 1 * y = y + 2 := by omega
        rw [e] at hd
        have hle := Nat.le_of_dvd (by omega) hd
        omega
      · have e : 2 * (y + 1) - 2 * y = 2 := by omega
        rw [e] at hd
        have hle := Nat.le_of_dvd (by omega) hd
        omega)
  obtain ⟨m, hm0, hm⟩ := hres
  refine ⟨m, hm0, ?_⟩
  rw [one_mul] at hm
  exact hm

end A248008

#print axioms A248008.class_switch
