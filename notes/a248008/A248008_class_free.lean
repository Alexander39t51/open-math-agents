import ClassAll

/-!
# A248008: odd squarefree `n` without the condition `≡ 2 (mod 3)`

`class_all` needed every prime of `n` to be `≡ 5 (mod 6)`.  The residue mod `3` was used only to
get `p ∤ w² + w + 1` for primes `p, w` of `n`, and to have the divisor options `1, 2, 3` of
`L = 6`.  Here the first is a hypothesis and the second is replaced by `L = 4`, options `1, 2, 4`,
switch factor `c = 2`.

`class_free`: let `P` be a finite nonempty set of primes `≥ 5` such that
* (H*) no `p ∈ P` divides `q² + q + 1` for another `q ∈ P`, and
* the largest prime `q` of `P` is `≡ 3 (mod 4)`, or some other prime of `P` does not divide
  `q + 1`.
Then `n = ∏ P` has a witness.  No condition on the collisions `x ∣ y + 1`, and no condition
mod `3`.  Left out (with H*): `q ≡ 1 (mod 4)` and every other prime of `n` divides `q + 1`.

The largest prime is always in the kernel of the collision graph; the second condition gives
`4 ∣ σ(V)` (either `4 ∣ q + 1`, or the kernel has two primes).

`class_free_kernel` is the sharper form with the kernel `T` as data: H* is needed only for
`q ∉ T`, i.e. a prime of `n` may divide `z² + z + 1` for a kernel prime `z` (kernel primes are
not squared in `m n`).  Up to `3 · 10⁶` this covers 97.2 % of the squarefree `n` coprime to `6`
with at least two prime factors.  It also allows `2` and `3` in `n` as saturated primes
(`x² ∣ σ(V)`; `16 ∣ σ(V)` for `2` when there is a critical prime), and the case of no critical
prime at all needs nothing but H* (`m = σ(K²) σ(V) - n`).
A critical prime `x ≥ 5` cannot divide `2 - 1`, `4 - 1`, `4 - 2`, and for a switched `y < x`
(both odd) it cannot divide `8 - h y`, `h ∈ {1, 2, 4}`: `|8 - h y| < 4 x` and parity.
-/

open ArithmeticFunction

namespace A248008

lemma not_dvd_sigma_sq_prod_of {y : ℕ} (hy : y.Prime) (X : Finset ℕ)
    (hX : ∀ x ∈ X, x.Prime) (hyX : ∀ x ∈ X, ¬ y ∣ x ^ 2 + x + 1) :
    ¬ y ∣ sigma 1 ((∏ x ∈ X, x) ^ 2) := by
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
    · exact hyX a (Finset.mem_insert_self a X') h1
    · exact ih hX' (fun x hx => hyX x (Finset.mem_insert_of_mem hx)) h1

lemma coprime_four_of_odd {x : ℕ} (hx : x.Prime) (h2 : x % 2 = 1) : Nat.Coprime x 4 := by
  have h : Nat.Coprime x 2 := (Nat.coprime_primes hx Nat.prime_two).2 (by omega)
  rw [show (4 : ℕ) = 2 * 2 by norm_num]
  exact Nat.Coprime.mul_right h h

open PQR in
set_option maxHeartbeats 4000000 in
/-- The universal switch with `L = 4`, `c = 2`, divisor options `1, 2, 4`. -/
theorem fclass_univ {V u : ℕ} (W X R : Finset ℕ) (hV : 0 < V)
    (hVs : Nat.Coprime V (sigma 1 V))
    (hVW : ∀ p : ℕ, p.Prime → p ∣ V → ∀ x ∈ W, ¬ p ∣ x ^ 2 + x + 1)
    (hRW : ∀ y ∈ R, ∀ x ∈ W, ¬ y ∣ x ^ 2 + x + 1)
    (hXW : X ⊆ W)
    (hWV : ∀ x ∈ W, Nat.Coprime x V) (hRV : ∀ y ∈ R, Nat.Coprime y V)
    (h2V : Nat.Coprime 2 V)
    (hWp : ∀ x ∈ W, x.Prime) (hRp : ∀ y ∈ R, y.Prime)
    (hX5 : ∀ x ∈ X, x % 2 = 1 ∧ 5 ≤ x) (hR5 : ∀ y ∈ R, y % 2 = 1 ∧ 5 ≤ y)
    (hXR : ∀ x ∈ X, ∀ y ∈ R, y < x)
    (hu : sigma 1 V = 4 * ((∏ y ∈ R, y) * u))
    (hWu : (∏ x ∈ W, x) ∣ u) (hsat : ∀ x ∈ W, x ∉ X → x ^ 2 ∣ u) (hRu : ∀ y ∈ R, ¬ y ∣ u)
    (hcard : X.card ≤ R.card + 2)
    (hsize : 4 * ∏ y ∈ R, y ≤ ∏ x ∈ W, x)
    (hsizeR : ∀ y ∈ R, (∏ y ∈ R, y) * y ≤ ∏ x ∈ W, x) :
    ∃ m : ℕ, 0 < m ∧
      m + (∏ y ∈ R, y) * (∏ x ∈ W, x) * V ∣ sigma 1 (m * ((∏ y ∈ R, y) * (∏ x ∈ W, x) * V)) := by
  obtain ⟨K, hK⟩ : ∃ K, K = ∏ x ∈ W, x := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = ∏ y ∈ R, y := ⟨_, rfl⟩
  rw [← hK] at hWu hsize hsizeR ⊢
  have hKpos : 0 < K := by rw [hK]; exact Finset.prod_pos (fun x hx => (hWp x hx).pos)
  have hPpos : 0 < P := by rw [hP]; exact Finset.prod_pos (fun y hy => (hRp y hy).pos)
  have hsVpos : 0 < sigma 1 V := lt_of_lt_of_le hV (self_le_sigma hV)
  have hmem : ∀ p : ℕ, p.Prime → p ∣ K → p ∈ W := by
    intro p hp hpd
    rw [hK] at hpd
    obtain ⟨b, hb, hpb⟩ := (Prime.dvd_finset_prod_iff (Nat.prime_iff.1 hp) _).1 hpd
    have : p = b := (Nat.prime_dvd_prime_iff_eq hp (hWp b hb)).1 hpb
    rw [this]; exact hb
  have hxK : ∀ x ∈ W, x ∣ K := fun x hx => by rw [hK]; exact Finset.dvd_prod_of_mem _ hx
  have hyP : ∀ y ∈ R, y ∣ P := fun y hy => by rw [hP]; exact Finset.dvd_prod_of_mem _ hy
  have cKV : Nat.Coprime K V := by
    rw [hK]; exact Nat.Coprime.prod_left (fun x hx => hWV x hx)
  have cVsK : Nat.Coprime V (sigma 1 (K ^ 2)) := by
    refine Nat.coprime_of_dvd ?_
    intro p hp hpV hps
    rw [hK] at hps
    exact not_dvd_sigma_sq_prod_of hp W hWp (hVW p hp hpV) hps
  have hKsq : K ^ 2 < sigma 1 (K ^ 2) := by
    have hK2 : 2 ≤ K := by
      have : 4 * P ≤ K := by rw [hP]; exact hsize
      omega
    exact lt_sigma (by nlinarith)
  have hres := switch_merge_c (E := 1) (K := K) (V := V) (U := sigma 1 (K ^ 2) * (4 * u))
    (D0 := sigma 1 (K ^ 2) * (P * u)) (L := 4) (c := 2) X R ({1, 2, 4} : Finset ℕ) hRp
    (fun x hx => hWp x (hXW hx))
    (by rw [show ({1, 2, 4} : Finset ℕ).card = 3 by decide]; omega) (by norm_num)
    (by
      intro h hh
      simp only [Finset.mem_insert, Finset.mem_singleton] at hh
      rcases hh with rfl | rfl | rfl <;> norm_num)
    (by
      intro h hh
      simp only [Finset.mem_insert, Finset.mem_singleton] at hh
      rcases hh with rfl | rfl | rfl <;> norm_num)
    cKV (Nat.coprime_one_right _) (Nat.coprime_one_right _)
    (by
      intro y hy
      rw [hK]
      refine Nat.Coprime.prod_right (fun x hx => ?_)
      refine (Nat.coprime_primes (hRp y hy) (hWp x hx)).2 ?_
      intro heq
      exact hRu y hy (by rw [heq]; exact (hxK x hx).trans hWu))
    hRV
    (fun y hy => Nat.coprime_one_right _)
    (fun y hy => Nat.dvd_of_mod_eq_zero (by have := hR5 y hy; omega))
    h2V
    (by
      intro y hy
      have hyp := hRp y hy
      have h5 := hR5 y hy
      refine ndvd_mul hyp ?_ (ndvd_mul hyp ?_ (hRu y hy))
      · rw [hK]; exact not_dvd_sigma_sq_prod_of hyp W hWp (hRW y hy)
      · intro h
        have := Nat.le_of_dvd (by norm_num) h
        omega)
    (by rw [← hP]; ring)
    (by
      rw [hu, ← hP]
      exact dvd_of_eq (by ring))
    (hWu.mul_left P |>.mul_left _)
    (by
      have e : sigma 1 (K ^ 2) * (P * u) * 4 = sigma 1 (K ^ 2) * sigma 1 V := by
        rw [hu, ← hP]; ring
      rw [e]
      exact (Nat.Coprime.mul_right cVsK hVs).symm)
    (by
      -- `n < D₀`
      rw [← hP]
      have h1 : 4 * (1 * P * K * V) ≤ K ^ 2 * V := by
        have : 4 * P ≤ K := by rw [hP]; exact hsize
        calc 4 * (1 * P * K * V) = (4 * P) * (K * V) := by ring
          _ ≤ K * (K * V) := Nat.mul_le_mul_right _ this
          _ = K ^ 2 * V := by ring
      have h2 : K ^ 2 * V < sigma 1 (K ^ 2) * sigma 1 V :=
        Nat.mul_lt_mul_of_lt_of_le hKsq (self_le_sigma hV) hsVpos
      have e : sigma 1 (K ^ 2) * sigma 1 V = 4 * (sigma 1 (K ^ 2) * (P * u)) := by
        rw [hu, ← hP]; ring
      rw [e] at h2
      omega)
    (by
      intro y hy
      rw [← hP]
      have hPy : P * y ≤ K := by rw [hP]; exact hsizeR y hy
      have h1 : 1 * P * K * V * y ≤ K ^ 2 * V := by
        calc 1 * P * K * V * y = (P * y) * (K * V) := by ring
          _ ≤ K * (K * V) := Nat.mul_le_mul_right _ hPy
          _ = K ^ 2 * V := by ring
      have h2 : K ^ 2 * V < sigma 1 (K ^ 2) * sigma 1 V :=
        Nat.mul_lt_mul_of_lt_of_le hKsq (self_le_sigma hV) hsVpos
      have e : sigma 1 (K ^ 2) * (P * u) * 4 * 2 = 2 * (sigma 1 (K ^ 2) * sigma 1 V) := by
        rw [hu, ← hP]; ring
      rw [e]
      omega)
    (by
      intro p hp hpK
      by_cases hpX : p ∈ X
      · exact Or.inl hpX
      · exact Or.inr (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (hsat p (hmem p hp hpK) hpX) _) _))
    (by
      intro x hxp hxd
      have hx := hmem x hxp hxd
      have hsplit : K = x * ∏ z ∈ W.erase x, z := by
        rw [hK, ← Finset.mul_prod_erase W (fun z => z) hx]
      have hxK' : ¬ x ∣ ∏ z ∈ W.erase x, z := by
        intro h
        obtain ⟨b, hb, hxb⟩ := (Prime.dvd_finset_prod_iff (Nat.prime_iff.1 hxp) _).1 h
        have hbX : b ∈ W := Finset.mem_of_mem_erase hb
        have : x = b := (Nat.prime_dvd_prime_iff_eq hxp (hWp b hbX)).1 hxb
        rw [← this] at hb
        exact (Finset.notMem_erase x W) hb
      have hxP : ¬ x ∣ ∏ y ∈ R, y := by
        intro h
        obtain ⟨b, hb, hxb⟩ := (Prime.dvd_finset_prod_iff (Nat.prime_iff.1 hxp) _).1 h
        have : x = b := (Nat.prime_dvd_prime_iff_eq hxp (hRp b hb)).1 hxb
        exact hRu b hb (by rw [← this]; exact (hxK x hx).trans hWu)
      have e : 1 * (∏ y ∈ R, y) * K * V = x * ((∏ y ∈ R, y) * (∏ z ∈ W.erase x, z) * V) := by
        rw [hsplit]; ring
      rw [e]
      exact not_sq hxp (ndvd_mul hxp (ndvd_mul hxp hxP hxK')
        ((hxp.coprime_iff_not_dvd).1 (hWV x hx))))
    (fun x hx => hxK x (hXW hx))
    (by
      intro x hx h hh h' hh' hlt hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hh hh'
      have hx5 := hX5 x hx
      have hle := Nat.le_of_dvd (by omega) hd
      rcases hh with rfl | rfl | rfl <;> rcases hh' with rfl | rfl | rfl <;> omega)
    (by
      intro x hx y hy y' hy' hlt hd
      have := hXR x hx y' hy'
      have hle := Nat.le_of_dvd (by omega) hd
      omega)
    (by
      intro x hx h hh y hy hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hh
      have hx5 := hX5 x hx
      have hy5 := hR5 y hy
      have hlt := hXR x hx y hy
      obtain ⟨k, hk⟩ := hd
      have hk3 : k ≤ 3 := by
        by_contra hcon
        have h4 : x * 4 ≤ x * k := Nat.mul_le_mul_left x (by omega)
        rcases hh with rfl | rfl | rfl <;> omega
      rcases hh with rfl | rfl | rfl <;> interval_cases k <;> omega)
  obtain ⟨m, hm0, hm⟩ := hres
  refine ⟨m, hm0, ?_⟩
  rw [one_mul] at hm
  exact hm

/-- A kernel of the collision graph `x → y ⇔ x ∣ y + 1` on odd numbers `≥ 3`; it contains the
largest element. -/
lemma kernel_exists_odd (P : Finset ℕ) (h3 : ∀ p ∈ P, p % 2 = 1 ∧ 3 ≤ p) :
    ∃ T : Finset ℕ, T ⊆ P ∧ (∀ z ∈ T, ∀ w ∈ T, ¬ z ∣ w + 1) ∧
      (∀ x ∈ P, x ∉ T → ∃ z ∈ T, x ∣ z + 1) ∧ (∀ p ∈ P, (∀ q ∈ P, q ≤ p) → p ∈ T) := by
  classical
  revert h3
  refine Finset.induction_on_min P ?_ ?_
  · intro _
    exact ⟨∅, Finset.Subset.refl _, fun z hz => absurd hz (Finset.notMem_empty z),
      fun x hx => absurd hx (Finset.notMem_empty x),
      fun x hx => absurd hx (Finset.notMem_empty x)⟩
  · intro a s ha ih h3
    obtain ⟨T, hTs, hind, habs, hmaxT⟩ := ih (fun p hp => h3 p (Finset.mem_insert_of_mem hp))
    have ha3 := h3 a (Finset.mem_insert_self a s)
    by_cases hex : ∃ z ∈ T, a ∣ z + 1
    · refine ⟨T, hTs.trans (Finset.subset_insert a s), hind, ?_, ?_⟩
      · intro x hx hxT
        rcases Finset.mem_insert.1 hx with hxa | hxs
        · rw [hxa]; exact hex
        · exact habs x hxs hxT
      · intro p hp hmax
        rcases Finset.mem_insert.1 hp with hpa | hps
        · obtain ⟨z, hz, _⟩ := hex
          have h1 := ha z (hTs hz)
          have h2 := hmax z (Finset.mem_insert_of_mem (hTs hz))
          omega
        · exact hmaxT p hps (fun q hq => hmax q (Finset.mem_insert_of_mem hq))
    · refine ⟨insert a T, Finset.insert_subset_insert a hTs, ?_, ?_, ?_⟩
      · intro z hz w hw hd
        rcases Finset.mem_insert.1 hz with hza | hzT <;>
          rcases Finset.mem_insert.1 hw with hwa | hwT
        · rw [hza, hwa] at hd
          have h1 := (Nat.dvd_add_right (dvd_refl a)).1 hd
          have h2 := Nat.dvd_one.1 h1
          omega
        · rw [hza] at hd
          exact hex ⟨w, hwT, hd⟩
        · rw [hwa] at hd
          have hlt := ha z (hTs hzT)
          have hz3 := h3 z (Finset.mem_insert_of_mem (hTs hzT))
          have hle := Nat.le_of_dvd (by omega) hd
          omega
        · exact hind z hzT w hwT hd
      · intro x hx hxT
        rcases Finset.mem_insert.1 hx with hxa | hxs
        · rw [hxa] at hxT
          exact absurd (Finset.mem_insert_self _ T) hxT
        · obtain ⟨z, hz, hd⟩ := habs x hxs (fun h => hxT (Finset.mem_insert_of_mem h))
          exact ⟨z, Finset.mem_insert_of_mem hz, hd⟩
      · intro p hp hmax
        rcases Finset.mem_insert.1 hp with hpa | hps
        · rw [hpa]; exact Finset.mem_insert_self a T
        · exact Finset.mem_insert_of_mem
            (hmaxT p hps (fun q hq => hmax q (Finset.mem_insert_of_mem hq)))

open PQR in
set_option maxHeartbeats 2000000 in
/-- `n = (∏ M) (∏ S) V`: critical primes `M ≠ ∅` (odd, `≥ 5`), saturated primes `S` (any primes,
`2` and `3` included, with `4 x² ∣ σ(V)`), `4 ∣ σ(V)`. -/
theorem fclass_total {V : ℕ} (M S : Finset ℕ) (hV : 0 < V)
    (hVs : Nat.Coprime V (sigma 1 V)) (h4 : 4 ∣ sigma 1 V) (h2V : Nat.Coprime 2 V)
    (hVW : ∀ p : ℕ, p.Prime → p ∣ V → ∀ x ∈ M ∪ S, ¬ p ∣ x ^ 2 + x + 1)
    (hMW : ∀ y ∈ M, ∀ x ∈ M ∪ S, ¬ y ∣ x ^ 2 + x + 1)
    (hMS : Disjoint M S)
    (hMp : ∀ x ∈ M, x.Prime) (hM5 : ∀ x ∈ M, x % 2 = 1 ∧ 5 ≤ x) (hMV : ∀ x ∈ M, Nat.Coprime x V)
    (hM1 : ∀ x ∈ M, x ∣ sigma 1 V)
    (hM2 : ∀ x ∈ M, ¬ x ^ 2 ∣ sigma 1 V)
    (hSp : ∀ x ∈ S, x.Prime) (hSV : ∀ x ∈ S, Nat.Coprime x V)
    (hS4 : ∀ x ∈ S, 4 * x ^ 2 ∣ sigma 1 V) (hne : M.Nonempty) :
    ∃ m : ℕ, 0 < m ∧ m + (∏ x ∈ M, x) * (∏ x ∈ S, x) * V ∣
      sigma 1 (m * ((∏ x ∈ M, x) * (∏ x ∈ S, x) * V)) := by
  classical
  rcases Nat.lt_or_ge M.card 2 with hsmall | hbig
  · -- at most one critical prime: no switch
    have hW : ∏ x ∈ M ∪ S, x = (∏ x ∈ M, x) * ∏ x ∈ S, x := Finset.prod_union hMS
    obtain ⟨u, hu⟩ := h4
    have hWp : ∀ x ∈ M ∪ S, x.Prime := by
      intro x hx
      rcases Finset.mem_union.1 hx with h | h
      · exact hMp x h
      · exact hSp x h
    have hWV : ∀ x ∈ M ∪ S, Nat.Coprime x V := by
      intro x hx
      rcases Finset.mem_union.1 hx with h | h
      · exact hMV x h
      · exact hSV x h
    have hc4 : ∀ x ∈ M, Nat.Coprime x 4 := fun x hx =>
      coprime_four_of_odd (hMp x hx) (hM5 x hx).1
    have hMu : ∀ x ∈ M, x ∣ u := fun x hx =>
      (hc4 x hx).dvd_of_dvd_mul_left (by rw [← hu]; exact hM1 x hx)
    have hSu : ∀ x ∈ S, x ^ 2 ∣ u := fun x hx =>
      Nat.dvd_of_mul_dvd_mul_left (by norm_num : 0 < 4) (by rw [← hu]; exact hS4 x hx)
    have hWu : (∏ x ∈ M ∪ S, x) ∣ u := by
      refine Finset.prod_primes_dvd u (fun x hx => Nat.prime_iff.1 (hWp x hx)) ?_
      intro x hx
      rcases Finset.mem_union.1 hx with h | h
      · exact hMu x h
      · exact dvd_trans (dvd_pow_self x (by norm_num)) (hSu x h)
    have hsat : ∀ x ∈ M ∪ S, x ∉ M → x ^ 2 ∣ u := by
      intro x hx hnx
      rcases Finset.mem_union.1 hx with h | h
      · exact absurd h hnx
      · exact hSu x h
    have hsize : 4 * ∏ y ∈ (∅ : Finset ℕ), y ≤ ∏ x ∈ M ∪ S, x := by
      obtain ⟨s0, hs0⟩ := hne
      have h1 : s0 ∣ ∏ x ∈ M ∪ S, x :=
        Finset.dvd_prod_of_mem (fun z => z) (Finset.mem_union_left _ hs0)
      have h2 := Nat.le_of_dvd (Finset.prod_pos (fun x hx => (hWp x hx).pos)) h1
      have h3 := (hM5 s0 hs0).2
      rw [Finset.prod_empty]
      omega
    have hres := fclass_univ (V := V) (u := u) (M ∪ S) M (∅ : Finset ℕ) hV hVs hVW
      (fun y hy => absurd hy (Finset.notMem_empty y))
      Finset.subset_union_left hWV (fun y hy => absurd hy (Finset.notMem_empty y)) h2V
      hWp (fun y hy => absurd hy (Finset.notMem_empty y))
      hM5 (fun y hy => absurd hy (Finset.notMem_empty y))
      (fun x hx y hy => absurd hy (Finset.notMem_empty y))
      (by rw [Finset.prod_empty, one_mul]; exact hu)
      hWu hsat (fun y hy => absurd hy (Finset.notMem_empty y))
      (by rw [Finset.card_empty]; omega) hsize
      (fun y hy => absurd hy (Finset.notMem_empty y))
    rw [Finset.prod_empty, one_mul, hW] at hres
    exact hres
  · -- two or more critical primes: the universal switch
    have hMne : M.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨xs, hxs⟩ : ∃ xs, xs = M.max' hMne := ⟨_, rfl⟩
    have hxsM : xs ∈ M := by rw [hxs]; exact Finset.max'_mem M hMne
    obtain ⟨X', R, hU, hD, hO, hC⟩ := split_half (M.erase xs).card (M.erase xs) rfl
    have hX'M : ∀ x ∈ X', x ∈ M.erase xs := fun x hx => by
      rw [← hU]; exact Finset.mem_union_left _ hx
    have hRE : ∀ y ∈ R, y ∈ M.erase xs := fun y hy => by
      rw [← hU]; exact Finset.mem_union_right _ hy
    have hEM : ∀ x ∈ M.erase xs, x ∈ M ∧ x < xs := by
      intro x hx
      have h1 := Finset.mem_of_mem_erase hx
      have h2 := Finset.ne_of_mem_erase hx
      have h3 : x ≤ xs := by rw [hxs]; exact Finset.le_max' M x h1
      exact ⟨h1, by omega⟩
    have hRM : ∀ y ∈ R, y ∈ M := fun y hy => (hEM y (hRE y hy)).1
    have hxsX' : xs ∉ X' := fun h => Finset.notMem_erase xs M (hX'M xs h)
    obtain ⟨X, hXdef⟩ : ∃ X, X = insert xs X' := ⟨_, rfl⟩
    have memX : ∀ x, x ∈ X ↔ x = xs ∨ x ∈ X' := fun x => by rw [hXdef, Finset.mem_insert]
    have hXM : ∀ x ∈ X, x ∈ M := by
      intro x hx
      rcases (memX x).1 hx with h | h
      · rw [h]; exact hxsM
      · exact (hEM x (hX'M x h)).1
    have hXprod : ∏ x ∈ X, x = xs * ∏ x ∈ X', x := by
      rw [hXdef]; exact Finset.prod_insert hxsX'
    have hEprod : ∏ x ∈ M.erase xs, x = (∏ x ∈ X', x) * ∏ y ∈ R, y := by
      rw [← hU]; exact Finset.prod_union hD
    have hprod : ∏ x ∈ M, x = (∏ x ∈ X, x) * ∏ y ∈ R, y := by
      rw [← Finset.mul_prod_erase M (fun z => z) hxsM, hEprod, hXprod]; ring
    have hOX : ∀ x ∈ X, ∀ y ∈ R, y < x := by
      intro x hx y hy
      rcases (memX x).1 hx with h | h
      · rw [h]; exact (hEM y (hRE y hy)).2
      · exact hO x h y hy
    have hXcard : X.card ≤ R.card + 2 := by
      rw [hXdef, Finset.card_insert_of_notMem hxsX']
      omega
    have hXS : Disjoint X S := Finset.disjoint_of_subset_left (fun x hx => hXM x hx) hMS
    have hRS : ∀ y ∈ R, y ∉ S := fun y hy hyS => Finset.disjoint_left.1 hMS (hRM y hy) hyS
    have hWX : ∏ x ∈ X ∪ S, x = (∏ x ∈ X, x) * ∏ x ∈ S, x := Finset.prod_union hXS
    have hRdvd : (∏ y ∈ R, y) ∣ sigma 1 V :=
      Finset.prod_primes_dvd (sigma 1 V) (fun y hy => Nat.prime_iff.1 (hMp y (hRM y hy)))
        (fun y hy => hM1 y (hRM y hy))
    have hR4c : Nat.Coprime 4 (∏ y ∈ R, y) :=
      Nat.Coprime.prod_right (fun y hy =>
        (coprime_four_of_odd (hMp y (hRM y hy)) (hM5 y (hRM y hy)).1).symm)
    obtain ⟨u, hu⟩ : 4 * (∏ y ∈ R, y) ∣ sigma 1 V := hR4c.mul_dvd_of_dvd_of_dvd h4 hRdvd
    have hu' : sigma 1 V = 4 * ((∏ y ∈ R, y) * u) := by rw [hu]; ring
    have hRu : ∀ y ∈ R, ¬ y ∣ u := by
      intro y hy hd
      apply hM2 y (hRM y hy)
      rw [hu', ← Finset.mul_prod_erase R (fun z => z) hy, pow_two]
      obtain ⟨v, hv⟩ := hd
      exact ⟨4 * (∏ z ∈ R.erase y, z) * v, by rw [hv]; ring⟩
    have hcop : ∀ x : ℕ, x.Prime → x % 2 = 1 → (∀ y ∈ R, x ≠ y) →
        Nat.Coprime x (4 * ∏ y ∈ R, y) := by
      intro x hx hx2 hxR
      exact Nat.Coprime.mul_right (coprime_four_of_odd hx hx2)
        (Nat.Coprime.prod_right (fun y hy =>
          (Nat.coprime_primes hx (hMp y (hRM y hy))).2 (hxR y hy)))
    have hXu : ∀ x ∈ X, x ∣ u := by
      intro x hx
      have hc := hcop x (hMp x (hXM x hx)) (hM5 x (hXM x hx)).1
        (fun y hy => by have := hOX x hx y hy; omega)
      have h1 : x ∣ 4 * (∏ y ∈ R, y) * u := by rw [← hu]; exact hM1 x (hXM x hx)
      exact hc.dvd_of_dvd_mul_left h1
    have hSu : ∀ x ∈ S, x ^ 2 ∣ u := by
      intro x hx
      have hc : Nat.Coprime x (∏ y ∈ R, y) :=
        Nat.Coprime.prod_right (fun y hy =>
          (Nat.coprime_primes (hSp x hx) (hMp y (hRM y hy))).2
            (fun heq => hRS y hy (by rw [← heq]; exact hx)))
      have h1 : 4 * x ^ 2 ∣ 4 * ((∏ y ∈ R, y) * u) := by rw [← hu']; exact hS4 x hx
      have h2 : x ^ 2 ∣ (∏ y ∈ R, y) * u := Nat.dvd_of_mul_dvd_mul_left (by norm_num) h1
      exact (Nat.Coprime.pow_left 2 hc).dvd_of_dvd_mul_left h2
    have hWp : ∀ x ∈ X ∪ S, x.Prime := by
      intro x hx
      rcases Finset.mem_union.1 hx with h | h
      · exact hMp x (hXM x h)
      · exact hSp x h
    have hWsub : ∀ x ∈ X ∪ S, x ∈ M ∪ S := by
      intro x hx
      rcases Finset.mem_union.1 hx with h | h
      · exact Finset.mem_union_left _ (hXM x h)
      · exact Finset.mem_union_right _ h
    have hWu : (∏ x ∈ X ∪ S, x) ∣ u := by
      refine Finset.prod_primes_dvd u (fun x hx => Nat.prime_iff.1 (hWp x hx)) ?_
      intro x hx
      rcases Finset.mem_union.1 hx with h | h
      · exact hXu x h
      · exact dvd_trans (dvd_pow_self x (by norm_num)) (hSu x h)
    have hsat : ∀ x ∈ X ∪ S, x ∉ X → x ^ 2 ∣ u := by
      intro x hx hnx
      rcases Finset.mem_union.1 hx with h | h
      · exact absurd h hnx
      · exact hSu x h
    have hWV : ∀ x ∈ X ∪ S, Nat.Coprime x V := by
      intro x hx
      rcases Finset.mem_union.1 hx with h | h
      · exact hMV x (hXM x h)
      · exact hSV x h
    have hXle : ∏ x ∈ X, x ≤ ∏ x ∈ X ∪ S, x := by
      rw [hWX]
      exact Nat.le_mul_of_pos_right _ (Finset.prod_pos (fun x hx => (hSp x hx).pos))
    have hbounds := prod_lower_le (X := X') (R := R) hO
      (fun x hx => (hMp x (hEM x (hX'M x hx)).1).two_le) (fun y hy => (hMp y (hRM y hy)).pos)
    have hRX' : ∏ y ∈ R, y ≤ ∏ x ∈ X', x := hbounds.1 (by omega)
    have hxs4 : 4 ≤ xs := by
      have := (hM5 xs hxsM).2
      omega
    have hsize : 4 * ∏ y ∈ R, y ≤ ∏ x ∈ X ∪ S, x := by
      refine le_trans ?_ hXle
      rw [hXprod]
      exact Nat.mul_le_mul hxs4 hRX'
    have hsizeR : ∀ y ∈ R, (∏ y ∈ R, y) * y ≤ ∏ x ∈ X ∪ S, x := by
      intro y hy
      refine le_trans ?_ hXle
      rw [hXprod, mul_comm xs]
      have hylt := (hEM y (hRE y hy)).2
      exact Nat.mul_le_mul hRX' (by omega)
    have e : (∏ y ∈ R, y) * (∏ x ∈ X ∪ S, x) * V = (∏ x ∈ M, x) * (∏ x ∈ S, x) * V := by
      rw [hWX, hprod]; ring
    have := fclass_univ (V := V) (u := u) (X ∪ S) X R hV hVs
      (fun p hp hpV x hx => hVW p hp hpV x (hWsub x hx))
      (fun y hy x hx => hMW y (hRM y hy) x (hWsub x hx))
      Finset.subset_union_left hWV (fun y hy => hMV y (hRM y hy)) h2V
      hWp (fun y hy => hMp y (hRM y hy))
      (fun x hx => hM5 x (hXM x hx)) (fun y hy => hM5 y (hRM y hy)) hOX hu'
      hWu hsat hRu hXcard hsize hsizeR
    rwa [e] at this

/-- **Kernel form.**  `P` a set of primes, `T ⊆ P` a kernel of the collision graph (`T`
independent, every other prime of `P` divides `z + 1` for some `z ∈ T`), `2 ∉ T`.  Write
`Σ = ∏_{z ∈ T} (z + 1) = σ(∏ T)`; a prime `x ∈ P ∖ T` is saturated if `x² ∣ Σ`, else critical.
Assume
* `2` and `3`, if they are in `P ∖ T`, are saturated;
* if there is a critical prime, then `4 ∣ Σ`, and `16 ∣ Σ` when `2 ∈ P`;
* no prime of `P` divides `x² + x + 1` for another prime `x ∈ P ∖ T`.
Then `n = ∏ P` has a witness.  (A prime of `P` may divide `z² + z + 1` for `z ∈ T`.) -/
theorem class_free_kernel (P T : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (hTP : T ⊆ P) (hT2 : ∀ z ∈ T, z ≠ 2) (hind : ∀ z ∈ T, ∀ w ∈ T, ¬ z ∣ w + 1)
    (habs : ∀ x ∈ P, x ∉ T → ∃ z ∈ T, x ∣ z + 1)
    (hsmall : ∀ x ∈ P, x ∉ T → x < 5 → x ^ 2 ∣ ∏ z ∈ T, (z + 1))
    (hcrit : (∃ x ∈ P, x ∉ T ∧ ¬ x ^ 2 ∣ ∏ z ∈ T, (z + 1)) →
      4 ∣ ∏ z ∈ T, (z + 1) ∧ (2 ∈ P → 16 ∣ ∏ z ∈ T, (z + 1)))
    (hstar : ∀ p ∈ P, ∀ x ∈ P, x ∉ T → p ≠ x → ¬ p ∣ x ^ 2 + x + 1)
    (hne : P.Nonempty) :
    ∃ m : ℕ, 0 < m ∧ m + ∏ p ∈ P, p ∣ sigma 1 (m * ∏ p ∈ P, p) := by
  classical
  have hstar' : ∀ p ∈ P, ∀ q ∈ P, q ∉ T → ¬ p ∣ q ^ 2 + q + 1 := by
    intro p hp q hq hqT hd
    by_cases hpq : p = q
    · rw [hpq, show q ^ 2 + q + 1 = q * (q + 1) + 1 by ring] at hd
      have h1 := (Nat.dvd_add_right (dvd_mul_right q (q + 1))).1 hd
      exact (hP q hq).one_lt.ne' (Nat.dvd_one.1 h1)
    · exact hstar p hp q hq hqT hpq hd
  obtain ⟨A, hA⟩ : ∃ A, A = P \ T := ⟨_, rfl⟩
  have memA : ∀ x, x ∈ A ↔ x ∈ P ∧ x ∉ T := fun x => by rw [hA, Finset.mem_sdiff]
  have hPAT : (∏ x ∈ A, x) * ∏ x ∈ T, x = ∏ x ∈ P, x := by
    rw [hA]; exact Finset.prod_sdiff hTP
  have hTp : ∀ z ∈ T, z.Prime := fun z hz => hP z (hTP hz)
  have hAp : ∀ x ∈ A, x.Prime := fun x hx => hP x ((memA x).1 hx).1
  obtain ⟨V, hVdef⟩ : ∃ V, V = ∏ z ∈ T, z := ⟨_, rfl⟩
  have hσ : sigma 1 V = ∏ z ∈ T, (z + 1) := by rw [hVdef]; exact sigma_prod_primes T hTp
  have hV : 0 < V := by rw [hVdef]; exact Finset.prod_pos (fun z hz => (hTp z hz).pos)
  have hVs : Nat.Coprime V (sigma 1 V) := by
    rw [hσ, hVdef]
    refine Nat.Coprime.prod_left (fun z hz => Nat.Coprime.prod_right (fun w hw => ?_))
    exact ((hTp z hz).coprime_iff_not_dvd).2 (hind z hz w hw)
  have hTne : T.Nonempty := by
    obtain ⟨p0, hp0⟩ := hne
    by_cases h : p0 ∈ T
    · exact ⟨p0, h⟩
    · obtain ⟨z, hz, _⟩ := habs p0 hp0 h
      exact ⟨z, hz⟩
  obtain ⟨t0, ht0⟩ := hTne
  have h2V : Nat.Coprime 2 V := by
    rw [hVdef]
    refine Nat.Coprime.prod_right (fun z hz => ?_)
    exact (Nat.coprime_primes Nat.prime_two (hTp z hz)).2 (fun h => hT2 z hz h.symm)
  have hV1 : 1 < V := by
    have h1 : t0 ∣ V := by rw [hVdef]; exact Finset.dvd_prod_of_mem (fun z => z) ht0
    have h2' := Nat.le_of_dvd hV h1
    have := (hTp t0 ht0).two_le
    omega
  have hAσ : ∀ x ∈ A, x ∣ sigma 1 V := by
    intro x hx
    obtain ⟨hxP, hxT⟩ := (memA x).1 hx
    obtain ⟨z, hz, hd⟩ := habs x hxP hxT
    rw [hσ]
    exact hd.trans (Finset.dvd_prod_of_mem (fun z => z + 1) hz)
  have hAV : ∀ x ∈ A, Nat.Coprime x V := by
    intro x hx
    rw [hVdef]
    refine Nat.Coprime.prod_right (fun z hz => ?_)
    refine (Nat.coprime_primes (hAp x hx) (hTp z hz)).2 ?_
    intro heq
    rw [heq] at hx
    exact ((memA z).1 hx).2 hz
  rcases A.eq_empty_or_nonempty with hA0 | hAne
  · -- no collision at all: `m = σ(n) - n`
    have hres := saturated_merge (K := 1) (V := V) one_pos hV (by omega)
      (Nat.coprime_one_left _)
      (fun x hx h => absurd (Nat.dvd_one.1 h) hx.one_lt.ne')
      (by
        have h1 : sigma 1 (1 ^ 2) = 1 := by simp
        rw [h1, one_mul]
        exact hVs)
    rw [one_mul] at hres
    rw [← hPAT, hA0, Finset.prod_empty, one_mul, ← hVdef]
    exact hres
  · obtain ⟨S, hS⟩ : ∃ S, S = A.filter (fun x => x ^ 2 ∣ sigma 1 V) := ⟨_, rfl⟩
    obtain ⟨M, hM⟩ : ∃ M, M = A.filter (fun x => ¬ x ^ 2 ∣ sigma 1 V) := ⟨_, rfl⟩
    have hSM : (∏ x ∈ S, x) * ∏ x ∈ M, x = ∏ x ∈ A, x := by
      rw [hS, hM]; exact Finset.prod_filter_mul_prod_filter_not A _ _
    have memS : ∀ x, x ∈ S ↔ x ∈ A ∧ x ^ 2 ∣ sigma 1 V := fun x => by
      rw [hS, Finset.mem_filter]
    have memM : ∀ x, x ∈ M ↔ x ∈ A ∧ ¬ x ^ 2 ∣ sigma 1 V := fun x => by
      rw [hM, Finset.mem_filter]
    have hMA : ∀ x ∈ M, x ∈ A := fun x hx => ((memM x).1 hx).1
    have hSA : ∀ x ∈ S, x ∈ A := fun x hx => ((memS x).1 hx).1
    have hAP : ∀ x ∈ A, x ∈ P := fun x hx => ((memA x).1 hx).1
    have hSp : ∀ x ∈ S, x.Prime := fun x hx => hAp x (hSA x hx)
    have hWA : ∀ x ∈ M ∪ S, x ∈ A := by
      intro x hx
      rcases Finset.mem_union.1 hx with h | h
      · exact hMA x h
      · exact hSA x h
    have hVW : ∀ p : ℕ, p.Prime → p ∣ V → ∀ x ∈ M ∪ S, ¬ p ∣ x ^ 2 + x + 1 := by
      intro p hp hpV x hx
      rw [hVdef] at hpV
      obtain ⟨b, hb, hpb⟩ := (Prime.dvd_finset_prod_iff (Nat.prime_iff.1 hp) _).1 hpV
      have : p = b := (Nat.prime_dvd_prime_iff_eq hp (hTp b hb)).1 hpb
      rw [this]
      exact hstar' b (hTP hb) x (hAP x (hWA x hx)) ((memA x).1 (hWA x hx)).2
    rcases M.eq_empty_or_nonempty with hM0 | hMne
    · -- every merged prime is saturated: `m = σ(K²) σ(V) - n`
      have hAS : ∏ x ∈ A, x = ∏ x ∈ S, x := by
        rw [← hSM, hM0, Finset.prod_empty, mul_one]
      obtain ⟨K, hK⟩ : ∃ K, K = ∏ x ∈ S, x := ⟨_, rfl⟩
      have hKpos : 0 < K := by rw [hK]; exact Finset.prod_pos (fun x hx => (hSp x hx).pos)
      have cKV : Nat.Coprime K V := by
        rw [hK]; exact Nat.Coprime.prod_left (fun x hx => hAV x (hSA x hx))
      have hres := saturated_merge (K := K) (V := V) hKpos hV (by nlinarith) cKV
        (by
          intro p hp hpK
          rw [hK] at hpK
          obtain ⟨b, hb, hpb⟩ := (Prime.dvd_finset_prod_iff (Nat.prime_iff.1 hp) _).1 hpK
          have hpb' : p = b := (Nat.prime_dvd_prime_iff_eq hp (hSp b hb)).1 hpb
          have hpS : p ∈ S := by rw [hpb']; exact hb
          have hsplit : K = p * ∏ z ∈ S.erase p, z := by
            rw [hK, ← Finset.mul_prod_erase S (fun z => z) hpS]
          have hrest : (∏ z ∈ S.erase p, z) ∣ sigma 1 V :=
            Finset.prod_primes_dvd (sigma 1 V)
              (fun z hz => Nat.prime_iff.1 (hSp z (Finset.mem_of_mem_erase hz)))
              (fun z hz => hAσ z (hSA z (Finset.mem_of_mem_erase hz)))
          have hcp : Nat.Coprime (p ^ 2) (∏ z ∈ S.erase p, z) := by
            refine Nat.Coprime.pow_left 2 (Nat.Coprime.prod_right (fun z hz => ?_))
            exact (Nat.coprime_primes hp (hSp z (Finset.mem_of_mem_erase hz))).2
              (fun h => Finset.ne_of_mem_erase hz h.symm)
          have h1 : p ^ 2 * ∏ z ∈ S.erase p, z ∣ sigma 1 V :=
            hcp.mul_dvd_of_dvd_of_dvd ((memS p).1 hpS).2 hrest
          have e : K * p = p ^ 2 * ∏ z ∈ S.erase p, z := by rw [hsplit]; ring
          rw [e]
          exact dvd_mul_of_dvd_right h1 _)
        (by
          refine Nat.Coprime.mul_right ?_ hVs
          refine Nat.coprime_of_dvd ?_
          intro p hp hpV hps
          rw [hK] at hps
          exact not_dvd_sigma_sq_prod_of hp S hSp
            (fun x hx => hVW p hp hpV x (Finset.mem_union_right _ hx)) hps)
      have e : K * V = ∏ x ∈ P, x := by rw [← hPAT, hAS, ← hVdef, ← hK]
      rwa [e] at hres
    · -- at least one critical prime
      have hcr : ∃ x ∈ P, x ∉ T ∧ ¬ x ^ 2 ∣ ∏ z ∈ T, (z + 1) := by
        obtain ⟨x0, hx0⟩ := hMne
        have h1 := (memM x0).1 hx0
        exact ⟨x0, hAP x0 h1.1, ((memA x0).1 h1.1).2, by rw [← hσ]; exact h1.2⟩
      obtain ⟨h4, h16⟩ := hcrit hcr
      have h4σ : 4 ∣ sigma 1 V := by rw [hσ]; exact h4
      have hM5 : ∀ x ∈ M, x % 2 = 1 ∧ 5 ≤ x := by
        intro x hx
        have h1 := (memM x).1 hx
        have hxP := hAP x h1.1
        have hxT := ((memA x).1 h1.1).2
        have h5 : 5 ≤ x := by
          by_contra hlt
          exact h1.2 (by rw [hσ]; exact hsmall x hxP hxT (by omega))
        rcases (hP x hxP).eq_two_or_odd with h2 | h2
        · omega
        · exact ⟨h2, h5⟩
      have hS4 : ∀ x ∈ S, 4 * x ^ 2 ∣ sigma 1 V := by
        intro x hx
        have h1 := (memS x).1 hx
        have hxP := hAP x h1.1
        rcases (hP x hxP).eq_two_or_odd with h2 | h2
        · have h16' := h16 (by rw [← h2]; exact hxP)
          have e16 : 4 * x ^ 2 = 16 := by rw [h2]; norm_num
          rw [e16, hσ]
          exact h16'
        · have hc : Nat.Coprime 4 (x ^ 2) :=
            (Nat.Coprime.pow_left 2 (coprime_four_of_odd (hP x hxP) h2)).symm
          exact hc.mul_dvd_of_dvd_of_dvd h4σ h1.2
      have hres := fclass_total (V := V) M S hV hVs h4σ h2V hVW
        (fun y hy x hx => hstar' y (hAP y (hMA y hy)) x (hAP x (hWA x hx))
          ((memA x).1 (hWA x hx)).2)
        (Finset.disjoint_left.2 (fun x hxM hxS => ((memM x).1 hxM).2 ((memS x).1 hxS).2))
        (fun x hx => hAp x (hMA x hx)) hM5
        (fun x hx => hAV x (hMA x hx))
        (fun x hx => hAσ x (hMA x hx)) (fun x hx => ((memM x).1 hx).2)
        hSp (fun x hx => hAV x (hSA x hx)) hS4 hMne
      have e : (∏ x ∈ M, x) * (∏ x ∈ S, x) * V = ∏ x ∈ P, x := by
        rw [← hPAT, ← hSM, ← hVdef]; ring
      rwa [e] at hres

/-- **Odd squarefree `n` with primes `≥ 5`, no prime of `n` dividing `q² + q + 1` for another
prime `q` of `n`: `n` has a witness, unless the largest prime `q` is `≡ 1 (mod 4)` and every
other prime of `n` divides `q + 1`.** -/
theorem class_free (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (h5 : ∀ p ∈ P, 5 ≤ p)
    (hstar : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → ¬ p ∣ q ^ 2 + q + 1)
    (hmax : ∀ q ∈ P, (∀ p ∈ P, p ≤ q) → q % 4 = 3 ∨ ∃ p ∈ P, p ≠ q ∧ ¬ p ∣ q + 1)
    (hne : P.Nonempty) :
    ∃ m : ℕ, 0 < m ∧ m + ∏ p ∈ P, p ∣ sigma 1 (m * ∏ p ∈ P, p) := by
  classical
  have hodd : ∀ p ∈ P, p % 2 = 1 ∧ 3 ≤ p := by
    intro p hp
    have h := h5 p hp
    rcases (hP p hp).eq_two_or_odd with h2 | h2
    · omega
    · exact ⟨h2, by omega⟩
  obtain ⟨T, hTP, hind, habs, hTmax⟩ := kernel_exists_odd P hodd
  obtain ⟨t0, ht0P, ht0max⟩ : ∃ t0 ∈ P, ∀ q ∈ P, q ≤ t0 :=
    ⟨P.max' hne, Finset.max'_mem P hne, fun q hq => Finset.le_max' P q hq⟩
  have ht0 : t0 ∈ T := hTmax t0 ht0P ht0max
  have h4 : 4 ∣ ∏ z ∈ T, (z + 1) := by
    rcases hmax t0 ht0P ht0max with h3 | ⟨p, hpP, hpne, hpd⟩
    · exact (Nat.dvd_of_mod_eq_zero (by omega)).trans
        (Finset.dvd_prod_of_mem (fun z => z + 1) ht0)
    · obtain ⟨z, hzT, hzne⟩ : ∃ z ∈ T, z ≠ t0 := by
        by_cases hpT : p ∈ T
        · exact ⟨p, hpT, hpne⟩
        · obtain ⟨z, hz, hd⟩ := habs p hpP hpT
          exact ⟨z, hz, fun h => hpd (by rw [← h]; exact hd)⟩
      have e := Finset.mul_prod_erase T (fun z => z + 1) ht0
      rw [← e]
      have h1 : 2 ∣ t0 + 1 := Nat.dvd_of_mod_eq_zero (by have := (hodd t0 ht0P).1; omega)
      have h2 : 2 ∣ z + 1 := Nat.dvd_of_mod_eq_zero (by have := (hodd z (hTP hzT)).1; omega)
      have h3 : z + 1 ∣ ∏ w ∈ T.erase t0, (w + 1) :=
        Finset.dvd_prod_of_mem (fun w => w + 1) (Finset.mem_erase.2 ⟨hzne, hzT⟩)
      have h4 : 2 * 2 ∣ (t0 + 1) * ∏ w ∈ T.erase t0, (w + 1) :=
        Nat.mul_dvd_mul h1 (h2.trans h3)
      exact h4
  exact class_free_kernel P T hP hTP
    (fun z hz h => absurd (h5 z (hTP hz)) (by omega))
    hind habs
    (fun x hx _ hlt => absurd (h5 x hx) (by omega))
    (fun _ => ⟨h4, fun h2 => absurd (h5 2 h2) (by norm_num)⟩)
    (fun p hp x hx _ hpx => hstar p hp x hx hpx) hne

/-- The same statement for a natural number `n`. -/
theorem class_free_nat (n : ℕ) (hn : Squarefree n) (h1 : 1 < n)
    (h5 : ∀ p : ℕ, p.Prime → p ∣ n → 5 ≤ p)
    (hstar : ∀ p q : ℕ, p.Prime → q.Prime → p ∣ n → q ∣ n → p ≠ q → ¬ p ∣ q ^ 2 + q + 1)
    (hmax : ∀ q : ℕ, q.Prime → q ∣ n → (∀ p : ℕ, p.Prime → p ∣ n → p ≤ q) →
      q % 4 = 3 ∨ ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p ≠ q ∧ ¬ p ∣ q + 1) :
    ∃ m : ℕ, 0 < m ∧ m + n ∣ sigma 1 (m * n) := by
  have h := class_free n.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
    (fun p hp => h5 p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp))
    (fun p hp q hq => hstar p q (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hq))
    (fun q hq hle => by
      rcases hmax q (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq)
        (fun p hpp hpn => hle p (Nat.mem_primeFactors.2 ⟨hpp, hpn, by omega⟩))
        with h | ⟨p, hpp, hpn, hpq, hd⟩
      · exact Or.inl h
      · exact Or.inr ⟨p, Nat.mem_primeFactors.2 ⟨hpp, hpn, by omega⟩, hpq, hd⟩)
    (Nat.nonempty_primeFactors.2 h1)
  rwa [Nat.prod_primeFactors_of_squarefree hn] at h

end A248008

#print axioms A248008.class_free_nat
#print axioms A248008.class_free_kernel
