import ClassCrit

/-!
# A248008: the pigeonhole master theorem

`exact_merge_x`: `exact_merge_g` where a prime `p` of `K = k t` may also be *lucky*:
`k p ∤ m` for `m = T' D' - n` (a condition on `n`).

`exact_merge_fam`: a finite family `O` of options `(c i, D' i, g i, T' i)` for the same
decomposition `n = E · ℓ^a · (k t) · V`.  Each prime of `K` is low, saturated, or in a set `X`
of critical numbers; if `|X| < |O|` and for every `x ∈ X` the values `T' i · D' i` are pairwise
incongruent modulo `k x`, one option is a witness.  The critical primes may divide `n` to any
power (their full power sits in `k`).

`unified_fam`: the same without an exact prime (`m + n = D i`).

`two_crit_fam`: `ℓ = 2` critical (`2^a ∥ n`, `D' i = 2^a u i`, `m` gets `2^(a+1)`), together with
critical odd primes: the options split into the classes `u i g i ≡ 1` and `≡ 3 (mod 4)`;
exactly one class has the right 2-adic valuation, so both classes need more than `|X|` options.
-/

open ArithmeticFunction

namespace A248008

/-- Pigeonhole: more options than critical numbers, each critical number is bad for at most
one option. -/
lemma pigeon_pred {ι : Type*} [DecidableEq ι] (X : Finset ℕ) (O : Finset ι) (bad : ℕ → ι → Prop)
    (hc : X.card < O.card)
    (hex : ∀ x ∈ X, ∀ i ∈ O, ∀ j ∈ O, i ≠ j → bad x i → bad x j → False) :
    ∃ i ∈ O, ∀ x ∈ X, ¬ bad x i := by
  by_contra hno
  have hall : ∀ i ∈ O, ∃ x, x ∈ X ∧ bad x i := by
    intro i hi
    by_contra hcon
    exact hno ⟨i, hi, fun x hx hbad => hcon ⟨x, hx, hbad⟩⟩
  choose! f hf using hall
  have hcard : O.card ≤ X.card := by
    refine Finset.card_le_card_of_injOn f (fun i hi => (hf i hi).1) ?_
    intro i hi j hj hEq
    have h1 := hf i (Finset.mem_coe.1 hi)
    have h2 := hf j (Finset.mem_coe.1 hj)
    by_contra hne
    exact hex (f i) h1.1 i (Finset.mem_coe.1 hi) j (Finset.mem_coe.1 hj) hne h1.2 (hEq ▸ h2.2)
  omega

/-- `exact_merge_g` with a third kind of prime of `K`: lucky (`k p ∤ m`). -/
theorem exact_merge_x {E l a c k t V D' g T' : ℕ} (hl : l.Prime) (hk : 0 < k)
    (hlE : ¬ l ∣ E) (hlK : ¬ l ∣ k * t) (hlV : ¬ l ∣ V)
    (hKV : Nat.Coprime (k * t) V) (hKE : Nat.Coprime (k * t) E) (hVE : Nat.Coprime V E)
    (hDd : D' ∣ sigma 1 (k * (k * t)) * sigma 1 V) (hkD : k ∣ D')
    (hg : sigma 1 (l ^ (a + c)) = g * T')
    (hval1 : l ^ c ∣ D' + g * ((l - 1) * (E * l ^ a * (k * t) * V)))
    (hval2 : ¬ l ^ (c + 1) ∣ D' + g * ((l - 1) * (E * l ^ a * (k * t) * V)))
    (hprimes : ∀ p : ℕ, p.Prime → p ∣ k * t →
      (p ∣ t ∧ ¬ k * p ∣ T' * D') ∨ (¬ p ∣ t ∧ k * p ∣ T' * D') ∨
        ¬ k * p ∣ T' * D' - E * l ^ a * (k * t) * V)
    (hcop : Nat.Coprime (T' * D') V)
    (hsize : E * l ^ a * (k * t) * V < T' * D') :
    ∃ m : ℕ, 0 < m ∧
      m + E * l ^ a * (k * t) * V ∣ sigma 1 (m * (E * l ^ a * (k * t) * V)) := by
  set n := E * l ^ a * (k * t) * V with hn
  set D := T' * D' with hD
  have hl2 := hl.two_le
  have hTeq : g * T' * (l - 1) + 1 = l ^ (a + c + 1) := by
    rw [← hg]; exact sigma_prime_pow_pred hl (a + c)
  have hlg : ¬ l ∣ g := by
    intro h
    have h1 : l ∣ g * T' * (l - 1) := (h.mul_right T').mul_right _
    have h2 : l ∣ l ^ (a + c + 1) := dvd_pow_self l (by omega)
    rw [← hTeq] at h2
    exact hl.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_right h1).1 h2))
  -- (ℓ - 1) m + (D' + (ℓ - 1) n) = ℓ^(a+c+1) D'
  have hmain : g * ((l - 1) * (D - n)) + (D' + g * ((l - 1) * n)) = l ^ (a + c + 1) * D' := by
    have hle : (l - 1) * n ≤ (l - 1) * D := Nat.mul_le_mul_left _ hsize.le
    have e1 : (l - 1) * (D - n) = (l - 1) * D - (l - 1) * n := Nat.mul_sub _ _ _
    have e2 : g * ((l - 1) * D) + D' = l ^ (a + c + 1) * D' := by
      rw [← hTeq, hD]; ring
    have e3 : g * ((l - 1) * (D - n)) + g * ((l - 1) * n) = g * ((l - 1) * D) := by
      rw [← Nat.mul_add, e1, Nat.sub_add_cancel hle]
    omega
  have clc : ∀ j, Nat.Coprime (l ^ j) (g * (l - 1)) := fun j =>
    Nat.Coprime.pow_left _ (Nat.Coprime.mul_right ((hl.coprime_iff_not_dvd).2 hlg)
      ((hl.coprime_iff_not_dvd).2
        (fun h => by have := Nat.le_of_dvd (by omega) h; omega)))
  have hpow1 : l ^ c ∣ l ^ (a + c + 1) * D' :=
    Dvd.dvd.mul_right (Nat.pow_dvd_pow l (by omega)) _
  have hpow2 : l ^ (c + 1) ∣ l ^ (a + c + 1) * D' :=
    Dvd.dvd.mul_right (Nat.pow_dvd_pow l (by omega)) _
  have hlm : l ^ c ∣ D - n := by
    have : l ^ c ∣ g * ((l - 1) * (D - n)) := by
      rw [← hmain] at hpow1
      exact (Nat.dvd_add_left hval1).1 hpow1
    rw [← mul_assoc] at this
    exact (clc c).dvd_of_dvd_mul_left this
  have hlm' : ¬ l ^ (c + 1) ∣ D - n := by
    intro h
    apply hval2
    rw [← hmain] at hpow2
    exact (Nat.dvd_add_right (Dvd.dvd.mul_left (Dvd.dvd.mul_left h _) _)).1 hpow2
  have hkn : k ∣ n := ⟨E * l ^ a * t * V, by rw [hn]; ring⟩
  have hkm : k ∣ D - n := Nat.dvd_sub (Dvd.dvd.mul_left hkD _) hkn
  have clk : Nat.Coprime l k := (hl.coprime_iff_not_dvd).2 (fun h => hlK (Dvd.dvd.mul_right h _))
  obtain ⟨w, hw⟩ : l ^ c * k ∣ D - n :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.Coprime.pow_left _ clk) hlm hkm
  refine ⟨D - n, by omega, ?_⟩
  have hlw : ¬ l ∣ w := by
    rintro ⟨u, rfl⟩
    exact hlm' ⟨k * u, by rw [hw]; ring⟩
  have hmV : Nat.Coprime (D - n) V := by
    have e : D - n + E * l ^ a * (k * t) * V = D := by omega
    rw [← Nat.coprime_add_mul_right_left (D - n) V (E * l ^ a * (k * t)), e]
    exact hcop
  have cwV : Nat.Coprime w V := by
    rw [hw] at hmV; exact Nat.Coprime.coprime_mul_left hmV
  have cwK : Nat.Coprime w (k * t) := by
    refine Nat.coprime_of_dvd ?_
    intro p hp hpw hpK
    have h1' : k * p ∣ D - n := by
      obtain ⟨u, rfl⟩ := hpw
      exact ⟨l ^ c * u, by rw [hw]; ring⟩
    rcases hprimes p hp hpK with ⟨hpt, hlow⟩ | ⟨hpt, hps⟩ | hx
    rotate_left 2
    · exact hx h1'
    · apply hlow
      obtain ⟨u, hu⟩ := hpt
      have hkpn : k * p ∣ n := ⟨E * l ^ a * u * V, by rw [hn, hu]; ring⟩
      have e : D = (D - n) + n := by omega
      rw [e]; exact Nat.dvd_add h1' hkpn
    · have h3' : k * p ∣ k * (E * l ^ a * t * V) := by
        have e : k * (E * l ^ a * t * V) = D - (D - n) := by
          have : k * (E * l ^ a * t * V) = n := by rw [hn]; ring
          omega
        rw [e]; exact Nat.dvd_sub hps h1'
      have hp4 : p ∣ E * l ^ a * t * V := Nat.dvd_of_mul_dvd_mul_left hk h3'
      have hpl : p ≠ l := by
        rintro rfl; exact hlK hpK
      rcases (hp.dvd_mul).1 hp4 with h5 | hpV
      · rcases (hp.dvd_mul).1 h5 with h6 | hpt'
        · rcases (hp.dvd_mul).1 h6 with hpE | hpla
          · have := Nat.dvd_gcd hpK hpE
            rw [hKE] at this
            exact hp.one_lt.ne' (Nat.dvd_one.1 this)
          · exact hpl ((Nat.prime_dvd_prime_iff_eq hp hl).1 (hp.dvd_of_dvd_pow hpla))
        · exact hpt hpt'
      · have := Nat.dvd_gcd hpK hpV
        rw [hKV] at this
        exact hp.one_lt.ne' (Nat.dvd_one.1 this)
  have clE : Nat.Coprime l E := (hl.coprime_iff_not_dvd).2 hlE
  have clw : Nat.Coprime l w := (hl.coprime_iff_not_dvd).2 hlw
  have clV : Nat.Coprime l V := (hl.coprime_iff_not_dvd).2 hlV
  have clK : Nat.Coprime l (k * t) := (hl.coprime_iff_not_dvd).2 hlK
  have ckE : Nat.Coprime k E := Nat.Coprime.coprime_mul_right hKE
  have ckV : Nat.Coprime k V := Nat.Coprime.coprime_mul_right hKV
  have cwk : Nat.Coprime w k := Nat.Coprime.coprime_mul_right_right cwK
  have key : (D - n) * n = l ^ (a + c) * (k * (k * t) * V) * (E * w) := by
    rw [hw, hn, pow_add]; ring
  have cA : Nat.Coprime (k * (k * t) * V) (E * w) :=
    Nat.Coprime.mul_left
      (Nat.Coprime.mul_left (Nat.Coprime.mul_right ckE cwk.symm)
        (Nat.Coprime.mul_right hKE cwK.symm))
      (Nat.Coprime.mul_right hVE cwV.symm)
  have c1 : Nat.Coprime (l ^ (a + c) * (k * (k * t) * V)) (E * w) :=
    Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (Nat.Coprime.mul_right clE clw)) cA
  have c2 : Nat.Coprime (l ^ (a + c)) (k * (k * t) * V) :=
    Nat.Coprime.pow_left _ (Nat.Coprime.mul_right (Nat.Coprime.mul_right clk clK) clV)
  have c3 : Nat.Coprime (k * (k * t)) V := Nat.Coprime.mul_left ckV hKV
  rw [key, isMultiplicative_sigma.map_mul_of_coprime c1,
    isMultiplicative_sigma.map_mul_of_coprime c2,
    isMultiplicative_sigma.map_mul_of_coprime c3, show D - n + n = D by omega, hD, hg]
  have hfin : T' * D' ∣ g * T' * (sigma 1 (k * (k * t)) * sigma 1 V) := by
    rw [mul_assoc]; exact (Nat.mul_dvd_mul_left T' hDd).mul_left g
  exact hfin.mul_right _

/-- **Pigeonhole master theorem.**  Options `i ∈ O` for one decomposition
`n = E · ℓ^a · (k t) · V`; option `i` proposes `m + n = T' i · D' i` with
`σ(ℓ^(a + c i)) = g i · T' i`.  Primes of `K = k t` are low, saturated or in `X`.  If
`|X| < |O|` and the values `T' i · D' i` are pairwise incongruent modulo `k x` for each
`x ∈ X`, some option gives a witness. -/
theorem exact_merge_fam {ι : Type*} [DecidableEq ι] {E l a k t V : ℕ} (X : Finset ℕ)
    (O : Finset ι) (c D' g T' : ι → ℕ) (hl : l.Prime) (hk : 0 < k)
    (hlE : ¬ l ∣ E) (hlK : ¬ l ∣ k * t) (hlV : ¬ l ∣ V)
    (hKV : Nat.Coprime (k * t) V) (hKE : Nat.Coprime (k * t) E) (hVE : Nat.Coprime V E)
    (hcard : X.card < O.card)
    (hDd : ∀ i ∈ O, D' i ∣ sigma 1 (k * (k * t)) * sigma 1 V) (hkD : ∀ i ∈ O, k ∣ D' i)
    (hg : ∀ i ∈ O, sigma 1 (l ^ (a + c i)) = g i * T' i)
    (hval1 : ∀ i ∈ O, l ^ c i ∣ D' i + g i * ((l - 1) * (E * l ^ a * (k * t) * V)))
    (hval2 : ∀ i ∈ O, ¬ l ^ (c i + 1) ∣ D' i + g i * ((l - 1) * (E * l ^ a * (k * t) * V)))
    (hprimes : ∀ i ∈ O, ∀ p : ℕ, p.Prime → p ∣ k * t →
      (p ∣ t ∧ ¬ k * p ∣ T' i * D' i) ∨ (¬ p ∣ t ∧ k * p ∣ T' i * D' i) ∨ p ∈ X)
    (hex : ∀ x ∈ X, ∀ i ∈ O, ∀ j ∈ O, i ≠ j → ¬ T' i * D' i ≡ T' j * D' j [MOD k * x])
    (hcop : ∀ i ∈ O, Nat.Coprime (T' i * D' i) V)
    (hsize : ∀ i ∈ O, E * l ^ a * (k * t) * V < T' i * D' i) :
    ∃ m : ℕ, 0 < m ∧
      m + E * l ^ a * (k * t) * V ∣ sigma 1 (m * (E * l ^ a * (k * t) * V)) := by
  obtain ⟨i, hi, hgood⟩ := pigeon_pred X O
    (fun x i => k * x ∣ T' i * D' i - E * l ^ a * (k * t) * V) hcard
    (by
      intro x hx i hi j hj hne h1 h2
      apply hex x hx i hi j hj hne
      have e1 : E * l ^ a * (k * t) * V ≡ T' i * D' i [MOD k * x] :=
        (Nat.modEq_iff_dvd' (hsize i hi).le).2 h1
      have e2 : E * l ^ a * (k * t) * V ≡ T' j * D' j [MOD k * x] :=
        (Nat.modEq_iff_dvd' (hsize j hj).le).2 h2
      exact e1.symm.trans e2)
  exact exact_merge_x hl hk hlE hlK hlV hKV hKE hVE (hDd i hi) (hkD i hi) (hg i hi)
    (hval1 i hi) (hval2 i hi)
    (by
      intro p hp hpK
      rcases hprimes i hi p hp hpK with h | h | hpX
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (hgood p hpX)))
    (hcop i hi) (hsize i hi)

/-- **Pigeonhole master theorem without an exact prime.**  `n = E · (k t) · V`, options
`m + n = D i` with `D i ∣ σ(k K) σ(V)`; primes of `K = k t` are low, saturated or in `X`;
`|X| < |O|` and the `D i` are pairwise incongruent modulo `k x` for each `x ∈ X`. -/
theorem unified_fam {ι : Type*} [DecidableEq ι] {E k t V : ℕ} (X : Finset ℕ)
    (O : Finset ι) (D : ι → ℕ) (hk : 0 < k) (hn : 0 < E * (k * t) * V)
    (hKV : Nat.Coprime (k * t) V) (hKE : Nat.Coprime (k * t) E) (hVE : Nat.Coprime V E)
    (hcard : X.card < O.card)
    (hDd : ∀ i ∈ O, D i ∣ sigma 1 (k * (k * t)) * sigma 1 V) (hkD : ∀ i ∈ O, k ∣ D i)
    (hprimes : ∀ i ∈ O, ∀ p : ℕ, p.Prime → p ∣ k * t →
      (p ∣ t ∧ ¬ k * p ∣ D i) ∨ (¬ p ∣ t ∧ k * p ∣ D i) ∨ p ∈ X)
    (hex : ∀ x ∈ X, ∀ i ∈ O, ∀ j ∈ O, i ≠ j → ¬ D i ≡ D j [MOD k * x])
    (hcop : ∀ i ∈ O, Nat.Coprime (D i) V)
    (hsize : ∀ i ∈ O, E * (k * t) * V < D i) :
    ∃ m : ℕ, 0 < m ∧ m + E * (k * t) * V ∣ sigma 1 (m * (E * (k * t) * V)) := by
  obtain ⟨l, hlge, hl⟩ := Nat.exists_infinite_primes (E * (k * t) * V + ∑ i ∈ O, D i + 1)
  have hDle : ∀ i ∈ O, D i ≤ ∑ i ∈ O, D i := fun i hi =>
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
  have hndvd : ∀ d, d ∣ E * (k * t) * V → ¬ l ∣ d := by
    intro d hd hld
    have := Nat.le_of_dvd hn (hld.trans hd)
    omega
  have e0 : E * l ^ 0 * (k * t) * V = E * (k * t) * V := by rw [pow_zero, mul_one]
  have h := exact_merge_fam (E := E) (l := l) (a := 0) (k := k) (t := t) (V := V) X O
    (fun _ => 0) D (fun _ => 1) (fun _ => 1) hl hk
    (hndvd E ⟨(k * t) * V, by ring⟩) (hndvd (k * t) ⟨E * V, by ring⟩)
    (hndvd V ⟨E * (k * t), by ring⟩) hKV hKE hVE hcard hDd hkD
    (by intro i _; simp)
    (by intro i _; simp)
    (by
      intro i hi
      rw [e0]
      simp only [zero_add, pow_one, one_mul]
      intro hdvd
      have hlt := hsize i hi
      have hle := hDle i hi
      have e1 : (l - 1) * (E * (k * t) * V) + E * (k * t) * V = l * (E * (k * t) * V) := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hl.one_lt.le]
      have e2 : D i + (l - 1) * (E * (k * t) * V)
          = (D i - E * (k * t) * V) + l * (E * (k * t) * V) := by omega
      rw [e2] at hdvd
      have h3 : l ∣ D i - E * (k * t) * V := (Nat.dvd_add_left (dvd_mul_right l _)).1 hdvd
      have := Nat.le_of_dvd (by omega) h3
      omega)
    (by
      intro i hi p hp hpK
      simp only [one_mul]
      exact hprimes i hi p hp hpK)
    (by
      intro x hx i hi j hj hne
      simp only [one_mul]
      exact hex x hx i hi j hj hne)
    (by intro i hi; simp only [one_mul]; exact hcop i hi)
    (by intro i hi; rw [e0]; simp only [one_mul]; exact hsize i hi)
  rwa [e0] at h

/-- **Critical power of two together with critical odd primes.**  `n = E · 2^a · (k t) · V`,
options `D' i = 2^a u i` and removed factors `g i` of `σ(2^(2a+1)) = g i · T' i`.  The options
with `u i g i ≡ E K V (mod 4)` have `2^(a+1) ∥ m`; so if both classes `u i g i ≡ 1` and
`≡ 3 (mod 4)` contain more options than there are critical numbers `X`, there is a witness. -/
theorem two_crit_fam {ι : Type*} [DecidableEq ι] {E a k t V : ℕ} (X : Finset ℕ)
    (O : Finset ι) (u g T' : ι → ℕ) (hk : 0 < k)
    (hlE : ¬ 2 ∣ E) (hlK : ¬ 2 ∣ k * t) (hlV : ¬ 2 ∣ V)
    (hKV : Nat.Coprime (k * t) V) (hKE : Nat.Coprime (k * t) E) (hVE : Nat.Coprime V E)
    (hc1 : X.card < (O.filter (fun i => (u i * g i) % 4 = 1)).card)
    (hc3 : X.card < (O.filter (fun i => (u i * g i) % 4 = 3)).card)
    (hDd : ∀ i ∈ O, 2 ^ a * u i ∣ sigma 1 (k * (k * t)) * sigma 1 V)
    (hkD : ∀ i ∈ O, k ∣ 2 ^ a * u i)
    (hg : ∀ i ∈ O, sigma 1 (2 ^ (a + (a + 1))) = g i * T' i)
    (hprimes : ∀ i ∈ O, ∀ p : ℕ, p.Prime → p ∣ k * t →
      (p ∣ t ∧ ¬ k * p ∣ T' i * (2 ^ a * u i)) ∨ (¬ p ∣ t ∧ k * p ∣ T' i * (2 ^ a * u i)) ∨
        p ∈ X)
    (hex : ∀ x ∈ X, ∀ i ∈ O, ∀ j ∈ O, i ≠ j →
      ¬ T' i * (2 ^ a * u i) ≡ T' j * (2 ^ a * u j) [MOD k * x])
    (hcop : ∀ i ∈ O, Nat.Coprime (T' i * (2 ^ a * u i)) V)
    (hsize : ∀ i ∈ O, E * 2 ^ a * (k * t) * V < T' i * (2 ^ a * u i)) :
    ∃ m : ℕ, 0 < m ∧
      m + E * 2 ^ a * (k * t) * V ∣ sigma 1 (m * (E * 2 ^ a * (k * t) * V)) := by
  have hN : (E * (k * t) * V) % 2 = 1 := by
    have h : ¬ 2 ∣ E * (k * t) * V := by
      intro h
      rcases (Nat.Prime.dvd_mul Nat.prime_two).1 h with h | h
      · rcases (Nat.Prime.dvd_mul Nat.prime_two).1 h with h | h
        · exact hlE h
        · exact hlK h
      · exact hlV h
    omega
  have key : ∀ i, 2 ^ a * u i + g i * ((2 - 1) * (E * 2 ^ a * (k * t) * V))
      = 2 ^ a * (u i + g i * (E * (k * t) * V)) := by
    intro i
    have e1 : (2 : ℕ) - 1 = 1 := rfl
    rw [e1]; ring
  -- the options of the class `r = E K V mod 4` have the right valuation
  have hclass : ∀ r, (E * (k * t) * V) % 4 = r → ∀ i ∈ O, (u i * g i) % 4 = r →
      (u i + g i * (E * (k * t) * V)) % 4 = 2 := by
    intro r hr i hi hir
    have hgo := odd_of_sigma_two_pow (hg i hi)
    have hm1 : (u i * g i) % 4 = ((u i % 4) * (g i % 4)) % 4 := Nat.mul_mod _ _ _
    have hm2 : (g i * (E * (k * t) * V)) % 4 = ((g i % 4) * ((E * (k * t) * V) % 4)) % 4 :=
      Nat.mul_mod _ _ _
    have hg4 : g i % 4 = 1 ∨ g i % 4 = 3 := by omega
    have hN4 : (E * (k * t) * V) % 4 = 1 ∨ (E * (k * t) * V) % 4 = 3 := by omega
    rcases hg4 with h4 | h4 <;> rcases hN4 with h5 | h5 <;>
      (rw [h4] at hm1 hm2; rw [h5] at hm2; omega)
  have main : ∀ r, (E * (k * t) * V) % 4 = r →
      X.card < (O.filter (fun i => (u i * g i) % 4 = r)).card →
      ∃ m : ℕ, 0 < m ∧
        m + E * 2 ^ a * (k * t) * V ∣ sigma 1 (m * (E * 2 ^ a * (k * t) * V)) := by
    intro r hr hcr
    have hmem : ∀ i ∈ O.filter (fun i => (u i * g i) % 4 = r), i ∈ O ∧ (u i * g i) % 4 = r :=
      fun i hi => Finset.mem_filter.1 hi
    exact exact_merge_fam (E := E) (l := 2) (a := a) (k := k) (t := t) (V := V) X
      (O.filter (fun i => (u i * g i) % 4 = r)) (fun _ => a + 1) (fun i => 2 ^ a * u i) g T'
      Nat.prime_two hk hlE hlK hlV hKV hKE hVE hcr
      (fun i hi => hDd i (hmem i hi).1) (fun i hi => hkD i (hmem i hi).1)
      (fun i hi => hg i (hmem i hi).1)
      (by
        intro i hi
        have h2 := hclass r hr i (hmem i hi).1 (hmem i hi).2
        show 2 ^ (a + 1) ∣ 2 ^ a * u i + g i * ((2 - 1) * (E * 2 ^ a * (k * t) * V))
        rw [key, pow_succ]
        exact Nat.mul_dvd_mul_left _ (by omega))
      (by
        intro i hi
        have h2 := hclass r hr i (hmem i hi).1 (hmem i hi).2
        show ¬ 2 ^ (a + 1 + 1) ∣ 2 ^ a * u i + g i * ((2 - 1) * (E * 2 ^ a * (k * t) * V))
        rw [key]
        intro h
        have e : 2 ^ (a + 1 + 1) = 2 ^ a * 4 := by ring
        rw [e] at h
        have h4 := Nat.dvd_of_mul_dvd_mul_left (pow_pos (by norm_num : 0 < 2) a) h
        omega)
      (fun i hi => hprimes i (hmem i hi).1)
      (fun x hx i hi j hj hne => hex x hx i (hmem i hi).1 j (hmem j hj).1 hne)
      (fun i hi => hcop i (hmem i hi).1) (fun i hi => hsize i (hmem i hi).1)
  have hN4 : (E * (k * t) * V) % 4 = 1 ∨ (E * (k * t) * V) % 4 = 3 := by omega
  rcases hN4 with h | h
  · exact main 1 h hc1
  · exact main 3 h hc3

end A248008

#print axioms A248008.exact_merge_x
#print axioms A248008.exact_merge_fam
#print axioms A248008.unified_fam
#print axioms A248008.two_crit_fam
