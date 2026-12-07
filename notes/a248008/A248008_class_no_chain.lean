import ClassSat

/-!
# A248008: squarefree `n` with all primes `≡ 5 (mod 6)` and no divisibility chain

`class_no_chain`: let `P` be a finite nonempty set of primes, all `≡ 5 (mod 6)`, such that no
`x, y, z ∈ P` satisfy `x ∣ y + 1` and `y ∣ z + 1`.  Then `n = ∏ P` has a witness.  Any number of
primes, any number of collisions `x ∣ y + 1` (with any multiplicity).

Proof: `A` = the primes of `P` dividing some `y + 1` (`y ∈ P`), `T` = the others, `V = ∏ T`.
Then `gcd(V, σ(V)) = 1`, every `x ∈ A` divides `σ(V)` (its target `y` is not in `A`, by the chain
hypothesis) and no prime of `V` divides `x + 1` (again by the chain hypothesis), so every prime
of `A` is switchable or saturated and `vclass_total_sat` applies.
-/

open ArithmeticFunction

namespace A248008

open PQR in
lemma sigma_prod_primes (T : Finset ℕ) (hT : ∀ z ∈ T, z.Prime) :
    sigma 1 (∏ z ∈ T, z) = ∏ z ∈ T, (z + 1) := by
  induction T using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty]
    exact isMultiplicative_sigma.map_one
  | insert a T' ha ih =>
    have hap : a.Prime := hT a (Finset.mem_insert_self a T')
    have hT' : ∀ z ∈ T', z.Prime := fun z hz => hT z (Finset.mem_insert_of_mem hz)
    have hcop : Nat.Coprime a (∏ z ∈ T', z) := by
      refine (hap.coprime_iff_not_dvd).2 ?_
      intro hd
      obtain ⟨b, hb, hab⟩ := (Prime.dvd_finset_prod_iff (Nat.prime_iff.1 hap) _).1 hd
      have : a = b := (Nat.prime_dvd_prime_iff_eq hap (hT' b hb)).1 hab
      rw [this] at ha
      exact ha hb
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      isMultiplicative_sigma.map_mul_of_coprime hcop, ih hT', sigma_p hap]

open PQR in
/-- Squarefree `n` with all primes `≡ 5 (mod 6)` and no chain `x ∣ y + 1`, `y ∣ z + 1`. -/
theorem class_no_chain (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (h6 : ∀ p ∈ P, p % 6 = 5)
    (hchain : ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ∣ y + 1 → ¬ y ∣ z + 1) (hne : P.Nonempty) :
    ∃ m : ℕ, 0 < m ∧ m + ∏ p ∈ P, p ∣ sigma 1 (m * ∏ p ∈ P, p) := by
  classical
  obtain ⟨A, hA⟩ : ∃ A, A = P.filter (fun x => ∃ y ∈ P, x ∣ y + 1) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = P.filter (fun x => ¬ ∃ y ∈ P, x ∣ y + 1) := ⟨_, rfl⟩
  have hPAT : (∏ x ∈ A, x) * ∏ x ∈ T, x = ∏ x ∈ P, x := by
    rw [hA, hT]; exact Finset.prod_filter_mul_prod_filter_not P _ _
  have memA : ∀ x, x ∈ A ↔ x ∈ P ∧ ∃ y ∈ P, x ∣ y + 1 := fun x => by rw [hA, Finset.mem_filter]
  have memT : ∀ x, x ∈ T ↔ x ∈ P ∧ ¬ ∃ y ∈ P, x ∣ y + 1 := fun x => by
    rw [hT, Finset.mem_filter]
  have hTp : ∀ z ∈ T, z.Prime := fun z hz => hP z ((memT z).1 hz).1
  have hAp : ∀ x ∈ A, x.Prime := fun x hx => hP x ((memA x).1 hx).1
  obtain ⟨V, hVdef⟩ : ∃ V, V = ∏ z ∈ T, z := ⟨_, rfl⟩
  have hσ : sigma 1 V = ∏ z ∈ T, (z + 1) := by rw [hVdef]; exact sigma_prod_primes T hTp
  have hV : 0 < V := by rw [hVdef]; exact Finset.prod_pos (fun z hz => (hTp z hz).pos)
  have hVs : Nat.Coprime V (sigma 1 V) := by
    rw [hσ, hVdef]
    refine Nat.Coprime.prod_left (fun z hz => Nat.Coprime.prod_right (fun w hw => ?_))
    exact ((hTp z hz).coprime_iff_not_dvd).2
      (fun hd => ((memT z).1 hz).2 ⟨w, ((memT w).1 hw).1, hd⟩)
  have hcl : ∀ p : ℕ, p.Prime → p ∣ V → p % 3 = 2 := by
    intro p hp hpV
    rw [hVdef] at hpV
    obtain ⟨b, hb, hpb⟩ := (Prime.dvd_finset_prod_iff (Nat.prime_iff.1 hp) _).1 hpV
    have : p = b := (Nat.prime_dvd_prime_iff_eq hp (hTp b hb)).1 hpb
    have := h6 b ((memT b).1 hb).1
    omega
  -- the largest prime is not a source
  have hgP : P.max' hne ∈ P := Finset.max'_mem P hne
  have hgT : P.max' hne ∈ T := by
    refine (memT _).2 ⟨hgP, ?_⟩
    rintro ⟨y, hy, hd⟩
    have hyle : y ≤ P.max' hne := Finset.le_max' P y hy
    have hg6 := h6 _ hgP
    have hy6 := h6 y hy
    have hle := Nat.le_of_dvd (by omega) hd
    have hcase : y + 1 = P.max' hne ∨ y + 1 = P.max' hne + 1 := by omega
    rcases hcase with h | h
    · omega
    · rw [h] at hd
      have h1 : P.max' hne ∣ 1 := (Nat.dvd_add_right (dvd_refl _)).1 hd
      have := Nat.dvd_one.1 h1
      omega
  have h2 : 2 ∣ sigma 1 V := by
    rw [hσ]
    have hg6 := h6 _ hgP
    exact (Nat.dvd_of_mod_eq_zero (by omega)).trans
      (Finset.dvd_prod_of_mem (fun z => z + 1) hgT)
  have hV1 : 1 < V := by
    have h1 : P.max' hne ∣ V := by rw [hVdef]; exact Finset.dvd_prod_of_mem (fun z => z) hgT
    have h2' := Nat.le_of_dvd hV h1
    have := (hP _ hgP).two_le
    omega
  -- facts about the sources
  have hAσ : ∀ x ∈ A, x ∣ sigma 1 V := by
    intro x hx
    obtain ⟨hxP, y, hy, hxy⟩ := (memA x).1 hx
    have hyT : y ∈ T := (memT y).2 ⟨hy, fun ⟨w, hw, hyw⟩ => hchain x hxP y hy w hw hxy hyw⟩
    rw [hσ]
    exact hxy.trans (Finset.dvd_prod_of_mem (fun z => z + 1) hyT)
  have hAV : ∀ x ∈ A, Nat.Coprime x V := by
    intro x hx
    rw [hVdef]
    refine Nat.Coprime.prod_right (fun z hz => ?_)
    refine (Nat.coprime_primes (hAp x hx) (hTp z hz)).2 ?_
    intro heq
    rw [heq] at hx
    exact ((memT z).1 hz).2 ((memA z).1 hx).2
  have hA1V : ∀ x ∈ A, Nat.Coprime (x + 1) V := by
    intro x hx
    obtain ⟨hxP, y, hy, hxy⟩ := (memA x).1 hx
    rw [hVdef]
    refine Nat.Coprime.prod_right (fun z hz => ?_)
    refine (((hTp z hz).coprime_iff_not_dvd).2 ?_).symm
    intro hzx
    exact hchain z ((memT z).1 hz).1 x hxP y hy hzx hxy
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
    have hA6 : ∀ x ∈ A, x % 6 = 5 := fun x hx => h6 x ((memA x).1 hx).1
    have hMSne : (M ∪ S).Nonempty := by
      obtain ⟨x0, hx0⟩ := hAne
      by_cases h : x0 ^ 2 ∣ sigma 1 V
      · exact ⟨x0, Finset.mem_union_right _ ((memS x0).2 ⟨hx0, h⟩)⟩
      · exact ⟨x0, Finset.mem_union_left _ ((memM x0).2 ⟨hx0, h⟩)⟩
    have hres := vclass_total_sat (V := V) M S hV hVs hcl h2
      (Finset.disjoint_left.2 (fun x hxM hxS => ((memM x).1 hxM).2 ((memS x).1 hxS).2))
      (fun x hx => hAp x (hMA x hx)) (fun x hx => hA6 x (hMA x hx))
      (fun x hx => hAV x (hMA x hx)) (fun x hx => hA1V x (hMA x hx))
      (fun x hx => hAσ x (hMA x hx)) (fun x hx => ((memM x).1 hx).2)
      (fun x hx => hAp x (hSA x hx))
      (fun x hx => by have := hA6 x (hSA x hx); omega)
      (fun x hx => hAV x (hSA x hx)) (fun x hx => ((memS x).1 hx).2) hMSne
    have e : (∏ x ∈ M, x) * (∏ x ∈ S, x) * V = ∏ x ∈ P, x := by
      rw [← hPAT, ← hSM, ← hVdef]; ring
    rwa [e] at hres

end A248008

#print axioms A248008.class_no_chain
