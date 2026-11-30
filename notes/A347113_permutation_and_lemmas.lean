import Mathlib
-- Kernel-checked groundwork for oeis-a347756 / oeis-a347755 (not a submission file).
-- Copies the statement definitions; namespace OMA.L_a347756. All theorems use only the axioms
-- propext, Classical.choice, Quot.sound. The whole file compiles.
-- Headline results:
--  * conj_of_growth: the conjecture follows from the small cases (mex <= 187) and the growth bound
--    "every composite c > 187 appears by index growthIndex c ~ c + (5/6) c / log c" (via mex_late).
--  * mex_chain / mex_chain_tol: if mex N = c and c <= M < 2c - 1, then
--    #primes in ((M+1)/2, c) <= #{P in (M/2, M+1] : P, 2P+1 prime} + #{q : q, (3q-1)/2 prime}
--      + #{non-doubling terms above M among the first N+1 terms}.
--    With Brun's sieve this reduces the conjecture to a first-order statement: before c appears,
--    only o(c/log c) non-doubling terms exceed (1+delta) c, for some delta < 1.
-- Other results: prime_entry, seqv_injective, finite_hits, no_cunningham, evens_appear, all_appear
-- (permutation), even_frontier, even_growth, frontier_upper, frontier_sharp, exceptional_runs,
-- mex_budget, mex_budget_sg, mex_ahead, even_case, mex_case_K.

namespace OMA.S_oeis_a347756
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ k ∉ l ∧ k ≠ l.headD 0 + 1 ∧ Nat.gcd k (l.headD 0 + 1) ≠ 1}
noncomputable def terms : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => next (terms n) :: terms n
noncomputable def mex (n : ℕ) : ℕ := sInf {k : ℕ | 0 < k ∧ k ∉ terms n}
end OMA.S_oeis_a347756

namespace OMA.L_a347756
open OMA.S_oeis_a347756

def H1 : Prop := ∀ c n : ℕ, 8 ≤ c → ¬ c.Prime → Even c → c ∉ OMA.S_oeis_a347756.terms n →
  ∃ q : ℕ, q.Prime ∧ c < 2 * q ∧ q < c ∧
    ∀ v ∈ OMA.S_oeis_a347756.terms n, ¬ (2 * q ≤ v + 1 ∧ q ∣ v + 1)

def H2 : Prop := ∀ c n : ℕ, 9 ≤ c → ¬ c.Prime → Odd c → c ∉ OMA.S_oeis_a347756.terms n →
  ∃ q : ℕ, q.Prime ∧ c < 2 * q ∧ q < c ∧
    ∀ v ∈ OMA.S_oeis_a347756.terms n, ¬ (2 * q ≤ v + 1 ∧ q ∣ v + 1)


/-- The defining property of a candidate for the next term. -/
abbrev Cand (l : List ℕ) (k : ℕ) : Prop :=
  0 < k ∧ k ∉ l ∧ k ≠ l.headD 0 + 1 ∧ Nat.gcd k (l.headD 0 + 1) ≠ 1

lemma cand_nonempty (l : List ℕ) (hl : 0 < l.headD 0) : {k : ℕ | Cand l k}.Nonempty := by
  set j := l.headD 0 + 1 with hj
  obtain ⟨N, hN⟩ : ∃ N, ∀ x ∈ l, x < N := ⟨l.sum + 1, fun x hx => by
    have := List.le_sum_of_mem hx; omega⟩
  refine ⟨j * (N + 2), by positivity, ?_, ?_, ?_⟩
  · intro h
    have := hN _ h
    have : N + 2 ≤ j * (N + 2) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  · intro h
    have : j * 1 < j * (N + 2) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    omega
  · rw [Nat.gcd_eq_right (Dvd.intro _ rfl)]; omega

lemma next_cand (l : List ℕ) (hl : 0 < l.headD 0) : Cand l (next l) :=
  Nat.sInf_mem (cand_nonempty l hl)

lemma next_eq (l : List ℕ) (k : ℕ) (hk : Cand l k) (hmin : ∀ m < k, ¬ Cand l m) :
    next l = k := by
  apply le_antisymm (Nat.sInf_le hk)
  by_contra h
  push Not at h
  have hne : {k : ℕ | Cand l k}.Nonempty := ⟨k, hk⟩
  exact hmin _ h (Nat.sInf_mem hne)

lemma terms_ne_nil (n : ℕ) : terms n ≠ [] := by
  cases n <;> simp [terms]

lemma terms_pos_aux : ∀ n, (∀ x ∈ terms n, 0 < x) := by
  intro n
  induction n with
  | zero => simp [terms]
  | succ n ih =>
    have hh : 0 < (terms n).headD 0 := by
      cases h : terms n with
      | nil => exact absurd h (terms_ne_nil n)
      | cons a t => simp only [List.headD_cons]; exact ih a (by simp [h])
    intro x hx
    simp only [terms, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact (next_cand _ hh).1
    · exact ih x hx

lemma head_pos (n : ℕ) : 0 < (terms n).headD 0 := by
  cases h : terms n with
  | nil => exact absurd h (terms_ne_nil n)
  | cons a t => simp only [List.headD_cons]; exact terms_pos_aux n a (by simp [h])

lemma head_mem (n : ℕ) : (terms n).headD 0 ∈ terms n := by
  cases h : terms n with
  | nil => exact absurd h (terms_ne_nil n)
  | cons a t => simp

lemma terms_mono {n m : ℕ} (h : n ≤ m) : ∀ x ∈ terms n, x ∈ terms m := by
  induction h with
  | refl => exact fun x hx => hx
  | step _ ih => intro x hx; simp only [terms, List.mem_cons]; exact Or.inr (ih x hx)

lemma one_mem (n : ℕ) : 1 ∈ terms n := terms_mono (Nat.zero_le n) 1 (by simp [terms])

/-- A prime enters the sequence only right after a term `v` with `q ∣ v + 1` and `2q ≤ v + 1`. -/
lemma prime_entry (q : ℕ) (hq : q.Prime) : ∀ n, q ∈ terms n →
    ∃ v ∈ terms n, 2 * q ≤ v + 1 ∧ q ∣ v + 1 := by
  intro n
  induction n with
  | zero =>
    intro h; simp [terms] at h; subst h; exact absurd hq Nat.not_prime_one
  | succ n ih =>
    intro h
    simp only [terms, List.mem_cons] at h
    rcases h with h | h
    · obtain ⟨_, _, hne, hg⟩ := next_cand _ (head_pos n)
      rw [← h] at hne hg
      set v := (terms n).headD 0
      have hdvd : q ∣ v + 1 := by
        rcases (Nat.coprime_or_dvd_of_prime hq (v + 1)) with hc | hd
        · exact absurd hc hg
        · exact hd
      refine ⟨v, ?_, ?_, hdvd⟩
      · simp only [terms, List.mem_cons]; exact Or.inr (head_mem n)
      · obtain ⟨t, ht⟩ := hdvd
        have hq2 := hq.two_le
        rcases t with _ | _ | t
        · omega
        · omega
        · rw [ht]; nlinarith
    · obtain ⟨v, hv, h1, h2⟩ := ih h
      exact ⟨v, by simp only [terms, List.mem_cons]; exact Or.inr hv, h1, h2⟩

lemma mex_spec (n : ℕ) : 0 < mex n ∧ mex n ∉ terms n ∧ ∀ k, 0 < k → k < mex n → k ∈ terms n := by
  have hne : {k : ℕ | 0 < k ∧ k ∉ terms n}.Nonempty := by
    refine ⟨(terms n).sum + 1, by omega, fun h => ?_⟩
    have := List.le_sum_of_mem h; omega
  have hm := Nat.sInf_mem hne
  refine ⟨hm.1, hm.2, fun k hk hlt => ?_⟩
  by_contra hc
  exact Nat.notMem_of_lt_sInf hlt ⟨hk, hc⟩


lemma next_le_of (n u : ℕ) (hu0 : 0 < u) (hu : u ∉ terms n) (hj : u ≠ (terms n).headD 0 + 1)
    (hg : Nat.gcd u ((terms n).headD 0 + 1) ≠ 1) : next (terms n) ≤ u :=
  Nat.sInf_le ⟨hu0, hu, hj, hg⟩

lemma head_succ (n : ℕ) : (terms (n + 1)).headD 0 = next (terms n) := rfl

lemma head_succ_ne {k k' : ℕ} (h : k < k') :
    (terms (k + 1)).headD 0 ≠ (terms (k' + 1)).headD 0 := by
  intro heq
  have hmem : (terms (k + 1)).headD 0 ∈ terms k' := terms_mono (by omega) _ (head_mem (k + 1))
  rw [heq, head_succ] at hmem
  exact (next_cand _ (head_pos k')).2.1 hmem

/-- While an even number `E` is missing, each odd term (other than `E - 1`) is followed by a term
at most `E`; so the number of such odd terms before time `n` is at most `E`. -/
theorem odd_terms_le (n E : ℕ) (hE : Even E) (hE0 : 0 < E) (hEn : E ∉ terms n) :
    ((Finset.range n).filter (fun k => Odd ((terms k).headD 0) ∧
      (terms k).headD 0 + 1 ≠ E)).card ≤ E := by
  set S := (Finset.range n).filter (fun k => Odd ((terms k).headD 0) ∧ (terms k).headD 0 + 1 ≠ E)
  have hmap : ∀ k ∈ S, (terms (k + 1)).headD 0 ∈ Finset.Icc 1 E := by
    intro k hk
    simp only [S, Finset.mem_filter, Finset.mem_range] at hk
    obtain ⟨hkn, hodd, hne⟩ := hk
    have hEk : E ∉ terms k := fun h => hEn (terms_mono hkn.le E h)
    have hle : next (terms k) ≤ E := by
      apply next_le_of k E hE0 hEk (Ne.symm hne)
      have h2 : 2 ∣ Nat.gcd E ((terms k).headD 0 + 1) :=
        Nat.dvd_gcd (even_iff_two_dvd.mp hE) (even_iff_two_dvd.mp (Odd.add_one hodd))
      intro h1; rw [h1] at h2; omega
    rw [head_succ, Finset.mem_Icc]
    exact ⟨(next_cand _ (head_pos k)).1, hle⟩
  have hinj : Set.InjOn (fun k => (terms (k + 1)).headD 0) S := by
    intro k hk k' hk' heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact head_succ_ne h heq
    · exact head_succ_ne h heq.symm
  calc S.card = (S.image (fun k => (terms (k + 1)).headD 0)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.Icc 1 E).card := Finset.card_le_card (fun x hx => by
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx; exact hmap k hk)
    _ = E := by simp


/-- Regime lemma: once every composite below `c` (and 1) is in, while `c` is still missing, any later
term below `c` is a prime, and if `j` shares a prime factor `r` of `c` (with `r` already in), the next
term is `c` itself or a prime dividing `j` that is below `c`. -/
theorem regime (c n k : ℕ) (hnk : n ≤ k) (hall : ∀ d, 0 < d → d < c → ¬ d.Prime → d ∈ terms n)
    (hc : c ∉ terms k) (hc0 : 0 < c) :
    (next (terms k) < c → (next (terms k)).Prime ∧ next (terms k) ∣ (terms k).headD 0 + 1) ∧
    (∀ r, r.Prime → r ∣ c → r ∈ terms k → r ∣ (terms k).headD 0 + 1 →
      c ≠ (terms k).headD 0 + 1 →
      next (terms k) = c ∨ (next (terms k) < c ∧ (next (terms k)).Prime ∧
        next (terms k) ∣ (terms k).headD 0 + 1)) := by
  obtain ⟨hpos, hnot, hne, hg⟩ := next_cand _ (head_pos k)
  have part1 : next (terms k) < c → (next (terms k)).Prime ∧
      next (terms k) ∣ (terms k).headD 0 + 1 := by
    intro hlt
    have hp : (next (terms k)).Prime := by
      by_contra hnp
      exact hnot (terms_mono hnk _ (hall _ hpos hlt hnp))
    refine ⟨hp, ?_⟩
    rcases Nat.coprime_or_dvd_of_prime hp ((terms k).headD 0 + 1) with h | h
    · exact absurd h hg
    · exact h
  refine ⟨part1, ?_⟩
  intro r hr hrc _ hrj hcj
  have hle : next (terms k) ≤ c := by
    apply next_le_of k c hc0 hc hcj
    intro h1
    have : r ∣ Nat.gcd c ((terms k).headD 0 + 1) := Nat.dvd_gcd hrc hrj
    rw [h1] at this
    exact hr.one_lt.ne' (Nat.dvd_one.mp this)
  rcases hle.lt_or_eq with h | h
  · exact Or.inr ⟨h, part1 h⟩
  · exact Or.inl h



/-- The `k`-th term of A347113 (0-indexed: `seqv 0 = 1`). -/
noncomputable def seqv (k : ℕ) : ℕ := (terms k).headD 0

lemma seqv_succ (k : ℕ) : seqv (k + 1) = next (terms k) := rfl

lemma seqv_pos (k : ℕ) : 0 < seqv k := head_pos k

lemma seqv_mem (k : ℕ) : seqv k ∈ terms k := head_mem k

lemma mem_terms_iff (n x : ℕ) : x ∈ terms n ↔ ∃ k ≤ n, seqv k = x := by
  constructor
  · induction n with
    | zero => intro h; simp [terms] at h; exact ⟨0, le_rfl, by simp [seqv, terms, h]⟩
    | succ n ih =>
      intro h
      simp only [terms, List.mem_cons] at h
      rcases h with h | h
      · exact ⟨n + 1, le_rfl, by rw [seqv_succ, h]⟩
      · obtain ⟨k, hk, hk'⟩ := ih h; exact ⟨k, by omega, hk'⟩
  · rintro ⟨k, hk, rfl⟩; exact terms_mono hk _ (seqv_mem k)

lemma seqv_injective : Function.Injective seqv := by
  intro k k' h
  by_contra hne
  wlog hlt : k < k' generalizing k k'
  · exact this h.symm (Ne.symm hne) (by omega)
  obtain ⟨m, rfl⟩ : ∃ m, k' = m + 1 := ⟨k' - 1, by omega⟩
  have hmem : seqv k ∈ terms m := terms_mono (by omega) _ (seqv_mem k)
  rw [h, seqv_succ] at hmem
  exact (next_cand _ (head_pos m)).2.1 hmem

lemma finite_le (X : ℕ) : {k | seqv k ≤ X}.Finite := by
  have : {k | seqv k ≤ X} ⊆ seqv ⁻¹' (Set.Iic X) := fun k hk => hk
  exact Set.Finite.subset ((Set.finite_Iic X).preimage seqv_injective.injOn) this

/-- If `u` never appears, the steps whose `j` shares a factor with `u` are finitely many. -/
lemma finite_hits (u : ℕ) (hu0 : 0 < u) (hu : ∀ k, seqv k ≠ u) :
    {k | Nat.gcd u (seqv k + 1) ≠ 1}.Finite := by
  have hsub : {k | Nat.gcd u (seqv k + 1) ≠ 1} ⊆
      (fun k => k + 1) ⁻¹' {k | seqv k ≤ u} ∪ {k | seqv k + 1 = u} := by
    intro k hk
    by_cases hj : seqv k + 1 = u
    · exact Or.inr hj
    · left
      show seqv (k + 1) ≤ u
      rw [seqv_succ]
      apply next_le_of k u hu0 _ (Ne.symm hj) hk
      intro hm; obtain ⟨i, _, hi⟩ := (mem_terms_iff k u).mp hm; exact hu i hi
  apply Set.Finite.subset _ hsub
  apply Set.Finite.union
  · exact (finite_le u).preimage (fun a _ b _ h => by simpa using h)
  · apply Set.Subsingleton.finite
    intro a ha b hb
    exact seqv_injective (by simp only [Set.mem_setOf_eq] at ha hb; omega)

lemma chain_closed (x : ℕ → ℕ) (hx : ∀ i, x (i + 1) = 2 * x i + 1) (i : ℕ) :
    x i + 1 = 2 ^ i * (x 0 + 1) := by
  induction i with
  | zero => simp
  | succ i ih => rw [hx, pow_succ]; nlinarith

/-- No infinite Cunningham chain of the first kind. -/
lemma no_cunningham (x : ℕ → ℕ) (hx : ∀ i, x (i + 1) = 2 * x i + 1) (hp : ∀ i, (x i).Prime)
    (h2 : x 0 ≠ 2) : False := by
  set P := x 0 with hP
  have hPp : P.Prime := hp 0
  have hP3 : 3 ≤ P := by have := hPp.two_le; omega
  have := Fact.mk hPp
  have hc := chain_closed x hx (P - 1)
  have hz : ((x (P - 1) : ℕ) : ZMod P) = 0 := by
    have h1 : ((x (P - 1) + 1 : ℕ) : ZMod P) = ((2 ^ (P - 1) * (P + 1) : ℕ) : ZMod P) := by
      rw [hc]
    push_cast at h1
    have h2' : (2 : ZMod P) ≠ 0 := by
      intro h
      have : ((2 : ℕ) : ZMod P) = 0 := by exact_mod_cast h
      rw [ZMod.natCast_eq_zero_iff] at this
      have := Nat.le_of_dvd (by norm_num) this; omega
    rw [ZMod.pow_card_sub_one_eq_one h2', ZMod.natCast_self] at h1
    simpa using h1
  rw [ZMod.natCast_eq_zero_iff] at hz
  rcases (hp (P - 1)).eq_one_or_self_of_dvd P hz with h | h
  · omega
  · have hmono : ∀ i, x 0 + i ≤ x i := by
      intro i; induction i with
      | zero => simp
      | succ i ih => rw [hx]; omega
    have := hmono (P - 1)
    omega

lemma ge_minFac_of_gcd (y j : ℕ) (hy : 0 < y) (_hj : j ≠ 1) (hg : Nat.gcd y j ≠ 1) : j.minFac ≤ y := by
  set g := Nat.gcd y j
  have hq := Nat.minFac_prime hg
  have hqj : g.minFac ∣ j := (Nat.minFac_dvd g).trans (Nat.gcd_dvd_right y j)
  have hqy : g.minFac ∣ y := (Nat.minFac_dvd g).trans (Nat.gcd_dvd_left y j)
  exact (Nat.minFac_le_of_dvd hq.two_le hqj).trans (Nat.le_of_dvd hy hqy)

/-- Every even number appears in A347113. -/
theorem evens_appear (E : ℕ) (hE : Even E) (hE0 : 0 < E) : ∃ k, seqv k = E := by
  by_contra hcon
  push Not at hcon
  -- odd terms are finitely many
  have hodd : {k | Odd (seqv k)}.Finite := by
    apply (finite_hits E hE0 hcon).subset
    intro k hk
    have h2 : 2 ∣ Nat.gcd E (seqv k + 1) :=
      Nat.dvd_gcd (even_iff_two_dvd.mp hE) (even_iff_two_dvd.mp (Odd.add_one hk))
    intro h1; rw [h1] at h2; omega
  obtain ⟨T0, hT0⟩ := hodd.bddAbove
  set T := T0 + 1
  have hev : ∀ k, T ≤ k → Even (seqv k) := by
    intro k hk
    rcases Nat.even_or_odd (seqv k) with h | h
    · exact h
    · have := hT0 h; omega
  set B := ∑ i ∈ Finset.range T, seqv i
  have hB : ∀ i, i < T → seqv i ≤ B := fun i hi =>
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hi)
  have hbig : ∀ v, Odd v → B < v → ∀ k, seqv k ≠ v := by
    intro v hv hvB k hk
    by_cases hkT : k < T
    · have := hB k hkT; omega
    · have := hev k (by omega); rw [hk] at this
      exact (Nat.not_even_iff_odd.mpr hv) this
  -- each odd prime r below B divides j only finitely often
  have hr : ∀ r, r.Prime → 3 ≤ r → {k | r ∣ seqv k + 1}.Finite := by
    intro r hrp hr3
    have hu0 : 0 < r * (2 * B + 1) := by positivity
    have hunever := hbig (r * (2 * B + 1))
      (Nat.odd_mul.mpr ⟨hrp.odd_of_ne_two (by omega), by exact odd_two_mul_add_one B⟩)
      (by nlinarith)
    apply (finite_hits _ hu0 hunever).subset
    intro k hk
    have : r ∣ Nat.gcd (r * (2 * B + 1)) (seqv k + 1) := Nat.dvd_gcd (dvd_mul_right _ _) hk
    intro h1; rw [h1] at this; exact hrp.one_lt.ne' (Nat.dvd_one.mp this)
  have hS4 : {k | ∃ r, r.Prime ∧ 3 ≤ r ∧ r ≤ B ∧ r ∣ seqv k + 1}.Finite := by
    have : {k | ∃ r, r.Prime ∧ 3 ≤ r ∧ r ≤ B ∧ r ∣ seqv k + 1} ⊆
        ⋃ r ∈ (Finset.range (B + 1)).filter (fun r => r.Prime ∧ 3 ≤ r), {k | r ∣ seqv k + 1} := by
      intro k ⟨r, hrp, hr3, hrB, hrk⟩
      simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_range]
      exact ⟨r, ⟨by omega, hrp, hr3⟩, hrk⟩
    apply Set.Finite.subset _ this
    apply Set.Finite.biUnion (Finset.finite_toSet _)
    intro r hrm
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hrm
    exact hr r hrm.2.1 hrm.2.2
  obtain ⟨T4, hT4⟩ := hS4.bddAbove
  set T3 := T + T4 + 1
  -- from T3 on, j is prime and the next term is 2j
  have hstep : ∀ k, T3 ≤ k → (seqv k + 1).Prime ∧ seqv (k + 1) = 2 * (seqv k + 1) := by
    intro k hk
    set j := seqv k + 1 with hjdef
    have hke : Even (seqv k) := hev k (by omega)
    have hk1e : Even (seqv (k + 1)) := hev (k + 1) (by omega)
    have hjodd : Odd j := Even.add_one hke
    have hj3 : 3 ≤ j := by
      have := seqv_pos k; obtain ⟨t, ht⟩ := hke; omega
    have hj1 : j ≠ 1 := by omega
    set p := j.minFac
    have hpp : p.Prime := Nat.minFac_prime hj1
    have hpj : p ∣ j := Nat.minFac_dvd j
    have hp2 : p ≠ 2 := by
      intro h; rw [h] at hpj
      exact (Nat.not_even_iff_odd.mpr hjodd) (even_iff_two_dvd.mpr hpj)
    have hpB : B < p := by
      by_contra hle; push Not at hle
      have : k ∈ {k | ∃ r, r.Prime ∧ 3 ≤ r ∧ r ≤ B ∧ r ∣ seqv k + 1} :=
        ⟨p, hpp, by have := hpp.two_le; omega, hle, hpj⟩
      have := hT4 this; omega
    have hpodd : Odd p := hpp.odd_of_ne_two hp2
    have hpnever := hbig p hpodd hpB
    have hpnot : p ∉ terms k := by
      intro hm; obtain ⟨i, _, hi⟩ := (mem_terms_iff k p).mp hm; exact hpnever i hi
    obtain ⟨hy0, hynot, hyne, hyg⟩ := next_cand _ (head_pos k)
    rw [← seqv_succ] at hy0 hynot hyne hyg
    have hyp : p ≤ seqv (k + 1) := ge_minFac_of_gcd _ _ hy0 hj1 hyg
    have hjprime : j.Prime := by
      by_contra hnp
      have hpltj : p ≠ j := fun h => hnp (h ▸ hpp)
      have hle : seqv (k + 1) ≤ p := by
        rw [seqv_succ]
        apply next_le_of k p hpp.pos hpnot hpltj
        show Nat.gcd p j ≠ 1
        rw [Nat.gcd_eq_left hpj]; exact hpp.one_lt.ne'
      have heq : seqv (k + 1) = p := le_antisymm hle hyp
      rw [heq] at hk1e
      exact (Nat.not_even_iff_odd.mpr hpodd) hk1e
    refine ⟨hjprime, ?_⟩
    have hpj' : p = j := (Nat.Prime.eq_one_or_self_of_dvd hjprime p hpj).resolve_left hpp.one_lt.ne'
    have h3never := hbig (3 * j) (Nat.odd_mul.mpr ⟨by decide, hjodd⟩) (by omega)
    have h3not : 3 * j ∉ terms k := by
      intro hm; obtain ⟨i, _, hi⟩ := (mem_terms_iff k _).mp hm; exact h3never i hi
    have hle3 : seqv (k + 1) ≤ 3 * j := by
      rw [seqv_succ]
      apply next_le_of k (3 * j) (by omega) h3not (by show 3 * j ≠ seqv k + 1; omega)
      show Nat.gcd (3 * j) j ≠ 1
      rw [Nat.gcd_eq_right (dvd_mul_left j 3)]; omega
    have hjdvd : j ∣ seqv (k + 1) := by
      rcases Nat.coprime_or_dvd_of_prime hjprime (seqv (k + 1)) with h | h
      · exact absurd (Nat.Coprime.symm h) hyg
      · exact h
    obtain ⟨t, ht⟩ := hjdvd
    have ht1 : t ≠ 1 := by intro h; rw [h, mul_one] at ht; exact hyne ht
    have ht0 : t ≠ 0 := by intro h; rw [h, mul_zero] at ht; omega
    have ht3 : t ≤ 3 := by
      by_contra h; push Not at h
      have : j * 4 ≤ j * t := Nat.mul_le_mul_left j h
      omega
    rcases (show t = 2 ∨ t = 3 by omega) with h | h
    · rw [ht, h]; ring
    · rw [h] at ht
      rw [ht] at hk1e
      exact absurd hk1e (Nat.not_even_iff_odd.mpr (Nat.odd_mul.mpr ⟨hjodd, by decide⟩))
  -- the chain j, 2j+1, 4j+3, ... would be prime forever
  apply no_cunningham (fun i => seqv (T3 + i) + 1)
  · intro i
    have := (hstep (T3 + i) (by omega)).2
    simp only [show T3 + (i + 1) = T3 + i + 1 by omega, this]
  · intro i; exact (hstep (T3 + i) (by omega)).1
  · simp only [Nat.add_zero]
    have := hev T3 (by omega)
    intro h
    have h1 : seqv T3 = 1 := by omega
    rw [h1] at this; exact (by decide : ¬ Even 1) this

/-- Every positive integer appears in A347113 (so A347113 is a permutation of the positive
integers; injectivity is `seqv_injective`). -/
theorem all_appear (m : ℕ) (hm : 0 < m) : ∃ k, seqv k = m := by
  rcases Nat.lt_or_ge m 2 with h1 | h2
  · exact ⟨0, by simp [seqv, terms]; omega⟩
  set r := m.minFac
  have hrp : r.Prime := Nat.minFac_prime (by omega)
  have hrm : r ∣ m := Nat.minFac_dvd m
  by_cases hr2 : r = 2
  · exact evens_appear m (even_iff_two_dvd.mpr (hr2 ▸ hrm)) hm
  by_contra hcon
  push Not at hcon
  have hfin := finite_hits m hm hcon
  have hrodd : Odd r := hrp.odd_of_ne_two hr2
  -- even numbers v_t = r (2t+1) - 1 all appear, and each is followed by a hit
  have hv : ∀ t : ℕ, ∃ k, seqv k = r * (2 * t + 1) - 1 := by
    intro t
    apply evens_appear
    · obtain ⟨s, hs⟩ := hrodd
      refine ⟨r * t + s, ?_⟩
      rw [hs]; ring_nf; omega
    · have := hrp.two_le
      have : r ≤ r * (2 * t + 1) := Nat.le_mul_of_pos_right _ (by omega)
      omega
  choose K hK using hv
  have hKinj : Function.Injective K := by
    intro t t' h
    have := congrArg seqv h
    rw [hK, hK] at this
    have hr2' := hrp.two_le
    have h1 : r * (2 * t + 1) = r * (2 * t' + 1) := by
      have := Nat.mul_le_mul_left r (show 1 ≤ 2 * t + 1 by omega)
      have := Nat.mul_le_mul_left r (show 1 ≤ 2 * t' + 1 by omega)
      omega
    have := Nat.eq_of_mul_eq_mul_left hrp.pos h1
    omega
  have hsub : Set.range K ⊆ {k | Nat.gcd m (seqv k + 1) ≠ 1} := by
    rintro _ ⟨t, rfl⟩
    show Nat.gcd m (seqv (K t) + 1) ≠ 1
    rw [hK]
    have : r ∣ r * (2 * t + 1) - 1 + 1 := by
      have := hrp.two_le
      rw [Nat.sub_add_cancel (by nlinarith)]; exact dvd_mul_right _ _
    have h := Nat.dvd_gcd hrm this
    intro h1; rw [h1] at h; exact hrp.one_lt.ne' (Nat.dvd_one.mp h)
  exact Set.infinite_range_of_injective hKinj (hfin.subset hsub)

/-- (a) A term above a missing even number `E` follows an even term (or the term `E - 1`). -/
lemma ahead_prev_even (k E : ℕ) (hE : Even E) (hE0 : 0 < E) (hEk : E ∉ terms k)
    (h : E < seqv (k + 1)) : Even (seqv k) ∨ seqv k + 1 = E := by
  by_contra hc
  push Not at hc
  obtain ⟨hodd, hne⟩ := hc
  have hodd' : Odd (seqv k) := Nat.not_even_iff_odd.mp hodd
  have hle : seqv (k + 1) ≤ E := by
    rw [seqv_succ]
    apply next_le_of k E hE0 hEk (Ne.symm hne)
    have h2 : 2 ∣ Nat.gcd E (seqv k + 1) :=
      Nat.dvd_gcd (even_iff_two_dvd.mp hE) (even_iff_two_dvd.mp (Odd.add_one hodd'))
    show Nat.gcd E (seqv k + 1) ≠ 1
    intro h1; rw [h1] at h2; omega
  omega

/-- (b) Window lemma: if `j = seqv k + 1` is composite with least prime `r`, and among the `g + 2`
consecutive multiples of `r` just above `X` at most `g` have been used, then the next term is at most
the top of that window. -/
lemma window_le (k X g : ℕ) (hj : ¬ (seqv k + 1).Prime)
    (hcount : (((Finset.range (g + 2)).image
      (fun i => (seqv k + 1).minFac * (X / (seqv k + 1).minFac + 1 + i))).filter
        (· ∈ terms k)).card ≤ g) :
    seqv (k + 1) ≤ (seqv k + 1).minFac * (X / (seqv k + 1).minFac + g + 2) := by
  set j := seqv k + 1 with hjdef
  set r := j.minFac
  have hj1 : j ≠ 1 := by have := seqv_pos k; omega
  have hr : r.Prime := Nat.minFac_prime hj1
  have hr0 : 0 < r := hr.pos
  set S := (Finset.range (g + 2)).image (fun i => r * (X / r + 1 + i))
  have hinj : Set.InjOn (fun i => r * (X / r + 1 + i)) (Finset.range (g + 2) : Set ℕ) := by
    intro a _ b _ h
    have := Nat.eq_of_mul_eq_mul_left hr0 h
    omega
  have hScard : S.card = g + 2 := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  -- unused elements of S
  have hF : 2 ≤ (S.filter (fun u => u ∉ terms k)).card := by
    have := Finset.card_filter_add_card_filter_not (s := S) (fun u => u ∈ terms k)
    omega
  -- pick an unused element different from j
  obtain ⟨u, huF, hune⟩ : ∃ u ∈ S.filter (fun u => u ∉ terms k), u ≠ j := by
    by_contra hall
    push Not at hall
    have : S.filter (fun u => u ∉ terms k) ⊆ {j} := fun u hu => Finset.mem_singleton.mpr (hall u hu)
    have := Finset.card_le_card this
    simp at this; omega
  simp only [S, Finset.mem_filter, Finset.mem_image, Finset.mem_range] at huF
  obtain ⟨⟨i, hi, rfl⟩, hunot⟩ := huF
  have hle : seqv (k + 1) ≤ r * (X / r + 1 + i) := by
    rw [seqv_succ]
    apply next_le_of k _ (by positivity) hunot hune
    have : r ∣ Nat.gcd (r * (X / r + 1 + i)) j := Nat.dvd_gcd (dvd_mul_right _ _) (Nat.minFac_dvd j)
    show Nat.gcd (r * (X / r + 1 + i)) j ≠ 1
    intro h1; rw [h1] at this; exact hr.one_lt.ne' (Nat.dvd_one.mp this)
  calc seqv (k + 1) ≤ r * (X / r + 1 + i) := hle
    _ ≤ r * (X / r + g + 2) := Nat.mul_le_mul_left r (by omega)

/-- Cunningham chains, mod 3: a chain `x (i+1) = 2 x i + 1` of primes above 3 of length 2 needs
`x 0 ≡ 2 (mod 3)`. -/
lemma chain_mod3 (x : ℕ → ℕ) (hx : ∀ i, x (i + 1) = 2 * x i + 1) (h0 : (x 0).Prime)
    (h1 : (x 1).Prime) (hbig : 3 < x 0) : x 0 % 3 = 2 := by
  have e1 : x 1 = 2 * x 0 + 1 := hx 0
  by_contra hne
  have hm : x 0 % 3 = 0 ∨ x 0 % 3 = 1 := by omega
  rcases hm with hm | hm
  · have : 3 ∣ x 0 := Nat.dvd_of_mod_eq_zero hm
    rcases h0.eq_one_or_self_of_dvd 3 this with h | h <;> omega
  · have : 3 ∣ x 1 := by rw [e1]; omega
    rcases h1.eq_one_or_self_of_dvd 3 this with h | h <;> omega

/-- Cunningham chains, mod 5: a chain of 4 primes above 5 needs `x 0 ≡ 4 (mod 5)`. -/
lemma chain_mod5 (x : ℕ → ℕ) (hx : ∀ i, x (i + 1) = 2 * x i + 1)
    (hp : ∀ i, i ≤ 3 → (x i).Prime) (hbig : 5 < x 0) : x 0 % 5 = 4 := by
  have e1 : x 1 = 2 * x 0 + 1 := hx 0
  have e2 : x 2 = 2 * x 1 + 1 := hx 1
  have e3 : x 3 = 2 * x 2 + 1 := hx 2
  have hmono : x 0 ≤ x 1 ∧ x 1 ≤ x 2 ∧ x 2 ≤ x 3 := by omega
  have key : ∀ i, i ≤ 3 → ¬ 5 ∣ x i := by
    intro i hi hd
    rcases (hp i hi).eq_one_or_self_of_dvd 5 hd with h | h
    · omega
    · interval_cases i <;> omega
  by_contra hne
  have k0 := key 0 (by omega)
  have k1 := key 1 (by omega)
  have k2 := key 2 (by omega)
  have k3 := key 3 le_rfl
  rw [Nat.dvd_iff_mod_eq_zero] at k0 k1 k2 k3
  rw [e3, e2, e1] at k3
  rw [e2, e1] at k2
  rw [e1] at k1
  have hc : x 0 % 5 = 1 ∨ x 0 % 5 = 2 ∨ x 0 % 5 = 3 := by omega
  rcases hc with hc | hc | hc <;> omega

/-- (c) Even-frontier inequality: while an even `E` is missing at time `n`,
`n ≤ (3/2) E + 1 + G`, where `G` counts the even terms above `E` so far. -/
theorem even_frontier (n E : ℕ) (hE : Even E) (hE0 : 0 < E) (hEn : E ∉ terms n) :
    n ≤ E + E / 2 + 1 + ((Finset.range (n + 1)).filter (fun k => Even (seqv k) ∧ E < seqv k)).card := by
  have hnever : ∀ k ≤ n, seqv k ≠ E := fun k hk h => hEn ((mem_terms_iff n E).mpr ⟨k, hk, h⟩)
  set R := Finset.range (n + 1)
  set Od := R.filter (fun k => Odd (seqv k))
  set Lo := R.filter (fun k => Even (seqv k) ∧ seqv k < E)
  set Hi := R.filter (fun k => Even (seqv k) ∧ E < seqv k)
  have hsplit : R.card ≤ Od.card + Lo.card + Hi.card := by
    have : R ⊆ Od ∪ Lo ∪ Hi := by
      intro k hk
      have hkn : k ≤ n := by simp [R] at hk; omega
      simp only [Od, Lo, Hi, Finset.mem_union, Finset.mem_filter]
      rcases Nat.even_or_odd (seqv k) with he | ho
      · rcases lt_or_gt_of_ne (hnever k hkn) with h | h
        · exact Or.inl (Or.inr ⟨hk, he, h⟩)
        · exact Or.inr ⟨hk, he, h⟩
      · exact Or.inl (Or.inl ⟨hk, ho⟩)
    calc R.card ≤ (Od ∪ Lo ∪ Hi).card := Finset.card_le_card this
      _ ≤ (Od ∪ Lo).card + Hi.card := Finset.card_union_le _ _
      _ ≤ Od.card + Lo.card + Hi.card := by have := Finset.card_union_le Od Lo; omega
  have hR : R.card = n + 1 := Finset.card_range _
  -- odd terms
  have hOd : Od.card ≤ E + 2 := by
    have hsub : Od ⊆ ((Finset.range n).filter (fun k => Odd ((terms k).headD 0) ∧
        (terms k).headD 0 + 1 ≠ E)) ∪ {n} ∪ R.filter (fun k => seqv k + 1 = E) := by
      intro k hk
      simp only [Od, R, Finset.mem_filter, Finset.mem_range] at hk
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, R]
      by_cases hkn : k = n
      · exact Or.inl (Or.inr hkn)
      · by_cases hj : seqv k + 1 = E
        · exact Or.inr ⟨hk.1, hj⟩
        · exact Or.inl (Or.inl ⟨by omega, hk.2, hj⟩)
    have h1 := odd_terms_le n E hE hE0 hEn
    have h3 : (R.filter (fun k => seqv k + 1 = E)).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro a ha b hb
      simp only [Finset.mem_filter] at ha hb
      exact seqv_injective (by omega)
    calc Od.card ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ _ := by
        have := Finset.card_union_le ((Finset.range n).filter (fun k => Odd ((terms k).headD 0) ∧
          (terms k).headD 0 + 1 ≠ E)) {n}
        simp only [Finset.card_singleton] at this
        omega
  -- even terms below E
  have hLo : Lo.card ≤ E / 2 := by
    have hmap : ∀ k ∈ Lo, seqv k / 2 ∈ Finset.Icc 1 (E / 2) := by
      intro k hk
      simp only [Lo, Finset.mem_filter] at hk
      obtain ⟨_, ⟨t, ht⟩, hlt⟩ := hk
      have := seqv_pos k
      simp only [Finset.mem_Icc]; omega
    have hinj : Set.InjOn (fun k => seqv k / 2) Lo := by
      intro a ha b hb h
      simp only [Lo, Finset.coe_filter, Set.mem_setOf_eq] at ha hb
      obtain ⟨_, ⟨t, ht⟩, _⟩ := ha
      obtain ⟨_, ⟨u, hu⟩, _⟩ := hb
      apply seqv_injective
      simp only at h
      omega
    calc Lo.card = (Lo.image (fun k => seqv k / 2)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.Icc 1 (E / 2)).card := Finset.card_le_card (fun x hx => by
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx; exact hmap k hk)
      _ = E / 2 := by simp
  omega

/-- Prime doubling: if `j = seqv k + 1` is prime and `2j` is unused, the next term is `2j`. -/
lemma prime_doubling (k : ℕ) (hj : (seqv k + 1).Prime) (h2 : 2 * (seqv k + 1) ∉ terms k) :
    seqv (k + 1) = 2 * (seqv k + 1) := by
  set j := seqv k + 1 with hjdef
  rw [seqv_succ]
  apply le_antisymm
  · apply next_le_of k (2 * j) (by have := hj.pos; omega) h2 (by show 2 * j ≠ j; have := hj.pos; omega)
    show Nat.gcd (2 * j) j ≠ 1
    rw [Nat.gcd_eq_right (dvd_mul_left j 2)]; exact hj.one_lt.ne'
  · obtain ⟨hpos, _, hne, hg⟩ := next_cand _ (head_pos k)
    have hdvd : j ∣ next (terms k) := by
      rcases Nat.coprime_or_dvd_of_prime hj (next (terms k)) with h | h
      · exact absurd (Nat.Coprime.symm h) hg
      · exact h
    obtain ⟨t, ht⟩ := hdvd
    have ht0 : t ≠ 0 := by intro h; rw [h, mul_zero] at ht; omega
    have ht1 : t ≠ 1 := by intro h; rw [h, mul_one] at ht; exact hne ht
    rw [ht]
    have : 2 ≤ t := by omega
    calc 2 * j = j * 2 := by ring
      _ ≤ j * t := Nat.mul_le_mul_left j this

/-- Even terms above a missing even `E` are bounded by `E/2 + 1` plus the number of steps where
two consecutive even terms are both above `E`. -/
theorem hi_le (n E : ℕ) (hE : Even E) (hE0 : 0 < E) (hEn : E ∉ terms n) :
    ((Finset.range (n + 1)).filter (fun k => Even (seqv k) ∧ E < seqv k)).card ≤
      E / 2 + 1 + ((Finset.range (n + 1)).filter (fun k => 1 ≤ k ∧ Even (seqv k) ∧ E < seqv k ∧
        Even (seqv (k - 1)) ∧ E < seqv (k - 1))).card := by
  have hnever : ∀ k ≤ n, seqv k ≠ E := fun k hk h => hEn ((mem_terms_iff n E).mpr ⟨k, hk, h⟩)
  set Hi := (Finset.range (n + 1)).filter (fun k => Even (seqv k) ∧ E < seqv k)
  set HH := (Finset.range (n + 1)).filter (fun k => 1 ≤ k ∧ Even (seqv k) ∧ E < seqv k ∧
        Even (seqv (k - 1)) ∧ E < seqv (k - 1))
  set A := Hi.filter (fun k => 1 ≤ k ∧ Even (seqv (k - 1)) ∧ seqv (k - 1) < E)
  set B := Hi.filter (fun k => 1 ≤ k ∧ seqv (k - 1) + 1 = E)
  have hcover : Hi ⊆ A ∪ B ∪ HH := by
    intro k hk
    have hk' := hk
    simp only [Hi, Finset.mem_filter, Finset.mem_range] at hk'
    obtain ⟨hkn, hke, hkE⟩ := hk'
    have hk1 : 1 ≤ k := by
      by_contra h0
      have : k = 0 := by omega
      subst this
      simp [seqv, terms] at hke
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hEm : E ∉ terms m := fun h => hEn (terms_mono (by omega) E h)
    have hprev := ahead_prev_even m E hE hE0 hEm hkE
    simp only [A, B, HH, Hi, Finset.mem_union, Finset.mem_filter, Finset.mem_range,
      Nat.add_sub_cancel]
    rcases hprev with hev | hEq
    · rcases lt_or_gt_of_ne (hnever m (by omega)) with hlt | hgt
      · exact Or.inl (Or.inl ⟨⟨by omega, hke, hkE⟩, by omega, hev, hlt⟩)
      · exact Or.inr ⟨by omega, by omega, hke, hkE, hev, hgt⟩
    · exact Or.inl (Or.inr ⟨⟨by omega, hke, hkE⟩, by omega, hEq⟩)
  have hA : A.card ≤ E / 2 := by
    have hmap : ∀ k ∈ A, seqv (k - 1) / 2 ∈ Finset.Icc 1 (E / 2) := by
      intro k hk
      simp only [A, Finset.mem_filter] at hk
      obtain ⟨_, _, ⟨t, ht⟩, hlt⟩ := hk
      have := seqv_pos (k - 1)
      simp only [Finset.mem_Icc]; omega
    have hinj : Set.InjOn (fun k => seqv (k - 1) / 2) A := by
      intro a ha b hb h
      simp only [A, Hi, Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_filter] at ha hb
      obtain ⟨_, ha1, ⟨t, ht⟩, _⟩ := ha
      obtain ⟨_, hb1, ⟨u, hu⟩, _⟩ := hb
      have := seqv_injective (show seqv (a - 1) = seqv (b - 1) by simp only at h; omega)
      omega
    calc A.card = (A.image (fun k => seqv (k - 1) / 2)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.Icc 1 (E / 2)).card := Finset.card_le_card (fun x hx => by
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx; exact hmap k hk)
      _ = E / 2 := by simp
  have hB : B.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    simp only [B, Hi, Finset.mem_filter] at ha hb
    have := seqv_injective (show seqv (a - 1) = seqv (b - 1) by omega)
    omega
  calc Hi.card ≤ (A ∪ B ∪ HH).card := Finset.card_le_card hcover
    _ ≤ (A ∪ B).card + HH.card := Finset.card_union_le _ _
    _ ≤ A.card + B.card + HH.card := by have := Finset.card_union_le A B; omega
    _ ≤ E / 2 + 1 + HH.card := by omega

/-- Consequence for even composites: while an even `E` is missing at time `n`,
`n ≤ 2E + 2 + HH`, with `HH` the number of double-ahead even steps. -/
theorem even_growth (n E : ℕ) (hE : Even E) (hE0 : 0 < E) (hEn : E ∉ terms n) :
    n ≤ 2 * E + 2 + ((Finset.range (n + 1)).filter (fun k => 1 ≤ k ∧ Even (seqv k) ∧ E < seqv k ∧
        Even (seqv (k - 1)) ∧ E < seqv (k - 1))).card := by
  have h1 := even_frontier n E hE hE0 hEn
  have h2 := hi_le n E hE hE0 hEn
  omega

/-- F-upper: if every positive even number below `E` is used by time `n`, then
`E ≤ n + 2 + U`, where `U` counts the unused odd numbers below `E`. -/
theorem frontier_upper (n E : ℕ) (hall : ∀ e, 0 < e → e < E → Even e → e ∈ terms n) :
    E ≤ n + 2 + ((Finset.range E).filter (fun o => Odd o ∧ o ∉ terms n)).card := by
  -- the used numbers below E, as a finset, inject into the indices 0..n
  set Used := (Finset.range E).filter (fun v => 0 < v ∧ v ∈ terms n)
  have hUsed : Used.card ≤ n + 1 := by
    have hsub : Used ⊆ (Finset.range (n + 1)).image seqv := by
      intro v hv
      simp only [Used, Finset.mem_filter] at hv
      obtain ⟨k, hk, rfl⟩ := (mem_terms_iff n v).mp hv.2.2
      exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩
    calc Used.card ≤ _ := Finset.card_le_card hsub
      _ ≤ (Finset.range (n + 1)).card := Finset.card_image_le
      _ = n + 1 := Finset.card_range _
  -- every v in [1, E) is used or is an unused odd number
  set Un := (Finset.range E).filter (fun o => Odd o ∧ o ∉ terms n)
  have hcover : (Finset.range E).filter (fun v => 0 < v) ⊆ Used ∪ Un := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_range] at hv
    simp only [Used, Un, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    by_cases hm : v ∈ terms n
    · exact Or.inl ⟨hv.1, hv.2, hm⟩
    · rcases Nat.even_or_odd v with he | ho
      · exact absurd (hall v hv.2 hv.1 he) hm
      · exact Or.inr ⟨hv.1, ho, hm⟩
  have hpos : ((Finset.range E).filter (fun v => 0 < v)).card = E - 1 := by
    have : (Finset.range E).filter (fun v => 0 < v) = Finset.Ioo 0 E := by
      ext v; simp [Finset.mem_Ioo]; omega
    rw [this]; simp
  have := Finset.card_le_card hcover
  have := Finset.card_union_le Used Un
  omega

/-- Linear bound for the even frontier while an odd multiple of an odd prime is missing: if `c` is
missing at time `n`, `p` is an odd prime dividing `c`, and every positive even number below `E` is
used, then `E / (2p) ≤ c + 3`. (Each even `v < E` with `p ∣ v + 1` is followed by a term `≤ c`.) -/
theorem even_frontier_odd_block (n c p E : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hpc : p ∣ c)
    (hc0 : 0 < c) (hc : c ∉ terms n)
    (hall : ∀ e, 0 < e → e < E → Even e → e ∈ terms n) : E / (2 * p) ≤ c + 3 := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hpodd : Odd p := hp.odd_of_ne_two hp2
  -- the even numbers v_i = (2i+1)p - 1 for i < E/(2p) are positive, even, below E, with p | v_i + 1
  set M := E / (2 * p)
  have hv : ∀ i < M, 0 < (2 * i + 1) * p - 1 ∧ (2 * i + 1) * p - 1 < E ∧
      Even ((2 * i + 1) * p - 1) ∧ p ∣ (2 * i + 1) * p - 1 + 1 := by
    intro i hi
    have h1 : p ≤ (2 * i + 1) * p := Nat.le_mul_of_pos_left p (by omega)
    have h2 : (2 * i + 1) * p ≤ E := by
      have hA : (2 * i + 1) * p ≤ 2 * p * M := by
        calc (2 * i + 1) * p ≤ (2 * M) * p := Nat.mul_le_mul_right p (by omega)
          _ = 2 * p * M := by ring
      calc (2 * i + 1) * p ≤ 2 * p * M := hA
        _ = M * (2 * p) := by ring
        _ ≤ E := Nat.div_mul_le_self E (2 * p)
    refine ⟨by omega, by omega, ?_, ?_⟩
    · obtain ⟨t, ht⟩ := hpodd
      refine ⟨i * p + t, ?_⟩
      have : (2 * i + 1) * p = 2 * (i * p) + 2 * t + 1 := by rw [ht]; ring
      omega
    · rw [Nat.sub_add_cancel (by omega)]; exact dvd_mul_left _ _
  -- each is a term at some index; for indices < n its successor is at most c
  have hidx : ∀ i < M, ∃ k ≤ n, seqv k = (2 * i + 1) * p - 1 := by
    intro i hi
    obtain ⟨h0, hE, he, _⟩ := hv i hi
    exact (mem_terms_iff n _).mp (hall _ h0 hE he)
  choose! K hKn hK using hidx
  set I := (Finset.range M).filter (fun i => K i < n ∧ (2 * i + 1) * p - 1 + 1 ≠ c)
  have hImap : ∀ i ∈ I, seqv (K i + 1) ∈ Finset.Icc 1 c := by
    intro i hi
    simp only [I, Finset.mem_filter, Finset.mem_range] at hi
    obtain ⟨hiM, hKlt, hne⟩ := hi
    have hcK : c ∉ terms (K i) := fun h => hc (terms_mono (by omega) c h)
    have hle : seqv (K i + 1) ≤ c := by
      rw [seqv_succ]
      apply next_le_of (K i) c hc0 hcK
      · show c ≠ seqv (K i) + 1
        rw [hK i hiM]; exact Ne.symm hne
      · show Nat.gcd c (seqv (K i) + 1) ≠ 1
        rw [hK i hiM]
        have := Nat.dvd_gcd hpc (hv i hiM).2.2.2
        intro h1; rw [h1] at this; exact hp.one_lt.ne' (Nat.dvd_one.mp this)
    simp only [Finset.mem_Icc]; exact ⟨seqv_pos _, hle⟩
  have hIinj : Set.InjOn (fun i => seqv (K i + 1)) I := by
    intro a ha b hb h
    simp only [I, Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_range] at ha hb
    have h1 : K a + 1 = K b + 1 := seqv_injective h
    have h2 : seqv (K a) = seqv (K b) := by rw [show K a = K b by omega]
    rw [hK a ha.1, hK b hb.1] at h2
    have h3 : (2 * a + 1) * p = (2 * b + 1) * p := by
      have := Nat.le_mul_of_pos_left p (show 0 < 2 * a + 1 by omega)
      have := Nat.le_mul_of_pos_left p (show 0 < 2 * b + 1 by omega)
      omega
    have := Nat.eq_of_mul_eq_mul_right hp.pos h3
    omega
  have hIcard : I.card ≤ c := by
    calc I.card = (I.image (fun i => seqv (K i + 1))).card := (Finset.card_image_of_injOn hIinj).symm
      _ ≤ (Finset.Icc 1 c).card := Finset.card_le_card (fun x hx => by
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx; exact hImap i hi)
      _ = c := by simp
  -- the excluded indices: K i = n (at most one) or v_i + 1 = c (at most one)
  have hrest : ((Finset.range M).filter (fun i => ¬ (K i < n ∧ (2 * i + 1) * p - 1 + 1 ≠ c))).card ≤ 2 := by
    have hsub : (Finset.range M).filter (fun i => ¬ (K i < n ∧ (2 * i + 1) * p - 1 + 1 ≠ c)) ⊆
        (Finset.range M).filter (fun i => K i = n) ∪
          (Finset.range M).filter (fun i => (2 * i + 1) * p - 1 + 1 = c) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union] at hi ⊢
      by_cases h : K i < n
      · exact Or.inr ⟨hi.1, by tauto⟩
      · exact Or.inl ⟨hi.1, by have := hKn i hi.1; omega⟩
    have hA : ((Finset.range M).filter (fun i => K i = n)).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro a ha b hb
      simp only [Finset.mem_filter, Finset.mem_range] at ha hb
      have h2 : seqv (K a) = seqv (K b) := by rw [ha.2, hb.2]
      rw [hK a ha.1, hK b hb.1] at h2
      have h3 : (2 * a + 1) * p = (2 * b + 1) * p := by
        have := Nat.le_mul_of_pos_left p (show 0 < 2 * a + 1 by omega)
        have := Nat.le_mul_of_pos_left p (show 0 < 2 * b + 1 by omega)
        omega
      have := Nat.eq_of_mul_eq_mul_right hp.pos h3
      omega
    have hB : ((Finset.range M).filter (fun i => (2 * i + 1) * p - 1 + 1 = c)).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro a ha b hb
      simp only [Finset.mem_filter, Finset.mem_range] at ha hb
      have h3 : (2 * a + 1) * p = (2 * b + 1) * p := by
        have := Nat.le_mul_of_pos_left p (show 0 < 2 * a + 1 by omega)
        have := Nat.le_mul_of_pos_left p (show 0 < 2 * b + 1 by omega)
        omega
      have := Nat.eq_of_mul_eq_mul_right hp.pos h3
      omega
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ 2 := by omega
  have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.range M)
    (fun i => K i < n ∧ (2 * i + 1) * p - 1 + 1 ≠ c)
  rw [Finset.card_range] at hsplit
  change I.card + _ = M at hsplit
  omega

/-- Sharp even frontier. While an even `E` is missing at time `n`,
`n + L' + 2 ≤ 3E/2 + B`, where `B` counts steps from an even term above `E` to a term above `E`, and
`L'` counts steps from an even term below `E` to a term below `E`. Hence `t(E) ≤ 3E/2 + 1` as soon
as `B ≤ L' + 2`. -/
theorem frontier_sharp (n E : ℕ) (hE : Even E) (hE0 : 0 < E) (hEn : E ∉ terms n) :
    n + ((Finset.range (n + 1)).filter (fun k => 1 ≤ k ∧ Even (seqv (k - 1)) ∧
        seqv (k - 1) < E ∧ seqv k < E)).card + 2 ≤
      E + E / 2 + ((Finset.range (n + 1)).filter (fun k => 1 ≤ k ∧ Even (seqv (k - 1)) ∧
        E < seqv (k - 1) ∧ E < seqv k)).card := by
  have hnever : ∀ k ≤ n, seqv k ≠ E := fun k hk h => hEn ((mem_terms_iff n E).mpr ⟨k, hk, h⟩)
  obtain ⟨h2, hh2⟩ := hE
  set R := Finset.range (n + 1)
  set LO := R.filter (fun k => ¬ Even (seqv k) ∧ seqv k < E)
  set LE := R.filter (fun k => Even (seqv k) ∧ seqv k < E)
  set Hi := R.filter (fun k => E < seqv k)
  set A := R.filter (fun k => 1 ≤ k ∧ Even (seqv (k - 1)) ∧ seqv (k - 1) < E ∧ E < seqv k)
  set Lp := R.filter (fun k => 1 ≤ k ∧ Even (seqv (k - 1)) ∧ seqv (k - 1) < E ∧ seqv k < E)
  set B := R.filter (fun k => 1 ≤ k ∧ Even (seqv (k - 1)) ∧ E < seqv (k - 1) ∧ E < seqv k)
  set C := R.filter (fun k => 1 ≤ k ∧ seqv (k - 1) + 1 = E)
  have hR : R.card = n + 1 := Finset.card_range _
  have hcov : R ⊆ LO ∪ LE ∪ Hi := by
    intro k hk
    have hkn : k ≤ n := by simp [R] at hk; omega
    simp only [LO, LE, Hi, Finset.mem_union, Finset.mem_filter]
    by_cases he : Even (seqv k)
    · rcases lt_or_gt_of_ne (hnever k hkn) with h | h
      · exact Or.inl (Or.inr ⟨hk, he, h⟩)
      · exact Or.inr ⟨hk, h⟩
    · rcases lt_or_gt_of_ne (hnever k hkn) with h | h
      · exact Or.inl (Or.inl ⟨hk, he, h⟩)
      · exact Or.inr ⟨hk, h⟩
  have hLO : LO.card ≤ h2 := by
    have hmap : ∀ k ∈ LO, seqv k / 2 ∈ Finset.range h2 := by
      intro k hk
      simp only [LO, Finset.mem_filter] at hk
      simp only [Finset.mem_range]; omega
    have hinj : Set.InjOn (fun k => seqv k / 2) LO := by
      intro a ha b hb h
      simp only [LO, Finset.coe_filter, Set.mem_setOf_eq] at ha hb
      have ha' := Nat.not_even_iff_odd.mp ha.2.1
      have hb' := Nat.not_even_iff_odd.mp hb.2.1
      obtain ⟨t, ht⟩ := ha'
      obtain ⟨u, hu⟩ := hb'
      apply seqv_injective
      simp only at h
      omega
    calc LO.card = (LO.image (fun k => seqv k / 2)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range h2).card := Finset.card_le_card (fun x hx => by
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx; exact hmap k hk)
      _ = h2 := by simp
  have hLE : LE.card + 1 ≤ h2 := by
    have hmap : ∀ k ∈ LE, seqv k / 2 ∈ Finset.Icc 1 (h2 - 1) := by
      intro k hk
      simp only [LE, Finset.mem_filter] at hk
      obtain ⟨_, ⟨t, ht⟩, hlt⟩ := hk
      have := seqv_pos k
      simp only [Finset.mem_Icc]; omega
    have hinj : Set.InjOn (fun k => seqv k / 2) LE := by
      intro a ha b hb h
      simp only [LE, Finset.coe_filter, Set.mem_setOf_eq] at ha hb
      obtain ⟨_, ⟨t, ht⟩, _⟩ := ha
      obtain ⟨_, ⟨u, hu⟩, _⟩ := hb
      apply seqv_injective
      simp only at h
      omega
    have : LE.card ≤ h2 - 1 := by
      calc LE.card = (LE.image (fun k => seqv k / 2)).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.Icc 1 (h2 - 1)).card := Finset.card_le_card (fun x hx => by
            obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx; exact hmap k hk)
        _ = h2 - 1 := by simp
    omega
  have hHi : Hi ⊆ A ∪ B ∪ C := by
    intro k hk
    have hk' := hk
    simp only [Hi, R, Finset.mem_filter, Finset.mem_range] at hk'
    obtain ⟨hkn, hkE⟩ := hk'
    have hk1 : 1 ≤ k := by
      by_contra h0
      have : k = 0 := by omega
      subst this
      simp [seqv, terms] at hkE
      omega
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hEm : E ∉ terms m := fun h => hEn (terms_mono (by omega) E h)
    have hprev := ahead_prev_even m E ⟨h2, hh2⟩ hE0 hEm hkE
    simp only [A, B, C, R, Finset.mem_union, Finset.mem_filter, Finset.mem_range, Nat.add_sub_cancel]
    rcases hprev with hev | hEq
    · rcases lt_or_gt_of_ne (hnever m (by omega)) with hlt | hgt
      · exact Or.inl (Or.inl ⟨by omega, by omega, hev, hlt, hkE⟩)
      · exact Or.inl (Or.inr ⟨by omega, by omega, hev, hgt, hkE⟩)
    · exact Or.inr ⟨by omega, by omega, hEq⟩
  have hC : C.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    simp only [C, Finset.mem_filter] at ha hb
    have := seqv_injective (show seqv (a - 1) = seqv (b - 1) by omega)
    omega
  have hAL : A.card + Lp.card ≤ LE.card := by
    have hdisj : Disjoint A Lp := by
      rw [Finset.disjoint_left]
      intro k ha hl
      simp only [A, Lp, Finset.mem_filter] at ha hl
      omega
    rw [← Finset.card_union_of_disjoint hdisj]
    have hinj : Set.InjOn (fun k => k - 1) (A ∪ Lp) := by
      intro a ha b hb h
      simp only [A, Lp, Finset.coe_union, Finset.coe_filter, Set.mem_union, Set.mem_setOf_eq] at ha hb
      simp only at h
      omega
    calc (A ∪ Lp).card = ((A ∪ Lp).image (fun k => k - 1)).card :=
          (Finset.card_image_of_injOn (by rw [Finset.coe_union]; exact hinj)).symm
      _ ≤ LE.card := Finset.card_le_card (fun x hx => by
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
          simp only [A, Lp, R, Finset.mem_union, Finset.mem_filter, Finset.mem_range] at hk
          simp only [LE, Finset.mem_filter, Finset.mem_range, R]
          rcases hk with hk | hk
          · exact ⟨by omega, hk.2.2.1, hk.2.2.2.1⟩
          · exact ⟨by omega, hk.2.2.1, hk.2.2.2.1⟩)
  have h1 : R.card ≤ LO.card + LE.card + Hi.card := by
    calc R.card ≤ (LO ∪ LE ∪ Hi).card := Finset.card_le_card hcov
      _ ≤ (LO ∪ LE).card + Hi.card := Finset.card_union_le _ _
      _ ≤ LO.card + LE.card + Hi.card := by have := Finset.card_union_le LO LE; omega
  have h3 : Hi.card ≤ A.card + B.card + C.card := by
    calc Hi.card ≤ (A ∪ B ∪ C).card := Finset.card_le_card hHi
      _ ≤ (A ∪ B).card + C.card := Finset.card_union_le _ _
      _ ≤ A.card + B.card + C.card := by have := Finset.card_union_le A B; omega
  have hE2 : E / 2 = h2 := by omega
  rw [hE2]
  omega

/-- Exceptional-run lemma. If the mex at time `N` is `c ≥ 4`, every prime `q ∈ (2c/3, c)` entered
before `N` right after a term above `c`. Apart from at most one `q` (the case `3q = 2c + 1`), that term
is not a simple doubling `2(v + 1)` of a term `v < c`. So the primes in `(2c/3, c)` number at most
`1 +` the steps from a non-doubling term above `c` down to a term below `c`. -/
theorem exceptional_runs (N c : ℕ) (hc4 : 4 ≤ c) (hmex : mex N = c) :
    ((Finset.range c).filter (fun q => q.Prime ∧ 2 * c < 3 * q)).card ≤ 1 +
      ((Finset.range N).filter (fun k => c < seqv k ∧ seqv (k + 1) < c ∧
        ¬ (1 ≤ k ∧ seqv (k - 1) < c ∧ seqv k = 2 * (seqv (k - 1) + 1)))).card := by
  obtain ⟨_, _, hlow⟩ := mex_spec N
  rw [hmex] at hlow
  set Q := (Finset.range c).filter (fun q => q.Prime ∧ 2 * c < 3 * q)
  set X := (Finset.range N).filter (fun k => c < seqv k ∧ seqv (k + 1) < c ∧
        ¬ (1 ≤ k ∧ seqv (k - 1) < c ∧ seqv k = 2 * (seqv (k - 1) + 1)))
  have hidx : ∀ q ∈ Q, ∃ k < N, seqv (k + 1) = q := by
    intro q hq
    simp only [Q, Finset.mem_filter, Finset.mem_range] at hq
    obtain ⟨i, hi, hiq⟩ := (mem_terms_iff N q).mp (hlow q hq.2.1.pos hq.1)
    rcases i with _ | k
    · simp [seqv, terms] at hiq
      rw [← hiq] at hq
      exact absurd hq.2.1 Nat.not_prime_one
    · exact ⟨k, by omega, hiq⟩
  choose! K hKN hKq using hidx
  -- basic facts about the step into q
  have hstep : ∀ q ∈ Q, ∃ m, seqv (K q) + 1 = q * m ∧ 2 ≤ m := by
    intro q hq
    have hqp : q.Prime := (Finset.mem_filter.mp hq).2.1
    obtain ⟨_, _, hne, hg⟩ := next_cand _ (head_pos (K q))
    have hne' : seqv (K q + 1) ≠ seqv (K q) + 1 := hne
    have hg' : Nat.gcd (seqv (K q + 1)) (seqv (K q) + 1) ≠ 1 := hg
    rw [hKq q hq] at hne' hg'
    have hdvd : q ∣ seqv (K q) + 1 := by
      rcases Nat.coprime_or_dvd_of_prime hqp (seqv (K q) + 1) with h | h
      · exact absurd h hg'
      · exact h
    obtain ⟨m, hm⟩ := hdvd
    refine ⟨m, hm, ?_⟩
    rcases m with _ | _ | m
    · omega
    · rw [zero_add, mul_one] at hm; exact absurd hm.symm hne'
    · omega
  set Q2 := Q.filter (fun q => 3 * q = 2 * c + 1)
  set Q1 := Q.filter (fun q => 3 * q ≠ 2 * c + 1)
  have hQ1 : ∀ q ∈ Q1, K q ∈ X := by
    intro q hq1
    have hq : q ∈ Q := (Finset.mem_filter.mp hq1).1
    have h3 : 3 * q ≠ 2 * c + 1 := (Finset.mem_filter.mp hq1).2
    have hqc : q < c ∧ 2 * c < 3 * q := by
      simp only [Q, Finset.mem_filter, Finset.mem_range] at hq; exact ⟨hq.1, hq.2.2⟩
    obtain ⟨m, hm, hm2⟩ := hstep q hq
    have h2q : q * 2 ≤ q * m := Nat.mul_le_mul_left q hm2
    simp only [X, Finset.mem_filter, Finset.mem_range]
    refine ⟨hKN q hq, by omega, by rw [hKq q hq]; exact hqc.1, ?_⟩
    rintro ⟨_, hlt, hdbl⟩
    have hm3 : 3 ≤ m := by
      by_contra hcon
      have : m = 2 := by omega
      rw [this] at hm
      omega
    have h3q : q * 3 ≤ q * m := Nat.mul_le_mul_left q hm3
    omega
  have hinj : Set.InjOn K Q1 := by
    intro a ha b hb h
    have ha' : a ∈ Q := (Finset.mem_filter.mp ha).1
    have hb' : b ∈ Q := (Finset.mem_filter.mp hb).1
    rw [← hKq a ha', ← hKq b hb', h]
  have hQ1c : Q1.card ≤ X.card := by
    calc Q1.card = (Q1.image K).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ X.card := Finset.card_le_card (fun x hx => by
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx; exact hQ1 q hq)
  have hQ2c : Q2.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    have := (Finset.mem_filter.mp ha).2
    have := (Finset.mem_filter.mp hb).2
    omega
  have hsplit := Finset.card_filter_add_card_filter_not (s := Q) (fun q => 3 * q = 2 * c + 1)
  change Q2.card + Q1.card = Q.card at hsplit
  omega

/-- Composite-mex budget. If the mex at time `N` is `c ≥ 4`, then the primes in `(2c/3, c)` number at
most `1 + R + C`, where `R` counts the ends (before `N`) of runs of length at least two above `c`, and `C` counts steps
from a term `w < c` to a term above `c` for which `w + 1` is composite or `2(w + 1)` was already used. -/
theorem mex_budget (N c : ℕ) (hc4 : 4 ≤ c) (hmex : mex N = c) :
    ((Finset.range c).filter (fun q => q.Prime ∧ 2 * c < 3 * q)).card ≤ 1 +
      ((Finset.range N).filter (fun k => 1 ≤ k ∧ c < seqv (k - 1) ∧ c < seqv k ∧ seqv (k + 1) < c)).card +
      ((Finset.range N).filter (fun k => 1 ≤ k ∧ seqv (k - 1) < c ∧ c < seqv k ∧
        (¬ (seqv (k - 1) + 1).Prime ∨ 2 * (seqv (k - 1) + 1) ∈ terms (k - 1)))).card := by
  have h1 := exceptional_runs N c hc4 hmex
  obtain ⟨_, hcN, _⟩ := mex_spec N
  rw [hmex] at hcN
  set X := (Finset.range N).filter (fun k => c < seqv k ∧ seqv (k + 1) < c ∧
        ¬ (1 ≤ k ∧ seqv (k - 1) < c ∧ seqv k = 2 * (seqv (k - 1) + 1)))
  set B := (Finset.range N).filter (fun k => 1 ≤ k ∧ c < seqv (k - 1) ∧ c < seqv k ∧ seqv (k + 1) < c)
  set C := (Finset.range N).filter (fun k => 1 ≤ k ∧ seqv (k - 1) < c ∧ c < seqv k ∧
        (¬ (seqv (k - 1) + 1).Prime ∨ 2 * (seqv (k - 1) + 1) ∈ terms (k - 1)))
  have hsub : X ⊆ B ∪ C := by
    intro k hk
    simp only [X, Finset.mem_filter, Finset.mem_range] at hk
    obtain ⟨hkN, hck, hdown, hnd⟩ := hk
    have hk1 : 1 ≤ k := by
      by_contra h0
      have : k = 0 := by omega
      subst this
      simp [seqv, terms] at hck
      omega
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hnd
    have hcm : c ∉ terms m := fun h => hcN (terms_mono (by omega) c h)
    have hne : seqv m ≠ c := fun h => hcm (h ▸ seqv_mem m)
    simp only [B, C, Finset.mem_union, Finset.mem_filter, Finset.mem_range, Nat.add_sub_cancel]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · right
      refine ⟨hkN, by omega, hlt, hck, ?_⟩
      by_contra hcon
      push Not at hcon
      have := prime_doubling m hcon.1 hcon.2
      exact hnd ⟨by omega, hlt, this⟩
    · left; exact ⟨hkN, by omega, hgt, hck, hdown⟩
  have h2 : X.card ≤ B.card + C.card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  omega

/-- Composite-mex budget, sieve form. If the mex at time `N` is `c ≥ 4`, then
`#primes in (2c/3, c) ≤ 1 + SG + S + P`, where `SG` counts primes `p ∈ (c/2, c]` with `2p + 1` prime
(pure number theory), and, among steps `i < N` landing above `c`, `S` counts those with
`seqv (i-1) + 1` composite and `P` those with `seqv (i-1) + 1` prime but its double already used. -/
theorem mex_budget_sg (N c : ℕ) (hc4 : 4 ≤ c) (hmex : mex N = c) :
    ((Finset.range c).filter (fun q => q.Prime ∧ 2 * c < 3 * q)).card ≤ 1 +
      ((Finset.range (c + 1)).filter (fun p => p.Prime ∧ (2 * p + 1).Prime ∧ c < 2 * p)).card +
      ((Finset.range N).filter (fun i => 1 ≤ i ∧ c < seqv i ∧ ¬ (seqv (i - 1) + 1).Prime)).card +
      ((Finset.range N).filter (fun i => 1 ≤ i ∧ c < seqv i ∧ (seqv (i - 1) + 1).Prime ∧
        2 * (seqv (i - 1) + 1) ∈ terms (i - 1))).card := by
  classical
  have h1 := exceptional_runs N c hc4 hmex
  obtain ⟨_, hcN, _⟩ := mex_spec N
  rw [hmex] at hcN
  have hne : ∀ m, m ≤ N → seqv m ≠ c := fun m hm h => hcN (terms_mono hm c (h ▸ seqv_mem m))
  set X := (Finset.range N).filter (fun k => c < seqv k ∧ seqv (k + 1) < c ∧
        ¬ (1 ≤ k ∧ seqv (k - 1) < c ∧ seqv k = 2 * (seqv (k - 1) + 1)))
  set SG := (Finset.range (c + 1)).filter (fun p => p.Prime ∧ (2 * p + 1).Prime ∧ c < 2 * p)
  set S := (Finset.range N).filter (fun i => 1 ≤ i ∧ c < seqv i ∧ ¬ (seqv (i - 1) + 1).Prime)
  set P := (Finset.range N).filter (fun i => 1 ≤ i ∧ c < seqv i ∧ (seqv (i - 1) + 1).Prime ∧
        2 * (seqv (i - 1) + 1) ∈ terms (i - 1))
  -- a step is "bad" if it is in the run ending at k and is not a doubling
  set bad : ℕ → ℕ → Prop := fun k i => i ≤ k ∧ (∀ m, i ≤ m → m ≤ k → c < seqv m) ∧ 1 ≤ i ∧
    (¬ (seqv (i - 1) + 1).Prime ∨ 2 * (seqv (i - 1) + 1) ∈ terms (i - 1))
  set X1 := X.filter (fun k => ∃ i, bad k i)
  set X2 := X.filter (fun k => ¬ ∃ i, bad k i)
  -- no two distinct run ends share a run
  have hsep : ∀ k1 ∈ X, ∀ k2 ∈ X, ∀ i, i ≤ k1 → (∀ m, i ≤ m → m ≤ k2 → c < seqv m) → k1 ≤ k2 →
      k1 = k2 := by
    intro k1 hk1 k2 _ i hi hrun hle
    by_contra hneq
    have := hrun (k1 + 1) (by omega) (by omega)
    simp only [X, Finset.mem_filter] at hk1
    omega
  have hX1 : X1.card ≤ (S ∪ P).card := by
    have hex : ∀ k ∈ X1, ∃ i, bad k i := fun k hk => (Finset.mem_filter.mp hk).2
    choose! I hI using hex
    have hmap : ∀ k ∈ X1, I k ∈ S ∪ P := by
      intro k hk
      obtain ⟨hik, hrun, hi1, hdis⟩ := hI k hk
      have hkX := (Finset.mem_filter.mp hk).1
      have hkN : k < N := by simp only [X, Finset.mem_filter, Finset.mem_range] at hkX; exact hkX.1
      have hc' := hrun (I k) le_rfl hik
      simp only [S, P, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
      by_cases hp : (seqv (I k - 1) + 1).Prime
      · right
        refine ⟨by omega, hi1, hc', hp, ?_⟩
        rcases hdis with h | h
        · exact absurd hp h
        · exact h
      · left; exact ⟨by omega, hi1, hc', hp⟩
    have hinj : Set.InjOn I X1 := by
      intro a ha b hb h
      have haX := (Finset.mem_filter.mp ha).1
      have hbX := (Finset.mem_filter.mp hb).1
      obtain ⟨hia, hruna, _, _⟩ := hI a ha
      obtain ⟨hib, hrunb, _, _⟩ := hI b hb
      rcases le_total a b with hab | hab
      · exact hsep a haX b hbX (I b) (h ▸ hia) hrunb hab
      · exact (hsep b hbX a haX (I a) (h ▸ hib) hruna hab).symm
    calc X1.card = (X1.image I).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (S ∪ P).card := Finset.card_le_card (fun x hx => by
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx; exact hmap k hk)
  have hX2 : X2.card ≤ SG.card := by
    -- the start of the run ending at k
    have hstart : ∀ k ∈ X2, ∃ s, 1 ≤ s ∧ s ≤ k ∧ seqv (s - 1) < c ∧
        (∀ m, s ≤ m → m ≤ k → c < seqv m) ∧ seqv (s - 1) + 1 ∈ SG := by
      intro k hk
      have hkX := (Finset.mem_filter.mp hk).1
      have hnb := (Finset.mem_filter.mp hk).2
      simp only [X, Finset.mem_filter, Finset.mem_range] at hkX
      obtain ⟨hkN, hck, _, hnd⟩ := hkX
      have hexr : ∃ s, s ≤ k ∧ ∀ m, s ≤ m → m ≤ k → c < seqv m :=
        ⟨k, le_rfl, fun m h1 h2 => by rw [show m = k by omega]; exact hck⟩
      set s := Nat.find hexr
      have hs : s ≤ k ∧ ∀ m, s ≤ m → m ≤ k → c < seqv m := Nat.find_spec hexr
      have hs1 : 1 ≤ s := by
        by_contra h0
        have : s = 0 := by omega
        have := hs.2 0 (by omega) (by omega)
        simp [seqv, terms] at this
        omega
      have hprev : seqv (s - 1) < c := by
        have hmin := Nat.find_min hexr (show s - 1 < s by omega)
        push Not at hmin
        obtain ⟨m, hm1, hm2, hm3⟩ := hmin (by omega)
        have hm : m = s - 1 := by
          by_contra hm
          have := hs.2 m (by omega) hm2
          omega
        subst hm
        have := hne (s - 1) (by omega)
        omega
      -- step s is a doubling (not bad)
      have hgood : ∀ i, s ≤ i → i ≤ k →
          (seqv (i - 1) + 1).Prime ∧ 2 * (seqv (i - 1) + 1) ∉ terms (i - 1) := by
        intro i hi1 hi2
        by_contra hcon
        apply hnb
        refine ⟨i, hi2, fun m h1 h2 => hs.2 m (by omega) h2, by omega, ?_⟩
        by_cases hp : (seqv (i - 1) + 1).Prime
        · right
          by_contra h2
          exact hcon ⟨hp, h2⟩
        · left; exact hp
      obtain ⟨hp, hnot⟩ := hgood s le_rfl hs.1
      have hdbl : seqv s = 2 * (seqv (s - 1) + 1) := by
        have := prime_doubling (s - 1) hp hnot
        rwa [Nat.sub_add_cancel hs1] at this
      have hsk : s < k := by
        by_contra hsk
        have : s = k := by omega
        apply hnd
        refine ⟨by omega, ?_, ?_⟩
        · rw [← this]; exact hprev
        · rw [← this]; exact hdbl
      obtain ⟨hp2, hnot2⟩ := hgood (s + 1) (by omega) (by omega)
      simp only [Nat.add_sub_cancel] at hp2
      rw [hdbl] at hp2
      refine ⟨s, hs1, hs.1, hprev, hs.2, ?_⟩
      simp only [SG, Finset.mem_filter, Finset.mem_range]
      have hcs := hs.2 s le_rfl hs.1
      rw [hdbl] at hcs
      refine ⟨by omega, hp, ?_, by omega⟩
      have : 2 * (seqv (s - 1) + 1) + 1 = 2 * (2 * (seqv (s - 1) + 1)) / 2 + 1 := by omega
      simpa [Nat.mul_comm] using hp2
    choose! St hSt using hstart
    have hinj : Set.InjOn (fun k => seqv (St k - 1) + 1) X2 := by
      intro a ha b hb h
      have haX := (Finset.mem_filter.mp ha).1
      have hbX := (Finset.mem_filter.mp hb).1
      obtain ⟨ha1, hak, _, hruna, _⟩ := hSt a ha
      obtain ⟨hb1, hbk, _, hrunb, _⟩ := hSt b hb
      simp only at h
      have hss : St a - 1 = St b - 1 := seqv_injective (by omega)
      have hss' : St a = St b := by omega
      rcases le_total a b with hab | hab
      · exact hsep a haX b hbX (St b) (hss' ▸ hak) hrunb hab
      · exact (hsep b hbX a haX (St a) (hss' ▸ hbk) hruna hab).symm
    calc X2.card = (X2.image (fun k => seqv (St k - 1) + 1)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ SG.card := Finset.card_le_card (fun x hx => by
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx; exact (hSt k hk).2.2.2.2)
  have hsplit := Finset.card_filter_add_card_filter_not (s := X) (fun k => ∃ i, bad k i)
  change X1.card + X2.card = X.card at hsplit
  have hSP := Finset.card_union_le S P
  omega

/-- Counting an arithmetic progression in an interval. -/
lemma ap_card (S : Finset ℕ) (lo hi m : ℕ) (hm : 0 < m) (hS : ∀ w ∈ S, lo ≤ w ∧ w < hi)
    (hmod : ∀ a ∈ S, ∀ b ∈ S, a ≤ b → m ∣ b - a) : S.card ≤ (hi - lo) / m + 1 := by
  have key : ∀ a ∈ S, ∀ b ∈ S, a ≤ b → (a - lo) / m = (b - lo) / m → a = b := by
    intro a ha b hb hab h
    have hd := hmod a ha b hb hab
    have h1 := (hS a ha).1
    have h2 := (hS b hb).1
    have e1 := Nat.div_add_mod (a - lo) m
    have e2 := Nat.div_add_mod (b - lo) m
    have h3 := Nat.mod_lt (b - lo) hm
    rw [h] at e1
    have hlt : b - a < m := by omega
    have := Nat.eq_zero_of_dvd_of_lt hd hlt
    omega
  have hinj : Set.InjOn (fun w => (w - lo) / m) S := by
    intro a ha b hb h
    simp only at h
    rcases le_total a b with hab | hab
    · exact key a ha b hb hab h
    · exact (key b hb a ha hab h.symm).symm
  calc S.card = (S.image (fun w => (w - lo) / m)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range ((hi - lo) / m + 1)).card := Finset.card_le_card (fun x hx => by
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
        simp only [Finset.mem_range]
        have := (hS w hw)
        have : (w - lo) / m ≤ (hi - lo) / m := Nat.div_le_div_right (by omega)
        omega)
    _ = (hi - lo) / m + 1 := Finset.card_range _

lemma small_prime_bounds (c p : ℕ) (hc : 40 < c) (hp3 : 3 ≤ p) (hpp : p * p ≤ 2 * c + 1) :
    2 * p ≤ c - 1 ∧ p < 2 * c + 2 := by
  constructor
  · by_contra h
    have : p * p ≤ 4 * p + 1 := by omega
    have : p ≤ 4 := by nlinarith
    omega
  · nlinarith

/-- The largest even multiple of `p` below `c`. -/
lemma top_mult (c p : ℕ) (hp : 0 < p) (h2p : 2 * p ≤ c - 1) :
    0 < 2 * p * ((c - 1) / (2 * p)) ∧ 2 * p * ((c - 1) / (2 * p)) ≤ c - 1 ∧
      c - 1 < 2 * p * ((c - 1) / (2 * p)) + 2 * p := by
  have e := Nat.div_add_mod (c - 1) (2 * p)
  have hm := Nat.mod_lt (c - 1) (show 0 < 2 * p by omega)
  have hq : 1 ≤ (c - 1) / (2 * p) := (Nat.one_le_div_iff (by omega)).mpr h2p
  have : 2 * p ≤ 2 * p * ((c - 1) / (2 * p)) := Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨by omega, by omega, by omega⟩

/-- A large even multiple `2pm` (with `p ≤ √(2c+1)`, `c > 40`) of `p` near `c` is not twice a prime. -/
lemma top_mult_not_dbl (c p v : ℕ) (hp : p.Prime) (hc : 40 < c) (hpp : p * p ≤ 2 * c + 1)
    (hlt : c - 1 < 2 * p * ((c - 1) / (2 * p)) + 2 * p)
    (hv : 2 * p * ((c - 1) / (2 * p)) = 2 * v) : ¬ v.Prime := by
  intro hvp
  have hv' : v = p * ((c - 1) / (2 * p)) := by
    have : 2 * (p * ((c - 1) / (2 * p))) = 2 * v := by rw [← hv]; ring
    omega
  rw [hv'] at hvp
  rcases Nat.prime_mul_iff.mp hvp with ⟨_, h1⟩ | ⟨_, h1⟩
  · rw [h1] at hlt
    have : c < 4 * p + 1 := by omega
    nlinarith
  · exact hp.one_lt.ne' h1

/-- Even case, conditional on the near-frontier lemma. Let `c > 40` be even with `mex N = c`.
Assume `NF(D)` up to time `N`: whenever `seqv k` is even and not a prime doubling of its
predecessor, every positive even `e` with `e + D < seqv k` is already used at time `k - 1`. Then the
primes in `(2c/3, c)` number at most `3 + D + SG(c) + ∑_{3 ≤ p ≤ √(2c+1)} 2 ((2p + D)/(2p) + 1)`. -/
theorem even_case (N c D : ℕ) (hc : 40 < c) (hce : Even c) (hDc : D ≤ c) (hmex : mex N = c)
    (hNF : ∀ k, 1 ≤ k → k ≤ N → Even (seqv k) →
      ¬ ((seqv (k - 1) + 1).Prime ∧ seqv k = 2 * (seqv (k - 1) + 1)) →
      ∀ e, 0 < e → Even e → e + D < seqv k → e ∈ terms (k - 1)) :
    ((Finset.range c).filter (fun q => q.Prime ∧ 2 * c < 3 * q)).card ≤ 3 + D +
      ((Finset.range (c + 1)).filter (fun p => p.Prime ∧ (2 * p + 1).Prime ∧ c < 2 * p)).card +
      ∑ p ∈ (Finset.range (2 * c + 2)).filter (fun p => p.Prime ∧ p ≠ 2 ∧ p * p ≤ 2 * c + 1),
        2 * ((2 * p + D) / (2 * p) + 1) := by
  classical
  have h1 := exceptional_runs N c (by omega) hmex
  obtain ⟨_, hcN, _⟩ := mex_spec N
  rw [hmex] at hcN
  have hcm : ∀ m, m ≤ N → c ∉ terms m := fun m hm h => hcN (terms_mono hm c h)
  set X := (Finset.range N).filter (fun k => c < seqv k ∧ seqv (k + 1) < c ∧
        ¬ (1 ≤ k ∧ seqv (k - 1) < c ∧ seqv k = 2 * (seqv (k - 1) + 1)))
  set SG := (Finset.range (c + 1)).filter (fun p => p.Prime ∧ (2 * p + 1).Prime ∧ c < 2 * p)
  set P := (Finset.range (2 * c + 2)).filter (fun p => p.Prime ∧ p ≠ 2 ∧ p * p ≤ 2 * c + 1)
  set T1 : ℕ → Finset ℕ := fun p => (Finset.Ico (c - 2 * p - D) c).filter (fun w => Even w ∧ p ∣ w + 1)
  set T2 : ℕ → Finset ℕ := fun p => (Finset.Ico (c - 2 * p - D) c).filter
    (fun w => Even w ∧ p ∣ 2 * w + 3)
  have hsep : ∀ k1 ∈ X, ∀ k2 ∈ X, ∀ i, i ≤ k1 → (∀ m, i ≤ m → m ≤ k2 → c < seqv m) → k1 ≤ k2 →
      k1 = k2 := by
    intro k1 hk1 k2 _ i hi hrun hle
    by_contra hneq
    have := hrun (k1 + 1) (by omega) (by omega)
    simp only [X, Finset.mem_filter] at hk1
    omega
  have hstart : ∀ k ∈ X, ∃ s, 1 ≤ s ∧ s ≤ k ∧ seqv (s - 1) < c ∧
      (∀ m, s ≤ m → m ≤ k → c < seqv m) := by
    intro k hk
    simp only [X, Finset.mem_filter, Finset.mem_range] at hk
    obtain ⟨hkN, hck, _, _⟩ := hk
    have hexr : ∃ s, s ≤ k ∧ ∀ m, s ≤ m → m ≤ k → c < seqv m :=
      ⟨k, le_rfl, fun m h1 h2 => by rw [show m = k by omega]; exact hck⟩
    have hs : Nat.find hexr ≤ k ∧ ∀ m, Nat.find hexr ≤ m → m ≤ k → c < seqv m := Nat.find_spec hexr
    have hs1 : 1 ≤ Nat.find hexr := by
      by_contra h0
      have : Nat.find hexr = 0 := by omega
      have := hs.2 0 (by omega) (by omega)
      simp [seqv, terms] at this
      omega
    have hprev : seqv (Nat.find hexr - 1) < c := by
      have hmin := Nat.find_min hexr (show Nat.find hexr - 1 < Nat.find hexr by omega)
      push Not at hmin
      obtain ⟨m, hm1, hm2, hm3⟩ := hmin (by omega)
      have hm : m = Nat.find hexr - 1 := by
        by_contra hm
        have := hs.2 m (by omega) hm2
        omega
      subst hm
      have : seqv (Nat.find hexr - 1) ≠ c := fun h => hcm (Nat.find hexr - 1) (by omega)
        (by have hm := seqv_mem (Nat.find hexr - 1); rw [h] at hm; exact hm)
      omega
    exact ⟨Nat.find hexr, hs1, hs.1, hprev, hs.2⟩
  choose! St hSt using hstart
  have hinjW : Set.InjOn (fun k => seqv (St k - 1)) X := by
    intro a ha b hb h
    obtain ⟨ha1, hak, _, hruna⟩ := hSt a ha
    obtain ⟨hb1, hbk, _, hrunb⟩ := hSt b hb
    simp only at h
    have hss : St a - 1 = St b - 1 := seqv_injective h
    have hss' : St a = St b := by omega
    rcases le_total a b with hab | hab
    · exact hsep a ha b hb (St b) (hss' ▸ hak) hrunb hab
    · exact (hsep b hb a ha (St a) (hss' ▸ hbk) hruna hab).symm
  -- every run start lands in one of the counted sets
  have hmem : ∀ k ∈ X, seqv (St k - 1) ∈ ({c - 1} : Finset ℕ) ∪ {6 * ((c - 1) / 6)} ∪
      Finset.range D ∪ SG.image (fun p => p - 1) ∪ P.biUnion T1 ∪ P.biUnion T2 := by
    intro k hk
    obtain ⟨hs1, hsk, hwc, hrun⟩ := hSt k hk
    have hkX := hk
    simp only [X, Finset.mem_filter, Finset.mem_range] at hkX
    obtain ⟨hkN, hck, _, hnd⟩ := hkX
    have hcs : c < seqv (St k) := hrun (St k) le_rfl hsk
    have hseqs : seqv (St k) = next (terms (St k - 1)) := by
      have := seqv_succ (St k - 1); rwa [Nat.sub_add_cancel hs1] at this
    have hpar := ahead_prev_even (St k - 1) c hce (by omega) (hcm (St k - 1) (by omega))
      (by rwa [Nat.sub_add_cancel hs1])
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_range, Finset.mem_image,
      Finset.mem_biUnion]
    have hw0 : 0 < seqv (St k - 1) := seqv_pos _
    rcases eq_or_ne (seqv (St k - 1) + 1) c with hwc1 | hwc1
    · left; left; left; left; left; omega
    have hwe : Even (seqv (St k - 1)) := hpar.resolve_right hwc1
    obtain ⟨hw2, hw2'⟩ := hwe
    -- a used value `x` at an index `t < St k - 1` cannot be followed by `w` being used before `t`
    have hlate : ∀ t, t < St k - 1 → seqv (St k - 1) ∉ terms t := by
      intro t ht hmemt
      obtain ⟨m, hm, hmv⟩ := (mem_terms_iff t _).mp hmemt
      have := seqv_injective hmv
      omega
    by_cases hjp : (seqv (St k - 1) + 1).Prime
    · by_cases hdbl : seqv (St k) = 2 * (seqv (St k - 1) + 1)
      · -- simple start: the run has a second step
        have hsk' : St k < k := by
          by_contra hcon
          have e : St k = k := by omega
          apply hnd
          rw [← e]
          exact ⟨hs1, hwc, hdbl⟩
        have hcs1 : c < seqv (St k + 1) := hrun (St k + 1) (by omega) (by omega)
        by_cases hjp2 : (seqv (St k) + 1).Prime
        · by_cases h2u : 2 * (seqv (St k) + 1) ∈ terms (St k)
          · exfalso
            obtain ⟨t, hts, htv⟩ := (mem_terms_iff (St k) _).mp h2u
            have ht1 : 1 ≤ t := by
              by_contra h0
              have : t = 0 := by omega
              subst this
              simp [seqv, terms] at htv
              omega
            have hts' : t < St k := by
              by_contra hcon
              have : t = St k := by omega
              rw [this] at htv
              omega
            have hndt : ¬ ((seqv (t - 1) + 1).Prime ∧ seqv t = 2 * (seqv (t - 1) + 1)) := by
              rintro ⟨_, hd⟩
              rw [htv] at hd
              have : seqv (t - 1) = seqv (St k) := by omega
              have := seqv_injective this
              omega
            have hev : Even (seqv t) := ⟨seqv (St k) + 1, by rw [htv]; ring⟩
            have := hNF t ht1 (by omega) hev hndt c (by omega) hce (by rw [htv, hdbl]; omega)
            exact hcm (t - 1) (by omega) this
          · -- doubling chain start: an SG prime
            left; left; right
            refine ⟨seqv (St k - 1) + 1, ?_, by omega⟩
            simp only [SG, Finset.mem_filter, Finset.mem_range]
            refine ⟨by omega, hjp, ?_, by omega⟩
            rw [hdbl] at hjp2
            exact hjp2
        · -- second step from 2p0 with 2p0 + 1 composite
          have hj' : seqv (St k) + 1 = 2 * seqv (St k - 1) + 3 := by rw [hdbl]; ring
          have hjn1 : seqv (St k) + 1 ≠ 1 := by omega
          have hp := Nat.minFac_prime hjn1
          have hpj := Nat.minFac_dvd (seqv (St k) + 1)
          set p := (seqv (St k) + 1).minFac with hpdef
          have hp2 : p ≠ 2 := by
            intro h
            rw [h, hj'] at hpj
            omega
          have hp3 : 3 ≤ p := by have := hp.two_le; omega
          have hpp : p * p ≤ 2 * c + 1 := by
            have := Nat.minFac_sq_le_self (show 0 < seqv (St k) + 1 by omega) hjp2
            rw [← hpdef, pow_two] at this
            omega
          have h2p : 2 * p ≤ c - 1 := (small_prime_bounds c p hc hp3 hpp).1
          obtain ⟨hy0, hy1, hy2⟩ := top_mult c p (by omega) h2p
          set y := 2 * p * ((c - 1) / (2 * p)) with hydef
          have hpy : p ∣ y := ⟨2 * ((c - 1) / (2 * p)), by rw [hydef]; ring⟩
          have hyev : y = 2 * (p * ((c - 1) / (2 * p))) := by rw [hydef]; ring
          have hymem : y ∈ terms (St k) := by
            by_contra hy
            have := next_le_of (St k) y hy0 hy (by
              show y ≠ seqv (St k) + 1
              rw [hj']; omega) (by
              show Nat.gcd y (seqv (St k) + 1) ≠ 1
              intro h1
              have := Nat.dvd_gcd hpy hpj
              rw [h1] at this
              exact hp.one_lt.ne' (Nat.dvd_one.mp this))
            rw [← seqv_succ] at this
            omega
          obtain ⟨ty, htys, htyv⟩ := (mem_terms_iff (St k) y).mp hymem
          by_cases hyw : y = seqv (St k - 1)
          · left; left; left; left; right
            have hp3' : p ∣ 3 := by
              have h3 : p ∣ seqv (St k) + 1 - 2 * seqv (St k - 1) :=
                Nat.dvd_sub hpj (hyw ▸ Dvd.dvd.mul_left hpy 2)
              rwa [show seqv (St k) + 1 - 2 * seqv (St k - 1) = 3 by omega] at h3
            have : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hp3'
            rw [← hyw, hydef, this]
          · have hty1 : ty < St k - 1 := by
              have hne1 : ty ≠ St k := by intro h; rw [h] at htyv; omega
              have hne2 : ty ≠ St k - 1 := by intro h; rw [h] at htyv; exact hyw htyv.symm
              omega
            have htyp : 1 ≤ ty := by
              by_contra h0
              have : ty = 0 := by omega
              subst this
              simp [seqv, terms] at htyv
              omega
            have hndt : ¬ ((seqv (ty - 1) + 1).Prime ∧ seqv ty = 2 * (seqv (ty - 1) + 1)) := by
              rintro ⟨hpr, hd⟩
              rw [htyv] at hd
              exact top_mult_not_dbl c p _ hp hc hpp hy2 hd hpr
            have hev : Even (seqv ty) := ⟨p * ((c - 1) / (2 * p)), by rw [htyv, hyev]; ring⟩
            have hyw' : y ≤ seqv (St k - 1) + D := by
              by_contra hlt
              have := hNF ty htyp (by omega) hev hndt _ hw0 ⟨hw2, hw2'⟩ (by rw [htyv]; omega)
              exact hlate (ty - 1) (by omega) this
            right
            refine ⟨p, ?_, ?_⟩
            · simp only [P, Finset.mem_filter, Finset.mem_range]
              refine ⟨(small_prime_bounds c p hc hp3 hpp).2, hp, hp2, hpp⟩
            · simp only [T2, Finset.mem_filter, Finset.mem_Ico]
              refine ⟨⟨by omega, hwc⟩, ⟨hw2, hw2'⟩, ?_⟩
              rw [← hj']; exact hpj
      · -- prime start whose double was already used: forces w < D
        have h2u : 2 * (seqv (St k - 1) + 1) ∈ terms (St k - 1) := by
          by_contra h
          have := prime_doubling (St k - 1) hjp h
          rw [Nat.sub_add_cancel hs1] at this
          exact hdbl this
        obtain ⟨t, hts, htv⟩ := (mem_terms_iff (St k - 1) _).mp h2u
        have ht1 : 1 ≤ t := by
          by_contra h0
          have : t = 0 := by omega
          subst this
          simp [seqv, terms] at htv
          omega
        have hts' : t < St k - 1 := by
          by_contra hcon
          have : t = St k - 1 := by omega
          rw [this] at htv
          omega
        have hndt : ¬ ((seqv (t - 1) + 1).Prime ∧ seqv t = 2 * (seqv (t - 1) + 1)) := by
          rintro ⟨_, hd⟩
          rw [htv] at hd
          have : seqv (t - 1) = seqv (St k - 1) := by omega
          have := seqv_injective this
          omega
        have hev : Even (seqv t) := ⟨seqv (St k - 1) + 1, by rw [htv]; ring⟩
        have : 2 * (seqv (St k - 1) + 1) ≤ seqv (St k - 1) + D := by
          by_contra hlt
          have := hNF t ht1 (by omega) hev hndt _ hw0 ⟨hw2, hw2'⟩ (by rw [htv]; omega)
          exact hlate (t - 1) (by omega) this
        left; left; left; right
        omega
    · -- composite start
      have hjn1 : seqv (St k - 1) + 1 ≠ 1 := by omega
      have hp := Nat.minFac_prime hjn1
      have hpj := Nat.minFac_dvd (seqv (St k - 1) + 1)
      set p := (seqv (St k - 1) + 1).minFac with hpdef
      have hp2 : p ≠ 2 := by
        intro h
        rw [h] at hpj
        omega
      have hp3 : 3 ≤ p := by have := hp.two_le; omega
      have hppw : p * p ≤ seqv (St k - 1) + 1 := by
        have := Nat.minFac_sq_le_self (show 0 < seqv (St k - 1) + 1 by omega) hjp
        rw [← hpdef, pow_two] at this
        exact this
      have hpp : p * p ≤ 2 * c + 1 := by omega
      have h2p : 2 * p ≤ c - 1 := (small_prime_bounds c p hc hp3 hpp).1
      obtain ⟨hy0, hy1, hy2⟩ := top_mult c p (by omega) h2p
      set y := 2 * p * ((c - 1) / (2 * p)) with hydef
      have hpy : p ∣ y := ⟨2 * ((c - 1) / (2 * p)), by rw [hydef]; ring⟩
      have hyev : y = 2 * (p * ((c - 1) / (2 * p))) := by rw [hydef]; ring
      have hymem : y ∈ terms (St k - 1) := by
        by_contra hy
        have := next_le_of (St k - 1) y hy0 hy (by
          show y ≠ seqv (St k - 1) + 1
          omega) (by
          show Nat.gcd y (seqv (St k - 1) + 1) ≠ 1
          intro h1
          have := Nat.dvd_gcd hpy hpj
          rw [h1] at this
          exact hp.one_lt.ne' (Nat.dvd_one.mp this))
        rw [← hseqs] at this
        omega
      obtain ⟨ty, htys, htyv⟩ := (mem_terms_iff (St k - 1) y).mp hymem
      have hyw : y ≠ seqv (St k - 1) := by
        intro h
        have h3 : p ∣ seqv (St k - 1) + 1 - seqv (St k - 1) := Nat.dvd_sub hpj (h ▸ hpy)
        rw [show seqv (St k - 1) + 1 - seqv (St k - 1) = 1 by omega] at h3
        exact hp.one_lt.ne' (Nat.dvd_one.mp h3)
      have hty1 : ty < St k - 1 := by
        have hne2 : ty ≠ St k - 1 := by intro h; rw [h] at htyv; exact hyw htyv.symm
        omega
      have htyp : 1 ≤ ty := by
        by_contra h0
        have : ty = 0 := by omega
        subst this
        simp [seqv, terms] at htyv
        omega
      have hndt : ¬ ((seqv (ty - 1) + 1).Prime ∧ seqv ty = 2 * (seqv (ty - 1) + 1)) := by
        rintro ⟨hpr, hd⟩
        rw [htyv] at hd
        exact top_mult_not_dbl c p _ hp hc hpp hy2 hd hpr
      have hev : Even (seqv ty) := ⟨p * ((c - 1) / (2 * p)), by rw [htyv, hyev]; ring⟩
      have hyw' : y ≤ seqv (St k - 1) + D := by
        by_contra hlt
        have := hNF ty htyp (by omega) hev hndt _ hw0 ⟨hw2, hw2'⟩ (by rw [htyv]; omega)
        exact hlate (ty - 1) (by omega) this
      left; right
      refine ⟨p, ?_, ?_⟩
      · simp only [P, Finset.mem_filter, Finset.mem_range]
        refine ⟨(small_prime_bounds c p hc hp3 hpp).2, hp, hp2, hpp⟩
      · simp only [T1, Finset.mem_filter, Finset.mem_Ico]
        exact ⟨⟨by omega, hwc⟩, ⟨hw2, hw2'⟩, hpj⟩
  -- counting
  have hT : ∀ p ∈ P, (T1 p).card + (T2 p).card ≤ 2 * ((2 * p + D) / (2 * p) + 1) := by
    intro p hpP
    simp only [P, Finset.mem_filter, Finset.mem_range] at hpP
    obtain ⟨_, hp, hp2, _⟩ := hpP
    have hcop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (fun h => hp2 h.symm)
    have hdiv : (c - (c - 2 * p - D)) / (2 * p) ≤ (2 * p + D) / (2 * p) :=
      Nat.div_le_div_right (by omega)
    have hp0 := hp.pos
    have hA : (T1 p).card ≤ (c - (c - 2 * p - D)) / (2 * p) + 1 := by
      apply ap_card (T1 p) (c - 2 * p - D) c (2 * p) (by omega)
      · intro w hw
        simp only [T1, Finset.mem_filter, Finset.mem_Ico] at hw
        exact hw.1
      · intro a ha b hb hab
        simp only [T1, Finset.mem_filter, Finset.mem_Ico] at ha hb
        obtain ⟨_, ⟨x, hx⟩, hpa⟩ := ha
        obtain ⟨_, ⟨z, hz⟩, hpb⟩ := hb
        have h2 : 2 ∣ b - a := ⟨z - x, by omega⟩
        have hpd : p ∣ b - a := by
          have := Nat.dvd_sub hpb hpa
          rwa [show b + 1 - (a + 1) = b - a by omega] at this
        exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2 hpd
    have hB : (T2 p).card ≤ (c - (c - 2 * p - D)) / (2 * p) + 1 := by
      apply ap_card (T2 p) (c - 2 * p - D) c (2 * p) (by omega)
      · intro w hw
        simp only [T2, Finset.mem_filter, Finset.mem_Ico] at hw
        exact hw.1
      · intro a ha b hb hab
        simp only [T2, Finset.mem_filter, Finset.mem_Ico] at ha hb
        obtain ⟨_, ⟨x, hx⟩, hpa⟩ := ha
        obtain ⟨_, ⟨z, hz⟩, hpb⟩ := hb
        have h2 : 2 ∣ b - a := ⟨z - x, by omega⟩
        have hpd2 : p ∣ 2 * (b - a) := by
          have := Nat.dvd_sub hpb hpa
          rwa [show 2 * b + 3 - (2 * a + 3) = 2 * (b - a) by omega] at this
        have hpd : p ∣ b - a := (Nat.Coprime.dvd_mul_left hcop.symm).mp hpd2
        exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2 hpd
    omega
  have hsum : ∑ p ∈ P, (T1 p).card + ∑ p ∈ P, (T2 p).card ≤
      ∑ p ∈ P, 2 * ((2 * p + D) / (2 * p) + 1) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hT
  have hXc : X.card = (X.image (fun k => seqv (St k - 1))).card :=
    (Finset.card_image_of_injOn hinjW).symm
  have hsubU : X.image (fun k => seqv (St k - 1)) ⊆ ({c - 1} : Finset ℕ) ∪ {6 * ((c - 1) / 6)} ∪
      Finset.range D ∪ SG.image (fun p => p - 1) ∪ P.biUnion T1 ∪ P.biUnion T2 := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    exact hmem k hk
  have c0 := Finset.card_le_card hsubU
  have c1 := Finset.card_union_le (({c - 1} : Finset ℕ) ∪ {6 * ((c - 1) / 6)} ∪ Finset.range D ∪
    SG.image (fun p => p - 1) ∪ P.biUnion T1) (P.biUnion T2)
  have c2 := Finset.card_union_le (({c - 1} : Finset ℕ) ∪ {6 * ((c - 1) / 6)} ∪ Finset.range D ∪
    SG.image (fun p => p - 1)) (P.biUnion T1)
  have c3 := Finset.card_union_le (({c - 1} : Finset ℕ) ∪ {6 * ((c - 1) / 6)} ∪ Finset.range D)
    (SG.image (fun p => p - 1))
  have c4 := Finset.card_union_le (({c - 1} : Finset ℕ) ∪ {6 * ((c - 1) / 6)}) (Finset.range D)
  have c5 := Finset.card_union_le ({c - 1} : Finset ℕ) {6 * ((c - 1) / 6)}
  have c6 : (SG.image (fun p => p - 1)).card ≤ SG.card := Finset.card_image_le
  have c7 : (P.biUnion T1).card ≤ ∑ p ∈ P, (T1 p).card := Finset.card_biUnion_le
  have c8 : (P.biUnion T2).card ≤ ∑ p ∈ P, (T2 p).card := Finset.card_biUnion_le
  simp only [Finset.card_singleton, Finset.card_range] at c4 c5
  omega

/-- The ahead-set hypothesis `HK(N, K)`: at every time `n ≤ N` and for every unused positive even `e`,
at most `K` used values above `e` entered other than as prime doublings. -/
def HK (N K : ℕ) : Prop := ∀ n, n ≤ N → ∀ e, 0 < e → Even e → e ∉ terms n →
  ((Finset.range (n + 1)).filter (fun t => e < seqv t ∧
    (1 ≤ t → ¬ ((seqv (t - 1) + 1).Prime ∧ seqv t = 2 * (seqv (t - 1) + 1))))).card ≤ K

lemma ahead_count (N K : ℕ) (hK : HK N K) (n w : ℕ) (hn : n ≤ N) (hw0 : 0 < w) (hwe : Even w)
    (hwn : w ∉ terms n) (Y : Finset ℕ)
    (hY : ∀ y ∈ Y, w < y ∧ y ∈ terms n ∧ ∀ t, seqv t = y → 1 ≤ t →
      ¬ ((seqv (t - 1) + 1).Prime ∧ seqv t = 2 * (seqv (t - 1) + 1))) : Y.card ≤ K := by
  classical
  have hidx : ∀ y ∈ Y, ∃ t ≤ n, seqv t = y := fun y hy => (mem_terms_iff n y).mp (hY y hy).2.1
  choose! I hIn hIv using hidx
  have hinj : Set.InjOn I Y := by
    intro a ha b hb h
    rw [← hIv a ha, ← hIv b hb, h]
  calc Y.card = (Y.image I).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ ((Finset.range (n + 1)).filter (fun t => w < seqv t ∧
        (1 ≤ t → ¬ ((seqv (t - 1) + 1).Prime ∧ seqv t = 2 * (seqv (t - 1) + 1))))).card :=
        Finset.card_le_card (fun t ht => by
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ht
          simp only [Finset.mem_filter, Finset.mem_range]
          refine ⟨by have := hIn y hy; omega, by rw [hIv y hy]; exact (hY y hy).1,
            fun h1 => (hY y hy).2.2 _ (hIv y hy) h1⟩)
    _ ≤ K := hK n hn w hw0 hwe hwn

lemma sub_mul_add (a m i : ℕ) (hi : i ≤ m) : a * (m - i) + a * i = a * m := by
  rw [← mul_add, Nat.sub_add_cancel hi]

/-- Window lemma under `HK`: if every even multiple of `p` in `(w, c)` is used at time `n` while
`w` is not, then `c ≤ w + 2p(K+2)`. -/
lemma window_mult (N K : ℕ) (hK : HK N K) (n w c p : ℕ) (hn : n ≤ N) (hw0 : 0 < w)
    (hwe : Even w) (hwn : w ∉ terms n) (hp : p.Prime)
    (hsat : ∀ y, w < y → y < c → p ∣ y → Even y → y ∈ terms n) : c ≤ w + 2 * p * (K + 2) := by
  classical
  by_contra hlt
  push Not at hlt
  have hp0 := hp.pos
  set m0 := (c - 1) / (2 * p) with hm0
  have e := Nat.div_add_mod (c - 1) (2 * p)
  have hmod := Nat.mod_lt (c - 1) (show 0 < 2 * p by omega)
  rw [← hm0] at e
  have hKp : 2 * p * (K + 2) = 2 * p * K + 2 * p + 2 * p := by ring
  have hm0K : K + 2 ≤ m0 := by
    by_contra h
    push Not at h
    have : 2 * p * m0 ≤ 2 * p * (K + 1) := Nat.mul_le_mul_left _ (by omega)
    have : 2 * p * (K + 1) = 2 * p * K + 2 * p := by ring
    omega
  set Y := (Finset.range (K + 1)).image (fun i => 2 * p * (m0 - i))
  have hYc : Y.card = K + 1 := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb h
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    try simp only at h
    have := Nat.eq_of_mul_eq_mul_left (show 0 < 2 * p by omega) h
    omega
  have hYb := ahead_count N K hK n w hn hw0 hwe hwn Y (by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
    simp only [Finset.mem_range] at hi
    have hs := sub_mul_add (2 * p) m0 i (by omega)
    have hiK : 2 * p * i ≤ 2 * p * K := Nat.mul_le_mul_left _ (by omega)
    refine ⟨by omega, hsat _ (by omega) (by omega) ⟨2 * (m0 - i), by ring⟩
      ⟨p * (m0 - i), by ring⟩, ?_⟩
    intro t ht _ hdbl
    obtain ⟨hpr, hd⟩ := hdbl
    rw [ht] at hd
    have : seqv (t - 1) + 1 = p * (m0 - i) := by
      have : 2 * (seqv (t - 1) + 1) = 2 * (p * (m0 - i)) := by rw [← hd]; ring
      omega
    rw [this] at hpr
    rcases Nat.prime_mul_iff.mp hpr with ⟨_, h1⟩ | ⟨_, h1⟩
    · omega
    · exact hp.one_lt.ne' h1)
  omega

lemma fiber_gt (c a b m : ℕ) (hm1 : 1 ≤ m) (ha : c < a * (m + 1)) (hb : m * b ≤ c) :
    b < 2 * a := by
  nlinarith


/-- Both parities, under the ahead-set hypothesis. Let `mex N = c > 40` and let `e ≤ C` be a positive
even number still unused at time `N`, where `c ≤ C` and `3C + 1 < 4c` (for even `c` take `e = C = c`;
for odd `c`, `C - c` is the lag of the even frontier behind `c`). Under `HK(N, K)`,
`#primes in (2c/3, c) ≤ 1 + (C - c + 2) + K + (2K + 2)(K + 1) + SG(C) + ∑_p 2 (K + 3)`,
where `SG(C) = #{p ≤ C + 1 : p, 2p + 1 prime, C < 2p}` and `p` runs over odd primes with `p² ≤ 2C+3`. -/
theorem mex_case_K (N c C K e : ℕ) (hc : 40 < c) (hcC : c ≤ C) (hC4 : 3 * C + 1 < 4 * c)
    (hmex : mex N = c) (hK : HK N K) (he0 : 0 < e) (hee : Even e) (heC : e ≤ C)
    (heN : e ∉ terms N) :
    ((Finset.range c).filter (fun q => q.Prime ∧ 2 * c < 3 * q)).card ≤
      1 + (C - c + 2) + K + (2 * K + 2) * (K + 1) +
      ((Finset.range (C + 2)).filter (fun p => p.Prime ∧ (2 * p + 1).Prime ∧ C < 2 * p)).card +
      ∑ _p ∈ (Finset.range (2 * C + 4)).filter (fun p => p.Prime ∧ p ≠ 2 ∧ p * p ≤ 2 * C + 3),
        2 * (K + 3) := by
  classical
  obtain ⟨_, hcN, hlow⟩ := mex_spec N
  rw [hmex] at hcN hlow
  have hem : ∀ m, m ≤ N → e ∉ terms m := fun m hm h => heN (terms_mono hm e h)
  set Q := (Finset.range c).filter (fun q => q.Prime ∧ 2 * c < 3 * q)
  set SG := (Finset.range (C + 2)).filter (fun p => p.Prime ∧ (2 * p + 1).Prime ∧ C < 2 * p)
  set P := (Finset.range (2 * C + 4)).filter (fun p => p.Prime ∧ p ≠ 2 ∧ p * p ≤ 2 * C + 3)
  set T1 : ℕ → Finset ℕ := fun p => (Finset.Ico (C + 1 - 2 * p * (K + 2)) (C + 1)).filter
    (fun w => Even w ∧ p ∣ w + 1)
  set T2 : ℕ → Finset ℕ := fun p => (Finset.Ico (C + 1 - 2 * p * (K + 2)) (C + 1)).filter
    (fun w => Even w ∧ p ∣ 2 * w + 3)
  -- the trigger step of each prime in (2c/3, c)
  have htrig : ∀ q ∈ Q, ∃ k < N, seqv (k + 1) = q ∧ C < seqv k ∧ q ∣ seqv k + 1 ∧
      q ≠ seqv k + 1 := by
    intro q hq
    simp only [Q, Finset.mem_filter, Finset.mem_range] at hq
    obtain ⟨hqc, hqp, hq3⟩ := hq
    obtain ⟨i, hi, hiq⟩ := (mem_terms_iff N q).mp (hlow q hqp.pos hqc)
    rcases i with _ | k
    · simp [seqv, terms] at hiq
      rw [← hiq] at hqp
      exact absurd hqp Nat.not_prime_one
    obtain ⟨_, _, hne, hg⟩ := next_cand _ (head_pos k)
    have hne' : seqv (k + 1) ≠ seqv k + 1 := hne
    have hg' : Nat.gcd (seqv (k + 1)) (seqv k + 1) ≠ 1 := hg
    rw [hiq] at hne' hg'
    have hdvd : q ∣ seqv k + 1 := by
      rcases Nat.coprime_or_dvd_of_prime hqp (seqv k + 1) with h | h
      · exact absurd h hg'
      · exact h
    obtain ⟨m, hm⟩ := hdvd
    have hm2 : 2 ≤ m := by
      rcases m with _ | _ | m
      · omega
      · rw [zero_add, mul_one] at hm; exact absurd hm.symm hne'
      · omega
    have : q * 2 ≤ q * m := Nat.mul_le_mul_left q hm2
    exact ⟨k, by omega, hiq, by omega, ⟨m, hm⟩, hne'⟩
  choose! Kq hKqN hKq hKqC hKqd hKqne using htrig
  have hstart : ∀ q ∈ Q, ∃ s, 1 ≤ s ∧ s ≤ Kq q ∧ seqv (s - 1) ≤ C ∧
      (∀ m, s ≤ m → m ≤ Kq q → C < seqv m) := by
    intro q hq
    have hexr : ∃ s, s ≤ Kq q ∧ ∀ m, s ≤ m → m ≤ Kq q → C < seqv m :=
      ⟨Kq q, le_rfl, fun m h1 h2 => by rw [show m = Kq q by omega]; exact hKqC q hq⟩
    have hs : Nat.find hexr ≤ Kq q ∧ ∀ m, Nat.find hexr ≤ m → m ≤ Kq q → C < seqv m :=
      Nat.find_spec hexr
    have hs1 : 1 ≤ Nat.find hexr := by
      by_contra h0
      have : Nat.find hexr = 0 := by omega
      have := hs.2 0 (by omega) (by omega)
      simp [seqv, terms] at this
      omega
    have hprev : seqv (Nat.find hexr - 1) ≤ C := by
      have hmin := Nat.find_min hexr (show Nat.find hexr - 1 < Nat.find hexr by omega)
      push Not at hmin
      obtain ⟨m, hm1, hm2, hm3⟩ := hmin (by omega)
      have hm : m = Nat.find hexr - 1 := by
        by_contra hm
        have := hs.2 m (by omega) hm2
        omega
      rw [← hm]; exact hm3
    exact ⟨Nat.find hexr, hs1, hs.1, hprev, hs.2⟩
  choose! St hSt using hstart
  have hsep : ∀ q1 ∈ Q, ∀ q2 ∈ Q, St q1 = St q2 → Kq q1 ≤ Kq q2 → q1 = q2 := by
    intro q1 hq1 q2 hq2 hs hle
    rcases Nat.lt_or_ge (Kq q1) (Kq q2) with hlt | hge
    · have h1 := (hSt q2 hq2).2.2.2 (Kq q1 + 1) (by have := (hSt q1 hq1).2.1; omega) (by omega)
      rw [hKq q1 hq1] at h1
      have := (Finset.mem_filter.mp hq1).1
      simp only [Finset.mem_range] at this
      omega
    · have : Kq q1 = Kq q2 := by omega
      rw [← hKq q1 hq1, ← hKq q2 hq2, this]
  have hinjW : Set.InjOn (fun q => seqv (St q - 1)) Q := by
    intro a ha b hb h
    have ha1 := (hSt a ha).1
    have hb1 := (hSt b hb).1
    have hss : St a - 1 = St b - 1 := seqv_injective h
    have hss' : St a = St b := by omega
    rcases le_total (Kq a) (Kq b) with hab | hab
    · exact hsep a ha b hb hss' hab
    · exact (hsep b hb a ha hss'.symm hab).symm
  have hbasic : ∀ q ∈ Q, Kq q < N ∧ C < seqv (St q) ∧ seqv (St q) = next (terms (St q - 1)) ∧
      0 < seqv (St q - 1) ∧ (seqv (St q - 1) + 1 ≠ e → Even (seqv (St q - 1))) ∧
      (∀ t, t < St q - 1 → seqv (St q - 1) ∉ terms t) := by
    intro q hq
    obtain ⟨hs1, hsk, hwc, hrun⟩ := hSt q hq
    have hkN := hKqN q hq
    have hseqs : seqv (St q) = next (terms (St q - 1)) := by
      have := seqv_succ (St q - 1); rwa [Nat.sub_add_cancel hs1] at this
    have hcs := hrun (St q) le_rfl hsk
    refine ⟨hkN, hcs, hseqs, seqv_pos _, ?_, ?_⟩
    · intro hne
      by_contra hodd
      have hodd' : Odd (seqv (St q - 1)) := Nat.not_even_iff_odd.mp hodd
      have := next_le_of (St q - 1) e he0 (hem _ (by omega)) (Ne.symm hne) (by
        show Nat.gcd e (seqv (St q - 1) + 1) ≠ 1
        have h2 : 2 ∣ Nat.gcd e (seqv (St q - 1) + 1) :=
          Nat.dvd_gcd (even_iff_two_dvd.mp hee) (even_iff_two_dvd.mp (Odd.add_one hodd'))
        intro h1; rw [h1] at h2; omega)
      rw [← hseqs] at this
      omega
    · intro t ht hmemt
      obtain ⟨m, hm, hmv⟩ := (mem_terms_iff t _).mp hmemt
      have := seqv_injective hmv
      omega
  -- kinds of runs
  set QO := Q.filter (fun q => seqv (St q - 1) + 1 = e)
  set QA2 := Q.filter (fun q => seqv (St q - 1) + 1 ≠ e ∧ (seqv (St q - 1) + 1).Prime ∧
    seqv (St q) ≠ 2 * (seqv (St q - 1) + 1))
  set QB2 := Q.filter (fun q => seqv (St q - 1) + 1 ≠ e ∧ (seqv (St q - 1) + 1).Prime ∧
    seqv (St q) = 2 * (seqv (St q - 1) + 1) ∧ St q < Kq q ∧ (seqv (St q) + 1).Prime ∧
    2 * (seqv (St q) + 1) ∈ terms (St q))
  set QR := Q.filter (fun q => seqv (St q - 1) + 1 ≠ e ∧
    ¬ ((seqv (St q - 1) + 1).Prime ∧ seqv (St q) ≠ 2 * (seqv (St q - 1) + 1)) ∧
    ¬ ((seqv (St q - 1) + 1).Prime ∧ seqv (St q) = 2 * (seqv (St q - 1) + 1) ∧ St q < Kq q ∧
      (seqv (St q) + 1).Prime ∧ 2 * (seqv (St q) + 1) ∈ terms (St q)))
  have hQsplit : Q.card ≤ QO.card + QA2.card + QB2.card + QR.card := by
    have hsub : Q ⊆ QO ∪ QA2 ∪ QB2 ∪ QR := by
      intro q hq
      simp only [QO, QA2, QB2, QR, Finset.mem_union, Finset.mem_filter]
      by_cases h0 : seqv (St q - 1) + 1 = e
      · exact Or.inl (Or.inl (Or.inl ⟨hq, h0⟩))
      by_cases h1 : (seqv (St q - 1) + 1).Prime ∧ seqv (St q) ≠ 2 * (seqv (St q - 1) + 1)
      · exact Or.inl (Or.inl (Or.inr ⟨hq, h0, h1⟩))
      by_cases h2 : (seqv (St q - 1) + 1).Prime ∧ seqv (St q) = 2 * (seqv (St q - 1) + 1) ∧
          St q < Kq q ∧ (seqv (St q) + 1).Prime ∧ 2 * (seqv (St q) + 1) ∈ terms (St q)
      · exact Or.inl (Or.inr ⟨hq, h0, h2⟩)
      · exact Or.inr ⟨hq, h0, h1, h2⟩
    calc Q.card ≤ (QO ∪ QA2 ∪ QB2 ∪ QR).card := Finset.card_le_card hsub
      _ ≤ (QO ∪ QA2 ∪ QB2).card + QR.card := Finset.card_union_le _ _
      _ ≤ (QO ∪ QA2).card + QB2.card + QR.card := by
          have := Finset.card_union_le (QO ∪ QA2) QB2; omega
      _ ≤ QO.card + QA2.card + QB2.card + QR.card := by
          have := Finset.card_union_le QO QA2; omega
  have hO : QO.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    have h1 := (Finset.mem_filter.mp ha).2
    have h2 := (Finset.mem_filter.mp hb).2
    exact hinjW (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1
      (by show seqv (St a - 1) = seqv (St b - 1); omega)
  have hB2 : QB2.card ≤ K := by
    have hY := ahead_count N K hK N e le_rfl he0 hee heN
      (QB2.image (fun q => 2 * (seqv (St q) + 1))) (by
        intro y hy
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
        have hqQ := (Finset.mem_filter.mp hq).1
        obtain ⟨_, _, _, _, _, h2u⟩ := (Finset.mem_filter.mp hq).2
        obtain ⟨hkN, hcs, _⟩ := hbasic q hqQ
        obtain ⟨hs1, hsk, _, _⟩ := hSt q hqQ
        refine ⟨by omega, terms_mono (by omega) _ h2u, ?_⟩
        intro t ht _ hdbl
        obtain ⟨_, hd⟩ := hdbl
        obtain ⟨t', ht'k, ht'v⟩ := (mem_terms_iff (St q) _).mp h2u
        have htt : t = t' := seqv_injective (by rw [ht, ht'v])
        rw [ht] at hd
        have : seqv (t - 1) = seqv (St q) := by omega
        have := seqv_injective this
        omega)
    have hinj : Set.InjOn (fun q => 2 * (seqv (St q) + 1)) QB2 := by
      intro a ha b hb h
      have h' : St a = St b := seqv_injective (by
        show seqv (St a) = seqv (St b)
        have : 2 * (seqv (St a) + 1) = 2 * (seqv (St b) + 1) := h
        omega)
      exact hinjW (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1
        (by show seqv (St a - 1) = seqv (St b - 1); rw [h'])
    rwa [Finset.card_image_of_injOn hinj] at hY
  -- prime starts whose double was used early
  have hA2facts : ∀ q ∈ QA2, Even (seqv (St q - 1)) ∧ 2 ≤ St q ∧
      2 * (seqv (St q - 1) + 1) ∈ terms (St q - 2) ∧
      (∀ t, seqv t = 2 * (seqv (St q - 1) + 1) → 1 ≤ t →
        ¬ ((seqv (t - 1) + 1).Prime ∧ seqv t = 2 * (seqv (t - 1) + 1))) ∧
      C / (seqv (St q - 1) + 1) ≤ 2 * K + 1 := by
    intro q hq
    have hqQ := (Finset.mem_filter.mp hq).1
    obtain ⟨hwe1, hjp, hdbl⟩ := (Finset.mem_filter.mp hq).2
    obtain ⟨hkN, hcs, hseqs, hw0, hev, hlate⟩ := hbasic q hqQ
    obtain ⟨hs1, hsk, hwc, hrun⟩ := hSt q hqQ
    have hwe := hev hwe1
    have hs2 : 2 ≤ St q := by
      by_contra h
      have : St q - 1 = 0 := by omega
      rw [this] at hwe
      simp [seqv, terms] at hwe
    set w := seqv (St q - 1) with hw
    have hsat : ∀ y, 0 < y → y ≤ C → (w + 1) ∣ y → y ≠ w + 1 → y ∈ terms (St q - 2) := by
      intro y hy0 hyc hdy hyj
      have hy1 : y ∈ terms (St q - 1) := by
        by_contra hy
        have := next_le_of (St q - 1) y hy0 hy hyj (by
          show Nat.gcd y (w + 1) ≠ 1
          rw [Nat.gcd_eq_right hdy]; omega)
        rw [← hseqs] at this
        omega
      obtain ⟨t, ht, htv⟩ := (mem_terms_iff _ _).mp hy1
      have hyw : w < y := by have := Nat.le_of_dvd hy0 hdy; omega
      have : t ≠ St q - 1 := by
        intro h; rw [h] at htv; omega
      exact (mem_terms_iff _ _).mpr ⟨t, by omega, htv⟩
    have h2u : 2 * (w + 1) ∈ terms (St q - 1) := by
      by_contra h
      have := prime_doubling (St q - 1) hjp h
      rw [Nat.sub_add_cancel hs1] at this
      exact hdbl this
    obtain ⟨t2, ht2, ht2v⟩ := (mem_terms_iff _ _).mp h2u
    have ht2' : t2 ≠ St q - 1 := by intro h; rw [h] at ht2v; omega
    have hnd2 : ∀ t, seqv t = 2 * (w + 1) → 1 ≤ t →
        ¬ ((seqv (t - 1) + 1).Prime ∧ seqv t = 2 * (seqv (t - 1) + 1)) := by
      intro t ht _ hd
      obtain ⟨_, hd⟩ := hd
      have htt : t = t2 := seqv_injective (by rw [ht, ht2v])
      rw [ht] at hd
      have : seqv (t - 1) = w := by omega
      have := seqv_injective this
      omega
    have h2u' : 2 * (w + 1) ∈ terms (St q - 2) := (mem_terms_iff _ _).mpr ⟨t2, by omega, ht2v⟩
    refine ⟨hwe, hs2, h2u', hnd2, ?_⟩
    by_contra hbig
    push Not at hbig
    have hcbig : (2 * K + 2) * (w + 1) ≤ C := by
      have := Nat.div_mul_le_self C (w + 1)
      have : (2 * K + 2) * (w + 1) ≤ C / (w + 1) * (w + 1) := Nat.mul_le_mul_right _ (by omega)
      omega
    have hY := ahead_count N K hK (St q - 2) w (by omega) hw0 hwe (hlate _ (by omega))
      ((Finset.range (K + 1)).image (fun i => 2 * (w + 1) * (i + 1))) (by
        intro y hy
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
        simp only [Finset.mem_range] at hi
        have hle : 2 * (w + 1) * (i + 1) ≤ 2 * (w + 1) * (K + 1) := Nat.mul_le_mul_left _ (by omega)
        have hge : 2 * (w + 1) ≤ 2 * (w + 1) * (i + 1) := Nat.le_mul_of_pos_right _ (by omega)
        have hKK : 2 * (w + 1) * (K + 1) = (2 * K + 2) * (w + 1) := by ring
        refine ⟨by omega, ?_, ?_⟩
        · rcases Nat.eq_zero_or_pos i with hi0 | hi0
          · subst hi0; simpa using h2u'
          · exact hsat _ (by omega) (by omega) ⟨2 * (i + 1), by ring⟩ (by omega)
        · intro t ht h1 hd
          rcases Nat.eq_zero_or_pos i with hi0 | hi0
          · subst hi0; exact hnd2 t (by rw [ht]; ring) h1 hd
          · obtain ⟨hpr, hdd⟩ := hd
            rw [ht] at hdd
            have : seqv (t - 1) + 1 = (w + 1) * (i + 1) := by
              have : 2 * (seqv (t - 1) + 1) = 2 * ((w + 1) * (i + 1)) := by rw [← hdd]; ring
              omega
            rw [this] at hpr
            rcases Nat.prime_mul_iff.mp hpr with ⟨_, h1⟩ | ⟨_, h1⟩
            · omega
            · omega)
    rw [Finset.card_image_of_injOn (by
      intro a _ b _ h
      try simp only at h
      have := Nat.eq_of_mul_eq_mul_left (show 0 < 2 * (w + 1) by omega) h
      omega), Finset.card_range] at hY
    omega
  have hA2 : QA2.card ≤ (2 * K + 2) * (K + 1) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun q => C / (seqv (St q - 1) + 1))
      (t := Finset.range (2 * K + 2)) (by
        intro q hq
        have := (hA2facts q hq).2.2.2.2
        simp only [Finset.coe_range, Set.mem_Iio, Finset.mem_range, Finset.mem_coe]
        omega)]
    calc ∑ m ∈ Finset.range (2 * K + 2),
          (QA2.filter (fun q => C / (seqv (St q - 1) + 1) = m)).card
        ≤ ∑ _m ∈ Finset.range (2 * K + 2), (K + 1) := Finset.sum_le_sum (fun m _ => by
          set F := QA2.filter (fun q => C / (seqv (St q - 1) + 1) = m)
          rcases F.eq_empty_or_nonempty with hF | hF
          · rw [hF]; simp
          rcases Nat.eq_zero_or_pos m with hm0 | hm1
          · -- `m = 0`: then `w = C`, so at most one run
            have : F.card ≤ 1 := by
              apply Finset.card_le_one.mpr
              intro a ha b hb
              have hfa := (Finset.mem_filter.mp ha).2
              have hfb := (Finset.mem_filter.mp hb).2
              have haQ := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1
              have hbQ := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1
              have hwa := (hSt a haQ).2.2.1
              have hwb := (hSt b hbQ).2.2.1
              rw [hm0] at hfa hfb
              have hca : C < seqv (St a - 1) + 1 := by
                by_contra h; push Not at h; have := Nat.div_pos h (by omega); omega
              have hcb : C < seqv (St b - 1) + 1 := by
                by_contra h; push Not at h; have := Nat.div_pos h (by omega); omega
              apply hinjW haQ hbQ
              show seqv (St a - 1) = seqv (St b - 1)
              omega
            omega
          obtain ⟨ks, hks, hmax⟩ := Finset.exists_max_image F St hF
          have hksA := (Finset.mem_filter.mp hks).1
          have hksQ := (Finset.mem_filter.mp hksA).1
          obtain ⟨hkN, _, _, hw0, _, hlate⟩ := hbasic ks hksQ
          obtain ⟨hwe, hs2, _, _, _⟩ := hA2facts ks hksA
          have hY := ahead_count N K hK (St ks - 2) (seqv (St ks - 1))
            (by have := (hSt ks hksQ).2.1; omega) hw0 hwe (hlate _ (by omega))
            (F.image (fun q => 2 * (seqv (St q - 1) + 1))) (by
              intro y hy
              obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
              have hqA := (Finset.mem_filter.mp hq).1
              have hqm := (Finset.mem_filter.mp hq).2
              have hksm := (Finset.mem_filter.mp hks).2
              obtain ⟨_, hs2q, h2u', hnd2, _⟩ := hA2facts q hqA
              have hle := hmax q hq
              refine ⟨?_, terms_mono (by omega) _ h2u', hnd2⟩
              have ha : C < (seqv (St q - 1) + 1) * (C / (seqv (St q - 1) + 1) + 1) := by
                have e := Nat.div_add_mod C (seqv (St q - 1) + 1)
                have := Nat.mod_lt C (show 0 < seqv (St q - 1) + 1 by omega)
                rw [Nat.mul_add, Nat.mul_one]
                omega
              have hb : C / (seqv (St ks - 1) + 1) * (seqv (St ks - 1) + 1) ≤ C :=
                Nat.div_mul_le_self C _
              rw [hqm] at ha
              rw [hksm] at hb
              have := fiber_gt C _ _ m hm1 ha hb
              omega)
          rw [Finset.card_image_of_injOn (by
            intro a ha b hb h
            try simp only at h
            exact hinjW (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1
              (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1
              (by show seqv (St a - 1) = seqv (St b - 1); omega))] at hY
          omega)
      _ = (2 * K + 2) * (K + 1) := by simp
  -- the remaining runs land in the counted sets
  have hmem : ∀ q ∈ QR, seqv (St q - 1) ∈ Finset.Icc (c - 1) C ∪ SG.image (fun p => p - 1) ∪
      P.biUnion T1 ∪ P.biUnion T2 := by
    intro q hq
    have hqQ := (Finset.mem_filter.mp hq).1
    obtain ⟨hwe1, hnA2, hnB2⟩ := (Finset.mem_filter.mp hq).2
    obtain ⟨hkN, hcs, hseqs, hw0, hev, hlate⟩ := hbasic q hqQ
    obtain ⟨hs1, hsk, hwc, hrun⟩ := hSt q hqQ
    have hwe := hev hwe1
    have hqQ' := hqQ
    simp only [Q, Finset.mem_filter, Finset.mem_range] at hqQ'
    obtain ⟨hqc, hqp, hq3⟩ := hqQ'
    have hs2 : 2 ≤ St q := by
      by_contra h
      have : St q - 1 = 0 := by omega
      rw [this] at hwe
      simp [seqv, terms] at hwe
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_image, Finset.mem_biUnion]
    by_cases hjp : (seqv (St q - 1) + 1).Prime
    · have hdbl : seqv (St q) = 2 * (seqv (St q - 1) + 1) := by
        by_contra h; exact hnA2 ⟨hjp, h⟩
      rcases Nat.lt_or_ge (St q) (Kq q) with hsk' | hsk'
      · have hcs1 : C < seqv (St q + 1) := hrun (St q + 1) (by omega) (by omega)
        by_cases hjp2 : (seqv (St q) + 1).Prime
        · have h2u : 2 * (seqv (St q) + 1) ∉ terms (St q) := fun h =>
            hnB2 ⟨hjp, hdbl, hsk', hjp2, h⟩
          left; left; right
          refine ⟨seqv (St q - 1) + 1, ?_, by omega⟩
          simp only [SG, Finset.mem_filter, Finset.mem_range]
          refine ⟨by omega, hjp, ?_, by omega⟩
          rw [hdbl] at hjp2
          exact hjp2
        · have hj' : seqv (St q) + 1 = 2 * seqv (St q - 1) + 3 := by rw [hdbl]; ring
          have hp := Nat.minFac_prime (show seqv (St q) + 1 ≠ 1 by omega)
          have hpj := Nat.minFac_dvd (seqv (St q) + 1)
          set p := (seqv (St q) + 1).minFac with hpdef
          have hp2 : p ≠ 2 := by intro h; rw [h, hj'] at hpj; omega
          have hp3 : 3 ≤ p := by have := hp.two_le; omega
          have hpp : p * p ≤ 2 * C + 3 := by
            have := Nat.minFac_sq_le_self (show 0 < seqv (St q) + 1 by omega) hjp2
            rw [← hpdef, pow_two] at this
            omega
          have hwin := window_mult N K hK (St q - 2) (seqv (St q - 1)) (C + 1) p (by omega) hw0
            hwe (hlate _ (by omega)) hp (by
              intro y hwy hyc hpy hye
              have hy1 : y ∈ terms (St q) := by
                by_contra hy
                have := next_le_of (St q) y (by omega) hy (by
                  show y ≠ seqv (St q) + 1
                  rw [hj']; obtain ⟨u, hu⟩ := hye; omega) (by
                  show Nat.gcd y (seqv (St q) + 1) ≠ 1
                  intro h1
                  have := Nat.dvd_gcd hpy hpj
                  rw [h1] at this
                  exact hp.one_lt.ne' (Nat.dvd_one.mp this))
                rw [← seqv_succ] at this
                omega
              obtain ⟨t, ht, htv⟩ := (mem_terms_iff _ _).mp hy1
              have h1 : t ≠ St q := by intro h; rw [h] at htv; omega
              have h2 : t ≠ St q - 1 := by intro h; rw [h] at htv; omega
              exact (mem_terms_iff _ _).mpr ⟨t, by omega, htv⟩)
          right
          refine ⟨p, ?_, ?_⟩
          · simp only [P, Finset.mem_filter, Finset.mem_range]
            exact ⟨(small_prime_bounds (C + 1) p (by omega) hp3 (by omega)).2, hp, hp2, hpp⟩
          · simp only [T2, Finset.mem_filter, Finset.mem_Ico]
            refine ⟨⟨by omega, by omega⟩, hwe, ?_⟩
            rw [← hj']; exact hpj
      · -- a run of one simple doubling: then `w ≥ c - 1`
        have heq : St q = Kq q := by omega
        left; left; left
        refine ⟨?_, hwc⟩
        obtain ⟨m, hm⟩ := hKqd q hqQ
        rw [← heq, hdbl] at hm
        have hne := hKqne q hqQ
        rw [← heq, hdbl] at hne
        have hm0 : m ≠ 0 := by rintro rfl; rw [mul_zero] at hm; omega
        have hm1 : m ≠ 1 := by rintro rfl; rw [mul_one] at hm; exact hne hm.symm
        have hm2 : m ≠ 2 := by rintro rfl; omega
        have hm3 : 3 ≤ m := by omega
        have : q * 3 ≤ q * m := Nat.mul_le_mul_left q hm3
        omega
    · -- composite start
      have hp := Nat.minFac_prime (show seqv (St q - 1) + 1 ≠ 1 by omega)
      have hpj := Nat.minFac_dvd (seqv (St q - 1) + 1)
      set p := (seqv (St q - 1) + 1).minFac with hpdef
      have hp2 : p ≠ 2 := by
        intro h; rw [h] at hpj; obtain ⟨u, hu⟩ := hwe; omega
      have hp3 : 3 ≤ p := by have := hp.two_le; omega
      have hppw : p * p ≤ seqv (St q - 1) + 1 := by
        have := Nat.minFac_sq_le_self (show 0 < seqv (St q - 1) + 1 by omega) hjp
        rw [← hpdef, pow_two] at this
        exact this
      have hpp : p * p ≤ 2 * C + 3 := by omega
      have hwin := window_mult N K hK (St q - 2) (seqv (St q - 1)) (C + 1) p (by omega) hw0 hwe
        (hlate _ (by omega)) hp (by
          intro y hwy hyc hpy hye
          have hy1 : y ∈ terms (St q - 1) := by
            by_contra hy
            have := next_le_of (St q - 1) y (by omega) hy (by
              show y ≠ seqv (St q - 1) + 1
              obtain ⟨u, hu⟩ := hye; obtain ⟨v, hv⟩ := hwe; omega) (by
              show Nat.gcd y (seqv (St q - 1) + 1) ≠ 1
              intro h1
              have := Nat.dvd_gcd hpy hpj
              rw [h1] at this
              exact hp.one_lt.ne' (Nat.dvd_one.mp this))
            rw [← hseqs] at this
            omega
          obtain ⟨t, ht, htv⟩ := (mem_terms_iff _ _).mp hy1
          have h2 : t ≠ St q - 1 := by intro h; rw [h] at htv; omega
          exact (mem_terms_iff _ _).mpr ⟨t, by omega, htv⟩)
      left; right
      refine ⟨p, ?_, ?_⟩
      · simp only [P, Finset.mem_filter, Finset.mem_range]
        exact ⟨(small_prime_bounds (C + 1) p (by omega) hp3 (by omega)).2, hp, hp2, hpp⟩
      · simp only [T1, Finset.mem_filter, Finset.mem_Ico]
        exact ⟨⟨by omega, by omega⟩, hwe, hpj⟩
  have hT : ∀ p ∈ P, (T1 p).card + (T2 p).card ≤ 2 * (K + 3) := by
    intro p hpP
    simp only [P, Finset.mem_filter, Finset.mem_range] at hpP
    obtain ⟨_, hp, hp2, _⟩ := hpP
    have hcop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (fun h => hp2 h.symm)
    have hp0 := hp.pos
    have hdiv : (C + 1 - (C + 1 - 2 * p * (K + 2))) / (2 * p) ≤ K + 2 := by
      have : C + 1 - (C + 1 - 2 * p * (K + 2)) ≤ 2 * p * (K + 2) := by omega
      calc (C + 1 - (C + 1 - 2 * p * (K + 2))) / (2 * p) ≤ 2 * p * (K + 2) / (2 * p) :=
            Nat.div_le_div_right this
        _ = K + 2 := Nat.mul_div_cancel_left _ (by omega)
    have hA : (T1 p).card ≤ (C + 1 - (C + 1 - 2 * p * (K + 2))) / (2 * p) + 1 := by
      apply ap_card (T1 p) (C + 1 - 2 * p * (K + 2)) (C + 1) (2 * p) (by omega)
      · intro w hw
        simp only [T1, Finset.mem_filter, Finset.mem_Ico] at hw
        exact hw.1
      · intro a ha b hb hab
        simp only [T1, Finset.mem_filter, Finset.mem_Ico] at ha hb
        obtain ⟨_, ⟨x, hx⟩, hpa⟩ := ha
        obtain ⟨_, ⟨z, hz⟩, hpb⟩ := hb
        have h2 : 2 ∣ b - a := ⟨z - x, by omega⟩
        have hpd : p ∣ b - a := by
          have := Nat.dvd_sub hpb hpa
          rwa [show b + 1 - (a + 1) = b - a by omega] at this
        exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2 hpd
    have hB : (T2 p).card ≤ (C + 1 - (C + 1 - 2 * p * (K + 2))) / (2 * p) + 1 := by
      apply ap_card (T2 p) (C + 1 - 2 * p * (K + 2)) (C + 1) (2 * p) (by omega)
      · intro w hw
        simp only [T2, Finset.mem_filter, Finset.mem_Ico] at hw
        exact hw.1
      · intro a ha b hb hab
        simp only [T2, Finset.mem_filter, Finset.mem_Ico] at ha hb
        obtain ⟨_, ⟨x, hx⟩, hpa⟩ := ha
        obtain ⟨_, ⟨z, hz⟩, hpb⟩ := hb
        have h2 : 2 ∣ b - a := ⟨z - x, by omega⟩
        have hpd2 : p ∣ 2 * (b - a) := by
          have := Nat.dvd_sub hpb hpa
          rwa [show 2 * b + 3 - (2 * a + 3) = 2 * (b - a) by omega] at this
        have hpd : p ∣ b - a := (Nat.Coprime.dvd_mul_left hcop.symm).mp hpd2
        exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2 hpd
    omega
  have hsum : ∑ p ∈ P, (T1 p).card + ∑ p ∈ P, (T2 p).card ≤ ∑ _p ∈ P, 2 * (K + 3) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hT
  have hinjR : Set.InjOn (fun q => seqv (St q - 1)) QR :=
    hinjW.mono (fun q hq => (Finset.mem_filter.mp hq).1)
  have hQRc : QR.card = (QR.image (fun q => seqv (St q - 1))).card :=
    (Finset.card_image_of_injOn hinjR).symm
  have hsubU : QR.image (fun q => seqv (St q - 1)) ⊆ Finset.Icc (c - 1) C ∪
      SG.image (fun p => p - 1) ∪ P.biUnion T1 ∪ P.biUnion T2 := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
    exact hmem q hq
  have c0 := Finset.card_le_card hsubU
  have c1 := Finset.card_union_le (Finset.Icc (c - 1) C ∪ SG.image (fun p => p - 1) ∪
    P.biUnion T1) (P.biUnion T2)
  have c2 := Finset.card_union_le (Finset.Icc (c - 1) C ∪ SG.image (fun p => p - 1))
    (P.biUnion T1)
  have c3 := Finset.card_union_le (Finset.Icc (c - 1) C) (SG.image (fun p => p - 1))
  have c6 : (SG.image (fun p => p - 1)).card ≤ SG.card := Finset.card_image_le
  have c7 : (P.biUnion T1).card ≤ ∑ p ∈ P, (T1 p).card := Finset.card_biUnion_le
  have c8 : (P.biUnion T2).card ≤ ∑ p ∈ P, (T2 p).card := Finset.card_biUnion_le
  have c9 : (Finset.Icc (c - 1) C).card = C + 1 - (c - 1) := Nat.card_Icc _ _
  omega

/-- Composite-mex budget, final form: if `mex N = c ≥ 4`, then
`π(c) − π(2c/3) ≤ 1 + SG(c) + #{i < N : seqv i > c and step i is not a prime doubling}`.
The last count is the number of non-doubling values above `c` used before time `N`. For even `c`
these all lie ahead of the even frontier. -/
theorem mex_ahead (N c : ℕ) (hc4 : 4 ≤ c) (hmex : mex N = c) :
    ((Finset.range c).filter (fun q => q.Prime ∧ 2 * c < 3 * q)).card ≤ 1 +
      ((Finset.range (c + 1)).filter (fun p => p.Prime ∧ (2 * p + 1).Prime ∧ c < 2 * p)).card +
      ((Finset.range N).filter (fun i => 1 ≤ i ∧ c < seqv i ∧
        ¬ ((seqv (i - 1) + 1).Prime ∧ seqv i = 2 * (seqv (i - 1) + 1)))).card := by
  classical
  have h := mex_budget_sg N c hc4 hmex
  set S := (Finset.range N).filter (fun i => 1 ≤ i ∧ c < seqv i ∧ ¬ (seqv (i - 1) + 1).Prime)
  set P := (Finset.range N).filter (fun i => 1 ≤ i ∧ c < seqv i ∧ (seqv (i - 1) + 1).Prime ∧
        2 * (seqv (i - 1) + 1) ∈ terms (i - 1))
  set A := (Finset.range N).filter (fun i => 1 ≤ i ∧ c < seqv i ∧
        ¬ ((seqv (i - 1) + 1).Prime ∧ seqv i = 2 * (seqv (i - 1) + 1)))
  have hdisj : Disjoint S P := by
    rw [Finset.disjoint_left]
    intro i hS hP
    exact (Finset.mem_filter.mp hS).2.2.2 (Finset.mem_filter.mp hP).2.2.2.1
  have hsub : S ∪ P ⊆ A := by
    intro i hi
    rcases Finset.mem_union.mp hi with hS | hP
    · obtain ⟨hr, h1, hc, hnp⟩ := Finset.mem_filter.mp hS
      exact Finset.mem_filter.mpr ⟨hr, h1, hc, fun hd => hnp hd.1⟩
    · obtain ⟨hr, h1, hc, hp, hu⟩ := Finset.mem_filter.mp hP
      refine Finset.mem_filter.mpr ⟨hr, h1, hc, fun hd => ?_⟩
      obtain ⟨m, hm, hmv⟩ := (mem_terms_iff (i - 1) _).mp hu
      rw [← hd.2] at hmv
      have := seqv_injective hmv
      omega
  have hc : S.card + P.card ≤ A.card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card hsub
  omega

/-- A composite mex is reached late. If `mex N = c ≥ 4`, then the `N + 1` terms include all of
`1, …, c − 1`, the doublings `2P` of the primes `P ∈ (c/2, c]` (all but at most one), and the trigger
terms (all above `c`) of the primes `q ∈ (c/2, c)`. A doubling can equal a trigger only when
`3q ≤ 2c + 1`. Hence `c + #D + #T ≤ N + 3 + #O`, where `D` = primes in `(c/2, c]`,
`T` = primes in `(c/2, c)` and `O` = those `q ∈ T` with `3q ≤ 2c + 1`. -/
theorem mex_late (N c : ℕ) (hc4 : 4 ≤ c) (hmex : mex N = c) :
    c + ((Finset.range (c + 1)).filter (fun P => P.Prime ∧ c < 2 * P)).card +
      ((Finset.range c).filter (fun q => q.Prime ∧ c < 2 * q)).card ≤
      N + 3 + ((Finset.range c).filter (fun q => q.Prime ∧ c < 2 * q ∧ 3 * q ≤ 2 * c + 1)).card := by
  classical
  obtain ⟨_, hcN, hlow⟩ := mex_spec N
  rw [hmex] at hcN hlow
  set D := (Finset.range (c + 1)).filter (fun P => P.Prime ∧ c < 2 * P)
  set T := (Finset.range c).filter (fun q => q.Prime ∧ c < 2 * q)
  set O := (Finset.range c).filter (fun q => q.Prime ∧ c < 2 * q ∧ 3 * q ≤ 2 * c + 1)
  set V := (Finset.range (N + 1)).image seqv
  have hV : V.card = N + 1 := by
    rw [Finset.card_image_of_injective _ seqv_injective, Finset.card_range]
  have hmemV : ∀ x, x ∈ terms N → x ∈ V := by
    intro x hx
    obtain ⟨k, hk, hkv⟩ := (mem_terms_iff N x).mp hx
    exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), hkv⟩
  -- trigger terms
  have htrig : ∀ q ∈ T, ∃ k < N, seqv (k + 1) = q ∧ c < seqv k ∧ q ∣ seqv k + 1 := by
    intro q hq
    simp only [T, Finset.mem_filter, Finset.mem_range] at hq
    obtain ⟨hqc, hqp, hq2⟩ := hq
    obtain ⟨i, hi, hiq⟩ := (mem_terms_iff N q).mp (hlow q hqp.pos hqc)
    rcases i with _ | k
    · simp [seqv, terms] at hiq
      rw [← hiq] at hqp
      exact absurd hqp Nat.not_prime_one
    obtain ⟨_, _, hne, hg⟩ := next_cand _ (head_pos k)
    have hne' : seqv (k + 1) ≠ seqv k + 1 := hne
    have hg' : Nat.gcd (seqv (k + 1)) (seqv k + 1) ≠ 1 := hg
    rw [hiq] at hne' hg'
    have hdvd : q ∣ seqv k + 1 := by
      rcases Nat.coprime_or_dvd_of_prime hqp (seqv k + 1) with h | h
      · exact absurd h hg'
      · exact h
    obtain ⟨m, hm⟩ := hdvd
    have hm2 : 2 ≤ m := by
      rcases m with _ | _ | m
      · omega
      · rw [zero_add, mul_one] at hm; exact absurd hm.symm hne'
      · omega
    have h2 : q * 2 ≤ q * m := Nat.mul_le_mul_left q hm2
    have hkc : seqv k ≠ c := fun h => hcN (terms_mono (show k ≤ N by omega) c (h ▸ seqv_mem k))
    exact ⟨k, by omega, hiq, by omega, ⟨m, hm⟩⟩
  choose! Kq hKqN hKq hKqc hKqd using htrig
  set Low := Finset.Ico 1 c
  set Dv := (D.filter (fun P => P - 1 ≠ seqv N)).image (fun P => 2 * P)
  set Tv := T.image (fun q => seqv (Kq q))
  have hLow : Low ⊆ V := by
    intro x hx
    simp only [Low, Finset.mem_Ico] at hx
    exact hmemV x (hlow x (by omega) hx.2)
  have hDv : Dv ⊆ V := by
    intro x hx
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hx
    simp only [D, Finset.mem_filter, Finset.mem_range] at hP
    obtain ⟨⟨hPc, hPp, hP2⟩, hPN⟩ := hP
    obtain ⟨i, hi, hiv⟩ := (mem_terms_iff N (P - 1)).mp (hlow (P - 1) (by have := hPp.two_le; omega)
      (by omega))
    have hiN : i < N := by
      rcases Nat.lt_or_ge i N with h | h
      · exact h
      · exfalso; apply hPN; rw [← hiv, show i = N by omega]
    apply hmemV
    by_cases h2 : 2 * P ∈ terms i
    · exact terms_mono (by omega) _ h2
    · have hj : (seqv i + 1).Prime := by rw [hiv, Nat.sub_add_cancel hPp.one_le]; exact hPp
      have h2' : 2 * (seqv i + 1) ∉ terms i := by rw [hiv, Nat.sub_add_cancel hPp.one_le]; exact h2
      have := prime_doubling i hj h2'
      rw [hiv, Nat.sub_add_cancel hPp.one_le] at this
      rw [← this]
      exact terms_mono (by omega) _ (seqv_mem _)
  have hTv : Tv ⊆ V := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
    exact hmemV _ (terms_mono (by have := hKqN q hq; omega) _ (seqv_mem _))
  have hDvc : (D.card) ≤ Dv.card + 1 := by
    have hinj : Set.InjOn (fun P => 2 * P) (D.filter (fun P => P - 1 ≠ seqv N)) := by
      intro a _ b _ h
      simp only at h
      omega
    rw [Finset.card_image_of_injOn hinj]
    have hsplit := Finset.card_filter_add_card_filter_not (s := D) (fun P => P - 1 ≠ seqv N)
    have hle : (D.filter (fun P => ¬ (P - 1 ≠ seqv N))).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro a ha b hb
      have h1 := (Finset.mem_filter.mp ha).2
      have h2 := (Finset.mem_filter.mp hb).2
      have ha1 := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2.1.two_le
      have hb1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2.1.two_le
      push Not at h1 h2
      omega
    omega
  have hTvc : Tv.card = T.card := by
    apply Finset.card_image_of_injOn
    intro a ha b hb h
    have : Kq a + 1 = Kq b + 1 := by have := seqv_injective h; omega
    rw [← hKq a ha, ← hKq b hb, this]
  have hint : (Dv ∩ Tv).card ≤ O.card := by
    have hsub : Dv ∩ Tv ⊆ O.image (fun q => seqv (Kq q)) := by
      intro x hx
      obtain ⟨hxD, hxT⟩ := Finset.mem_inter.mp hx
      obtain ⟨P, hP, hPx⟩ := Finset.mem_image.mp hxD
      obtain ⟨q, hq, hqx⟩ := Finset.mem_image.mp hxT
      refine Finset.mem_image.mpr ⟨q, ?_, hqx⟩
      have hqT := hq
      simp only [T, Finset.mem_filter, Finset.mem_range] at hq
      simp only [D, Finset.mem_filter, Finset.mem_range] at hP
      simp only [O, Finset.mem_filter, Finset.mem_range]
      refine ⟨hq.1, hq.2.1, hq.2.2, ?_⟩
      obtain ⟨m, hm⟩ := hKqd q hqT
      have hv : seqv (Kq q) = 2 * P := by rw [hqx, ← hPx]
      rw [hv] at hm
      have hm0 : m ≠ 0 := by rintro rfl; rw [mul_zero] at hm; omega
      have hm1 : m ≠ 1 := by
        rintro rfl
        rw [mul_one] at hm
        have := hKqc q hqT
        rw [hv] at this
        omega
      have hm2 : m ≠ 2 := by rintro rfl; omega
      have h3 : q * 3 ≤ q * m := Nat.mul_le_mul_left q (by omega)
      omega
    calc (Dv ∩ Tv).card ≤ (O.image (fun q => seqv (Kq q))).card := Finset.card_le_card hsub
      _ ≤ O.card := Finset.card_image_le
  have hdisj : Disjoint Low (Dv ∪ Tv) := by
    rw [Finset.disjoint_left]
    intro x hxL hxU
    simp only [Low, Finset.mem_Ico] at hxL
    rcases Finset.mem_union.mp hxU with h | h
    · obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp h
      simp only [D, Finset.mem_filter, Finset.mem_range] at hP
      omega
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp h
      have := hKqc q hq
      omega
  have hU : (Low ∪ (Dv ∪ Tv)).card ≤ N + 1 := by
    rw [← hV]
    exact Finset.card_le_card (Finset.union_subset hLow (Finset.union_subset hDv hTv))
  rw [Finset.card_union_of_disjoint hdisj] at hU
  have hDT := Finset.card_union_add_card_inter Dv Tv
  have hLc : Low.card = c - 1 := by simp [Low]
  omega

/-- The growth index `G(c) = c - 4 + #(primes in (c/2, c]) + #(primes in (c/2, c)) - #(those q with
3q ≤ 2c + 1)`, about `c + (5/6) c / log c`. -/
noncomputable def growthIndex (c : ℕ) : ℕ :=
  c + ((Finset.range (c + 1)).filter (fun P => P.Prime ∧ c < 2 * P)).card +
    ((Finset.range c).filter (fun q => q.Prime ∧ c < 2 * q)).card -
    ((Finset.range c).filter (fun q => q.Prime ∧ c < 2 * q ∧ 3 * q ≤ 2 * c + 1)).card - 4

/-- If `c ≥ 4` appears by index `G(c)`, then `c` is never the mex. -/
theorem mex_ne_of_growth (c : ℕ) (hc4 : 4 ≤ c) (hgrow : c ∈ terms (growthIndex c)) (N : ℕ) :
    mex N ≠ c := by
  intro hN
  have hlate := mex_late N c hc4 hN
  obtain ⟨_, hcN, _⟩ := mex_spec N
  rw [hN] at hcN
  apply hcN
  apply terms_mono _ c hgrow
  unfold growthIndex
  omega

/-- The conjecture follows from the growth bound for composites above 187, together with the
finitely many small cases. -/
theorem conj_of_growth (hsmall : ∀ n, mex n ≤ 187 → mex n = 1 ∨ (mex n).Prime)
    (hgrow : ∀ c, 187 < c → ¬ c.Prime → c ∈ terms (growthIndex c)) :
    ∀ n, mex n = 1 ∨ (mex n).Prime := by
  intro n
  by_cases h : mex n ≤ 187
  · exact hsmall n h
  · right
    by_contra hp
    exact mex_ne_of_growth (mex n) (by omega) (hgrow (mex n) (by omega) hp) n rfl

/-- First-order reduction. Suppose `mex N = c ≥ 4` and every term above `M` among the first `N + 1`
terms is a prime doubling, where `c ≤ M` and `M + 1 < 2c`. Then every prime `q ∈ ((M+1)/2, c)` was
triggered at the end of a doubling chain starting below `M`, so
`#primes in ((M+1)/2, c) ≤ #{P ∈ (M/2, M+1] : P, 2P+1 prime} + #{q ∈ ((M+1)/2, c) : q, (3q-1)/2 prime}`.
Both counts on the right are `O(c / log² c)` by Brun's sieve, while the left is about
`(1 - (M/c)/2) c / log c`. -/
theorem mex_chain (N c M : ℕ) (hc4 : 4 ≤ c) (hmex : mex N = c) (hcM : c ≤ M) (hM2 : M + 1 < 2 * c)
    (hND : ∀ k, 1 ≤ k → k ≤ N → M < seqv k →
      (seqv (k - 1) + 1).Prime ∧ seqv k = 2 * (seqv (k - 1) + 1)) :
    ((Finset.range c).filter (fun q => q.Prime ∧ M + 1 < 2 * q)).card ≤
      ((Finset.range (M + 2)).filter (fun P => P.Prime ∧ (2 * P + 1).Prime ∧ M < 2 * P)).card +
      ((Finset.range c).filter (fun q => q.Prime ∧ M + 1 < 2 * q ∧ ((3 * q - 1) / 2).Prime)).card := by
  classical
  obtain ⟨_, hcN, hlow⟩ := mex_spec N
  rw [hmex] at hcN hlow
  set Q := (Finset.range c).filter (fun q => q.Prime ∧ M + 1 < 2 * q)
  set SG := (Finset.range (M + 2)).filter (fun P => P.Prime ∧ (2 * P + 1).Prime ∧ M < 2 * P)
  set Q3 := (Finset.range c).filter (fun q => q.Prime ∧ M + 1 < 2 * q ∧ ((3 * q - 1) / 2).Prime)
  -- trigger index of each q
  have htrig : ∀ q ∈ Q, ∃ k < N, seqv (k + 1) = q ∧ M < seqv k ∧ q ∣ seqv k + 1 ∧
      q ≠ seqv k + 1 := by
    intro q hq
    simp only [Q, Finset.mem_filter, Finset.mem_range] at hq
    obtain ⟨hqc, hqp, hq2⟩ := hq
    obtain ⟨i, hi, hiq⟩ := (mem_terms_iff N q).mp (hlow q hqp.pos hqc)
    rcases i with _ | k
    · simp [seqv, terms] at hiq
      rw [← hiq] at hqp
      exact absurd hqp Nat.not_prime_one
    obtain ⟨_, _, hne, hg⟩ := next_cand _ (head_pos k)
    have hne' : seqv (k + 1) ≠ seqv k + 1 := hne
    have hg' : Nat.gcd (seqv (k + 1)) (seqv k + 1) ≠ 1 := hg
    rw [hiq] at hne' hg'
    have hdvd : q ∣ seqv k + 1 := by
      rcases Nat.coprime_or_dvd_of_prime hqp (seqv k + 1) with h | h
      · exact absurd h hg'
      · exact h
    obtain ⟨m, hm⟩ := hdvd
    have hm2 : 2 ≤ m := by
      rcases m with _ | _ | m
      · omega
      · rw [zero_add, mul_one] at hm; exact absurd hm.symm hne'
      · omega
    have : q * 2 ≤ q * m := Nat.mul_le_mul_left q hm2
    exact ⟨k, by omega, hiq, by omega, ⟨m, hm⟩, hne'⟩
  choose! Kq hKqN hKq hKqM hKqd hKqne using htrig
  -- start of the chain above `M` ending at the trigger
  have hstart : ∀ q ∈ Q, ∃ s, 1 ≤ s ∧ s ≤ Kq q ∧ seqv (s - 1) ≤ M ∧
      (∀ m, s ≤ m → m ≤ Kq q → M < seqv m) := by
    intro q hq
    have hexr : ∃ s, s ≤ Kq q ∧ ∀ m, s ≤ m → m ≤ Kq q → M < seqv m :=
      ⟨Kq q, le_rfl, fun m h1 h2 => by rw [show m = Kq q by omega]; exact hKqM q hq⟩
    have hs : Nat.find hexr ≤ Kq q ∧ ∀ m, Nat.find hexr ≤ m → m ≤ Kq q → M < seqv m :=
      Nat.find_spec hexr
    have hs1 : 1 ≤ Nat.find hexr := by
      by_contra h0
      have : Nat.find hexr = 0 := by omega
      have := hs.2 0 (by omega) (by omega)
      simp [seqv, terms] at this
      omega
    have hprev : seqv (Nat.find hexr - 1) ≤ M := by
      have hmin := Nat.find_min hexr (show Nat.find hexr - 1 < Nat.find hexr by omega)
      push Not at hmin
      obtain ⟨m, hm1, hm2, hm3⟩ := hmin (by omega)
      have hm : m = Nat.find hexr - 1 := by
        by_contra hm
        have := hs.2 m (by omega) hm2
        omega
      rw [← hm]; exact hm3
    exact ⟨Nat.find hexr, hs1, hs.1, hprev, hs.2⟩
  choose! St hSt using hstart
  -- every step of the chain is a prime doubling
  have hdbl : ∀ q ∈ Q, ∀ m, St q ≤ m → m ≤ Kq q →
      (seqv (m - 1) + 1).Prime ∧ seqv m = 2 * (seqv (m - 1) + 1) := by
    intro q hq m h1 h2
    obtain ⟨hs1, _, _, hrun⟩ := hSt q hq
    exact hND m (by omega) (by have := hKqN q hq; omega) (hrun m h1 h2)
  -- distinct primes have distinct chain starts
  have hsep : ∀ a ∈ Q, ∀ b ∈ Q, St a = St b → a = b := by
    intro a ha b hb hs
    rcases lt_trichotomy (Kq a) (Kq b) with hlt | heq | hgt
    · exfalso
      have h1 := (hSt b hb).2.2.2 (Kq a + 1) (by have := (hSt a ha).2.1; omega) (by omega)
      rw [hKq a ha] at h1
      have := (Finset.mem_filter.mp ha).1
      simp only [Finset.mem_range] at this
      omega
    · rw [← hKq a ha, ← hKq b hb, heq]
    · exfalso
      have h1 := (hSt a ha).2.2.2 (Kq b + 1) (by have := (hSt b hb).2.1; omega) (by omega)
      rw [hKq b hb] at h1
      have := (Finset.mem_filter.mp hb).1
      simp only [Finset.mem_range] at this
      omega
  -- split by the chain length
  set Q1 := Q.filter (fun q => St q = Kq q)
  set Q2 := Q.filter (fun q => St q ≠ Kq q)
  have hQ1 : Q1 ⊆ Q3 := by
    intro q hq
    have hqQ := (Finset.mem_filter.mp hq).1
    have heq := (Finset.mem_filter.mp hq).2
    obtain ⟨hs1, _, hprev, _⟩ := hSt q hqQ
    obtain ⟨hP, hd⟩ := hdbl q hqQ (Kq q) (by omega) le_rfl
    have hqQ' := hqQ
    simp only [Q, Finset.mem_filter, Finset.mem_range] at hqQ'
    obtain ⟨hqc, hqp, hq2⟩ := hqQ'
    obtain ⟨s, hs⟩ := hKqd q hqQ
    have hne := hKqne q hqQ
    rw [heq] at hprev
    rw [hd] at hs hne
    -- `2P + 1 = s q` with `s` odd and `3 ≤ s < 4`
    have hs0 : s ≠ 0 := by rintro rfl; rw [mul_zero] at hs; omega
    have hs1' : s ≠ 1 := by rintro rfl; rw [mul_one] at hs; exact hne hs.symm
    have hs2 : s ≠ 2 := by rintro rfl; omega
    have hs4 : s < 4 := by
      by_contra h
      have : q * 4 ≤ q * s := Nat.mul_le_mul_left q (by omega)
      omega
    have hs3 : s = 3 := by omega
    rw [hs3] at hs
    simp only [Q3, Finset.mem_filter, Finset.mem_range]
    refine ⟨hqc, hqp, hq2, ?_⟩
    have : (3 * q - 1) / 2 = seqv (Kq q - 1) + 1 := by omega
    rw [this]; exact hP
  have hQ2 : Q2.card ≤ SG.card := by
    have hmap : ∀ q ∈ Q2, seqv (St q - 1) + 1 ∈ SG := by
      intro q hq
      have hqQ := (Finset.mem_filter.mp hq).1
      have hne := (Finset.mem_filter.mp hq).2
      obtain ⟨hs1, hsk, hprev, hrun⟩ := hSt q hqQ
      obtain ⟨hP, hd⟩ := hdbl q hqQ (St q) le_rfl hsk
      obtain ⟨hP2, hd2⟩ := hdbl q hqQ (St q + 1) (by omega) (by omega)
      have hM1 := hrun (St q) le_rfl hsk
      simp only [Nat.add_sub_cancel] at hP2 hd2
      simp only [SG, Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, hP, ?_, by omega⟩
      rw [hd] at hP2
      have : 2 * (seqv (St q - 1) + 1) + 1 = 2 * (seqv (St q - 1) + 1) + 1 := rfl
      exact hP2
    have hinj : Set.InjOn (fun q => seqv (St q - 1) + 1) Q2 := by
      intro a ha b hb h
      have haQ := (Finset.mem_filter.mp ha).1
      have hbQ := (Finset.mem_filter.mp hb).1
      have h' : seqv (St a - 1) = seqv (St b - 1) := by
        have : seqv (St a - 1) + 1 = seqv (St b - 1) + 1 := h
        omega
      have hss := seqv_injective h'
      have ha1 := (hSt a haQ).1
      have hb1 := (hSt b hbQ).1
      exact hsep a haQ b hbQ (by omega)
    calc Q2.card = (Q2.image (fun q => seqv (St q - 1) + 1)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ SG.card := Finset.card_le_card (fun x hx => by
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx; exact hmap q hq)
  have hsplit := Finset.card_filter_add_card_filter_not (s := Q) (fun q => St q = Kq q)
  change Q1.card + Q2.card = Q.card at hsplit
  have := Finset.card_le_card hQ1
  omega

/-- Tolerant first-order reduction (no hypothesis on the sequence): if `mex N = c ≥ 4` and
`c ≤ M`, `M + 1 < 2c`, then `#primes in ((M+1)/2, c) ≤ SG(M) + #{q : q, (3q-1)/2 prime}
+ #{non-doubling terms above M by time N}`. -/
theorem mex_chain_tol (N c M : ℕ) (hc4 : 4 ≤ c) (hmex : mex N = c) (hcM : c ≤ M) (hM2 : M + 1 < 2 * c) :
    ((Finset.range c).filter (fun q => q.Prime ∧ M + 1 < 2 * q)).card ≤
      ((Finset.range (M + 2)).filter (fun P => P.Prime ∧ (2 * P + 1).Prime ∧ M < 2 * P)).card +
      ((Finset.range c).filter (fun q => q.Prime ∧ M + 1 < 2 * q ∧ ((3 * q - 1) / 2).Prime)).card +
      ((Finset.range (N + 1)).filter (fun t => 1 ≤ t ∧ M < seqv t ∧
        ¬ ((seqv (t - 1) + 1).Prime ∧ seqv t = 2 * (seqv (t - 1) + 1)))).card := by
  classical
  obtain ⟨_, hcN, hlow⟩ := mex_spec N
  rw [hmex] at hcN hlow
  set Q := (Finset.range c).filter (fun q => q.Prime ∧ M + 1 < 2 * q)
  set SG := (Finset.range (M + 2)).filter (fun P => P.Prime ∧ (2 * P + 1).Prime ∧ M < 2 * P)
  set Q3 := (Finset.range c).filter (fun q => q.Prime ∧ M + 1 < 2 * q ∧ ((3 * q - 1) / 2).Prime)
  -- trigger index of each q
  have htrig : ∀ q ∈ Q, ∃ k < N, seqv (k + 1) = q ∧ M < seqv k ∧ q ∣ seqv k + 1 ∧
      q ≠ seqv k + 1 := by
    intro q hq
    simp only [Q, Finset.mem_filter, Finset.mem_range] at hq
    obtain ⟨hqc, hqp, hq2⟩ := hq
    obtain ⟨i, hi, hiq⟩ := (mem_terms_iff N q).mp (hlow q hqp.pos hqc)
    rcases i with _ | k
    · simp [seqv, terms] at hiq
      rw [← hiq] at hqp
      exact absurd hqp Nat.not_prime_one
    obtain ⟨_, _, hne, hg⟩ := next_cand _ (head_pos k)
    have hne' : seqv (k + 1) ≠ seqv k + 1 := hne
    have hg' : Nat.gcd (seqv (k + 1)) (seqv k + 1) ≠ 1 := hg
    rw [hiq] at hne' hg'
    have hdvd : q ∣ seqv k + 1 := by
      rcases Nat.coprime_or_dvd_of_prime hqp (seqv k + 1) with h | h
      · exact absurd h hg'
      · exact h
    obtain ⟨m, hm⟩ := hdvd
    have hm2 : 2 ≤ m := by
      rcases m with _ | _ | m
      · omega
      · rw [zero_add, mul_one] at hm; exact absurd hm.symm hne'
      · omega
    have : q * 2 ≤ q * m := Nat.mul_le_mul_left q hm2
    exact ⟨k, by omega, hiq, by omega, ⟨m, hm⟩, hne'⟩
  choose! Kq hKqN hKq hKqM hKqd hKqne using htrig
  -- start of the chain above `M` ending at the trigger
  have hstart : ∀ q ∈ Q, ∃ s, 1 ≤ s ∧ s ≤ Kq q ∧ seqv (s - 1) ≤ M ∧
      (∀ m, s ≤ m → m ≤ Kq q → M < seqv m) := by
    intro q hq
    have hexr : ∃ s, s ≤ Kq q ∧ ∀ m, s ≤ m → m ≤ Kq q → M < seqv m :=
      ⟨Kq q, le_rfl, fun m h1 h2 => by rw [show m = Kq q by omega]; exact hKqM q hq⟩
    have hs : Nat.find hexr ≤ Kq q ∧ ∀ m, Nat.find hexr ≤ m → m ≤ Kq q → M < seqv m :=
      Nat.find_spec hexr
    have hs1 : 1 ≤ Nat.find hexr := by
      by_contra h0
      have : Nat.find hexr = 0 := by omega
      have := hs.2 0 (by omega) (by omega)
      simp [seqv, terms] at this
      omega
    have hprev : seqv (Nat.find hexr - 1) ≤ M := by
      have hmin := Nat.find_min hexr (show Nat.find hexr - 1 < Nat.find hexr by omega)
      push Not at hmin
      obtain ⟨m, hm1, hm2, hm3⟩ := hmin (by omega)
      have hm : m = Nat.find hexr - 1 := by
        by_contra hm
        have := hs.2 m (by omega) hm2
        omega
      rw [← hm]; exact hm3
    exact ⟨Nat.find hexr, hs1, hs.1, hprev, hs.2⟩
  choose! St hSt using hstart
  -- distinct primes have distinct chain starts
  have hsep : ∀ a ∈ Q, ∀ b ∈ Q, St a = St b → a = b := by
    intro a ha b hb hs
    rcases lt_trichotomy (Kq a) (Kq b) with hlt | heq | hgt
    · exfalso
      have h1 := (hSt b hb).2.2.2 (Kq a + 1) (by have := (hSt a ha).2.1; omega) (by omega)
      rw [hKq a ha] at h1
      have := (Finset.mem_filter.mp ha).1
      simp only [Finset.mem_range] at this
      omega
    · rw [← hKq a ha, ← hKq b hb, heq]
    · exfalso
      have h1 := (hSt a ha).2.2.2 (Kq b + 1) (by have := (hSt b hb).2.1; omega) (by omega)
      rw [hKq b hb] at h1
      have := (Finset.mem_filter.mp hb).1
      simp only [Finset.mem_range] at this
      omega
  set F := (Finset.range (N + 1)).filter (fun t => 1 ≤ t ∧ M < seqv t ∧
        ¬ ((seqv (t - 1) + 1).Prime ∧ seqv t = 2 * (seqv (t - 1) + 1)))
  set QF := Q.filter (fun q => ∃ m, St q ≤ m ∧ m ≤ Kq q ∧
    ¬ ((seqv (m - 1) + 1).Prime ∧ seqv m = 2 * (seqv (m - 1) + 1)))
  set QD := Q.filter (fun q => ¬ ∃ m, St q ≤ m ∧ m ≤ Kq q ∧
    ¬ ((seqv (m - 1) + 1).Prime ∧ seqv m = 2 * (seqv (m - 1) + 1)))
  have hQF : QF.card ≤ F.card := by
    have hex : ∀ q ∈ QF, ∃ m, St q ≤ m ∧ m ≤ Kq q ∧
        ¬ ((seqv (m - 1) + 1).Prime ∧ seqv m = 2 * (seqv (m - 1) + 1)) :=
      fun q hq => (Finset.mem_filter.mp hq).2
    choose! I hI1 hI2 hI3 using hex
    have hinj : Set.InjOn I QF := by
      intro a ha b hb h
      have haQ := (Finset.mem_filter.mp ha).1
      have hbQ := (Finset.mem_filter.mp hb).1
      have h1 := hI1 a ha
      have h2 := hI2 a ha
      have h3 := hI1 b hb
      have h4 := hI2 b hb
      try simp only at h
      rcases lt_trichotomy (Kq a) (Kq b) with hlt | heq | hgt
      · exfalso
        have := (hSt b hbQ).2.2.2 (Kq a + 1) (by omega) (by omega)
        rw [hKq a haQ] at this
        have := (Finset.mem_filter.mp haQ).1
        simp only [Finset.mem_range] at this
        omega
      · rw [← hKq a haQ, ← hKq b hbQ, heq]
      · exfalso
        have := (hSt a haQ).2.2.2 (Kq b + 1) (by omega) (by omega)
        rw [hKq b hbQ] at this
        have := (Finset.mem_filter.mp hbQ).1
        simp only [Finset.mem_range] at this
        omega
    calc QF.card = (QF.image I).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ F.card := Finset.card_le_card (fun x hx => by
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
          have hqQ := (Finset.mem_filter.mp hq).1
          obtain ⟨hs1, _, _, hrun⟩ := hSt q hqQ
          simp only [F, Finset.mem_filter, Finset.mem_range]
          exact ⟨by have := hI2 q hq; have := hKqN q hqQ; omega, by have := hI1 q hq; omega,
            hrun _ (hI1 q hq) (hI2 q hq), hI3 q hq⟩)
  have hdbl : ∀ q ∈ QD, ∀ m, St q ≤ m → m ≤ Kq q →
      (seqv (m - 1) + 1).Prime ∧ seqv m = 2 * (seqv (m - 1) + 1) := by
    intro q hq m h1 h2
    by_contra hcon
    exact (Finset.mem_filter.mp hq).2 ⟨m, h1, h2, hcon⟩
  -- split by the chain length
  set Q1 := QD.filter (fun q => St q = Kq q)
  set Q2 := QD.filter (fun q => St q ≠ Kq q)
  have hQ1 : Q1 ⊆ Q3 := by
    intro q hq
    have hqD := (Finset.mem_filter.mp hq).1
    have hqQ := (Finset.mem_filter.mp hqD).1
    have heq := (Finset.mem_filter.mp hq).2
    obtain ⟨hs1, _, hprev, _⟩ := hSt q hqQ
    obtain ⟨hP, hd⟩ := hdbl q hqD (Kq q) (by omega) le_rfl
    have hqQ' := hqQ
    simp only [Q, Finset.mem_filter, Finset.mem_range] at hqQ'
    obtain ⟨hqc, hqp, hq2⟩ := hqQ'
    obtain ⟨s, hs⟩ := hKqd q hqQ
    have hne := hKqne q hqQ
    rw [heq] at hprev
    rw [hd] at hs hne
    -- `2P + 1 = s q` with `s` odd and `3 ≤ s < 4`
    have hs0 : s ≠ 0 := by rintro rfl; rw [mul_zero] at hs; omega
    have hs1' : s ≠ 1 := by rintro rfl; rw [mul_one] at hs; exact hne hs.symm
    have hs2 : s ≠ 2 := by rintro rfl; omega
    have hs4 : s < 4 := by
      by_contra h
      have : q * 4 ≤ q * s := Nat.mul_le_mul_left q (by omega)
      omega
    have hs3 : s = 3 := by omega
    rw [hs3] at hs
    simp only [Q3, Finset.mem_filter, Finset.mem_range]
    refine ⟨hqc, hqp, hq2, ?_⟩
    have : (3 * q - 1) / 2 = seqv (Kq q - 1) + 1 := by omega
    rw [this]; exact hP
  have hQ2 : Q2.card ≤ SG.card := by
    have hmap : ∀ q ∈ Q2, seqv (St q - 1) + 1 ∈ SG := by
      intro q hq
      have hqD := (Finset.mem_filter.mp hq).1
      have hqQ := (Finset.mem_filter.mp hqD).1
      have hne := (Finset.mem_filter.mp hq).2
      obtain ⟨hs1, hsk, hprev, hrun⟩ := hSt q hqQ
      obtain ⟨hP, hd⟩ := hdbl q hqD (St q) le_rfl hsk
      obtain ⟨hP2, hd2⟩ := hdbl q hqD (St q + 1) (by omega) (by omega)
      have hM1 := hrun (St q) le_rfl hsk
      simp only [Nat.add_sub_cancel] at hP2 hd2
      simp only [SG, Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, hP, ?_, by omega⟩
      rw [hd] at hP2
      have : 2 * (seqv (St q - 1) + 1) + 1 = 2 * (seqv (St q - 1) + 1) + 1 := rfl
      exact hP2
    have hinj : Set.InjOn (fun q => seqv (St q - 1) + 1) Q2 := by
      intro a ha b hb h
      have haQ := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1
      have hbQ := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1
      have h' : seqv (St a - 1) = seqv (St b - 1) := by
        have : seqv (St a - 1) + 1 = seqv (St b - 1) + 1 := h
        omega
      have hss := seqv_injective h'
      have ha1 := (hSt a haQ).1
      have hb1 := (hSt b hbQ).1
      exact hsep a haQ b hbQ (by omega)
    calc Q2.card = (Q2.image (fun q => seqv (St q - 1) + 1)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ SG.card := Finset.card_le_card (fun x hx => by
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx; exact hmap q hq)
  have hsplit := Finset.card_filter_add_card_filter_not (s := QD) (fun q => St q = Kq q)
  change Q1.card + Q2.card = QD.card at hsplit
  have hsplit2 := Finset.card_filter_add_card_filter_not (s := Q) (fun q => ∃ m, St q ≤ m ∧ m ≤ Kq q ∧
    ¬ ((seqv (m - 1) + 1).Prime ∧ seqv m = 2 * (seqv (m - 1) + 1)))
  change QF.card + QD.card = Q.card at hsplit2
  have := Finset.card_le_card hQ1
  omega

end OMA.L_a347756
