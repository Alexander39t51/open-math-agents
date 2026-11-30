import A248TwoAP
import Boost

/-!
# A248008 for every `n = 2^a p`, except one residue class of Mersenne exponents

`two_pow_mul_prime_complete`: for every `a ≥ 1` and prime `p`, `n = 2^a p` has a witness, unless
`p = 2^(2a+1) - 1` and `a ≡ 2666 (mod 2667)` (Mersenne exponent `≡ 5333 mod 5334`).
-/

open ArithmeticFunction

namespace A248008

lemma mers_w0 (k : ℕ) : ∃ w, 28 * w = 10 * 64 ^ (k + 1) + 4 := by
  induction k with
  | zero => exact ⟨23, by norm_num⟩
  | succ k ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨64 * w - 9, ?_⟩
    have : (64 : ℕ) ^ (k + 1 + 1) = 64 * 64 ^ (k + 1) := by ring
    omega

lemma mers_w1 (k : ℕ) : ∃ w, 56 * w + 8 = 2080 * 64 ^ k ∧ w % 7 = (2 + 2 * k) % 7 := by
  induction k with
  | zero => exact ⟨37, by norm_num, by norm_num⟩
  | succ k ih =>
    obtain ⟨w, hw, hm⟩ := ih
    refine ⟨64 * w + 9, ?_, ?_⟩
    · have : (64 : ℕ) ^ (k + 1) = 64 * 64 ^ k := by ring
      omega
    · omega

lemma w2_chain (f : ℕ → ℕ) (h0 : f 0 = 2199023255552)
    (hs : ∀ q, f (q + 1) = f q * 4398046511104) (q : ℕ) :
    ∃ w, 2064512 * w + 16256 = 2080895 * f q ∧ w % 127 = (6 + 6 * q) % 127 := by
  induction q with
  | zero => exact ⟨2216473673857, by rw [h0], by norm_num⟩
  | succ q ih =>
    obtain ⟨w, hw, hm⟩ := ih
    refine ⟨4398046511104 * w + 34630287489, ?_, ?_⟩
    · rw [hs q]; generalize f q = P at *; linarith
    · have e : 4398046511104 * w + 34630287489 = 127 * (34630287489 * w + 272679429) + (w + 6) := by
        ring
      rw [e, Nat.mul_add_mod]
      clear hw h0 hs e
      omega

lemma mers_w2 (q : ℕ) : ∃ w, 2064512 * w + 16256 = 2080895 * 2 ^ (42 * q + 41) ∧
    w % 127 = (6 + 6 * q) % 127 := by
  have e2 : (2 : ℕ) ^ 42 = 4398046511104 := by norm_num
  refine w2_chain (fun q => 2 ^ (42 * q + 41)) (by norm_num) ?_ q
  intro q
  show (2 : ℕ) ^ (42 * (q + 1) + 41) = 2 ^ (42 * q + 41) * 4398046511104
  rw [← e2, ← pow_add]
  congr 1

lemma seven_dvd_aux (k : ℕ) : ∃ c, 8 * 64 ^ k = 7 * c + 1 := by
  induction k with
  | zero => exact ⟨1, by norm_num⟩
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨64 * c + 9, ?_⟩
    have : (64 : ℕ) ^ (k + 1) = 64 * 64 ^ k := by ring
    omega

set_option maxHeartbeats 4000000 in
/-- Every Mersenne case `n = 2^a (2^(2a+1) - 1)`, `a ≥ 2`, outside `a ≡ 2666 (mod 2667)`. -/
theorem mersenne_all {a : ℕ} (ha : 2 ≤ a) (hM : (2 ^ (2 * a + 1) - 1).Prime)
    (hne : a % 2667 ≠ 2666) :
    ∃ m : ℕ, 0 < m ∧
      m + 2 ^ a * (2 ^ (2 * a + 1) - 1) ∣ sigma 1 (m * (2 ^ a * (2 ^ (2 * a + 1) - 1))) := by
  have h3 : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  rcases h3 with h | h | h
  · obtain ⟨k, rfl⟩ : ∃ k, a = 3 * (k + 1) := ⟨a / 3 - 1, by omega⟩
    obtain ⟨w, hw⟩ := mers_w0 k
    have hX : 2 ^ (2 * (3 * (k + 1)) + 1) = 2 * 64 ^ (k + 1) := by
      rw [show 2 * (3 * (k + 1)) + 1 = 6 * (k + 1) + 1 by ring, pow_succ, pow_mul]; norm_num
      ring
    have hw' : 28 * w = 5 * 2 ^ (2 * (3 * (k + 1)) + 1) + 4 := by rw [hX]; omega
    exact mersenne_zero_mod_three (w := w) ha hM hw'
  · exfalso
    obtain ⟨k, rfl⟩ : ∃ k, a = 3 * k + 1 := ⟨a / 3, by omega⟩
    have hX : 2 ^ (2 * (3 * k + 1) + 1) = 8 * 64 ^ k := by
      rw [show 2 * (3 * k + 1) + 1 = 6 * k + 3 by ring, pow_add, pow_mul]; norm_num
      ring
    obtain ⟨c, hc⟩ := seven_dvd_aux k
    rw [hX] at hM
    have h7 : 7 ∣ 8 * 64 ^ k - 1 := ⟨c, by omega⟩
    have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hM).1 h7
    have hk : 1 ≤ k := by omega
    have h64 : 64 ≤ 64 ^ k := by
      calc 64 = 64 ^ 1 := by norm_num
        _ ≤ 64 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    omega
  · obtain ⟨k, rfl⟩ : ∃ k, a = 3 * k + 2 := ⟨a / 3, by omega⟩
    obtain ⟨w, hw, hm⟩ := mers_w1 k
    have hX : 2 ^ (2 * (3 * k + 2) + 1) = 32 * 64 ^ k := by
      rw [show 2 * (3 * k + 2) + 1 = 6 * k + 5 by ring, pow_add, pow_mul]; norm_num
      ring
    by_cases h7 : 7 ∣ w
    · -- a ≡ 20 (mod 21)
      have hk : k % 7 = 6 := by omega
      obtain ⟨q, hq⟩ : ∃ q, k = 7 * q + 6 := ⟨k / 7, by omega⟩
      have h11 : 11 ≤ 3 * k + 2 := by omega
      have hE : 2 * (3 * k + 2) + 1 = 42 * q + 41 := by omega
      obtain ⟨w2, hw2, hm2⟩ := mers_w2 q
      have h127 : ¬ 127 ∣ w2 := by
        clear hw2 hw hX hM hE
        intro h127
        omega
      have hw2' : 2064512 * w2 + 16256 = 2080895 * 2 ^ (2 * (3 * k + 2) + 1) := by
        rw [hE]; exact hw2
      exact mersenne_six_mod_seven (w := w2) h11 hM hw2' h127
    · have hw' : 56 * w + 8 = 65 * 2 ^ (2 * (3 * k + 2) + 1) := by rw [hX]; omega
      exact mersenne_two_mod_three (w := w) ha hM hw' h7

/-- **Every `n = 2^a p`** (`a ≥ 1`, `p` prime) has a witness, unless `p = 2^(2a+1) - 1` with
`a ≡ 2666 (mod 2667)`. -/
theorem two_pow_mul_prime_complete {a p : ℕ} (ha : 1 ≤ a) (hp : p.Prime)
    (hex : p = 2 ^ (2 * a + 1) - 1 → a % 2667 ≠ 2666) :
    ∃ m : ℕ, 0 < m ∧ m + 2 ^ a * p ∣ sigma 1 (m * (2 ^ a * p)) := by
  by_cases hpm : p = 2 ^ (2 * a + 1) - 1
  · by_cases h1 : a = 1
    · exact two_pow_mul_prime_all'' ha hp (fun _ => by subst h1; decide)
    · subst hpm
      exact mersenne_all (by omega) hp (hex rfl)
  · exact two_pow_mul_prime_all'' ha hp (fun h => absurd h hpm)

end A248008

#print axioms A248008.two_pow_mul_prime_complete
