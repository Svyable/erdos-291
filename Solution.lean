module

/-
  Erdős 291 — Solution (scaffold; `parts.ii` proved, generalization sketched).

  The mathematics is Steinerberger's observation from erdosproblems.com/291,
  NOT a new theorem: this is a formalization of a known result. An
  independent Lean proof of `parts.ii` already exists as fc PR #8217
  (laughingbear, 2026-11-23, open); the proof below is a fresh write-up of
  the same public argument (`n = 2·3^k`), not a copy of that PR's code.
  The full leading-digit criterion (`steinerberger_generalization`) was
  already formalized by Wilms (Palomar PALOMAR-2026-11-28-000053, 0
  sorries); the congruence lemma below is stated as the entry point and
  left `sorry` — duplicating Wilms' proof is out of scope.

  Route for `parts.ii`: for `n = 2·3^k`, `k ≥ 1`, every term `L n / i`
  with `i ∉ {3^k, 2·3^k}` is divisible by 3 (because `3^k ∣ L n` and
  `3^k ∤ i` forces a spare factor of 3), and the two leftover terms add
  up to `3 · (L n / (2·3^k))`. Hence `3 ∣ a n` and `3 ∣ L n`, so
  `3 ∣ gcd (a n) (L n)`. The map `k ↦ 2·3^(k+1)` is injective, giving
  infinitely many such `n`.
-/

import Challenge

open Nat Finset Set Filter

namespace Erdos291

/-- FIRST LEMMA (leading-digit congruence, `ZMod p` form): with
`q = p ^ ⌊log_p n⌋` the largest power of `p` at most `n`, reducing
`a n` mod `p` kills every term `L n / i` with `q ∤ i`, and the surviving
terms `i = q * j` (`j ≤ k`, the leading base-`p` digit of `n`) contribute
`(L n / q) * j⁻¹` each. Since `p ∤ L n / q`, the factor `L n / q` is a
unit mod `p`, so `p ∣ a n` iff `p` divides the numerator of
`H_k = 1 + ⋯ + 1/k` — the full `steinerberger_generalization` iff.

TODO: prove this (the `p`-adic valuation bookkeeping: `v_p (L n) =
⌊log_p n⌋`, so `v_p (L n / i) ≥ 1` iff `v_p i < ⌊log_p n⌋`, and
`v_p (L n / q) = 0`). Wilms' Palomar entry PALOMAR-2026-11-28-000053
already proves the resulting iff; see README.md. -/
theorem a_mod_p_eq (n p : ℕ) (hp : p.Prime) (hpn : p ≤ n) :
    let q := p ^ Nat.log p n;
    let k := n / q;
    (a n : ZMod p) = (L n / q : ZMod p) * ∑ j ∈ Finset.Icc 1 k, (j : ZMod p)⁻¹ := by
  sorry

/-- For `n = 2 * 3 ^ k` with `k ≥ 1`, `3` divides both `a n` and `L n`.
Steinerberger's observation, specialized to `p = 3`. -/
theorem three_dvd_a_and_L (k : ℕ) (hk : 1 ≤ k) :
    3 ∣ a (2 * 3 ^ k) ∧ 3 ∣ L (2 * 3 ^ k) := by
  have hqpos : 0 < 3 ^ k := by positivity
  have h3k : 3 ^ k ≤ 2 * 3 ^ k := by omega
  -- Every `i ∈ [1, n]` divides `L n`.
  have hmem : ∀ i, 1 ≤ i → i ≤ 2 * 3 ^ k → i ∣ L (2 * 3 ^ k) := fun i h1 h2 =>
    Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨h1, h2⟩)
  refine ⟨?_, hmem 3 (by norm_num) (by omega)⟩
  -- Split off the two exceptional indices `3 ^ k` and `2 * 3 ^ k`.
  have hT : {3 ^ k, 2 * 3 ^ k} ⊆ Finset.Icc 1 (2 * 3 ^ k) := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [Finset.mem_Icc]
    omega
  rw [a, ← Finset.sum_sdiff hT, Finset.sum_pair (by omega : 3 ^ k ≠ 2 * 3 ^ k)]
  apply dvd_add
  · -- Every remaining term `L n / i` is divisible by 3.
    apply Finset.dvd_sum
    intro i hi
    rw [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton] at hi
    obtain ⟨⟨h1, h2⟩, hne⟩ := hi
    push_neg at hne
    obtain ⟨hne1, hne2⟩ := hne
    -- `3 ^ k ∣ L n`, hence `3 ^ k ∣ i * (L n / i)`.
    have hdiv : 3 ^ k ∣ i * (L (2 * 3 ^ k) / i) := by
      rw [Nat.mul_div_cancel' (hmem i h1 h2)]
      exact hmem _ (by omega) h3k
    -- If `3 ∤ L n / i`, then `gcd (3 ^ k) (L n / i) = 1`, forcing `3 ^ k ∣ i`.
    by_contra h3
    have hcop : Nat.Coprime (3 ^ k) (L (2 * 3 ^ k) / i) :=
      (Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3))
    have hqi : 3 ^ k ∣ i := hcop.dvd_of_dvd_mul_right hdiv
    obtain ⟨c, hc⟩ := hqi
    -- `i = 3 ^ k * c` with `1 ≤ c ≤ 2`, so `i ∈ {3 ^ k, 2 * 3 ^ k}`: contradiction.
    have hc1 : 1 ≤ c := by
      rcases Nat.eq_zero_or_pos c with h | h
      · simp [h] at hc; omega
      · exact h
    have hc2 : c ≤ 2 := by
      have := Nat.le_of_mul_le_mul_left (by rw [← hc]; omega) hqpos
      exact this
    interval_cases c <;> omega
  · -- The two leftover terms sum to `3 * (L n / (2 * 3 ^ k))`.
    obtain ⟨t, ht⟩ := hmem (2 * 3 ^ k) (by omega) le_rfl
    have hLq : L (2 * 3 ^ k) / 3 ^ k = 2 * t := by
      rw [ht, show 2 * 3 ^ k * t = 3 ^ k * (2 * t) by ring]
      exact Nat.mul_div_cancel_left _ hqpos
    have hL2q : L (2 * 3 ^ k) / (2 * 3 ^ k) = t := by
      rw [ht]
      exact Nat.mul_div_cancel_left _ (by positivity)
    rw [hLq, hL2q]
    exact ⟨t, by ring⟩

/-- `parts.ii`: `gcd (a n) (L n) > 1` for infinitely many `n`. -/
theorem erdos_291.parts.ii_proof :
    { n : ℕ | Nat.gcd (a n) (L n) > 1 }.Infinite := by
  refine Set.infinite_of_injective_forall_mem
    (f := fun k : ℕ => 2 * 3 ^ (k + 1)) (fun x y h => ?_) fun k => ?_
  · have hpow := Nat.pow_right_injective (by norm_num : 2 ≤ 3)
      (Nat.eq_of_mul_eq_mul_left (by norm_num) h)
    omega
  · obtain ⟨ha, hL⟩ := three_dvd_a_and_L (k + 1) (by omega)
    have hL0 : L (2 * 3 ^ (k + 1)) ≠ 0 := by
      rw [L, Ne, Finset.lcm_eq_zero_iff]
      simp
    exact lt_of_lt_of_le (by norm_num)
      (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero hL0))
        (Nat.dvd_gcd ha hL))

end Erdos291
