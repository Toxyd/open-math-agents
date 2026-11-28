import Mathlib


namespace OMA477

/-- Section 1 of PROOF.md: a representation `N = u^3 - v^3` of a nonzero `N` gives a divisor
`d ≥ 1` of `N` and an integer `s` with `4|N| = d (d^2 + 3 s^2)`. -/
lemma bad_pair_of_diff_cubes (N u v : ℤ) (h : N = u ^ 3 - v ^ 3) (hN : N ≠ 0) :
    ∃ d s : ℤ, 0 < d ∧ d ∣ N ∧ 4 * |N| = d * (d ^ 2 + 3 * s ^ 2) := by
  have huv : u - v ≠ 0 := by
    intro h0
    apply hN
    rw [h, show u = v by linarith]; ring
  refine ⟨|u - v|, u + v, abs_pos.mpr huv, ?_, ?_⟩
  · rw [abs_dvd, h]
    exact ⟨u ^ 2 + u * v + v ^ 2, by ring⟩
  · rw [sq_abs, h, show (4 : ℤ) * |u ^ 3 - v ^ 3| = |4 * (u ^ 3 - v ^ 3)| by rw [abs_mul]; norm_num,
      show 4 * (u ^ 3 - v ^ 3) = (u - v) * ((u - v) ^ 2 + 3 * (u + v) ^ 2) by ring, abs_mul]
    congr 1
    exact abs_of_nonneg (by positivity)

/-- The size constraint `d^3 ≤ 4|N|`. -/
lemma bad_pair_size (N d s : ℤ) (hd : 0 < d) (h : 4 * |N| = d * (d ^ 2 + 3 * s ^ 2)) :
    d ^ 3 ≤ 4 * |N| := by
  rw [h]
  nlinarith [mul_nonneg hd.le (sq_nonneg s)]

/-- Lemma 1 of PROOF.md: for a prime `l ≡ 2 (mod 3)`, `l ≥ 5`, the map
`a ↦ 3 (4 e (c - a^3) / b - b^2)` is a bijection of `ZMod l`. -/
lemma phi_bijective (l : ℕ) [hl : Fact l.Prime] (hl3 : l % 3 = 2) (hl5 : 5 ≤ l)
    (c e b : ZMod l) (he : e ≠ 0) (hb : b ≠ 0) :
    Function.Bijective (fun a : ZMod l => 3 * (4 * e * (c - a ^ 3) * b⁻¹ - b ^ 2)) := by
  have key : ∀ x : ZMod l, x ^ (3 * (2 * (l / 3) + 1)) = x := by
    intro x
    have h1 : 3 * (2 * (l / 3) + 1) = l + (l - 1) := by have := hl.out.two_le; omega
    have h2 : x * x ^ (l - 1) = x ^ l := by rw [← pow_succ', Nat.sub_add_cancel hl.out.one_le]
    rw [h1, pow_add, ZMod.pow_card, h2, ZMod.pow_card]
  have h2 : (2 : ZMod l) ≠ 0 := by
    intro h
    have : (l : ℕ) ∣ 2 := (ZMod.natCast_eq_zero_iff 2 l).mp (by exact_mod_cast h)
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have h3 : (3 : ZMod l) ≠ 0 := by
    intro h
    have : (l : ℕ) ∣ 3 := (ZMod.natCast_eq_zero_iff 3 l).mp (by exact_mod_cast h)
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have h4 : (4 : ZMod l) ≠ 0 := by
    have : (4 : ZMod l) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  apply Finite.injective_iff_bijective.mp
  intro a a' h
  simp only at h
  have hcube : a ^ 3 = a' ^ 3 := by
    have h5 := mul_left_cancel₀ h3 h
    have h6 : 4 * e * (c - a ^ 3) * b⁻¹ = 4 * e * (c - a' ^ 3) * b⁻¹ := by linear_combination h5
    have h7 := mul_right_cancel₀ (inv_ne_zero hb) h6
    have h8 := mul_left_cancel₀ (mul_ne_zero h4 he) h7
    linear_combination -h8
  rw [← key a, ← key a', pow_mul, pow_mul, hcube]

#print axioms bad_pair_of_diff_cubes
#print axioms phi_bijective

end OMA477
