import FormalConjectures.ErdosProblems.«477»
import Mathlib

set_option linter.style.moduleDocstring false

namespace OMA477

/-- Cubing is injective modulo a prime `p ≡ 2 (mod 3)`. -/
lemma cube_inj_zmod (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 2) (a b : ZMod p)
    (h : a ^ 3 = b ^ 3) : a = b := by
  have key : ∀ x : ZMod p, x ^ (3 * (2 * (p / 3) + 1)) = x := by
    intro x
    have h1 : 3 * (2 * (p / 3) + 1) = p + (p - 1) := by
      have := hp.out.two_le
      omega
    rw [h1, pow_add, ZMod.pow_card]
    have h2 : x * x ^ (p - 1) = x ^ p := by
      rw [← pow_succ', Nat.sub_add_cancel hp.out.one_le]
    rw [h2, ZMod.pow_card]
  rw [← key a, ← key b, pow_mul, pow_mul, h]

lemma prime_dvd_sub_of_dvd_cube_sub (p : ℕ) (hp : p.Prime) (hp3 : p % 3 = 2) (u v : ℤ)
    (h : (p : ℤ) ∣ u ^ 3 - v ^ 3) : (p : ℤ) ∣ u - v := by
  have : Fact p.Prime := ⟨hp⟩
  have h1 : ((u ^ 3 - v ^ 3 : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h
  have h2 : ((u : ZMod p)) ^ 3 = (v : ZMod p) ^ 3 := by
    push_cast at h1
    exact sub_eq_zero.mp h1
  have h3 := cube_inj_zmod p hp3 _ _ h2
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
  push_cast
  exact sub_eq_zero.mpr h3

/-- Key lemma (prime case): a nonzero multiple `N` of a prime `p ≡ 2 (mod 3)` with
`4 |N| < p ^ 3` is not a difference of two cubes. -/
lemma not_diff_cubes_of_prime_dvd (p : ℕ) (hp : p.Prime) (hp3 : p % 3 = 2) (N : ℤ)
    (hpN : (p : ℤ) ∣ N) (hN : N ≠ 0) (hbig : 4 * |N| < (p : ℤ) ^ 3) :
    ¬ ∃ u v : ℤ, N = u ^ 3 - v ^ 3 := by
  rintro ⟨u, v, rfl⟩
  have hd := prime_dvd_sub_of_dvd_cube_sub p hp hp3 u v hpN
  have huv : u - v ≠ 0 := by
    intro h0
    apply hN
    have : u = v := by linarith
    rw [this]; ring
  have hle : (p : ℤ) ≤ |u - v| := by
    have := Int.le_of_dvd (abs_pos.mpr huv) ((dvd_abs _ _).mpr hd)
    exact this
  have hp0 : (0 : ℤ) ≤ p := Int.natCast_nonneg p
  have hcube : (p : ℤ) ^ 3 ≤ |u - v| ^ 3 := pow_le_pow_left₀ hp0 hle 3
  have hfac : 4 * (u ^ 3 - v ^ 3) = (u - v) * ((u - v) ^ 2 + 3 * (u + v) ^ 2) := by ring
  have habs : 4 * |u ^ 3 - v ^ 3| = |u - v| * ((u - v) ^ 2 + 3 * (u + v) ^ 2) := by
    have h4 : (4 : ℤ) * |u ^ 3 - v ^ 3| = |4 * (u ^ 3 - v ^ 3)| := by
      rw [abs_mul]; norm_num
    rw [h4, hfac, abs_mul]
    congr 1
    exact abs_of_nonneg (by positivity)
  have hge : |u - v| ^ 3 ≤ |u - v| * ((u - v) ^ 2 + 3 * (u + v) ^ 2) := by
    have hsq : |u - v| ^ 2 = (u - v) ^ 2 := sq_abs _
    have : |u - v| ^ 3 = |u - v| * (u - v) ^ 2 := by rw [← hsq]; ring
    rw [this]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    nlinarith [sq_nonneg (u + v)]
  linarith

/-- Avoidance for a single non-cube `c`. -/
lemma avoid_one (c : ℤ) (hc : ¬ ∃ m : ℤ, m ^ 3 = c) :
    ∃ t : ℤ, ¬ ∃ u v : ℤ, c - t ^ 3 = u ^ 3 - v ^ 3 := by
  obtain ⟨p, hpgt, hp, hpmod⟩ :=
    Nat.forall_exists_prime_gt_and_eq_mod (q := 3) (a := 2) (by decide) (8 * c.natAbs + 8)
  have : Fact p.Prime := ⟨hp⟩
  have hp3 : p % 3 = 2 := by
    have := (ZMod.natCast_eq_iff 3 p 2).mp hpmod
    obtain ⟨k, hk⟩ := this
    simp [ZMod.val] at hk
    omega
  have hinj : Function.Injective (fun x : ZMod p => x ^ 3) := fun a b h => cube_inj_zmod p hp3 a b h
  have hsurj : Function.Surjective (fun x : ZMod p => x ^ 3) := Finite.surjective_of_injective hinj
  obtain ⟨x, hx⟩ := hsurj (c : ZMod p)
  refine ⟨x.valMinAbs, ?_⟩
  set t := x.valMinAbs with ht
  have htx : ((t : ℤ) : ZMod p) = x := ZMod.coe_valMinAbs x
  have hdvd : (p : ℤ) ∣ c - t ^ 3 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    push_cast
    rw [htx]
    simp only at hx
    rw [hx]; ring
  have hne : c - t ^ 3 ≠ 0 := by
    intro h0
    exact hc ⟨t, by linarith⟩
  have htle : 2 * |t| ≤ (p : ℤ) := by
    have h1 := ZMod.natAbs_valMinAbs_le x
    have h2 : (t.natAbs : ℤ) = |t| := Int.natCast_natAbs t
    have h3 : 2 * t.natAbs ≤ p := by
      have := Nat.mul_div_le p 2
      omega
    rw [← h2]
    exact_mod_cast h3
  apply not_diff_cubes_of_prime_dvd p hp hp3 _ hdvd hne
  have hpc : 8 * |c| + 8 < (p : ℤ) := by
    have h2 : (c.natAbs : ℤ) = |c| := Int.natCast_natAbs c
    rw [← h2]
    exact_mod_cast hpgt
  have habs : |c - t ^ 3| ≤ |c| + |t| ^ 3 := by
    calc |c - t ^ 3| ≤ |c| + |t ^ 3| := abs_sub _ _
      _ = |c| + |t| ^ 3 := by rw [abs_pow]
  have ht0 : 0 ≤ |t| := abs_nonneg t
  have hc0 : 0 ≤ |c| := abs_nonneg c
  have h8 : 8 * |t| ^ 3 ≤ (p : ℤ) ^ 3 := by
    have : (2 * |t|) ^ 3 ≤ (p : ℤ) ^ 3 := pow_le_pow_left₀ (by positivity) htle 3
    nlinarith
  have hp1 : (1 : ℤ) ≤ p := by linarith
  have hpp : (p : ℤ) ≤ (p : ℤ) ^ 3 := by nlinarith [mul_pos (show (0:ℤ) < p by linarith) (show (0:ℤ) < p by linarith)]
  nlinarith

#print axioms avoid_one

end OMA477
