section assembly

open Finset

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

open Classical in
/-- The set of bad shifts for `c` in `[-T, T]`. -/
noncomputable def badSet (c : ℤ) (T : ℕ) : Finset ℤ :=
  (Finset.Icc (-(T : ℤ)) T).filter (fun t => ∃ u v : ℤ, c - t ^ 3 = u ^ 3 - v ^ 3)

/-- Density form of Theorem A of PROOF.md: for every non-cube `c` and every `k`,
`k * #(bad shifts in [-T, T]) ≤ T` for all large `T`. -/
def DensityZero : Prop :=
  ∀ c : ℤ, (¬ ∃ m : ℤ, m ^ 3 = c) → ∀ k : ℕ, ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
    k * (badSet c T).card ≤ T

/-- Corollary B of PROOF.md: density zero of the bad sets gives simultaneous avoidance. -/
theorem avoid_of_density (h : DensityZero) (C : Finset ℤ)
    (hC : ∀ c ∈ C, ¬ ∃ m : ℤ, m ^ 3 = c) :
    ∃ t : ℤ, ∀ c ∈ C, ¬ ∃ u v : ℤ, c - t ^ 3 = u ^ 3 - v ^ 3 := by
  classical
  by_cases hne : C.card = 0
  · refine ⟨0, fun c hc => ?_⟩
    rw [Finset.card_eq_zero] at hne
    simp [hne] at hc
  have hk : 0 < C.card := Nat.pos_of_ne_zero hne
  have hex : ∀ c : ℤ, ∃ T₀ : ℕ, c ∈ C → ∀ T : ℕ, T₀ ≤ T → C.card * (badSet c T).card ≤ T := by
    intro c
    by_cases hc : c ∈ C
    · obtain ⟨T₀, hT₀⟩ := h c (hC c hc) C.card
      exact ⟨T₀, fun _ => hT₀⟩
    · exact ⟨0, fun h' => absurd h' hc⟩
  choose T₀ hT₀ using hex
  set T := C.sup T₀ with hT
  by_contra hcon
  push_neg at hcon
  have hsub : Finset.Icc (-(T : ℤ)) T ⊆ C.biUnion (fun c => badSet c T) := by
    intro t ht
    obtain ⟨c, hc, hbad⟩ := hcon t
    exact Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_filter.mpr ⟨ht, hbad⟩⟩
  have hcard : (Finset.Icc (-(T : ℤ)) T).card = 2 * T + 1 := by
    rw [Int.card_Icc]
    have : (T : ℤ) + 1 - -(T : ℤ) = ((2 * T + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [this, Int.toNat_natCast]
  have h1 : 2 * T + 1 ≤ ∑ c ∈ C, (badSet c T).card := by
    rw [← hcard]
    exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have h2 : C.card * ∑ c ∈ C, (badSet c T).card ≤ C.card * T := by
    rw [Finset.mul_sum]
    calc ∑ c ∈ C, C.card * (badSet c T).card ≤ ∑ _c ∈ C, T :=
          Finset.sum_le_sum (fun c hc => hT₀ c hc T (Finset.le_sup hc))
      _ = C.card * T := by rw [Finset.sum_const, smul_eq_mul]
  have h3 : ∑ c ∈ C, (badSet c T).card ≤ T := Nat.le_of_mul_le_mul_left h2 hk
  omega


open Classical in
/-- Shifts `t ∈ [-T, T]` that are bad through a divisor `d > T / A`. -/
noncomputable def LargeBad (c : ℤ) (T A : ℕ) : Finset ℤ :=
  (Finset.Icc (-(T : ℤ)) T).filter (fun t => ∃ d s : ℤ, ((T / A : ℕ) : ℤ) < d ∧ d ∣ c - t ^ 3
    ∧ 4 * |c - t ^ 3| = d * (d ^ 2 + 3 * s ^ 2))

/-- The statement still to be proved: the large divisors contribute `o(T)` bad shifts. -/
def LargeRange (c : ℤ) : Prop :=
  ∀ k A : ℕ, 0 < A → ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T → k * (LargeBad c T A).card ≤ T

lemma badSet_subset (c : ℤ) (hc : ¬ ∃ m : ℤ, m ^ 3 = c) (T A : ℕ) :
    badSet c T ⊆ SmallBad c T (T / A) ∪ LargeBad c T A := by
  classical
  intro t ht
  unfold badSet at ht
  obtain ⟨hIcc, u, v, huv⟩ := mem_filter.mp ht
  have hN : c - t ^ 3 ≠ 0 := fun h0 => hc ⟨t, by linarith⟩
  obtain ⟨d, s, hd, hdvd, heq⟩ := bad_pair_of_diff_cubes (c - t ^ 3) u v huv hN
  by_cases hsmall : d ≤ ((T / A : ℕ) : ℤ)
  · refine mem_union_left _ ?_
    unfold SmallBad
    exact mem_filter.mpr ⟨hIcc, d, s, by omega, hsmall, hdvd, heq⟩
  · refine mem_union_right _ ?_
    unfold LargeBad
    exact mem_filter.mpr ⟨hIcc, d, s, by omega, hdvd, heq⟩

/-- Everything is reduced to the large divisors. -/
theorem densityZero_of_largeRange (h : ∀ c : ℤ, (¬ ∃ m : ℤ, m ^ 3 = c) → LargeRange c) :
    DensityZero := by
  intro c hc k
  obtain ⟨A, hA, hsmall⟩ := small_range c hc (2 * k)
  obtain ⟨T₀, hlarge⟩ := h c hc (2 * k) A hA
  refine ⟨T₀, fun T hT => ?_⟩
  have h1 := hsmall T
  have h2 := hlarge T hT
  have h3 : (badSet c T).card ≤ (SmallBad c T (T / A)).card + (LargeBad c T A).card :=
    (card_le_card (badSet_subset c hc T A)).trans (card_union_le _ _)
  have h4 : 2 * (k * (badSet c T).card) ≤ 2 * T := by
    calc 2 * (k * (badSet c T).card)
        ≤ 2 * (k * ((SmallBad c T (T / A)).card + (LargeBad c T A).card)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h3)
      _ = 2 * k * (SmallBad c T (T / A)).card + 2 * k * (LargeBad c T A).card := by ring
      _ ≤ T + T := Nat.add_le_add h1 h2
      _ = 2 * T := by ring
  exact Nat.le_of_mul_le_mul_left h4 (by norm_num)

end assembly
