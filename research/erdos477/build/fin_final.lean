
section finalAssembly

open Classical in
/-- Simultaneous avoidance for every finite set of non-cubes. -/
theorem avoidFinite_proved : AvoidFinite := by
  intro C hC
  by_cases hne : C.card = 0
  · refine ⟨0, fun c hc => ?_⟩
    rw [Finset.card_eq_zero] at hne
    simp [hne] at hc
  have hkpos : 0 < C.card := Nat.pos_of_ne_zero hne
  have hsm : ∀ c : ℤ, ∃ A : ℕ, 0 < A ∧ (c ∈ C → ∀ T : ℕ,
      4 * C.card * (SmallBad c T (T / A)).card ≤ T) := by
    intro c
    by_cases hc : c ∈ C
    · obtain ⟨A, hA, h⟩ := small_range c (hC c hc) (4 * C.card)
      exact ⟨A, hA, fun _ => h⟩
    · exact ⟨1, one_pos, fun h => absurd h hc⟩
  choose Af hAf hsmall using hsm
  obtain ⟨T, hT, hlarge⟩ := exists_good_T C hC Af (fun c _ => hAf c) 2 (by norm_num)
    (fun c hc => MV c (hC c hc)) (fun c hc => split_not_summable c (hC c hc))
  by_contra hcon
  push Not at hcon
  have hcover : Finset.Icc (-(T : ℤ)) T ⊆ C.biUnion (fun c => badSet c T) := by
    intro t ht
    obtain ⟨c, hc, huv⟩ := hcon t
    rw [Finset.mem_biUnion]
    refine ⟨c, hc, ?_⟩
    unfold badSet
    exact Finset.mem_filter.mpr ⟨ht, huv⟩
  have h1 : (Finset.Icc (-(T : ℤ)) T).card ≤ ∑ c ∈ C, (badSet c T).card :=
    (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  have h2 : (Finset.Icc (-(T : ℤ)) T).card = 2 * T + 1 := by
    rw [Int.card_Icc]
    omega
  have h3 : ∀ c ∈ C, (badSet c T).card
      ≤ (SmallBad c T (T / Af c)).card + (LargeBad c T (Af c)).card := fun c hc =>
    (Finset.card_le_card (badSet_subset c (hC c hc) T (Af c))).trans (Finset.card_union_le _ _)
  have h4 : ∑ c ∈ C, (badSet c T).card
      ≤ ∑ c ∈ C, (SmallBad c T (T / Af c)).card + ∑ c ∈ C, (LargeBad c T (Af c)).card := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum h3
  have h5 : 4 * C.card * ∑ c ∈ C, (SmallBad c T (T / Af c)).card ≤ C.card * T := by
    rw [Finset.mul_sum]
    calc ∑ c ∈ C, 4 * C.card * (SmallBad c T (T / Af c)).card
        ≤ ∑ _c ∈ C, T := Finset.sum_le_sum (fun c hc => hsmall c hc T)
      _ = C.card * T := by rw [Finset.sum_const, smul_eq_mul]
  have h6 : 4 * ∑ c ∈ C, (SmallBad c T (T / Af c)).card ≤ T := by
    have h7 : C.card * (4 * ∑ c ∈ C, (SmallBad c T (T / Af c)).card) ≤ C.card * T := by
      rw [← mul_assoc, mul_comm C.card 4]
      exact h5
    exact Nat.le_of_mul_le_mul_left h7 hkpos
  omega

theorem disproof_final : ¬ (type_of% @Erdos477.erdos_477.variants.X_pow_three) :=
  disproof_of_avoid avoidFinite_proved

end finalAssembly
