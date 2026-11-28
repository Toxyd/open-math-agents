
section reduction

/-- Bad roots for the modulus `d`: `4 e (c - t^3) = d (d^2 + 3 s^2)` with `t = r + d m`. -/
def badRoot (c m e : ℤ) (d r : ℕ) : Prop :=
  ∃ s : ℤ, 4 * e * (c - ((r : ℤ) + d * m) ^ 3) = d * ((d : ℤ) ^ 2 + 3 * s ^ 2)

lemma adm_of_bad (c m e : ℤ) (L d r : ℕ) (hd : 0 < d) (hcop : Nat.Coprime L d) (hr : r < d)
    (ℓ : ℕ) (hℓ : ℓ ∣ L) (hbad : badRoot c m e d r) : adm c m e ℓ d (jidx L d r) := by
  obtain ⟨s, hs⟩ := hbad
  have hmul := uL_mul L d r hd hcop hr
  refine ⟨3 * d * s, ?_⟩
  have ht : (ℓ : ℤ) ∣ ((r : ℤ) + d * m) - (d : ℤ) * (m - (jidx L d r : ℤ)) := by
    have e1 : ((r : ℤ) + d * m) - (d : ℤ) * (m - (jidx L d r : ℤ))
        = ((uL L d r * L : ℕ) : ℤ) := by
      rw [hmul]
      push_cast
      ring
    rw [e1]
    push_cast
    exact dvd_mul_of_dvd_right (by exact_mod_cast hℓ) _
  obtain ⟨u, hu⟩ := ht
  unfold Wf
  refine ⟨12 * e * d * u * (((r : ℤ) + d * m) ^ 2
    + ((r : ℤ) + d * m) * ((d : ℤ) * (m - (jidx L d r : ℤ)))
    + ((d : ℤ) * (m - (jidx L d r : ℤ))) ^ 2), ?_⟩
  linear_combination (3 * (d : ℤ)) * hs + (12 * e * d * (((r : ℤ) + d * m) ^ 2
    + ((r : ℤ) + d * m) * ((d : ℤ) * (m - (jidx L d r : ℤ)))
    + ((d : ℤ) * (m - (jidx L d r : ℤ))) ^ 2)) * hu

/-- Arbitrarily many large primes `≡ 2 (mod 3)`. -/
lemma exists_primes_two (B : ℕ) : ∀ n : ℕ, ∃ S : Finset ℕ, S.card = n
    ∧ ∀ ℓ ∈ S, ℓ.Prime ∧ ℓ % 3 = 2 ∧ B < ℓ := by
  intro n
  induction n with
  | zero => exact ⟨∅, rfl, by simp⟩
  | succ n ih =>
    obtain ⟨S, hS1, hS2⟩ := ih
    obtain ⟨p, hp1, hp2, hp3⟩ := Nat.forall_exists_prime_gt_and_modEq (max B (∑ ℓ ∈ S, ℓ))
      (q := 3) (a := 2) (by norm_num) (by norm_num)
    have hpS : p ∉ S := by
      intro h
      have h1 : p ≤ ∑ ℓ ∈ S, ℓ := Finset.single_le_sum (fun i _ => Nat.zero_le i) h
      have h2 : ∑ ℓ ∈ S, ℓ ≤ max B (∑ ℓ ∈ S, ℓ) := le_max_right _ _
      omega
    refine ⟨insert p S, by rw [Finset.card_insert_of_notMem hpS, hS1], ?_⟩
    intro ℓ hℓ
    rcases Finset.mem_insert.mp hℓ with rfl | h
    · refine ⟨hp2, ?_, lt_of_le_of_lt (le_max_left _ _) hp1⟩
      have h4 : ℓ % 3 = 2 % 3 := hp3
      omega
    · exact hS2 ℓ h

open Classical in
/-- Bad roots are counted by the admissible arcs. -/
lemma bad_card_le (c m e : ℤ) (he : e ^ 2 = 1) (S : Finset ℕ)
    (hS : ∀ ℓ ∈ S, ℓ.Prime ∧ ℓ % 3 = 2 ∧ 5 ≤ ℓ) (d : ℕ) (hd : 0 < d)
    (hcop : Nat.Coprime (∏ ℓ ∈ S, ℓ) d) (N : ℕ) (hN : 0 < N) (hNL : 3 * N ≤ ∏ ℓ ∈ S, ℓ) :
    (((rootsMod c d).filter (badRoot c m e d)).card : ℝ)
      ≤ (∏ ℓ ∈ S, (((ℓ : ℝ) + 1) / 2)) * (4 / (N : ℝ) ^ 2 * ∑ k ∈ Finset.range N,
          ∑ k' ∈ Finset.range N, ‖Sx c (((k : ℤ) - (k' : ℤ)) * Linv (∏ ℓ ∈ S, ℓ) d) d‖) := by
  obtain ⟨L, hL⟩ : ∃ L : ℕ, L = ∏ ℓ ∈ S, ℓ := ⟨_, rfl⟩
  rw [← hL] at hcop hNL ⊢
  have hLpos : 0 < L := by omega
  have hSd : ∀ ℓ ∈ S, ℓ.Prime ∧ ℓ % 3 = 2 ∧ 5 ≤ ℓ ∧ ¬ ℓ ∣ d := by
    intro ℓ hℓ
    obtain ⟨h1, h2, h3⟩ := hS ℓ hℓ
    refine ⟨h1, h2, h3, ?_⟩
    intro h
    have hℓL : ℓ ∣ L := by rw [hL]; exact Finset.dvd_prod_of_mem _ hℓ
    have := Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left hℓL hcop) h
    have := h1.one_lt
    omega
  obtain ⟨J, hJ⟩ : ∃ J : Finset ℕ,
      J = (Finset.range L).filter (fun j => ∀ ℓ ∈ S, adm c m e ℓ d j) := ⟨_, rfl⟩
  have hJcard : (J.card : ℝ) ≤ ∏ ℓ ∈ S, (((ℓ : ℝ) + 1) / 2) := by
    rw [hJ, hL]
    exact jclass_card_le c m e he d S hSd
  have hsub : (rootsMod c d).filter (badRoot c m e d)
      ⊆ J.biUnion (fun j => (rootsMod c d).filter (fun r => jidx L d r = j)) := by
    intro r hr
    obtain ⟨hr1, hr2⟩ := Finset.mem_filter.mp hr
    have hrd := ((mem_rootsMod c d r).mp hr1).1
    rw [Finset.mem_biUnion]
    refine ⟨jidx L d r, ?_, Finset.mem_filter.mpr ⟨hr1, rfl⟩⟩
    rw [hJ, Finset.mem_filter, Finset.mem_range]
    refine ⟨jidx_lt L d r hd hLpos, ?_⟩
    intro ℓ hℓ
    have hℓL : ℓ ∣ L := by rw [hL]; exact Finset.dvd_prod_of_mem _ hℓ
    exact adm_of_bad c m e L d r hd hcop hrd ℓ hℓL hr2
  have h1 : (((rootsMod c d).filter (badRoot c m e d)).card : ℝ)
      ≤ ∑ j ∈ J, (((rootsMod c d).filter (fun r => jidx L d r = j)).card : ℝ) := by
    have h2 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    exact_mod_cast h2
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = 4 / (N : ℝ) ^ 2 * ∑ k ∈ Finset.range N,
      ∑ k' ∈ Finset.range N, ‖Sx c (((k : ℤ) - (k' : ℤ)) * Linv L d) d‖ := ⟨_, rfl⟩
  rw [← hZ]
  have hZ0 : 0 ≤ Z := by
    rw [hZ]
    exact mul_nonneg (by positivity)
      (Finset.sum_nonneg (fun k _ => Finset.sum_nonneg (fun k' _ => norm_nonneg _)))
  have h3 : ∑ j ∈ J, (((rootsMod c d).filter (fun r => jidx L d r = j)).card : ℝ)
      ≤ ∑ _j ∈ J, Z := by
    apply Finset.sum_le_sum
    intro j _
    rw [hZ]
    exact arc_count_le c L d hd hcop N hN hNL j
  rw [Finset.sum_const, nsmul_eq_mul] at h3
  exact h1.trans (h3.trans (mul_le_mul_of_nonneg_right hJcard hZ0))

end reduction
