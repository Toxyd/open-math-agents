
section largeBad

open Classical in
/-- Number of bad pairs `(d, r)` with `d ≤ Y`, for given `m` and `e`. -/
noncomputable def Nbad (c m e : ℤ) (Y : ℕ) : ℕ :=
  ∑ d ∈ Finset.Icc 1 Y, ((rootsMod c d).filter (badRoot c m e d)).card

lemma largeBad_data (c : ℤ) (hc : ¬ ∃ m : ℤ, m ^ 3 = c) (T A : ℕ) (hA : 0 < A)
    (hT : c.natAbs ≤ T ^ 3) (t : ℤ) (ht : t ∈ LargeBad c T A) :
    ∃ (m e : ℤ) (d r : ℕ), m ∈ Finset.Icc (-(A : ℤ)) A ∧ e ∈ ({1, -1} : Finset ℤ)
      ∧ d ∈ Finset.Icc 1 (2 * T) ∧ r ∈ rootsMod c d ∧ badRoot c m e d r
      ∧ t = (r : ℤ) + (d : ℤ) * m := by
  classical
  unfold LargeBad at ht
  obtain ⟨htI, d, s, hDd, hdvd, heq⟩ := Finset.mem_filter.mp ht
  obtain ⟨ht1, ht2⟩ := Finset.mem_Icc.mp htI
  have hN : c - t ^ 3 ≠ 0 := fun h0 => hc ⟨t, by linarith⟩
  have hD0 : (0 : ℤ) ≤ ((T / A : ℕ) : ℤ) := Int.natCast_nonneg _
  have hdpos : 0 < d := by linarith
  -- the sign
  obtain ⟨e, he1, he2⟩ : ∃ e : ℤ, e ∈ ({1, -1} : Finset ℤ) ∧ e * (c - t ^ 3) = |c - t ^ 3| := by
    rcases lt_or_gt_of_ne hN with h | h
    · exact ⟨-1, by simp, by rw [abs_of_neg h]; ring⟩
    · exact ⟨1, by simp, by rw [abs_of_pos h]; ring⟩
  -- naturals
  obtain ⟨d', hd'⟩ : ∃ d' : ℕ, (d' : ℤ) = d := ⟨d.toNat, Int.toNat_of_nonneg hdpos.le⟩
  have hr0 : 0 ≤ t % d := Int.emod_nonneg _ hdpos.ne'
  have hrlt : t % d < d := Int.emod_lt_of_pos _ hdpos
  obtain ⟨r', hr'⟩ : ∃ r' : ℕ, (r' : ℤ) = t % d := ⟨(t % d).toNat, Int.toNat_of_nonneg hr0⟩
  have ht_eq : t = (r' : ℤ) + (d' : ℤ) * (t / d) := by
    rw [hr', hd', Int.emod_def]
    ring
  have hd'pos : 0 < d' := by
    have : (0 : ℤ) < (d' : ℤ) := by rw [hd']; exact hdpos
    exact_mod_cast this
  have hr'lt : r' < d' := by
    have : (r' : ℤ) < (d' : ℤ) := by rw [hr', hd']; exact hrlt
    exact_mod_cast this
  -- size of d
  have habs_t : |t| ≤ (T : ℤ) := abs_le.mpr ⟨ht1, ht2⟩
  have hcabs : |c| ≤ ((T ^ 3 : ℕ) : ℤ) := by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast hT
  have hNabs : |c - t ^ 3| ≤ 2 * (T : ℤ) ^ 3 := by
    have h1 : |c - t ^ 3| ≤ |c| + |t ^ 3| := abs_sub _ _
    have h2 : |t ^ 3| ≤ (T : ℤ) ^ 3 := by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg t) habs_t 3
    push_cast at hcabs
    linarith
  have hd3 : d ^ 3 ≤ (2 * (T : ℤ)) ^ 3 := by
    have h1 : d ^ 3 ≤ d * (d ^ 2 + 3 * s ^ 2) := by nlinarith [sq_nonneg s, hdpos]
    have h2 : (2 * (T : ℤ)) ^ 3 = 4 * (2 * (T : ℤ) ^ 3) := by ring
    rw [h2]
    linarith
  have hd2T : d ≤ 2 * (T : ℤ) := by
    by_contra hcon
    push Not at hcon
    have h1 : (2 * (T : ℤ)) ^ 3 < d ^ 3 :=
      pow_lt_pow_left₀ hcon (by positivity) (by norm_num)
    linarith
  have hd'2T : d' ≤ 2 * T := by
    have : (d' : ℤ) ≤ 2 * (T : ℤ) := by rw [hd']; exact hd2T
    exact_mod_cast this
  -- size of m
  have hTA : (T : ℤ) < d * A := by
    have h1 : T < A * (T / A) + A := by
      have h2 := Nat.div_add_mod T A
      have h3 := Nat.mod_lt T hA
      omega
    have h4 : (T : ℤ) < (A : ℤ) * ((T / A : ℕ) : ℤ) + A := by exact_mod_cast h1
    have h5 : ((T / A : ℕ) : ℤ) + 1 ≤ d := by linarith
    have hA' : (0 : ℤ) < A := by exact_mod_cast hA
    nlinarith
  have hm1 : -(A : ℤ) ≤ t / d := by
    apply Int.le_ediv_of_mul_le hdpos
    nlinarith
  have hm2 : t / d ≤ (A : ℤ) := by
    have h1 : t / d < (A : ℤ) := by
      apply Int.ediv_lt_of_lt_mul hdpos
      nlinarith
    exact h1.le
  refine ⟨t / d, e, d', r', Finset.mem_Icc.mpr ⟨hm1, hm2⟩, he1,
    Finset.mem_Icc.mpr ⟨hd'pos, hd'2T⟩, ?_, ?_, ht_eq⟩
  · rw [mem_rootsMod]
    refine ⟨hr'lt, ?_⟩
    rw [hd']
    have h1 : d ∣ t ^ 3 - c := by
      have := dvd_neg.mpr hdvd
      have e1 : -(c - t ^ 3) = t ^ 3 - c := by ring
      rwa [e1] at this
    have h2 : d ∣ t - (r' : ℤ) := by
      rw [hr', Int.emod_def]
      exact ⟨t / d, by ring⟩
    exact (dvd_cube_sub_congr d t r' c h2).mp h1
  · refine ⟨s, ?_⟩
    rw [← ht_eq, hd']
    have e1 : 4 * e * (c - t ^ 3) = 4 * (e * (c - t ^ 3)) := by ring
    rw [e1, he2]
    exact heq

open Classical in
/-- The bad shifts with a large divisor inject into the bad pairs. -/
lemma largeBad_card_le (c : ℤ) (hc : ¬ ∃ m : ℤ, m ^ 3 = c) (T A : ℕ) (hA : 0 < A)
    (hT : c.natAbs ≤ T ^ 3) :
    (LargeBad c T A).card
      ≤ ∑ m ∈ Finset.Icc (-(A : ℤ)) A, ∑ e ∈ ({1, -1} : Finset ℤ), Nbad c m e (2 * T) := by
  have hdata := largeBad_data c hc T A hA hT
  choose! fm fe fd fr hf using hdata
  have hcard : ((Finset.Icc (-(A : ℤ)) A).sigma (fun m => ({1, -1} : Finset ℤ).sigma
      (fun e => (Finset.Icc 1 (2 * T)).sigma
        (fun d => (rootsMod c d).filter (badRoot c m e d))))).card
      = ∑ m ∈ Finset.Icc (-(A : ℤ)) A, ∑ e ∈ ({1, -1} : Finset ℤ), Nbad c m e (2 * T) := by
    simp only [Finset.card_sigma, Nbad]
  rw [← hcard]
  apply Finset.card_le_card_of_injOn
    (fun t => (⟨fm t, ⟨fe t, ⟨fd t, fr t⟩⟩⟩ : Σ _ : ℤ, Σ _ : ℤ, Σ _ : ℕ, ℕ))
  · intro t ht
    have h := hf t (Finset.mem_coe.mp ht)
    rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_sigma, Finset.mem_sigma, Finset.mem_filter]
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
  · intro t ht t' ht' h
    have h1 := (hf t (Finset.mem_coe.mp ht)).2.2.2.2.2
    have h2 := (hf t' (Finset.mem_coe.mp ht')).2.2.2.2.2
    simp only [Sigma.mk.injEq, heq_eq_eq] at h
    obtain ⟨hm, _, hd, hr⟩ := h
    rw [h1, h2, hm, hd, hr]

end largeBad
