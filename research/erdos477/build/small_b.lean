section smallrange2

open Finset

lemma Spairs_zero (c : ℤ) : Spairs c 0 = ∅ := by
  classical
  simp [Spairs]

/-- Filtering `Spairs c y` by `d ≤ y'` gives `Spairs c y'`. -/
lemma Spairs_filter (c : ℤ) (y y' : ℕ) (h : y' ≤ y) :
    (Spairs c y).filter (fun p => p.1 ≤ y') = Spairs c y' := by
  classical
  ext p
  unfold Spairs
  simp only [mem_filter, mem_product, mem_Icc, mem_range]
  constructor
  · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩, h6⟩
    exact ⟨⟨⟨h1, h6⟩, by omega⟩, h4, h5⟩
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩
    exact ⟨⟨⟨⟨h1, by omega⟩, by omega⟩, h4, h5⟩, h2⟩

/-- Small divisors: for every `k` there is `A` such that the shifts that are bad through a
divisor `d ≤ T / A` number at most `T / k`. -/
theorem small_range (c : ℤ) (hc : ¬ ∃ m : ℤ, m ^ 3 = c) (k : ℕ) :
    ∃ A : ℕ, 0 < A ∧ ∀ T : ℕ, k * (SmallBad c T (T / A)).card ≤ T := by
  classical
  have hc0 : c ≠ 0 := by
    intro h0
    exact hc ⟨0, by rw [h0]; ring⟩
  obtain ⟨n, Λ₀, hsb⟩ := small_bound_uncond c hc0
  obtain ⟨C, hC⟩ := MV c hc
  set Cn : ℕ := ⌈C⌉₊ with hCn
  have hcard : ∀ y : ℕ, (Spairs c y).card ≤ Cn * y := by
    intro y
    have h1 := hC y
    have h2 : C * (y : ℝ) ≤ (Cn : ℝ) * y :=
      mul_le_mul_of_nonneg_right (Nat.le_ceil C) (Nat.cast_nonneg y)
    have h3 : ((Spairs c y).card : ℝ) ≤ ((Cn * y : ℕ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast h3
  set q : ℕ := 2 * n + 1 with hq
  set K : ℕ := 36 * 2 ^ q * Cn with hK
  -- bound for one pair and one sign
  have hpair : ∀ (T y : ℕ) (p : ℕ × ℕ), p ∈ Spairs c y → ∀ Λ : ℕ, Λ₀ ≤ Λ → ∀ e : ℤ, e ^ 2 = 1 →
      Λ * (Bset c T p e).card ≤ 6 * XT T p + 6 * Λ ^ q := by
    intro T y p hp Λ hΛ e he
    obtain ⟨hd, _, _, hdiv⟩ := mem_Spairs c y p hp
    have hdiv' : (p.1 : ℤ) ∣ c - (p.2 : ℤ) ^ 3 := by
      have := dvd_neg.mpr hdiv
      rwa [neg_sub] at this
    have hκ : c - (p.2 : ℤ) ^ 3 = (p.1 : ℤ) * kap c p := by
      unfold kap
      rw [Int.mul_ediv_cancel' hdiv']
    exact hsb Λ hΛ (p.1 : ℤ) (p.2 : ℤ) (kap c p) e hκ he (aT T p) (XT T p) (Bset c T p e)
      (filter_subset _ _) (fun j hj => (mem_filter.mp hj).2)
  -- one dyadic layer
  have hstep : ∀ T i : ℕ, Λ₀ ≤ 2 ^ i →
      2 ^ i * ∑ p ∈ (Spairs c (T / 2 ^ (q * i))).filter
        (fun p => ¬ p.1 ≤ T / 2 ^ (q * (i + 1))), bT c T p ≤ K * T := by
    intro T i hi
    set W : ℕ := 2 ^ (q * (i + 1)) with hW
    have hWpos : 0 < W := by positivity
    have hWeq : W = 2 ^ q * 2 ^ (q * i) := by rw [hW, ← pow_add]; congr 1; ring
    have hpow : (2 ^ i) ^ q ≤ W := by
      rw [hW, ← pow_mul]
      exact Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    have hterm : ∀ p ∈ (Spairs c (T / 2 ^ (q * i))).filter
        (fun p => ¬ p.1 ≤ T / 2 ^ (q * (i + 1))), 2 ^ i * bT c T p ≤ 36 * W := by
      intro p hp
      obtain ⟨hpS, hpgt⟩ := mem_filter.mp hp
      rw [not_le] at hpgt
      obtain ⟨hd, _, _, _⟩ := mem_Spairs c _ p hpS
      have hlt : T / p.1 < W := by
        rw [Nat.div_lt_iff_lt_mul hd]
        calc T < W * (T / W + 1) := Nat.lt_mul_div_succ T hWpos
          _ ≤ W * p.1 := Nat.mul_le_mul_left _ hpgt
      have hX : XT T p ≤ 2 * W := by
        unfold XT; omega
      have h1 := hpair T _ p hpS (2 ^ i) hi 1 (by norm_num)
      have h2 := hpair T _ p hpS (2 ^ i) hi (-1) (by norm_num)
      unfold bT
      rw [Nat.mul_add]
      omega
    calc 2 ^ i * ∑ p ∈ (Spairs c (T / 2 ^ (q * i))).filter
          (fun p => ¬ p.1 ≤ T / 2 ^ (q * (i + 1))), bT c T p
        = ∑ p ∈ (Spairs c (T / 2 ^ (q * i))).filter
          (fun p => ¬ p.1 ≤ T / 2 ^ (q * (i + 1))), 2 ^ i * bT c T p := mul_sum _ _ _
      _ ≤ ∑ _p ∈ (Spairs c (T / 2 ^ (q * i))).filter
          (fun p => ¬ p.1 ≤ T / 2 ^ (q * (i + 1))), 36 * W := sum_le_sum hterm
      _ = ((Spairs c (T / 2 ^ (q * i))).filter
          (fun p => ¬ p.1 ≤ T / 2 ^ (q * (i + 1)))).card * (36 * W) := by
          rw [sum_const, smul_eq_mul]
      _ ≤ (Cn * (T / 2 ^ (q * i))) * (36 * W) :=
          Nat.mul_le_mul_right _ ((card_le_card (filter_subset _ _)).trans (hcard _))
      _ = 36 * 2 ^ q * Cn * ((T / 2 ^ (q * i)) * 2 ^ (q * i)) := by rw [hWeq]; ring
      _ ≤ 36 * 2 ^ q * Cn * T := Nat.mul_le_mul_left _ (Nat.div_mul_le_self T _)
  -- summing the layers
  have hsum : ∀ (T m i : ℕ), T ≤ i + m → Λ₀ ≤ 2 ^ i →
      2 ^ i * ∑ p ∈ Spairs c (T / 2 ^ (q * i)), bT c T p ≤ 2 * K * T := by
    intro T m
    induction m with
    | zero =>
      intro i hi _
      have h1 : T < 2 ^ (q * i) := by
        calc T ≤ i := by omega
          _ < 2 ^ i := Nat.lt_two_pow_self
          _ ≤ 2 ^ (q * i) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
      rw [Nat.div_eq_of_lt h1, Spairs_zero, sum_empty]
      simp
    | succ m ih =>
      intro i hi hΛ
      have hΛ' : Λ₀ ≤ 2 ^ (i + 1) := hΛ.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      have h1 := ih (i + 1) (by omega) hΛ'
      have h2 := hstep T i hΛ
      have hle : T / 2 ^ (q * (i + 1)) ≤ T / 2 ^ (q * i) :=
        Nat.div_le_div_left (Nat.pow_le_pow_right (by norm_num) (by nlinarith)) (by positivity)
      have hsplit : ∑ p ∈ Spairs c (T / 2 ^ (q * i)), bT c T p
          = ∑ p ∈ Spairs c (T / 2 ^ (q * (i + 1))), bT c T p
            + ∑ p ∈ (Spairs c (T / 2 ^ (q * i))).filter
              (fun p => ¬ p.1 ≤ T / 2 ^ (q * (i + 1))), bT c T p := by
        rw [← Spairs_filter c _ _ hle]
        exact (sum_filter_add_sum_filter_not _ _ _).symm
      rw [hsplit, Nat.mul_add]
      have h3 : 2 ^ (i + 1) * ∑ p ∈ Spairs c (T / 2 ^ (q * (i + 1))), bT c T p
          = 2 * (2 ^ i * ∑ p ∈ Spairs c (T / 2 ^ (q * (i + 1))), bT c T p) := by
        rw [pow_succ]; ring
      rw [h3] at h1
      have h4 : 2 ^ i * ∑ p ∈ Spairs c (T / 2 ^ (q * (i + 1))), bT c T p ≤ K * T := by
        have h5 : 2 * (2 ^ i * ∑ p ∈ Spairs c (T / 2 ^ (q * (i + 1))), bT c T p) ≤ 2 * (K * T) := by
          calc 2 * (2 ^ i * ∑ p ∈ Spairs c (T / 2 ^ (q * (i + 1))), bT c T p) ≤ 2 * K * T := h1
            _ = 2 * (K * T) := by ring
        exact Nat.le_of_mul_le_mul_left h5 (by norm_num)
      calc 2 ^ i * ∑ p ∈ Spairs c (T / 2 ^ (q * (i + 1))), bT c T p
            + 2 ^ i * ∑ p ∈ (Spairs c (T / 2 ^ (q * i))).filter
              (fun p => ¬ p.1 ≤ T / 2 ^ (q * (i + 1))), bT c T p
          ≤ K * T + K * T := Nat.add_le_add h4 h2
        _ = 2 * K * T := by ring
  -- conclusion
  set i₀ : ℕ := max Λ₀ (2 * K * k) with hi₀
  have h2i : i₀ < 2 ^ i₀ := Nat.lt_two_pow_self
  have hΛi : Λ₀ ≤ 2 ^ i₀ := (le_max_left _ _).trans h2i.le
  have hKi : 2 * K * k ≤ 2 ^ i₀ := (le_max_right _ _).trans h2i.le
  refine ⟨2 ^ (q * i₀), by positivity, ?_⟩
  intro T
  have h1 := smallBad_card_le c T (T / 2 ^ (q * i₀))
  have h2 := hsum T T i₀ (by omega) hΛi
  have h3 : 2 ^ i₀ * (k * (SmallBad c T (T / 2 ^ (q * i₀))).card) ≤ 2 ^ i₀ * T := by
    calc 2 ^ i₀ * (k * (SmallBad c T (T / 2 ^ (q * i₀))).card)
        ≤ 2 ^ i₀ * (k * ∑ p ∈ Spairs c (T / 2 ^ (q * i₀)), bT c T p) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h1)
      _ = k * (2 ^ i₀ * ∑ p ∈ Spairs c (T / 2 ^ (q * i₀)), bT c T p) := by ring
      _ ≤ k * (2 * K * T) := Nat.mul_le_mul_left _ h2
      _ = (2 * K * k) * T := by ring
      _ ≤ 2 ^ i₀ * T := Nat.mul_le_mul_right _ hKi
  exact Nat.le_of_mul_le_mul_left h3 (by positivity)

end smallrange2
