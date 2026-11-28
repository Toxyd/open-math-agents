
section reductionMain

lemma multiples_sum_le (c : ℤ) (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓ3 : ℓ % 3 = 2)
    (hℓc : ¬ (ℓ : ℤ) ∣ 3 * c) (x : ℝ)
    (hs : Summable (fun d : ℕ => (nu c d : ℝ) * (d : ℝ) ^ (-x))) (Y : ℕ) :
    ∑ d ∈ Finset.Icc 1 Y, (if ℓ ∣ d then (nu c d : ℝ) * (d : ℝ) ^ (-x) else 0)
      ≤ (ℓ : ℝ) ^ (-x) * ∑' d : ℕ, (nu c d : ℝ) * (d : ℝ) ^ (-x) := by
  have hnn : ∀ d : ℕ, 0 ≤ (nu c d : ℝ) * (d : ℝ) ^ (-x) :=
    fun d => mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg d) _)
  have hsG : Summable (fun d : ℕ => if ℓ ∣ d then (nu c d : ℝ) * (d : ℝ) ^ (-x) else 0) := by
    refine Summable.of_nonneg_of_le (fun d => ?_) (fun d => ?_) hs
    · split_ifs
      · exact hnn d
      · exact le_rfl
    · split_ifs
      · exact le_rfl
      · exact hnn d
  have hinj : Function.Injective (fun m : ℕ => ℓ * m) :=
    fun a b hab => Nat.eq_of_mul_eq_mul_left hℓ.pos hab
  have hsupp : Function.support (fun d : ℕ => if ℓ ∣ d then (nu c d : ℝ) * (d : ℝ) ^ (-x) else 0)
      ⊆ Set.range (fun m : ℕ => ℓ * m) := by
    intro d hd
    rw [Function.mem_support] at hd
    by_cases hdvd : ℓ ∣ d
    · obtain ⟨m', rfl⟩ := hdvd
      exact ⟨m', rfl⟩
    · rw [if_neg hdvd] at hd
      exact absurd rfl hd
  have h1 : ∑ d ∈ Finset.Icc 1 Y, (if ℓ ∣ d then (nu c d : ℝ) * (d : ℝ) ^ (-x) else 0)
      ≤ ∑' d : ℕ, (if ℓ ∣ d then (nu c d : ℝ) * (d : ℝ) ^ (-x) else 0) :=
    hsG.sum_le_tsum _ (fun d _ => by
      split_ifs
      · exact hnn d
      · exact le_rfl)
  refine h1.trans (le_of_eq ?_)
  rw [← hinj.tsum_eq hsupp, ← tsum_mul_left]
  apply tsum_congr
  intro m
  show (if ℓ ∣ ℓ * m then (nu c (ℓ * m) : ℝ) * ((ℓ * m : ℕ) : ℝ) ^ (-x) else 0) = _
  rw [if_pos (dvd_mul_right ℓ m)]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [nu_zero]
  · rw [nu_two_mul c ℓ m hℓ hℓ3 hℓc hm]
    push_cast
    rw [Real.mul_rpow (Nat.cast_nonneg ℓ) (Nat.cast_nonneg m)]
    ring

open Classical in
/-- **Reduction.** The bad pairs `(d, r)` for fixed `m` and `e` have logarithmic density
zero among the pairs (modulus, cube root of `c`). -/
theorem bad_pairs_bound (c : ℤ) (hc0 : c ≠ 0) (C : ℝ)
    (hC : ∀ y : ℕ, ((Spairs c y).card : ℝ) ≤ C * y)
    (hsplit : ¬ Summable (fun p : ℕ => if Psplit c p then (1 : ℝ) / p else 0))
    (m e : ℤ) (he : e ^ 2 = 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ x : ℝ, 1 < x → x < 1 + η → ∀ Y : ℕ,
      ∑ d ∈ Finset.Icc 1 Y,
        (((rootsMod c d).filter (badRoot c m e d)).card : ℝ) * (d : ℝ) ^ (-x)
        ≤ ε / (x - 1) := by
  have hC1 : 1 ≤ C := by
    have h1 := hC 1
    rw [card_Spairs_eq] at h1
    simp [nu_one] at h1
    exact h1
  have hCpos : 0 < C := by linarith
  -- number of auxiliary primes
  obtain ⟨n₀, hn₀⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < ε / (144 * C) by positivity)
    (show (3 / 5 : ℝ) < 1 by norm_num)
  obtain ⟨n, hndef⟩ : ∃ n : ℕ, n = n₀ + 1 := ⟨_, rfl⟩
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hpow : (3 / 5 : ℝ) ^ n ≤ ε / (144 * C) := by
    rw [hndef, pow_succ]
    have h1 : (0 : ℝ) ≤ (3 / 5 : ℝ) ^ n₀ := by positivity
    nlinarith
  have hn48 : 48 * C * (3 / 5 : ℝ) ^ n ≤ ε / 3 := by
    have h1 := mul_le_mul_of_nonneg_left hpow (by positivity : (0 : ℝ) ≤ 48 * C)
    have e1 : 48 * C * (ε / (144 * C)) = ε / 3 := by
      field_simp
      ring
    linarith
  -- the auxiliary primes
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = max (max 5 (3 * c.natAbs)) ⌈6 * n * C / ε⌉₊ := ⟨_, rfl⟩
  obtain ⟨S, hScard, hSp⟩ := exists_primes_two B n
  have hS5 : ∀ ℓ ∈ S, ℓ.Prime ∧ ℓ % 3 = 2 ∧ 5 ≤ ℓ := by
    intro ℓ hℓ
    obtain ⟨h1, h2, h3⟩ := hSp ℓ hℓ
    have h4 : 5 ≤ B := by rw [hB]; exact (le_max_left _ _).trans (le_max_left _ _)
    exact ⟨h1, h2, by omega⟩
  have hS3c : ∀ ℓ ∈ S, ¬ (ℓ : ℤ) ∣ 3 * c := by
    intro ℓ hℓ h
    obtain ⟨_, _, h3⟩ := hSp ℓ hℓ
    have h4 : 3 * c.natAbs ≤ B := by rw [hB]; exact (le_max_right _ _).trans (le_max_left _ _)
    have h5 : ℓ ∣ (3 * c).natAbs := Int.natCast_dvd.mp h
    rw [Int.natAbs_mul] at h5
    have h6 : (3 : ℤ).natAbs = 3 := rfl
    rw [h6] at h5
    have hcpos : 0 < c.natAbs := Int.natAbs_pos.mpr hc0
    have := Nat.le_of_dvd (by omega) h5
    omega
  have hSbig : ∀ ℓ ∈ S, 6 * n * C / ε ≤ ℓ := by
    intro ℓ hℓ
    obtain ⟨_, _, h3⟩ := hSp ℓ hℓ
    have h4 : ⌈6 * n * C / ε⌉₊ ≤ B := by rw [hB]; exact le_max_right _ _
    have h5 : (⌈6 * n * C / ε⌉₊ : ℝ) ≤ ℓ := by exact_mod_cast (h4.trans h3.le)
    exact (Nat.le_ceil _).trans h5
  obtain ⟨L, hL⟩ : ∃ L : ℕ, L = ∏ ℓ ∈ S, ℓ := ⟨_, rfl⟩
  have hLpos : 0 < L := by
    rw [hL]
    exact Finset.prod_pos (fun ℓ hℓ => (hS5 ℓ hℓ).1.pos)
  have hL5 : 5 ≤ L := by
    have hne : S.Nonempty := by
      rw [← Finset.card_pos, hScard]
      omega
    obtain ⟨ℓ₀, hℓ₀⟩ := hne
    have h1 : ℓ₀ ∣ L := by rw [hL]; exact Finset.dvd_prod_of_mem _ hℓ₀
    have h2 := Nat.le_of_dvd hLpos h1
    have h3 := (hS5 ℓ₀ hℓ₀).2.2
    omega
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = L / 3 := ⟨_, rfl⟩
  have hN0 : 0 < N := by omega
  have h3N : 3 * N ≤ L := by omega
  have hL6N : L ≤ 6 * N := by omega
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN0
  have hLR : (0 : ℝ) < L := by exact_mod_cast hLpos
  have hL6NR : (L : ℝ) ≤ 6 * N := by exact_mod_cast hL6N
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : ℝ, Θ = ∏ ℓ ∈ S, (((ℓ : ℝ) + 1) / 2) := ⟨_, rfl⟩
  have hΘ0 : 0 ≤ Θ := by
    rw [hΘ]
    exact Finset.prod_nonneg (fun ℓ _ => by positivity)
  have hΘL : Θ ≤ (3 / 5 : ℝ) ^ n * L := by
    rw [hΘ, hL, ← hScard]
    push_cast
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod
    · intro ℓ _
      positivity
    · intro ℓ hℓ
      have h5 : (5 : ℝ) ≤ ℓ := by exact_mod_cast (hS5 ℓ hℓ).2.2
      linarith
  have hΘleL : Θ ≤ L := by
    have h1 : (3 / 5 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith
  -- the core bounds for the finitely many frequencies
  obtain ⟨ε', hε'⟩ : ∃ ε' : ℝ, ε' = ε / (12 * L) := ⟨_, rfl⟩
  have hε'pos : 0 < ε' := by rw [hε']; positivity
  have hcore : ∀ g : ℤ, ∃ η : ℝ, 0 < η ∧ (g ≠ 0 → ∀ x : ℝ, 1 < x → x < 1 + η → ∀ Y : ℕ,
      ∑ d ∈ (Finset.Icc 1 Y).filter (fun d => Nat.Coprime d L),
        ‖Sx c (g * Linv L d) d‖ * (d : ℝ) ^ (-x) ≤ ε' / (x - 1)) := by
    intro g
    by_cases hg : g = 0
    · exact ⟨1, one_pos, fun h => absurd hg h⟩
    · obtain ⟨η, hη, h⟩ := core_bound c hc0 C hC hsplit L hLpos g hg ε' hε'pos
      exact ⟨η, hη, fun _ => h⟩
  choose ηg hηg hηgb using hcore
  have hGne : (Finset.Icc (-(N : ℤ)) N).Nonempty := ⟨0, by
    rw [Finset.mem_Icc]
    constructor <;> omega⟩
  obtain ⟨η₁, hη₁def⟩ : ∃ η₁ : ℝ, η₁ = (Finset.Icc (-(N : ℤ)) N).inf' hGne ηg := ⟨_, rfl⟩
  have hη₁pos : 0 < η₁ := by
    rw [hη₁def, Finset.lt_inf'_iff]
    intro g _
    exact hηg g
  have hη₁le : ∀ g ∈ Finset.Icc (-(N : ℤ)) N, η₁ ≤ ηg g := by
    intro g hg
    rw [hη₁def]
    exact Finset.inf'_le _ hg
  refine ⟨min 1 η₁, lt_min one_pos hη₁pos, ?_⟩
  intro x hx1 hx2 Y
  have hxa : x < 1 + 1 := lt_of_lt_of_le hx2 (by linarith [min_le_left 1 η₁])
  have hxb : x < 1 + η₁ := lt_of_lt_of_le hx2 (by linarith [min_le_right 1 η₁])
  have hxpos : 0 < x - 1 := by linarith
  obtain ⟨hs, hsbound⟩ := nu_series c C hC x hx1 (by linarith)
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = ∑' d : ℕ, (nu c d : ℝ) * (d : ℝ) ^ (-x) := ⟨_, rfl⟩
  rw [← hZ] at hsbound
  have hnn : ∀ d : ℕ, 0 ≤ (nu c d : ℝ) * (d : ℝ) ^ (-x) :=
    fun d => mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg d) _)
  have hZ0 : 0 ≤ Z := by rw [hZ]; exact tsum_nonneg hnn
  have hrp0 : ∀ d : ℕ, 0 ≤ (d : ℝ) ^ (-x) := fun d => Real.rpow_nonneg (Nat.cast_nonneg d) _
  -- termwise bound
  have hterm : ∀ d ∈ Finset.Icc 1 Y,
      (((rootsMod c d).filter (badRoot c m e d)).card : ℝ) * (d : ℝ) ^ (-x)
        ≤ (if Nat.Coprime d L then Θ * (4 / (N : ℝ) ^ 2 * ∑ k ∈ Finset.range N,
            ∑ k' ∈ Finset.range N, ‖Sx c (((k : ℤ) - (k' : ℤ)) * Linv L d) d‖) * (d : ℝ) ^ (-x)
          else 0)
          + ∑ ℓ ∈ S, (if ℓ ∣ d then (nu c d : ℝ) * (d : ℝ) ^ (-x) else 0) := by
    intro d hd
    have hd1 := (Finset.mem_Icc.mp hd).1
    have hsecond : 0 ≤ ∑ ℓ ∈ S, (if ℓ ∣ d then (nu c d : ℝ) * (d : ℝ) ^ (-x) else 0) := by
      apply Finset.sum_nonneg
      intro ℓ _
      split_ifs
      · exact hnn d
      · exact le_rfl
    by_cases hcop : Nat.Coprime d L
    · rw [if_pos hcop]
      have h1 := bad_card_le c m e he S hS5 d hd1 (by rw [← hL]; exact hcop.symm) N hN0
        (by rw [← hL]; exact h3N)
      rw [← hL, ← hΘ] at h1
      have h2 := mul_le_mul_of_nonneg_right h1 (hrp0 d)
      linarith
    · rw [if_neg hcop, zero_add]
      have hex : ∃ ℓ ∈ S, ℓ ∣ d := by
        by_contra hne
        push Not at hne
        apply hcop
        rw [hL]
        apply Nat.Coprime.prod_right
        intro ℓ hℓ
        exact ((Nat.Prime.coprime_iff_not_dvd (hS5 ℓ hℓ).1).mpr (hne ℓ hℓ)).symm
      obtain ⟨ℓ, hℓ, hℓd⟩ := hex
      have h1 : (((rootsMod c d).filter (badRoot c m e d)).card : ℝ) ≤ nu c d := by
        unfold nu
        exact_mod_cast Finset.card_filter_le _ _
      have h2 : (nu c d : ℝ) * (d : ℝ) ^ (-x)
          ≤ ∑ ℓ' ∈ S, (if ℓ' ∣ d then (nu c d : ℝ) * (d : ℝ) ^ (-x) else 0) := by
        have h3 : (if ℓ ∣ d then (nu c d : ℝ) * (d : ℝ) ^ (-x) else 0)
            ≤ ∑ ℓ' ∈ S, (if ℓ' ∣ d then (nu c d : ℝ) * (d : ℝ) ^ (-x) else 0) :=
          Finset.single_le_sum
            (f := fun ℓ' : ℕ => (if ℓ' ∣ d then (nu c d : ℝ) * (d : ℝ) ^ (-x) else 0))
            (fun ℓ' _ => by split_ifs <;> first | exact hnn d | exact le_rfl) hℓ
        rwa [if_pos hℓd] at h3
      exact (mul_le_mul_of_nonneg_right h1 (hrp0 d)).trans h2
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_add_distrib]
  -- second part: moduli divisible by an auxiliary prime
  have hpart2 : ∑ d ∈ Finset.Icc 1 Y, ∑ ℓ ∈ S,
      (if ℓ ∣ d then (nu c d : ℝ) * (d : ℝ) ^ (-x) else 0) ≤ ε / 3 / (x - 1) := by
    rw [Finset.sum_comm]
    have h1 : ∀ ℓ ∈ S, ∑ d ∈ Finset.Icc 1 Y,
        (if ℓ ∣ d then (nu c d : ℝ) * (d : ℝ) ^ (-x) else 0) ≤ ε / (6 * n * C) * Z := by
      intro ℓ hℓ
      obtain ⟨hℓp, hℓ3, hℓ5⟩ := hS5 ℓ hℓ
      have h2 := multiples_sum_le c ℓ hℓp hℓ3 (hS3c ℓ hℓ) x hs Y
      rw [← hZ] at h2
      have hℓR : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓp.one_le
      have h3 : (ℓ : ℝ) ^ (-x) ≤ (ℓ : ℝ) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hℓR (by linarith)
      rw [Real.rpow_neg_one] at h3
      have h4 := hSbig ℓ hℓ
      have h5 : (ℓ : ℝ)⁻¹ ≤ ε / (6 * n * C) := by
        have h6 : 0 < 6 * (n : ℝ) * C / ε := by positivity
        have h7 : (ℓ : ℝ)⁻¹ ≤ (6 * (n : ℝ) * C / ε)⁻¹ := inv_anti₀ h6 h4
        rw [inv_div] at h7
        exact h7
      exact h2.trans (mul_le_mul_of_nonneg_right (h3.trans h5) hZ0)
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_const, hScard, nsmul_eq_mul]
    have h8 : (n : ℝ) * (ε / (6 * n * C) * Z) ≤ (n : ℝ) * (ε / (6 * n * C) * (2 * C / (x - 1))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsbound (by positivity))
        (by positivity)
    have e1 : (n : ℝ) * (ε / (6 * n * C) * (2 * C / (x - 1))) = ε / 3 / (x - 1) := by
      field_simp
      ring
    linarith
  -- first part: moduli coprime to `L`
  have hpart1 : ∑ d ∈ Finset.Icc 1 Y, (if Nat.Coprime d L then Θ * (4 / (N : ℝ) ^ 2
        * ∑ k ∈ Finset.range N, ∑ k' ∈ Finset.range N,
          ‖Sx c (((k : ℤ) - (k' : ℤ)) * Linv L d) d‖) * (d : ℝ) ^ (-x) else 0)
      ≤ 2 * ε / 3 / (x - 1) := by
    rw [← Finset.sum_filter]
    have e1 : ∑ d ∈ (Finset.Icc 1 Y).filter (fun d => Nat.Coprime d L),
          Θ * (4 / (N : ℝ) ^ 2 * ∑ k ∈ Finset.range N, ∑ k' ∈ Finset.range N,
            ‖Sx c (((k : ℤ) - (k' : ℤ)) * Linv L d) d‖) * (d : ℝ) ^ (-x)
        = Θ * (4 / (N : ℝ) ^ 2) * ∑ k ∈ Finset.range N, ∑ k' ∈ Finset.range N,
            ∑ d ∈ (Finset.Icc 1 Y).filter (fun d => Nat.Coprime d L),
              ‖Sx c (((k : ℤ) - (k' : ℤ)) * Linv L d) d‖ * (d : ℝ) ^ (-x) := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun k' _ => ?_)
      refine Finset.sum_congr rfl (fun d _ => ?_)
      ring
    rw [e1]
    have hkk : ∀ k ∈ Finset.range N, ∀ k' ∈ Finset.range N,
        ∑ d ∈ (Finset.Icc 1 Y).filter (fun d => Nat.Coprime d L),
          ‖Sx c (((k : ℤ) - (k' : ℤ)) * Linv L d) d‖ * (d : ℝ) ^ (-x)
        ≤ (if k = k' then 2 * C / (x - 1) else 0) + ε' / (x - 1) := by
      intro k hk k' hk'
      have hεx : 0 ≤ ε' / (x - 1) := by positivity
      by_cases hkk' : k = k'
      · rw [if_pos hkk']
        have h1 : ∑ d ∈ (Finset.Icc 1 Y).filter (fun d => Nat.Coprime d L),
            ‖Sx c (((k : ℤ) - (k' : ℤ)) * Linv L d) d‖ * (d : ℝ) ^ (-x)
            ≤ ∑ d ∈ (Finset.Icc 1 Y).filter (fun d => Nat.Coprime d L),
              (nu c d : ℝ) * (d : ℝ) ^ (-x) :=
          Finset.sum_le_sum (fun d _ =>
            mul_le_mul_of_nonneg_right (norm_Sx_le c _ d) (hrp0 d))
        have h2 : ∑ d ∈ (Finset.Icc 1 Y).filter (fun d => Nat.Coprime d L),
            (nu c d : ℝ) * (d : ℝ) ^ (-x) ≤ Z := by
          rw [hZ]
          exact hs.sum_le_tsum _ (fun d _ => hnn d)
        linarith
      · rw [if_neg hkk', zero_add]
        have hg : ((k : ℤ) - (k' : ℤ)) ≠ 0 := by
          intro h
          apply hkk'
          omega
        have hgmem : ((k : ℤ) - (k' : ℤ)) ∈ Finset.Icc (-(N : ℤ)) N := by
          have h1 := Finset.mem_range.mp hk
          have h2 := Finset.mem_range.mp hk'
          rw [Finset.mem_Icc]
          constructor <;> omega
        exact hηgb _ hg x hx1 (lt_of_lt_of_le hxb (by linarith [hη₁le _ hgmem])) Y
    have hsum : ∑ k ∈ Finset.range N, ∑ k' ∈ Finset.range N,
          ∑ d ∈ (Finset.Icc 1 Y).filter (fun d => Nat.Coprime d L),
            ‖Sx c (((k : ℤ) - (k' : ℤ)) * Linv L d) d‖ * (d : ℝ) ^ (-x)
        ≤ (N : ℝ) * (2 * C / (x - 1)) + (N : ℝ) * ((N : ℝ) * (ε' / (x - 1))) := by
      calc ∑ k ∈ Finset.range N, ∑ k' ∈ Finset.range N,
            ∑ d ∈ (Finset.Icc 1 Y).filter (fun d => Nat.Coprime d L),
              ‖Sx c (((k : ℤ) - (k' : ℤ)) * Linv L d) d‖ * (d : ℝ) ^ (-x)
          ≤ ∑ k ∈ Finset.range N, ∑ k' ∈ Finset.range N,
              ((if k = k' then 2 * C / (x - 1) else 0) + ε' / (x - 1)) :=
            Finset.sum_le_sum (fun k hk => Finset.sum_le_sum (fun k' hk' => hkk k hk k' hk'))
        _ = ∑ k ∈ Finset.range N, (2 * C / (x - 1) + (N : ℝ) * (ε' / (x - 1))) := by
            apply Finset.sum_congr rfl
            intro k hk
            rw [Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos hk, Finset.sum_const,
              Finset.card_range, nsmul_eq_mul]
        _ = (N : ℝ) * (2 * C / (x - 1)) + (N : ℝ) * ((N : ℝ) * (ε' / (x - 1))) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            ring
    have hcoef : 0 ≤ Θ * (4 / (N : ℝ) ^ 2) := by positivity
    refine (mul_le_mul_of_nonneg_left hsum hcoef).trans ?_
    have e2 : Θ * (4 / (N : ℝ) ^ 2) * ((N : ℝ) * (2 * C / (x - 1))
          + (N : ℝ) * ((N : ℝ) * (ε' / (x - 1))))
        = (8 * C * (Θ / N) + 4 * Θ * ε') / (x - 1) := by
      field_simp
      ring
    rw [e2]
    have h1 : Θ / N ≤ 6 * (3 / 5 : ℝ) ^ n := by
      rw [div_le_iff₀ hNR]
      have h2 : (3 / 5 : ℝ) ^ n * L ≤ (3 / 5 : ℝ) ^ n * (6 * N) :=
        mul_le_mul_of_nonneg_left hL6NR (by positivity)
      linarith
    have h3 : 8 * C * (Θ / N) ≤ ε / 3 := by
      have h4 : 8 * C * (Θ / N) ≤ 8 * C * (6 * (3 / 5 : ℝ) ^ n) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      linarith
    have h5 : 4 * Θ * ε' ≤ ε / 3 := by
      have h6 : 4 * Θ * ε' ≤ 4 * L * ε' := by
        have := mul_le_mul_of_nonneg_right hΘleL hε'pos.le
        linarith
      have e3 : 4 * (L : ℝ) * ε' = ε / 3 := by
        rw [hε']
        field_simp
        ring
      linarith
    have h7 : (8 * C * (Θ / N) + 4 * Θ * ε') / (x - 1) ≤ (ε / 3 + ε / 3) / (x - 1) :=
      div_le_div_of_nonneg_right (by linarith) hxpos.le
    have e4 : (ε / 3 + ε / 3) / (x - 1) = 2 * ε / 3 / (x - 1) := by ring
    linarith
  have e5 : 2 * ε / 3 / (x - 1) + ε / 3 / (x - 1) = ε / (x - 1) := by
    field_simp
    ring
  linarith

end reductionMain
