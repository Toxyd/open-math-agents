
section blocks

/-- Lower bound for a Dirichlet-type sum from lower bounds of the partial sums on a geometric
sequence of scales (a substitute for Abel summation). -/
lemma blocks_lower (b : ℕ → ℝ) (hb : ∀ d, 0 ≤ b d) (U κ : ℝ) (hκ : 0 < κ) (Λ : ℕ) (hΛ : 2 ≤ Λ)
    (hΛU : 2 * κ * U ≤ Λ) (i₀ : ℕ)
    (hU : ∀ Y : ℕ, ∑ d ∈ Finset.Icc 1 Y, b d ≤ U * Y)
    (hLo : ∀ i : ℕ, i₀ ≤ i → (Λ : ℝ) ^ i / κ ≤ ∑ d ∈ Finset.Icc 1 (Λ ^ i), b d)
    (Mf : ℕ) (hMf : 0 < Mf) :
    ∀ M : ℕ, i₀ ≤ M → M ≤ Mf →
      ((M : ℝ) - i₀) / (2 * κ * Λ)
        ≤ ∑ d ∈ Finset.Icc 1 (Λ ^ M), b d * (d : ℝ) ^ (-(1 + 1 / (Mf : ℝ))) := by
  have hΛR : (2 : ℝ) ≤ Λ := by exact_mod_cast hΛ
  have hΛpos : (0 : ℝ) < Λ := by linarith
  have hMfR : (0 : ℝ) < Mf := by exact_mod_cast hMf
  intro M hM
  induction M, hM using Nat.le_induction with
  | base =>
    intro _
    rw [sub_self, zero_div]
    exact Finset.sum_nonneg
      (fun d _ => mul_nonneg (hb d) (Real.rpow_nonneg (Nat.cast_nonneg d) _))
  | succ M hM ih =>
    intro hMf'
    have ih' := ih (by omega)
    have hle : Λ ^ M ≤ Λ ^ (M + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have h1 : 1 ≤ Λ ^ M := Nat.one_le_pow _ _ (by omega)
    have hsplit : Finset.Icc 1 (Λ ^ (M + 1))
        = Finset.Icc 1 (Λ ^ M) ∪ Finset.Ioc (Λ ^ M) (Λ ^ (M + 1)) := by
      ext d
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
      omega
    have hdisj : Disjoint (Finset.Icc 1 (Λ ^ M)) (Finset.Ioc (Λ ^ M) (Λ ^ (M + 1))) := by
      rw [Finset.disjoint_left]
      intro d h2 h3
      rw [Finset.mem_Icc] at h2
      rw [Finset.mem_Ioc] at h3
      omega
    have hY : (0 : ℝ) < (Λ : ℝ) ^ (M + 1) := by positivity
    have hYcast : (((Λ ^ (M + 1) : ℕ)) : ℝ) = (Λ : ℝ) ^ (M + 1) := by push_cast; rfl
    have hblock : 1 / (2 * κ * Λ) ≤ ∑ d ∈ Finset.Ioc (Λ ^ M) (Λ ^ (M + 1)),
        b d * (d : ℝ) ^ (-(1 + 1 / (Mf : ℝ))) := by
      have hxneg : -(1 + 1 / (Mf : ℝ)) ≤ 0 := by
        have : 0 < 1 / (Mf : ℝ) := by positivity
        linarith
      have h2 : ∑ d ∈ Finset.Ioc (Λ ^ M) (Λ ^ (M + 1)),
            b d * ((Λ : ℝ) ^ (M + 1)) ^ (-(1 + 1 / (Mf : ℝ)))
          ≤ ∑ d ∈ Finset.Ioc (Λ ^ M) (Λ ^ (M + 1)), b d * (d : ℝ) ^ (-(1 + 1 / (Mf : ℝ))) := by
        apply Finset.sum_le_sum
        intro d hd
        obtain ⟨hd1, hd2⟩ := Finset.mem_Ioc.mp hd
        apply mul_le_mul_of_nonneg_left _ (hb d)
        have hdpos : (0 : ℝ) < d := by
          have : 0 < d := by omega
          exact_mod_cast this
        have hdle : (d : ℝ) ≤ (Λ : ℝ) ^ (M + 1) := by
          rw [← hYcast]
          exact_mod_cast hd2
        exact Real.rpow_le_rpow_of_nonpos hdpos hdle hxneg
      have h3 : ∑ d ∈ Finset.Ioc (Λ ^ M) (Λ ^ (M + 1)), b d
          = ∑ d ∈ Finset.Icc 1 (Λ ^ (M + 1)), b d - ∑ d ∈ Finset.Icc 1 (Λ ^ M), b d := by
        rw [hsplit, Finset.sum_union hdisj]
        ring
      have h4 := hLo (M + 1) (by omega)
      have h5 := hU (Λ ^ M)
      have h6 : (Λ : ℝ) ^ (M + 1) / (2 * κ) ≤ ∑ d ∈ Finset.Ioc (Λ ^ M) (Λ ^ (M + 1)), b d := by
        rw [h3]
        have h7 : U * ((Λ ^ M : ℕ) : ℝ) ≤ (Λ : ℝ) ^ (M + 1) / (2 * κ) := by
          push_cast
          rw [pow_succ, le_div_iff₀ (by positivity)]
          have h8 : (0 : ℝ) ≤ (Λ : ℝ) ^ M := by positivity
          nlinarith
        have e : (Λ : ℝ) ^ (M + 1) / κ
            = (Λ : ℝ) ^ (M + 1) / (2 * κ) + (Λ : ℝ) ^ (M + 1) / (2 * κ) := by
          field_simp
          ring
        linarith
      have h8 : ((Λ : ℝ) ^ (M + 1))⁻¹ * (Λ : ℝ)⁻¹
          ≤ ((Λ : ℝ) ^ (M + 1)) ^ (-(1 + 1 / (Mf : ℝ))) := by
        have hx : -(1 + 1 / (Mf : ℝ)) = -1 + -(1 / (Mf : ℝ)) := by ring
        rw [hx, Real.rpow_add hY, Real.rpow_neg_one]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [← Real.rpow_natCast, ← Real.rpow_mul hΛpos.le, ← Real.rpow_neg_one]
        apply Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ Λ)
        have h9 : ((M + 1 : ℕ) : ℝ) ≤ Mf := by exact_mod_cast hMf'
        have h10 : ((M + 1 : ℕ) : ℝ) * (1 / (Mf : ℝ)) ≤ 1 := by
          rw [mul_one_div, div_le_one hMfR]
          exact h9
        linarith
      have hsum0 : 0 ≤ ∑ d ∈ Finset.Ioc (Λ ^ M) (Λ ^ (M + 1)), b d :=
        Finset.sum_nonneg (fun d _ => hb d)
      calc 1 / (2 * κ * Λ)
          = ((Λ : ℝ) ^ (M + 1) / (2 * κ)) * (((Λ : ℝ) ^ (M + 1))⁻¹ * (Λ : ℝ)⁻¹) := by
            field_simp
        _ ≤ (∑ d ∈ Finset.Ioc (Λ ^ M) (Λ ^ (M + 1)), b d)
              * ((Λ : ℝ) ^ (M + 1)) ^ (-(1 + 1 / (Mf : ℝ))) :=
            mul_le_mul h6 h8 (by positivity) hsum0
        _ = ∑ d ∈ Finset.Ioc (Λ ^ M) (Λ ^ (M + 1)),
              b d * ((Λ : ℝ) ^ (M + 1)) ^ (-(1 + 1 / (Mf : ℝ))) := Finset.sum_mul _ _ _
        _ ≤ _ := h2
    rw [hsplit, Finset.sum_union hdisj]
    have e : (((M + 1 : ℕ) : ℝ) - i₀) / (2 * κ * Λ)
        = ((M : ℝ) - i₀) / (2 * κ * Λ) + 1 / (2 * κ * Λ) := by
      push_cast
      ring
    rw [e]
    linarith

end blocks
