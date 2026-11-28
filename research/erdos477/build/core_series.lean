
section dirichlet

lemma card_Spairs_eq (c : ℤ) (y : ℕ) : (Spairs c y).card = ∑ d ∈ Finset.Icc 1 y, nu c d := by
  classical
  have hmaps : ∀ p ∈ Spairs c y, p.1 ∈ Finset.Icc 1 y := by
    intro p hp
    unfold Spairs at hp
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  apply Finset.sum_congr rfl
  intro d hd
  unfold nu
  refine Finset.card_bij (fun (p : ℕ × ℕ) _ => p.2) ?_ ?_ ?_
  · intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
    unfold Spairs at hp1
    obtain ⟨_, h3, h4⟩ := Finset.mem_filter.mp hp1
    rw [mem_rootsMod, ← hp2]
    exact ⟨h3, h4⟩
  · intro p hp p' hp' h
    have h1 := (Finset.mem_filter.mp hp).2
    have h2 := (Finset.mem_filter.mp hp').2
    exact Prod.ext (h1.trans h2.symm) h
  · intro r hr
    rw [mem_rootsMod] at hr
    refine ⟨(d, r), ?_, rfl⟩
    rw [Finset.mem_filter]
    refine ⟨?_, rfl⟩
    unfold Spairs
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    have := Finset.mem_Icc.mp hd
    exact ⟨⟨hd, by omega⟩, hr.1, hr.2⟩

/-- Abel summation as an inequality: partial sums `≤ C n` against a nonincreasing weight. -/
lemma abel_le (a g : ℕ → ℝ) (C : ℝ) (hV : ∀ n : ℕ, ∑ d ∈ Finset.Icc 1 n, a d ≤ C * n)
    (hg : ∀ n : ℕ, 1 ≤ n → g (n + 1) ≤ g n) (hg0 : ∀ n, 0 ≤ g n) (Y : ℕ) :
    ∑ d ∈ Finset.Icc 1 Y, a d * g d ≤ C * ∑ n ∈ Finset.Icc 1 Y, g n := by
  have inv : ∀ Y : ℕ, (C * Y - ∑ d ∈ Finset.Icc 1 Y, a d) * g Y
      ≤ C * ∑ n ∈ Finset.Icc 1 Y, g n - ∑ d ∈ Finset.Icc 1 Y, a d * g d := by
    intro Y
    induction Y with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega),
        Finset.sum_Icc_succ_top (by omega)]
      have hU : 0 ≤ C * n - ∑ d ∈ Finset.Icc 1 n, a d := by linarith [hV n]
      have hstep : (C * n - ∑ d ∈ Finset.Icc 1 n, a d) * g (n + 1)
          ≤ (C * n - ∑ d ∈ Finset.Icc 1 n, a d) * g n := by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp
        · exact mul_le_mul_of_nonneg_left (hg n hn) hU
      push_cast
      nlinarith
  have h1 := inv Y
  have h2 : 0 ≤ (C * Y - ∑ d ∈ Finset.Icc 1 Y, a d) * g Y :=
    mul_nonneg (by linarith [hV Y]) (hg0 Y)
  linarith

lemma sum_rpow_le (x : ℝ) (hx : 1 < x) (Y : ℕ) :
    ∑ n ∈ Finset.Icc 1 Y, (n : ℝ) ^ (-x) ≤ x / (x - 1) := by
  have hx1 : 0 < x - 1 := by linarith
  rcases Nat.eq_zero_or_pos Y with rfl | hY
  · simp
    exact div_nonneg (by linarith) hx1.le
  · have h1 := sum_rpow_tail x hx 1 Y le_rfl hY
    have e : Finset.Icc 1 Y = insert 1 (Finset.Ico (1 + 1) (Y + 1)) := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [e, Finset.sum_insert (by simp)]
    simp only [Nat.cast_one, Real.one_rpow] at h1 ⊢
    have e2 : x / (x - 1) = 1 + 1 / (x - 1) := by
      field_simp
      ring
    rw [e2]
    linarith

/-- Dirichlet series of `ν`: summability and the bound `2C/(x-1)`. -/
lemma nu_series (c : ℤ) (C : ℝ) (hC : ∀ y : ℕ, ((Spairs c y).card : ℝ) ≤ C * y)
    (x : ℝ) (hx : 1 < x) (hx2 : x ≤ 2) :
    Summable (fun d : ℕ => (nu c d : ℝ) * (d : ℝ) ^ (-x))
      ∧ ∑' d : ℕ, (nu c d : ℝ) * (d : ℝ) ^ (-x) ≤ 2 * C / (x - 1) := by
  have hx1 : 0 < x - 1 := by linarith
  have hC0 : 0 ≤ C := by
    have := hC 1
    have h2 : (0 : ℝ) ≤ ((Spairs c 1).card : ℝ) := Nat.cast_nonneg _
    simp only [Nat.cast_one, mul_one] at this
    linarith
  have hV : ∀ n : ℕ, ∑ d ∈ Finset.Icc 1 n, (nu c d : ℝ) ≤ C * n := by
    intro n
    have := hC n
    rw [card_Spairs_eq] at this
    exact_mod_cast this
  have hg : ∀ n : ℕ, 1 ≤ n → ((n + 1 : ℕ) : ℝ) ^ (-x) ≤ (n : ℝ) ^ (-x) := by
    intro n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    exact Real.rpow_le_rpow_of_nonpos hn0 (by push_cast; linarith) (by linarith)
  have hfin : ∀ Y : ℕ, ∑ d ∈ Finset.Icc 1 Y, (nu c d : ℝ) * (d : ℝ) ^ (-x) ≤ 2 * C / (x - 1) := by
    intro Y
    have h1 := abel_le (fun d => (nu c d : ℝ)) (fun n => (n : ℝ) ^ (-x)) C hV hg
      (fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _) Y
    have h2 := sum_rpow_le x hx Y
    have h3 : C * ∑ n ∈ Finset.Icc 1 Y, (n : ℝ) ^ (-x) ≤ C * (x / (x - 1)) :=
      mul_le_mul_of_nonneg_left h2 hC0
    have h4 : C * (x / (x - 1)) ≤ 2 * C / (x - 1) := by
      rw [mul_div_assoc', div_le_div_iff_of_pos_right hx1]
      nlinarith
    linarith
  have hnn : ∀ d : ℕ, 0 ≤ (nu c d : ℝ) * (d : ℝ) ^ (-x) :=
    fun d => mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg d) _)
  have hrange : ∀ N : ℕ, ∑ d ∈ Finset.range N, (nu c d : ℝ) * (d : ℝ) ^ (-x) ≤ 2 * C / (x - 1) := by
    intro N
    refine le_trans ?_ (hfin N)
    rw [← Finset.sum_filter_of_ne (p := fun n => n ≠ 0)]
    · apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro n hn
        rw [Finset.mem_filter, Finset.mem_range] at hn
        rw [Finset.mem_Icc]
        omega
      · intro n _ _
        exact hnn n
    · intro n _ hne h0
      apply hne
      rw [h0, nu_zero]
      simp
  exact ⟨summable_of_sum_range_le hnn hrange, Real.tsum_le_of_sum_range_le hnn hrange⟩

/-- Peeling lemma: the Euler factor at `p` of a series with `F (p m) = z F m`. -/
lemma peel {𝕜 : Type*} [RCLike 𝕜] (F : ℕ → 𝕜) (hF : Summable F) (p : ℕ) (hp : 0 < p) (z : 𝕜)
    (hz : z ≠ 1) (h : ∀ m, F (p * m) = z * F m) :
    ∑' m, F m = (1 - z)⁻¹ * ∑' m, (if p ∣ m then 0 else F m) := by
  classical
  have e1 : ∀ m, F m = (if p ∣ m then F m else 0) + (if p ∣ m then 0 else F m) := by
    intro m
    split_ifs <;> simp
  have s1 : Summable (fun m => if p ∣ m then F m else 0) := by
    have := hF.indicator {m : ℕ | p ∣ m}
    refine this.congr (fun m => ?_)
    simp [Set.indicator]
  have s2 : Summable (fun m => if p ∣ m then 0 else F m) := by
    have := hF.indicator {m : ℕ | ¬ p ∣ m}
    refine this.congr (fun m => ?_)
    simp [Set.indicator]
  have hinj : Function.Injective (fun m : ℕ => p * m) :=
    fun a b hab => Nat.eq_of_mul_eq_mul_left hp hab
  have e2 : ∑' m, (if p ∣ m then F m else 0) = z * ∑' m, F m := by
    have hsupp : Function.support (fun m => if p ∣ m then F m else 0)
        ⊆ Set.range (fun m : ℕ => p * m) := by
      intro m hm
      rw [Function.mem_support] at hm
      by_cases hd : p ∣ m
      · obtain ⟨m', rfl⟩ := hd
        exact ⟨m', rfl⟩
      · rw [if_neg hd] at hm
        exact absurd rfl hm
    rw [← hinj.tsum_eq hsupp, ← tsum_mul_left]
    apply tsum_congr
    intro m
    rw [if_pos (dvd_mul_right p m), h m]
  have e3 : ∑' m, F m = z * ∑' m, F m + ∑' m, (if p ∣ m then 0 else F m) := by
    conv_lhs => rw [tsum_congr e1]
    rw [s1.tsum_add s2, e2]
  have hz' : (1 - z) ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
  rw [eq_inv_mul_iff_mul_eq₀ hz']
  linear_combination e3

end dirichlet
