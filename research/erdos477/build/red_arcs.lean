
section arcs

/-- `u = r · L⁻¹ mod d`, as a natural number below `d`. -/
def uL (L d r : ℕ) : ℕ := Int.toNat (((r : ℤ) * Linv L d) % (d : ℤ))

/-- Index of the arc of length `1/L` containing `u/d`. -/
def jidx (L d r : ℕ) : ℕ := uL L d r * L / d

lemma uL_spec (L d r : ℕ) (hd : 0 < d) :
    uL L d r < d ∧ (d : ℤ) ∣ (uL L d r : ℤ) - (r : ℤ) * Linv L d := by
  have hd0 : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
  have hdpos : (0 : ℤ) < d := by exact_mod_cast hd
  have h0 : 0 ≤ ((r : ℤ) * Linv L d) % (d : ℤ) := Int.emod_nonneg _ hd0
  have h1 : ((r : ℤ) * Linv L d) % (d : ℤ) < d := Int.emod_lt_of_pos _ hdpos
  have hu : (uL L d r : ℤ) = ((r : ℤ) * Linv L d) % (d : ℤ) := Int.toNat_of_nonneg h0
  constructor
  · have : (uL L d r : ℤ) < d := by rw [hu]; exact h1
    exact_mod_cast this
  · rw [hu, Int.emod_def]
    exact ⟨-(((r : ℤ) * Linv L d) / (d : ℤ)), by ring⟩

lemma uL_mul (L d r : ℕ) (hd : 0 < d) (hcop : Nat.Coprime L d) (hr : r < d) :
    uL L d r * L = d * jidx L d r + r := by
  obtain ⟨_, h2⟩ := uL_spec L d r hd
  obtain ⟨v, hv⟩ := Linv_spec L d hcop
  obtain ⟨w, hw⟩ := h2
  have h3 : (d : ℤ) ∣ ((uL L d r * L : ℕ) : ℤ) - (r : ℤ) := by
    refine ⟨w * L + r * v, ?_⟩
    push_cast
    linear_combination (L : ℤ) * hw + (r : ℤ) * hv
  have h4 : (uL L d r * L) % d = r := by
    have h5 : r ≡ uL L d r * L [MOD d] := Nat.modEq_iff_dvd.mpr h3
    have h6 : r % d = (uL L d r * L) % d := h5
    rw [← h6, Nat.mod_eq_of_lt hr]
  have h7 := Nat.div_add_mod (uL L d r * L) d
  unfold jidx
  rw [h4] at h7
  exact h7.symm

lemma jidx_lt (L d r : ℕ) (hd : 0 < d) (hL : 0 < L) : jidx L d r < L := by
  unfold jidx
  apply Nat.div_lt_of_lt_mul
  exact Nat.mul_lt_mul_of_pos_right (uL_spec L d r hd).1 hL

lemma ee_re (t : ℝ) : (ee t).re = Real.cos (2 * Real.pi * t) := by
  unfold ee
  have e : (2 * Real.pi * Complex.I * t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [e, Complex.exp_ofReal_mul_I_re]

/-- Fejér-type lower bound: a short exponential sum is large near the origin. -/
lemma norm_sum_ee_ge (N : ℕ) (w : ℝ) (hw : |w| * (6 * N) ≤ 1) :
    (N : ℝ) / 2 ≤ ‖∑ k ∈ Finset.range N, ee ((k : ℝ) * w)‖ := by
  refine le_trans ?_ (Complex.re_le_norm _)
  rw [Complex.re_sum]
  have hterm : ∀ k ∈ Finset.range N, (1 : ℝ) / 2 ≤ (ee ((k : ℝ) * w)).re := by
    intro k hk
    have hkN : (k : ℝ) ≤ N := by exact_mod_cast (Finset.mem_range.mp hk).le
    have habs : |2 * Real.pi * ((k : ℝ) * w)| = 2 * Real.pi * ((k : ℝ) * |w|) := by
      have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
      rw [abs_mul (2 * Real.pi) ((k : ℝ) * w), abs_of_pos h2pi, abs_mul (k : ℝ) w,
        abs_of_nonneg (Nat.cast_nonneg k)]
    rw [ee_re, ← Real.cos_abs, ← Real.cos_pi_div_three, habs]
    apply Real.cos_le_cos_of_nonneg_of_le_pi
    · have := abs_nonneg w
      positivity
    · linarith [Real.pi_pos]
    · have h1 : (k : ℝ) * |w| ≤ 1 / 6 := by
        have h2 : (k : ℝ) * |w| ≤ N * |w| := mul_le_mul_of_nonneg_right hkN (abs_nonneg w)
        nlinarith [abs_nonneg w]
      nlinarith [Real.pi_pos]
  calc (N : ℝ) / 2 = ∑ _k ∈ Finset.range N, (1 : ℝ) / 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring
    _ ≤ ∑ k ∈ Finset.range N, (ee ((k : ℝ) * w)).re := Finset.sum_le_sum hterm

/-- The number of roots whose `u/d` lies in a given arc is controlled by exponential sums. -/
lemma arc_count_le (c : ℤ) (L d : ℕ) (hd : 0 < d) (hcop : Nat.Coprime L d) (N : ℕ) (hN : 0 < N)
    (hNL : 3 * N ≤ L) (j : ℕ) :
    (((rootsMod c d).filter (fun r => jidx L d r = j)).card : ℝ)
      ≤ 4 / (N : ℝ) ^ 2 * ∑ k ∈ Finset.range N, ∑ k' ∈ Finset.range N,
          ‖Sx c (((k : ℤ) - (k' : ℤ)) * Linv L d) d‖ := by
  have hLpos : 0 < L := by omega
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hLR : (0 : ℝ) < L := by exact_mod_cast hLpos
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = (2 * (j : ℝ) + 1) / (2 * L) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℕ → ℂ, A = fun r : ℕ =>
      ∑ k ∈ Finset.range N, ee ((k : ℝ) * ((uL L d r : ℝ) / d - y)) := ⟨_, rfl⟩
  have hAa : ∀ r, A r = ∑ k ∈ Finset.range N, ee ((k : ℝ) * ((uL L d r : ℝ) / d - y)) :=
    fun _ => by rw [hA]
  -- each root in the arc contributes at least 1
  have hone : ∀ r ∈ (rootsMod c d).filter (fun r => jidx L d r = j),
      (1 : ℝ) ≤ 4 / (N : ℝ) ^ 2 * ‖A r‖ ^ 2 := by
    intro r hr
    obtain ⟨hr1, hr2⟩ := Finset.mem_filter.mp hr
    have hrd := ((mem_rootsMod c d r).mp hr1).1
    have hmul := uL_mul L d r hd hcop hrd
    rw [hr2] at hmul
    have hmulR : (uL L d r : ℝ) * L = d * j + r := by exact_mod_cast hmul
    have hrR : (r : ℝ) < d := by exact_mod_cast hrd
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have hw : (uL L d r : ℝ) / d - y = ((r : ℝ) / d - 1 / 2) / L := by
      rw [hy]
      field_simp
      linear_combination (2 : ℝ) * hmulR
    have hrd1 : (r : ℝ) / d < 1 := (div_lt_one hdR).mpr hrR
    have hrd0 : 0 ≤ (r : ℝ) / d := div_nonneg hr0 hdR.le
    have hwabs : |(uL L d r : ℝ) / d - y| * (6 * N) ≤ 1 := by
      rw [hw, abs_div, abs_of_pos hLR]
      have h1 : |(r : ℝ) / d - 1 / 2| ≤ 1 / 2 := by
        rw [abs_le]
        constructor <;> linarith
      have h2 : (6 : ℝ) * N ≤ 2 * L := by
        have : (3 * N : ℕ) ≤ L := hNL
        have h3 : ((3 * N : ℕ) : ℝ) ≤ L := by exact_mod_cast this
        push_cast at h3
        linarith
      rw [div_mul_eq_mul_div, div_le_one hLR]
      nlinarith [abs_nonneg ((r : ℝ) / d - 1 / 2)]
    have h3 := norm_sum_ee_ge N _ hwabs
    rw [← hAa] at h3
    have h4 : ((N : ℝ) / 2) ^ 2 ≤ ‖A r‖ ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
    have h5 : (1 : ℝ) = 4 / (N : ℝ) ^ 2 * ((N : ℝ) / 2) ^ 2 := by
      field_simp
      norm_num
    rw [h5]
    exact mul_le_mul_of_nonneg_left h4 (by positivity)
  -- sum of squares as a double sum of exponential sums
  have hsq : ∑ r ∈ rootsMod c d, ‖A r‖ ^ 2
      ≤ ∑ k ∈ Finset.range N, ∑ k' ∈ Finset.range N,
          ‖Sx c (((k : ℤ) - (k' : ℤ)) * Linv L d) d‖ := by
    have h1 : ((∑ r ∈ rootsMod c d, ‖A r‖ ^ 2 : ℝ) : ℂ)
        = ∑ k ∈ Finset.range N, ∑ k' ∈ Finset.range N,
            ee (-(((k : ℝ) - k') * y)) * Sx c (((k : ℤ) - (k' : ℤ)) * Linv L d) d := by
      have h2 : ∀ r ∈ rootsMod c d, ((‖A r‖ ^ 2 : ℝ) : ℂ)
          = ∑ k ∈ Finset.range N, ∑ k' ∈ Finset.range N, ee (-(((k : ℝ) - k') * y))
              * ee ((((((k : ℤ) - (k' : ℤ)) * Linv L d : ℤ)) : ℝ) * r / d) := by
        intro r hr
        have hrd := ((mem_rootsMod c d r).mp hr).1
        obtain ⟨_, w, hw⟩ := uL_spec L d r hd
        push_cast
        rw [← Complex.mul_conj', hAa, map_sum, Finset.sum_mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        apply Finset.sum_congr rfl
        intro k' _
        rw [conj_ee, ← ee_add, ← ee_add]
        apply ee_eq_of_sub_int _ _ (((k : ℤ) - k') * w)
        have hwR : (uL L d r : ℝ) - (r : ℝ) * (Linv L d : ℝ) = d * w := by exact_mod_cast hw
        push_cast
        field_simp
        linear_combination ((k : ℝ) - k') * hwR
      rw [Complex.ofReal_sum, Finset.sum_congr rfl h2, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k' _
      unfold Sx
      rw [Finset.mul_sum]
    have h3 : 0 ≤ ∑ r ∈ rootsMod c d, ‖A r‖ ^ 2 := Finset.sum_nonneg (fun r _ => sq_nonneg _)
    have h4 := congrArg norm h1
    rw [Complex.norm_real, Real.norm_of_nonneg h3] at h4
    rw [h4]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun k _ => ?_))
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun k' _ => ?_))
    rw [norm_mul, norm_ee, one_mul]
  calc (((rootsMod c d).filter (fun r => jidx L d r = j)).card : ℝ)
      = ∑ _r ∈ (rootsMod c d).filter (fun r => jidx L d r = j), (1 : ℝ) := by simp
    _ ≤ ∑ r ∈ (rootsMod c d).filter (fun r => jidx L d r = j), 4 / (N : ℝ) ^ 2 * ‖A r‖ ^ 2 :=
        Finset.sum_le_sum hone
    _ ≤ ∑ r ∈ rootsMod c d, 4 / (N : ℝ) ^ 2 * ‖A r‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun r _ _ => by positivity)
    _ = 4 / (N : ℝ) ^ 2 * ∑ r ∈ rootsMod c d, ‖A r‖ ^ 2 := by rw [Finset.mul_sum]
    _ ≤ 4 / (N : ℝ) ^ 2 * ∑ k ∈ Finset.range N, ∑ k' ∈ Finset.range N,
          ‖Sx c (((k : ℤ) - (k' : ℤ)) * Linv L d) d‖ :=
        mul_le_mul_of_nonneg_left hsq (by positivity)

end arcs
