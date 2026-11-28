
section characters

lemma char_term_norm_le {k : ℕ} [NeZero k] (χ : DirichletCharacter ℂ k) (x : ℝ) (a : ℕ → ℝ)
    (ha : ∀ m, 0 ≤ a m) (m : ℕ) :
    ‖(a m : ℂ) * χ (m : ZMod k) * (((m : ℝ) ^ (-x) : ℝ) : ℂ)‖ ≤ a m * (m : ℝ) ^ (-x) := by
  have h3 : 0 ≤ (m : ℝ) ^ (-x) := Real.rpow_nonneg (Nat.cast_nonneg m) _
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (ha m),
    Real.norm_of_nonneg h3]
  have h1 := DirichletCharacter.norm_le_one χ (m : ZMod k)
  calc a m * ‖χ (m : ZMod k)‖ * (m : ℝ) ^ (-x) ≤ a m * 1 * (m : ℝ) ^ (-x) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (ha m)) h3
    _ = a m * (m : ℝ) ^ (-x) := by ring

lemma char_term_summable {k : ℕ} [NeZero k] (χ : DirichletCharacter ℂ k) (x : ℝ) (a : ℕ → ℝ)
    (ha : ∀ m, 0 ≤ a m) (hs : Summable (fun m : ℕ => a m * (m : ℝ) ^ (-x))) :
    Summable (fun m : ℕ => (a m : ℂ) * χ (m : ZMod k) * (((m : ℝ) ^ (-x) : ℝ) : ℂ)) :=
  Summable.of_norm (Summable.of_nonneg_of_le (fun m => norm_nonneg _)
    (char_term_norm_le χ x a ha) hs)

lemma char_sum_norm_le {k : ℕ} [NeZero k] (χ : DirichletCharacter ℂ k) (x : ℝ) (a : ℕ → ℝ)
    (ha : ∀ m, 0 ≤ a m) (hs : Summable (fun m : ℕ => a m * (m : ℝ) ^ (-x))) :
    ‖∑' m : ℕ, (a m : ℂ) * χ (m : ZMod k) * (((m : ℝ) ^ (-x) : ℝ) : ℂ)‖
      ≤ ∑' m : ℕ, a m * (m : ℝ) ^ (-x) := by
  have hsn : Summable (fun m : ℕ => ‖(a m : ℂ) * χ (m : ZMod k) * (((m : ℝ) ^ (-x) : ℝ) : ℂ)‖) :=
    Summable.of_nonneg_of_le (fun m => norm_nonneg _) (char_term_norm_le χ x a ha) hs
  exact (norm_tsum_le_tsum_norm hsn).trans (hsn.tsum_le_tsum (char_term_norm_le χ x a ha) hs)

/-- Twisted sums lose one Euler-factor ratio for every prime under which the weight is
invariant. -/
lemma char_sum_le {k : ℕ} [NeZero k] (χ : DirichletCharacter ℂ k) (x : ℝ) (hx : 1 < x) :
    ∀ (P : Finset ℕ), (∀ p ∈ P, p.Prime) → ∀ (a : ℕ → ℝ), (∀ m, 0 ≤ a m) →
      Summable (fun m : ℕ => a m * (m : ℝ) ^ (-x)) → (∀ p ∈ P, ∀ m, a (p * m) = a m) →
      ‖∑' m : ℕ, (a m : ℂ) * χ (m : ZMod k) * (((m : ℝ) ^ (-x) : ℝ) : ℂ)‖
        ≤ (∏ p ∈ P, (1 - (p : ℝ) ^ (-x)) / ‖1 - χ (p : ZMod k) * (((p : ℝ) ^ (-x) : ℝ) : ℂ)‖)
          * ∑' m : ℕ, a m * (m : ℝ) ^ (-x) := by
  classical
  intro P
  induction P using Finset.induction_on with
  | empty =>
    intro _ a ha hs _
    rw [Finset.prod_empty, one_mul]
    exact char_sum_norm_le χ x a ha hs
  | insert p P hpP ih =>
    intro hP a ha hs hinv
    have hp : p.Prime := hP p (Finset.mem_insert_self p P)
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    have hp0 : (0 : ℝ) < p := by linarith
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (p : ℝ) ^ (-x) := ⟨_, rfl⟩
    have ht0 : 0 < t := by rw [ht]; exact Real.rpow_pos_of_pos hp0 _
    have ht1 : t < 1 := by rw [ht]; exact Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
    obtain ⟨z, hz⟩ : ∃ z : ℂ, z = χ (p : ZMod k) * ((t : ℝ) : ℂ) := ⟨_, rfl⟩
    have hznorm : ‖z‖ ≤ t := by
      rw [hz, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le]
      have := DirichletCharacter.norm_le_one χ (p : ZMod k)
      nlinarith [norm_nonneg (χ (p : ZMod k))]
    have hz1 : z ≠ 1 := by
      intro h
      rw [h, norm_one] at hznorm
      linarith
    obtain ⟨a', ha'def⟩ : ∃ a' : ℕ → ℝ, a' = fun m => if p ∣ m then 0 else a m := ⟨_, rfl⟩
    have ha'm : ∀ m, a' m = if p ∣ m then 0 else a m := fun _ => by rw [ha'def]
    have ha' : ∀ m, 0 ≤ a' m := by
      intro m
      rw [ha'm]
      split_ifs
      · exact le_rfl
      · exact ha m
    have hs' : Summable (fun m : ℕ => a' m * (m : ℝ) ^ (-x)) := by
      refine Summable.of_nonneg_of_le
        (fun m => mul_nonneg (ha' m) (Real.rpow_nonneg (Nat.cast_nonneg m) _)) (fun m => ?_) hs
      rw [ha'm]
      split_ifs
      · rw [zero_mul]
        exact mul_nonneg (ha m) (Real.rpow_nonneg (Nat.cast_nonneg m) _)
      · exact le_rfl
    have hinv' : ∀ q ∈ P, ∀ m, a' (q * m) = a' m := by
      intro q hq m
      have hqp : q.Prime := hP q (Finset.mem_insert_of_mem hq)
      have hne : p ≠ q := fun h => hpP (h ▸ hq)
      have hiff : p ∣ q * m ↔ p ∣ m := by
        constructor
        · intro h
          rcases (Nat.Prime.dvd_mul hp).mp h with h | h
          · exact absurd ((Nat.prime_dvd_prime_iff_eq hp hqp).mp h) hne
          · exact h
        · intro h
          exact dvd_mul_of_dvd_right h q
      rw [ha'm, ha'm, hinv q (Finset.mem_insert_of_mem hq) m]
      by_cases h : p ∣ m
      · rw [if_pos (hiff.mpr h), if_pos h]
      · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]
    have ih' := ih (fun q hq => hP q (Finset.mem_insert_of_mem hq)) a' ha' hs' hinv'
    have hrp : ∀ m : ℕ, (((p * m : ℕ) : ℝ)) ^ (-x) = t * (m : ℝ) ^ (-x) := by
      intro m
      push_cast
      rw [Real.mul_rpow hp0.le (Nat.cast_nonneg m), ht]
    have hFmul : ∀ m : ℕ, (a (p * m) : ℂ) * χ ((p * m : ℕ) : ZMod k)
        * ((((p * m : ℕ) : ℝ) ^ (-x) : ℝ) : ℂ)
        = z * ((a m : ℂ) * χ (m : ZMod k) * (((m : ℝ) ^ (-x) : ℝ) : ℂ)) := by
      intro m
      rw [hinv p (Finset.mem_insert_self p P) m, hrp m]
      have e1 : ((p * m : ℕ) : ZMod k) = (p : ZMod k) * (m : ZMod k) := by push_cast; ring
      rw [e1, map_mul, hz]
      push_cast
      ring
    have hpeelC := peel (fun m : ℕ => (a m : ℂ) * χ (m : ZMod k) * (((m : ℝ) ^ (-x) : ℝ) : ℂ))
      (char_term_summable χ x a ha hs) p hp.pos z hz1 hFmul
    have hGmul : ∀ m : ℕ, a (p * m) * ((p * m : ℕ) : ℝ) ^ (-x) = t * (a m * (m : ℝ) ^ (-x)) := by
      intro m
      rw [hinv p (Finset.mem_insert_self p P) m, hrp m]
      ring
    have hpeelR := peel (fun m : ℕ => a m * (m : ℝ) ^ (-x)) hs p hp.pos t (ne_of_lt ht1) hGmul
    have eC : ∀ m : ℕ, (if p ∣ m then 0
        else (a m : ℂ) * χ (m : ZMod k) * (((m : ℝ) ^ (-x) : ℝ) : ℂ))
        = (a' m : ℂ) * χ (m : ZMod k) * (((m : ℝ) ^ (-x) : ℝ) : ℂ) := by
      intro m
      rw [ha'm]
      split_ifs <;> simp
    have eR : ∀ m : ℕ, (if p ∣ m then 0 else a m * (m : ℝ) ^ (-x)) = a' m * (m : ℝ) ^ (-x) := by
      intro m
      rw [ha'm]
      split_ifs <;> simp
    rw [tsum_congr eC] at hpeelC
    rw [tsum_congr eR] at hpeelR
    rw [hpeelC, norm_mul, norm_inv, Finset.prod_insert hpP, hpeelR, ← ht, ← hz]
    have hnz : 0 < ‖1 - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hz1))
    have h1t : 0 < 1 - t := by linarith
    calc ‖1 - z‖⁻¹ * ‖∑' m : ℕ, (a' m : ℂ) * χ (m : ZMod k) * (((m : ℝ) ^ (-x) : ℝ) : ℂ)‖
        ≤ ‖1 - z‖⁻¹ * ((∏ q ∈ P, (1 - (q : ℝ) ^ (-x))
            / ‖1 - χ (q : ZMod k) * (((q : ℝ) ^ (-x) : ℝ) : ℂ)‖)
            * ∑' m : ℕ, a' m * (m : ℝ) ^ (-x)) :=
          mul_le_mul_of_nonneg_left ih' (inv_nonneg.mpr hnz.le)
      _ = (1 - t) / ‖1 - z‖ * (∏ q ∈ P, (1 - (q : ℝ) ^ (-x))
            / ‖1 - χ (q : ZMod k) * (((q : ℝ) ^ (-x) : ℝ) : ℂ)‖)
            * ((1 - t)⁻¹ * ∑' m : ℕ, a' m * (m : ℝ) ^ (-x)) := by
          field_simp

lemma euler_ratio_le (ζ : ℂ) (hζ : ‖ζ‖ = 1) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    ((1 - t) / ‖1 - ζ * (t : ℂ)‖) ^ 2 * (1 + 2 * (1 - ζ.re) * t) ≤ 1 := by
  have h2 : ζ.re ^ 2 + ζ.im ^ 2 = 1 := by
    have := Complex.normSq_eq_norm_sq ζ
    rw [hζ, Complex.normSq_apply] at this
    nlinarith
  have h1 : ‖1 - ζ * (t : ℂ)‖ ^ 2 = (1 - t) ^ 2 + 2 * (1 - ζ.re) * t := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hre : (1 - ζ * (t : ℂ)).re = 1 - ζ.re * t := by simp
    have him : (1 - ζ * (t : ℂ)).im = -(ζ.im * t) := by simp
    rw [hre, him]
    nlinarith
  have hre1 : ζ.re ≤ 1 := (Complex.re_le_norm ζ).trans hζ.le
  have hpos : 0 < (1 - t) ^ 2 + 2 * (1 - ζ.re) * t := by
    have : 0 < (1 - t) ^ 2 := by nlinarith
    nlinarith
  rw [div_pow, h1, div_mul_eq_mul_div, div_le_one hpos]
  have h3 : 0 ≤ 2 * (1 - ζ.re) * t := by nlinarith
  have h4 : (1 - t) ^ 2 ≤ 1 := by nlinarith
  nlinarith

lemma prod_ratio_le (ζ : ℂ) (hζ : ‖ζ‖ = 1) (f : ℕ → ℝ) :
    ∀ P : Finset ℕ, (∀ p ∈ P, 0 < f p ∧ f p < 1) →
      (∏ p ∈ P, (1 - f p) / ‖1 - ζ * (f p : ℂ)‖) ^ 2 * (1 + 2 * (1 - ζ.re) * ∑ p ∈ P, f p) ≤ 1 := by
  classical
  have hre1 : ζ.re ≤ 1 := (Complex.re_le_norm ζ).trans hζ.le
  intro P
  induction P using Finset.induction_on with
  | empty => intro _; simp
  | insert q P hqP ih =>
    intro hf
    have hq := hf q (Finset.mem_insert_self q P)
    have ih' := ih (fun p hp => hf p (Finset.mem_insert_of_mem hp))
    have h1 := euler_ratio_le ζ hζ (f q) hq.1 hq.2
    rw [Finset.prod_insert hqP, Finset.sum_insert hqP, mul_pow]
    have hS : 0 ≤ ∑ p ∈ P, f p := Finset.sum_nonneg (fun p hp => (hf p (Finset.mem_insert_of_mem hp)).1.le)
    have hA : 0 ≤ ((1 - f q) / ‖1 - ζ * (f q : ℂ)‖) ^ 2 := sq_nonneg _
    have hB : 0 ≤ (∏ p ∈ P, (1 - f p) / ‖1 - ζ * (f p : ℂ)‖) ^ 2 := sq_nonneg _
    have hη : 0 ≤ 2 * (1 - ζ.re) := by linarith
    have e : 1 + 2 * (1 - ζ.re) * (f q + ∑ p ∈ P, f p)
        ≤ (1 + 2 * (1 - ζ.re) * f q) * (1 + 2 * (1 - ζ.re) * ∑ p ∈ P, f p) := by
      have : 0 ≤ (2 * (1 - ζ.re) * f q) * (2 * (1 - ζ.re) * ∑ p ∈ P, f p) :=
        mul_nonneg (mul_nonneg hη hq.1.le) (mul_nonneg hη hS)
      nlinarith
    calc ((1 - f q) / ‖1 - ζ * (f q : ℂ)‖) ^ 2 * (∏ p ∈ P, (1 - f p) / ‖1 - ζ * (f p : ℂ)‖) ^ 2
          * (1 + 2 * (1 - ζ.re) * (f q + ∑ p ∈ P, f p))
        ≤ ((1 - f q) / ‖1 - ζ * (f q : ℂ)‖) ^ 2 * (∏ p ∈ P, (1 - f p) / ‖1 - ζ * (f p : ℂ)‖) ^ 2
          * ((1 + 2 * (1 - ζ.re) * f q) * (1 + 2 * (1 - ζ.re) * ∑ p ∈ P, f p)) :=
          mul_le_mul_of_nonneg_left e (mul_nonneg hA hB)
      _ = (((1 - f q) / ‖1 - ζ * (f q : ℂ)‖) ^ 2 * (1 + 2 * (1 - ζ.re) * f q))
          * ((∏ p ∈ P, (1 - f p) / ‖1 - ζ * (f p : ℂ)‖) ^ 2
            * (1 + 2 * (1 - ζ.re) * ∑ p ∈ P, f p)) := by ring
      _ ≤ 1 * 1 := mul_le_mul h1 ih' (mul_nonneg hB (by nlinarith)) (by norm_num)
      _ = 1 := one_mul 1

end characters

section classes

/-- Orthogonality: a class sum is at most its share plus the twisted sums. -/
lemma class_sum_le {k : ℕ} [NeZero k] (x : ℝ) (a : ℕ → ℝ) (ha : ∀ m, 0 ≤ a m)
    (hs : Summable (fun m : ℕ => a m * (m : ℝ) ^ (-x))) (ε : ℝ) (hε : 0 ≤ ε)
    (hχ : ∀ χ : DirichletCharacter ℂ k, χ ≠ 1 →
      ‖∑' m : ℕ, (a m : ℂ) * χ (m : ZMod k) * (((m : ℝ) ^ (-x) : ℝ) : ℂ)‖
        ≤ ε * ∑' m : ℕ, a m * (m : ℝ) ^ (-x))
    (β : ZMod k) (hβ : IsUnit β) :
    ∑' m : ℕ, (if (m : ZMod k) = β then a m * (m : ℝ) ^ (-x) else 0)
      ≤ (k.totient : ℝ)⁻¹ * (1 + Fintype.card (DirichletCharacter ℂ k) * ε)
        * ∑' m : ℕ, a m * (m : ℝ) ^ (-x) := by
  classical
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = ∑' m : ℕ, a m * (m : ℝ) ^ (-x) := ⟨_, rfl⟩
  rw [← hD] at hχ ⊢
  have hD0 : 0 ≤ D := by
    rw [hD]
    exact tsum_nonneg (fun m => mul_nonneg (ha m) (Real.rpow_nonneg (Nat.cast_nonneg m) _))
  have hφ : (0 : ℝ) < k.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos k)
  have hφ' : (k.totient : ℂ) ≠ 0 := by exact_mod_cast hφ.ne'
  have hterm : ∀ m : ℕ, (((if (m : ZMod k) = β then a m * (m : ℝ) ^ (-x) else 0 : ℝ)) : ℂ)
      = (k.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ k,
          χ β⁻¹ * ((a m : ℂ) * χ (m : ZMod k) * (((m : ℝ) ^ (-x) : ℝ) : ℂ)) := by
    intro m
    have h1 := DirichletCharacter.sum_char_inv_mul_char_eq ℂ hβ (m : ZMod k)
    have h2 : ∑ χ : DirichletCharacter ℂ k,
          χ β⁻¹ * ((a m : ℂ) * χ (m : ZMod k) * (((m : ℝ) ^ (-x) : ℝ) : ℂ))
        = (∑ χ : DirichletCharacter ℂ k, χ β⁻¹ * χ (m : ZMod k))
          * ((a m : ℂ) * (((m : ℝ) ^ (-x) : ℝ) : ℂ)) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro χ _
      ring
    rw [h2, h1]
    by_cases hm : (m : ZMod k) = β
    · rw [if_pos hm, if_pos hm.symm]
      push_cast
      field_simp
    · rw [if_neg hm, if_neg (fun h => hm h.symm)]
      simp
  have hV : ((∑' m : ℕ, (if (m : ZMod k) = β then a m * (m : ℝ) ^ (-x) else 0) : ℝ) : ℂ)
      = (k.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ k, χ β⁻¹
          * ∑' m : ℕ, (a m : ℂ) * χ (m : ZMod k) * (((m : ℝ) ^ (-x) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum, tsum_congr hterm, tsum_mul_left]
    congr 1
    rw [Summable.tsum_finsetSum]
    · apply Finset.sum_congr rfl
      intro χ _
      rw [tsum_mul_left]
    · intro χ _
      exact (char_term_summable χ x a ha hs).mul_left _
  have hVnn : 0 ≤ ∑' m : ℕ, (if (m : ZMod k) = β then a m * (m : ℝ) ^ (-x) else 0) := by
    apply tsum_nonneg
    intro m
    split_ifs
    · exact mul_nonneg (ha m) (Real.rpow_nonneg (Nat.cast_nonneg m) _)
    · exact le_rfl
  have hnorm := congrArg norm hV
  rw [Complex.norm_real, Real.norm_of_nonneg hVnn] at hnorm
  rw [hnorm, norm_mul, norm_inv, Complex.norm_natCast]
  have hsum : ‖∑ χ : DirichletCharacter ℂ k, χ β⁻¹
        * ∑' m : ℕ, (a m : ℂ) * χ (m : ZMod k) * (((m : ℝ) ^ (-x) : ℝ) : ℂ)‖
      ≤ (1 + Fintype.card (DirichletCharacter ℂ k) * ε) * D := by
    calc ‖∑ χ : DirichletCharacter ℂ k, χ β⁻¹
          * ∑' m : ℕ, (a m : ℂ) * χ (m : ZMod k) * (((m : ℝ) ^ (-x) : ℝ) : ℂ)‖
        ≤ ∑ χ : DirichletCharacter ℂ k, ‖χ β⁻¹
          * ∑' m : ℕ, (a m : ℂ) * χ (m : ZMod k) * (((m : ℝ) ^ (-x) : ℝ) : ℂ)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ χ : DirichletCharacter ℂ k, ((if χ = 1 then D else 0) + ε * D) := by
          apply Finset.sum_le_sum
          intro χ _
          rw [norm_mul]
          have h1 := DirichletCharacter.norm_le_one χ β⁻¹
          have h3 : ‖χ β⁻¹‖ * ‖∑' m : ℕ, (a m : ℂ) * χ (m : ZMod k)
              * (((m : ℝ) ^ (-x) : ℝ) : ℂ)‖
              ≤ ‖∑' m : ℕ, (a m : ℂ) * χ (m : ZMod k) * (((m : ℝ) ^ (-x) : ℝ) : ℂ)‖ := by
            calc _ ≤ 1 * ‖∑' m : ℕ, (a m : ℂ) * χ (m : ZMod k)
                  * (((m : ℝ) ^ (-x) : ℝ) : ℂ)‖ :=
                  mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
              _ = _ := one_mul _
          have hεD : 0 ≤ ε * D := mul_nonneg hε hD0
          by_cases h : χ = 1
          · rw [if_pos h]
            have := char_sum_norm_le χ x a ha hs
            rw [← hD] at this
            linarith
          · rw [if_neg h]
            have := hχ χ h
            linarith
      _ = (1 + Fintype.card (DirichletCharacter ℂ k) * ε) * D := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul]
          simp
          ring
  calc ((k.totient : ℕ) : ℝ)⁻¹ * ‖∑ χ : DirichletCharacter ℂ k, χ β⁻¹
          * ∑' m : ℕ, (a m : ℂ) * χ (m : ZMod k) * (((m : ℝ) ^ (-x) : ℝ) : ℂ)‖
      ≤ ((k.totient : ℕ) : ℝ)⁻¹ * ((1 + Fintype.card (DirichletCharacter ℂ k) * ε) * D) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hφ.le)
    _ = _ := by ring

end classes

section dirdiv

open ArithmeticFunction ArithmeticFunction.vonMangoldt

/-- If `∑ 1/p` converges over a set of primes, then `∑ log p · p^{-x}` over that set is
`O(1) + o(1/(x-1))`. -/
lemma log_sum_le_of_summable (Pr : ℕ → Prop) [DecidablePred Pr] (hPr : ∀ p, Pr p → p.Prime)
    (x : ℝ) (hx : 1 < x) (z : ℕ) (τ : ℝ)
    (hsum : Summable (fun p : ℕ => if Pr p then (1 : ℝ) / p else 0))
    (hz : ∑' p : ℕ, (if Pr p then (1 : ℝ) / p else 0)
        - ∑ p ∈ Finset.range z, (if Pr p then (1 : ℝ) / p else 0) ≤ τ) (Y : ℕ) :
    ∑ p ∈ Finset.range Y, (if Pr p then Real.log p * (p : ℝ) ^ (-x) else 0)
      ≤ ∑ p ∈ Finset.range z, Real.log p + (1 / (x - 1)) * τ := by
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ, g = fun p : ℕ => if Pr p then (1 : ℝ) / p else 0 := ⟨_, rfl⟩
  rw [← hg] at hsum hz
  have hg0 : ∀ p, 0 ≤ g p := by
    intro p
    rw [hg]
    dsimp only
    split_ifs
    · positivity
    · exact le_rfl
  have hδ : 0 < x - 1 := by linarith
  have hterm : ∀ p : ℕ, (if Pr p then Real.log p * (p : ℝ) ^ (-x) else 0)
      ≤ (if p < z then Real.log p else 0) + (1 / (x - 1)) * (if z ≤ p then g p else 0) := by
    intro p
    by_cases hsp : Pr p
    · rw [if_pos hsp]
      have hpp := hPr p hsp
      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hpp.one_le
      have hppos : (0 : ℝ) < p := by linarith
      have hlog : 0 ≤ Real.log p := Real.log_nonneg hp1
      by_cases hpz : p < z
      · rw [if_pos hpz, if_neg (by omega), mul_zero, add_zero]
        have h1 : (p : ℝ) ^ (-x) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hp1 (by linarith)
        calc Real.log p * (p : ℝ) ^ (-x) ≤ Real.log p * 1 := mul_le_mul_of_nonneg_left h1 hlog
          _ = Real.log p := mul_one _
      · rw [if_neg hpz, if_pos (by omega), zero_add]
        have hgp : g p = 1 / (p : ℝ) := by
          rw [hg]
          dsimp only
          rw [if_pos hsp]
        rw [hgp]
        have e : (p : ℝ) ^ (-x) = (p : ℝ) ^ (-(x - 1)) * (p : ℝ)⁻¹ := by
          rw [← Real.rpow_neg_one (p : ℝ), ← Real.rpow_add hppos]
          congr 1
          ring
        have h1 := Real.log_le_rpow_div hppos.le hδ
        have h2 : (p : ℝ) ^ (-(x - 1)) = ((p : ℝ) ^ (x - 1))⁻¹ := Real.rpow_neg hppos.le _
        have h3 : 0 < (p : ℝ) ^ (x - 1) := Real.rpow_pos_of_pos hppos _
        have h4 : Real.log p * (p : ℝ) ^ (-(x - 1)) ≤ 1 / (x - 1) := by
          rw [h2, ← div_eq_mul_inv, div_le_iff₀ h3]
          calc Real.log p ≤ (p : ℝ) ^ (x - 1) / (x - 1) := h1
            _ = 1 / (x - 1) * (p : ℝ) ^ (x - 1) := by ring
        rw [e]
        calc Real.log p * ((p : ℝ) ^ (-(x - 1)) * (p : ℝ)⁻¹)
            = (Real.log p * (p : ℝ) ^ (-(x - 1))) * (p : ℝ)⁻¹ := by ring
          _ ≤ (1 / (x - 1)) * (p : ℝ)⁻¹ := mul_le_mul_of_nonneg_right h4 (by positivity)
          _ = 1 / (x - 1) * (1 / (p : ℝ)) := by ring
    · rw [if_neg hsp]
      have h1 : 0 ≤ (if p < z then Real.log p else 0) := by
        split_ifs
        · exact Real.log_natCast_nonneg p
        · exact le_rfl
      have h2 : 0 ≤ (1 / (x - 1)) * (if z ≤ p then g p else 0) := by
        apply mul_nonneg (by positivity)
        split_ifs
        · exact hg0 p
        · exact le_rfl
      linarith
  have hA : ∑ p ∈ Finset.range Y, (if p < z then Real.log p else 0)
      ≤ ∑ p ∈ Finset.range z, Real.log p := by
    rw [← Finset.sum_filter]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      rw [Finset.mem_filter] at hp
      rw [Finset.mem_range]
      exact hp.2
    · intro p _ _
      exact Real.log_natCast_nonneg p
  have hB : ∑ p ∈ Finset.range Y, (if z ≤ p then g p else 0) ≤ τ := by
    obtain ⟨N, hN⟩ : ∃ N : ℕ, N = max Y z := ⟨_, rfl⟩
    have hN1 : Y ≤ N := by rw [hN]; exact le_max_left _ _
    have hN2 : z ≤ N := by rw [hN]; exact le_max_right _ _
    have e1 : ∀ p : ℕ, (if z ≤ p then g p else 0) + (if p < z then g p else 0) = g p := by
      intro p
      by_cases h : p < z
      · rw [if_neg (by omega), if_pos h, zero_add]
      · rw [if_pos (by omega), if_neg h, add_zero]
    have h1 : ∑ p ∈ Finset.range Y, (if z ≤ p then g p else 0)
        ≤ ∑ p ∈ Finset.range N, (if z ≤ p then g p else 0) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN1)
      intro p _ _
      split_ifs
      · exact hg0 p
      · exact le_rfl
    have h2 : ∑ p ∈ Finset.range z, g p
        = ∑ p ∈ Finset.range N, (if p < z then g p else 0) := by
      rw [← Finset.sum_filter]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext p
      simp only [Finset.mem_range, Finset.mem_filter]
      omega
    have h3 : ∑ p ∈ Finset.range N, (if z ≤ p then g p else 0)
        + ∑ p ∈ Finset.range N, (if p < z then g p else 0) = ∑ p ∈ Finset.range N, g p := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun p _ => e1 p)
    have h4 : ∑ p ∈ Finset.range N, g p ≤ ∑' p, g p :=
      hsum.sum_le_tsum _ (fun p _ => hg0 p)
    linarith
  calc ∑ p ∈ Finset.range Y, (if Pr p then Real.log p * (p : ℝ) ^ (-x) else 0)
      ≤ ∑ p ∈ Finset.range Y, ((if p < z then Real.log p else 0)
          + (1 / (x - 1)) * (if z ≤ p then g p else 0)) :=
        Finset.sum_le_sum (fun p _ => hterm p)
    _ = ∑ p ∈ Finset.range Y, (if p < z then Real.log p else 0)
          + (1 / (x - 1)) * ∑ p ∈ Finset.range Y, (if z ≤ p then g p else 0) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ ∑ p ∈ Finset.range z, Real.log p + (1 / (x - 1)) * τ := by
        have := mul_le_mul_of_nonneg_left hB (by positivity : (0 : ℝ) ≤ 1 / (x - 1))
        linarith

/-- Dirichlet's theorem in the form: `∑ 1/p` diverges over the primes of an invertible class. -/
theorem not_summable_primes_class (N : ℕ) [NeZero N] (a : ZMod N) (ha : IsUnit a) :
    ¬ Summable (fun p : ℕ => if p.Prime ∧ (p : ZMod N) = a then (1 : ℝ) / p else 0) := by
  intro hsum
  obtain ⟨C', hC'⟩ := LSeries_residueClass_lower_bound ha
  have hnp := summable_residueClass_non_primes_div a
  obtain ⟨Cnp, hCnp⟩ : ∃ Cnp : ℝ,
      Cnp = ∑' n : ℕ, (if n.Prime then 0 else residueClass a n) / n := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = (N.totient : ℝ)⁻¹ := ⟨_, rfl⟩
  have hA0 : 0 < A := by
    rw [hA]
    exact inv_pos.mpr (by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos N))
  rw [← hA] at hC'
  obtain ⟨z, hz⟩ : ∃ z : ℕ,
      ∑' p : ℕ, (if p.Prime ∧ (p : ZMod N) = a then (1 : ℝ) / p else 0)
        - ∑ p ∈ Finset.range z, (if p.Prime ∧ (p : ZMod N) = a then (1 : ℝ) / p else 0)
        ≤ A / 2 := by
    have h1 := hsum.hasSum.tendsto_sum_nat
    have h2 := h1.eventually (lt_mem_nhds
      (show ∑' p : ℕ, (if p.Prime ∧ (p : ZMod N) = a then (1 : ℝ) / p else 0) - A / 2
        < ∑' p : ℕ, (if p.Prime ∧ (p : ZMod N) = a then (1 : ℝ) / p else 0) by linarith))
    obtain ⟨z, hz⟩ := h2.exists
    exact ⟨z, by linarith⟩
  obtain ⟨Cz, hCz⟩ : ∃ Cz : ℝ, Cz = ∑ p ∈ Finset.range z, Real.log p := ⟨_, rfl⟩
  have key : ∀ x : ℝ, 1 < x → x ≤ 2 →
      A / (x - 1) - C' ≤ Cnp + Cz + (1 / (x - 1)) * (A / 2) := by
    intro x hx1 hx2
    refine (hC' ⟨hx1, hx2⟩).trans ?_
    apply Real.tsum_le_of_sum_range_le
      (fun n => div_nonneg (residueClass_nonneg a n) (Real.rpow_nonneg (Nat.cast_nonneg n) _))
    intro M
    have hterm : ∀ n : ℕ, residueClass a n / (n : ℝ) ^ x
        ≤ (if n.Prime then 0 else residueClass a n) / n
          + (if n.Prime ∧ (n : ZMod N) = a then Real.log n * (n : ℝ) ^ (-x) else 0) := by
      intro n
      by_cases hn : n.Prime
      · rw [if_pos hn, zero_div, zero_add]
        by_cases hna : (n : ZMod N) = a
        · rw [if_pos ⟨hn, hna⟩]
          have h4 : residueClass a n = Real.log n := by
            rw [residueClass, Set.indicator_of_mem (show n ∈ {m : ℕ | (m : ZMod N) = a} from hna)]
            exact vonMangoldt_apply_prime hn
          rw [h4, Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]
        · rw [if_neg (fun h => hna h.2)]
          have h4 : residueClass a n = 0 := by
            rw [residueClass,
              Set.indicator_of_notMem (show n ∉ {m : ℕ | (m : ZMod N) = a} from hna)]
          rw [h4, zero_div]
      · rw [if_neg hn, if_neg (fun h => hn h.1), add_zero]
        rcases Nat.eq_zero_or_pos n with rfl | hpos
        · simp
        · apply div_le_div_of_nonneg_left (residueClass_nonneg a n) (by exact_mod_cast hpos)
          conv_lhs => rw [← Real.rpow_one n]
          exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hpos) hx1.le
    have h5 : ∑ n ∈ Finset.range M, (if n.Prime then 0 else residueClass a n) / n ≤ Cnp := by
      rw [hCnp]
      refine hnp.sum_le_tsum _ (fun n _ => ?_)
      apply div_nonneg _ (Nat.cast_nonneg n)
      split_ifs
      · exact le_rfl
      · exact residueClass_nonneg a n
    have h6 := log_sum_le_of_summable (fun p : ℕ => p.Prime ∧ (p : ZMod N) = a)
      (fun p h => h.1) x hx1 z (A / 2) hsum hz M
    rw [← hCz] at h6
    calc ∑ n ∈ Finset.range M, residueClass a n / (n : ℝ) ^ x
        ≤ ∑ n ∈ Finset.range M, ((if n.Prime then 0 else residueClass a n) / n
          + (if n.Prime ∧ (n : ZMod N) = a then Real.log n * (n : ℝ) ^ (-x) else 0)) :=
          Finset.sum_le_sum (fun n _ => hterm n)
      _ = ∑ n ∈ Finset.range M, (if n.Prime then 0 else residueClass a n) / n
          + ∑ n ∈ Finset.range M,
            (if n.Prime ∧ (n : ZMod N) = a then Real.log n * (n : ℝ) ^ (-x) else 0) :=
          Finset.sum_add_distrib
      _ ≤ Cnp + Cz + (1 / (x - 1)) * (A / 2) := by linarith
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = max 1 (C' + Cnp + Cz) := ⟨_, rfl⟩
  have hK1 : 1 ≤ K := by rw [hK]; exact le_max_left _ _
  have hK2 : C' + Cnp + Cz ≤ K := by rw [hK]; exact le_max_right _ _
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = min 1 (A / (4 * K)) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by
    rw [hδ]
    exact lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := by rw [hδ]; exact min_le_left _ _
  have hδ2 : δ ≤ A / (4 * K) := by rw [hδ]; exact min_le_right _ _
  have h1 := key (1 + δ) (by linarith) (by linarith)
  rw [show (1 + δ) - 1 = δ by ring] at h1
  have h2 : A / 2 ≤ (C' + Cnp + Cz) * δ := by
    have e : A / δ - C' - (Cnp + Cz + 1 / δ * (A / 2)) = (A / 2 - (C' + Cnp + Cz) * δ) / δ := by
      field_simp
      ring
    have h3 : (A / 2 - (C' + Cnp + Cz) * δ) / δ ≤ 0 := by
      rw [← e]
      linarith
    have h4 : A / 2 - (C' + Cnp + Cz) * δ ≤ 0 := by
      by_contra hneg
      push Not at hneg
      have := div_pos hneg hδ0
      linarith
    linarith
  have h3 : (C' + Cnp + Cz) * δ ≤ K * δ := mul_le_mul_of_nonneg_right hK2 hδ0.le
  have h4 : K * δ ≤ K * (A / (4 * K)) := mul_le_mul_of_nonneg_left hδ2 (by linarith)
  have h5 : K * (A / (4 * K)) = A / 4 := by
    field_simp
  linarith

end dirdiv

section equidist

/-- Many primes `≡ 2 (mod 3)` in a prescribed invertible class modulo `k`, avoiding `E`. -/
lemma exists_primes_class (k : ℕ) [NeZero k] (hk3 : Nat.Coprime 3 k) (β : ZMod k)
    (hβ : IsUnit β) (E : Finset ℕ) (M : ℝ) :
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p % 3 = 2 ∧ (p : ZMod k) = β ∧ p ∉ E)
      ∧ M ≤ ∑ p ∈ P, (1 : ℝ) / p := by
  classical
  have hk0 : 0 < k := NeZero.pos k
  have : NeZero (3 * k) := ⟨by omega⟩
  obtain ⟨x₀, hx3, hxk⟩ : ∃ x₀ : ℕ, x₀ ≡ 2 [MOD 3] ∧ x₀ ≡ β.val [MOD k] :=
    ⟨_, (Nat.chineseRemainder hk3 2 β.val).2⟩
  have hβv : Nat.Coprime β.val k := by
    rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
    exact hβ
  have hcop : Nat.Coprime x₀ (3 * k) := by
    apply Nat.Coprime.mul_right
    · rw [Nat.coprime_iff_gcd_eq_one, hx3.gcd_eq]
      rfl
    · rw [Nat.coprime_iff_gcd_eq_one, hxk.gcd_eq]
      exact hβv
  have ha' : IsUnit ((x₀ : ℕ) : ZMod (3 * k)) := (ZMod.isUnit_iff_coprime x₀ (3 * k)).mpr hcop
  have hns := not_summable_primes_class (3 * k) (x₀ : ZMod (3 * k)) ha'
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ, g = fun p : ℕ =>
      if p.Prime ∧ (p : ZMod (3 * k)) = (x₀ : ZMod (3 * k)) then (1 : ℝ) / p else 0 := ⟨_, rfl⟩
  rw [← hg] at hns
  have hg0 : ∀ p, 0 ≤ g p := by
    intro p
    rw [hg]
    dsimp only
    split_ifs
    · positivity
    · exact le_rfl
  obtain ⟨g', hg'⟩ : ∃ g' : ℕ → ℝ, g' = fun p : ℕ => if p ∈ E then 0 else g p := ⟨_, rfl⟩
  have hg'0 : ∀ p, 0 ≤ g' p := by
    intro p
    rw [hg']
    dsimp only
    split_ifs
    · exact le_rfl
    · exact hg0 p
  have hns' : ¬ Summable g' := by
    intro h
    apply hns
    have hfin : Summable (fun p => if p ∈ E then g p else 0) :=
      summable_of_ne_finset_zero (s := E) (fun p hp => if_neg hp)
    refine (h.add hfin).congr (fun p => ?_)
    rw [hg']
    dsimp only
    split_ifs <;> simp
  have htend := (not_summable_iff_tendsto_nat_atTop_of_nonneg hg'0).mp hns'
  obtain ⟨n, hn⟩ := (htend.eventually (Filter.eventually_ge_atTop M)).exists
  refine ⟨(Finset.range n).filter
    (fun p => (p.Prime ∧ (p : ZMod (3 * k)) = (x₀ : ZMod (3 * k))) ∧ p ∉ E), ?_, ?_⟩
  · intro p hp
    obtain ⟨_, ⟨hpp, hpa⟩, hpE⟩ := Finset.mem_filter.mp hp
    have hmod : p ≡ x₀ [MOD 3 * k] := (ZMod.natCast_eq_natCast_iff p x₀ (3 * k)).mp hpa
    have h3 : p ≡ x₀ [MOD 3] := Nat.ModEq.of_mul_right k hmod
    have hk' : p ≡ x₀ [MOD k] := Nat.ModEq.of_mul_left 3 hmod
    refine ⟨hpp, ?_, ?_, hpE⟩
    · have h4 : p % 3 = 2 % 3 := h3.trans hx3
      omega
    · have h4 := (ZMod.natCast_eq_natCast_iff p β.val k).mpr (hk'.trans hxk)
      rw [h4, ZMod.natCast_zmod_val]
  · refine hn.trans (le_of_eq ?_)
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    rw [hg', hg]
    dsimp only
    by_cases hE : p ∈ E
    · rw [if_pos hE, if_neg (fun h => h.2 hE)]
    · rw [if_neg hE]
      by_cases hc : p.Prime ∧ (p : ZMod (3 * k)) = (x₀ : ZMod (3 * k))
      · rw [if_pos hc, if_pos ⟨hc, hE⟩]
      · rw [if_neg hc, if_neg (fun h => hc h.1)]

/-- For `x` close to `1`, `p ^ (-x) ≥ 1 / (2 p)` uniformly over a finite set. -/
lemma rpow_neg_ge (P : Finset ℕ) :
    ∃ η : ℝ, 0 < η ∧ ∀ p ∈ P, 0 < p → ∀ x : ℝ, 1 < x → x < 1 + η →
      1 / (2 * (p : ℝ)) ≤ (p : ℝ) ^ (-x) := by
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = ∑ p ∈ P, p := ⟨_, rfl⟩
  refine ⟨((B + 1 : ℕ) : ℝ)⁻¹, by positivity, ?_⟩
  intro p hp hp0 x hx1 hx2
  have hpB : p ≤ B := by
    rw [hB]
    exact Finset.single_le_sum (fun i _ => Nat.zero_le i) hp
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp0
  have hppos : (0 : ℝ) < p := by linarith
  have h1 : (p : ℝ) ^ (x - 1) ≤ (p : ℝ) ^ (((B + 1 : ℕ) : ℝ)⁻¹) :=
    Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
  have h2 : (p : ℝ) ^ (((B + 1 : ℕ) : ℝ)⁻¹) ≤ ((2 : ℝ) ^ (B + 1)) ^ (((B + 1 : ℕ) : ℝ)⁻¹) := by
    apply Real.rpow_le_rpow hppos.le _ (by positivity)
    have h3 : p < 2 ^ (B + 1) := lt_of_le_of_lt hpB (lt_trans (Nat.lt_succ_self B) Nat.lt_two_pow_self)
    exact_mod_cast h3.le
  have h4 : ((2 : ℝ) ^ (B + 1)) ^ (((B + 1 : ℕ) : ℝ)⁻¹) = 2 :=
    Real.pow_rpow_inv_natCast (by norm_num) (by omega)
  have h5 : (p : ℝ) ^ (x - 1) ≤ 2 := by
    rw [h4] at h2
    exact h1.trans h2
  have h6 : 0 < (p : ℝ) ^ (x - 1) := Real.rpow_pos_of_pos hppos _
  have e : (p : ℝ) ^ (-x) = ((p : ℝ) ^ (x - 1))⁻¹ * (p : ℝ)⁻¹ := by
    rw [← Real.rpow_neg hppos.le, ← Real.rpow_neg_one (p : ℝ), ← Real.rpow_add hppos]
    congr 1
    ring
  rw [e, one_div, mul_inv]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact inv_anti₀ h6 h5

/-- Equidistribution in the invertible classes modulo `k` (logarithmic density) for every
nonnegative weight invariant under multiplication by suitable primes `≡ 2 (mod 3)`. -/
lemma equidist (k : ℕ) [NeZero k] (hk3 : Nat.Coprime 3 k) (E : Finset ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ (P : Finset ℕ) (η : ℝ), 0 < η ∧ (∀ p ∈ P, p.Prime ∧ p % 3 = 2 ∧ p ∉ E) ∧
      ∀ x : ℝ, 1 < x → x < 1 + η → ∀ a : ℕ → ℝ, (∀ m, 0 ≤ a m) →
        Summable (fun m : ℕ => a m * (m : ℝ) ^ (-x)) → (∀ p ∈ P, ∀ m, a (p * m) = a m) →
        ∀ β : ZMod k, IsUnit β →
          ∑' m : ℕ, (if (m : ZMod k) = β then a m * (m : ℝ) ^ (-x) else 0)
            ≤ (1 + ε) / k.totient * ∑' m : ℕ, a m * (m : ℝ) ^ (-x) := by
  classical
  obtain ⟨Nχ, hNχ⟩ : ∃ Nχ : ℕ, Nχ = Fintype.card (DirichletCharacter ℂ k) := ⟨_, rfl⟩
  have hNpos : 0 < Nχ := by
    rw [hNχ]
    exact Fintype.card_pos
  have hNposR : (0 : ℝ) < Nχ := by exact_mod_cast hNpos
  obtain ⟨ε', hε'⟩ : ∃ ε' : ℝ, ε' = ε / Nχ := ⟨_, rfl⟩
  have hε'0 : 0 < ε' := by rw [hε']; positivity
  have hchoice : ∀ χ : DirichletCharacter ℂ k, ∃ Pχ : Finset ℕ,
      (∀ p ∈ Pχ, p.Prime ∧ p % 3 = 2 ∧ p ∉ E) ∧
      (χ ≠ 1 → ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ (∀ p ∈ Pχ, χ (p : ZMod k) = ζ)
        ∧ 1 ≤ ε' ^ 2 * (1 + (1 - ζ.re) * ∑ p ∈ Pχ, (1 : ℝ) / p)) := by
    intro χ
    by_cases hχ : χ = 1
    · exact ⟨∅, by simp, fun h => absurd hχ h⟩
    · obtain ⟨u, hu⟩ := MulChar.ne_one_iff.mp hχ
      have hnorm : ‖χ (u : ZMod k)‖ = 1 := DirichletCharacter.unit_norm_eq_one χ u
      have hre : (χ (u : ZMod k)).re < 1 := by
        rcases lt_or_eq_of_le ((Complex.re_le_norm _).trans hnorm.le) with h | h
        · exact h
        · exfalso
          apply hu
          have h2 := Complex.normSq_eq_norm_sq (χ (u : ZMod k))
          rw [hnorm, Complex.normSq_apply, h] at h2
          have him : (χ (u : ZMod k)).im = 0 := by nlinarith
          exact Complex.ext (by simpa using h) (by simpa using him)
      obtain ⟨Pχ, hP1, hP2⟩ := exists_primes_class k hk3 (u : ZMod k) u.isUnit E
        (1 / ε' ^ 2 / (1 - (χ (u : ZMod k)).re))
      refine ⟨Pχ, fun p hp => ⟨(hP1 p hp).1, (hP1 p hp).2.1, (hP1 p hp).2.2.2⟩, fun _ => ?_⟩
      refine ⟨χ (u : ZMod k), hnorm, fun p hp => by rw [(hP1 p hp).2.2.1], ?_⟩
      have hpos : 0 < 1 - (χ (u : ZMod k)).re := by linarith
      have h3 : 1 / ε' ^ 2 ≤ (1 - (χ (u : ZMod k)).re) * ∑ p ∈ Pχ, (1 : ℝ) / p := by
        have := mul_le_mul_of_nonneg_left hP2 hpos.le
        have e : (1 - (χ (u : ZMod k)).re) * (1 / ε' ^ 2 / (1 - (χ (u : ZMod k)).re))
            = 1 / ε' ^ 2 := by field_simp
        linarith
      have h4 : ε' ^ 2 * (1 / ε' ^ 2) = 1 := by field_simp
      have h5 : 0 < ε' ^ 2 := by positivity
      nlinarith
  choose Pf hPf using hchoice
  obtain ⟨P, hPdef⟩ : ∃ P : Finset ℕ, P = Finset.univ.biUnion Pf := ⟨_, rfl⟩
  have hsub : ∀ χ, Pf χ ⊆ P := by
    intro χ p hp
    rw [hPdef, Finset.mem_biUnion]
    exact ⟨χ, Finset.mem_univ _, hp⟩
  have hPprop : ∀ p ∈ P, p.Prime ∧ p % 3 = 2 ∧ p ∉ E := by
    intro p hp
    rw [hPdef, Finset.mem_biUnion] at hp
    obtain ⟨χ, _, hpχ⟩ := hp
    exact (hPf χ).1 p hpχ
  obtain ⟨η, hη, hηb⟩ := rpow_neg_ge P
  refine ⟨P, η, hη, hPprop, ?_⟩
  intro x hx1 hx2 a ha hs hinv β hβ
  have hφ : (0 : ℝ) < k.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos k)
  have hD0 : 0 ≤ ∑' m : ℕ, a m * (m : ℝ) ^ (-x) :=
    tsum_nonneg (fun m => mul_nonneg (ha m) (Real.rpow_nonneg (Nat.cast_nonneg m) _))
  have hχbound : ∀ χ : DirichletCharacter ℂ k, χ ≠ 1 →
      ‖∑' m : ℕ, (a m : ℂ) * χ (m : ZMod k) * (((m : ℝ) ^ (-x) : ℝ) : ℂ)‖
        ≤ ε' * ∑' m : ℕ, a m * (m : ℝ) ^ (-x) := by
    intro χ hχ
    obtain ⟨ζ, hζ, hζp, hbig⟩ := (hPf χ).2 hχ
    have h1 := char_sum_le χ x hx1 (Pf χ) (fun p hp => ((hPf χ).1 p hp).1) a ha hs
      (fun p hp m => hinv p (hsub χ hp) m)
    have hf : ∀ p ∈ Pf χ, 0 < (p : ℝ) ^ (-x) ∧ (p : ℝ) ^ (-x) < 1 := by
      intro p hp
      have hpp := ((hPf χ).1 p hp).1
      have hp1 : (1 : ℝ) < p := by exact_mod_cast hpp.one_lt
      exact ⟨Real.rpow_pos_of_pos (by linarith) _,
        Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)⟩
    have h2 := prod_ratio_le ζ hζ (fun p : ℕ => (p : ℝ) ^ (-x)) (Pf χ) hf
    have hprodeq : ∏ p ∈ Pf χ, (1 - (p : ℝ) ^ (-x))
          / ‖1 - χ (p : ZMod k) * (((p : ℝ) ^ (-x) : ℝ) : ℂ)‖
        = ∏ p ∈ Pf χ, (1 - (p : ℝ) ^ (-x)) / ‖1 - ζ * (((p : ℝ) ^ (-x) : ℝ) : ℂ)‖ := by
      apply Finset.prod_congr rfl
      intro p hp
      rw [hζp p hp]
    rw [hprodeq] at h1
    obtain ⟨Pi0, hPi0⟩ : ∃ Pi0 : ℝ, Pi0 = ∏ p ∈ Pf χ, (1 - (p : ℝ) ^ (-x))
        / ‖1 - ζ * (((p : ℝ) ^ (-x) : ℝ) : ℂ)‖ := ⟨_, rfl⟩
    rw [← hPi0] at h1 h2
    have hPi00 : 0 ≤ Pi0 := by
      rw [hPi0]
      apply Finset.prod_nonneg
      intro p hp
      exact div_nonneg (by linarith [(hf p hp).2]) (norm_nonneg _)
    have hre1 : ζ.re ≤ 1 := (Complex.re_le_norm ζ).trans hζ.le
    have hsum : ∑ p ∈ Pf χ, (1 : ℝ) / p ≤ 2 * ∑ p ∈ Pf χ, (p : ℝ) ^ (-x) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro p hp
      have hpp := ((hPf χ).1 p hp).1
      have := hηb p (hsub χ hp) hpp.pos x hx1 hx2
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
      have e : (1 : ℝ) / p = 2 * (1 / (2 * (p : ℝ))) := by field_simp
      rw [e]
      linarith
    have hT : 1 + (1 - ζ.re) * ∑ p ∈ Pf χ, (1 : ℝ) / p
        ≤ 1 + 2 * (1 - ζ.re) * ∑ p ∈ Pf χ, (p : ℝ) ^ (-x) := by
      have := mul_le_mul_of_nonneg_left hsum (by linarith : (0 : ℝ) ≤ 1 - ζ.re)
      linarith
    have hTpos : 0 < 1 + (1 - ζ.re) * ∑ p ∈ Pf χ, (1 : ℝ) / p := by
      have : 0 ≤ (1 - ζ.re) * ∑ p ∈ Pf χ, (1 : ℝ) / p :=
        mul_nonneg (by linarith) (Finset.sum_nonneg (fun p _ => by positivity))
      linarith
    have h3 : Pi0 ^ 2 * (1 + (1 - ζ.re) * ∑ p ∈ Pf χ, (1 : ℝ) / p) ≤ 1 :=
      (mul_le_mul_of_nonneg_left hT (sq_nonneg Pi0)).trans h2
    have h4 : Pi0 ^ 2 ≤ ε' ^ 2 := by
      by_contra hneg
      push Not at hneg
      have := mul_lt_mul_of_pos_right hneg hTpos
      linarith
    have h5 : Pi0 ≤ ε' := (pow_le_pow_iff_left₀ hPi00 hε'0.le two_ne_zero).mp h4
    exact h1.trans (mul_le_mul_of_nonneg_right h5 hD0)
  have h6 := class_sum_le x a ha hs ε' hε'0.le hχbound β hβ
  rw [← hNχ] at h6
  have e : ((k.totient : ℕ) : ℝ)⁻¹ * (1 + (Nχ : ℝ) * ε') = (1 + ε) / k.totient := by
    rw [hε']
    field_simp
  rw [e] at h6
  exact h6

end equidist
