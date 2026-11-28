
section roots

/-- Cube roots of `c` modulo `d`, as natural numbers below `d`. -/
def rootsMod (c : ℤ) (d : ℕ) : Finset ℕ :=
  (Finset.range d).filter (fun r => (d : ℤ) ∣ (r : ℤ) ^ 3 - c)

/-- Number of cube roots of `c` modulo `d`. -/
def nu (c : ℤ) (d : ℕ) : ℕ := (rootsMod c d).card

lemma mem_rootsMod (c : ℤ) (d r : ℕ) :
    r ∈ rootsMod c d ↔ r < d ∧ (d : ℤ) ∣ (r : ℤ) ^ 3 - c := by
  simp [rootsMod]

lemma dvd_cube_sub_congr (k a b c : ℤ) (h : k ∣ a - b) : k ∣ a ^ 3 - c ↔ k ∣ b ^ 3 - c := by
  apply dvd_iff_dvd_of_dvd_sub
  have e : a ^ 3 - c - (b ^ 3 - c) = (a - b) * (a ^ 2 + a * b + b ^ 2) := by ring
  rw [e]
  exact dvd_mul_of_dvd_left h _

lemma natCast_mod_sub (r k : ℕ) : (k : ℤ) ∣ ((r % k : ℕ) : ℤ) - (r : ℤ) := by
  refine ⟨-((r / k : ℕ) : ℤ), ?_⟩
  have h3 : ((r % k : ℕ) : ℤ) + (k : ℤ) * ((r / k : ℕ) : ℤ) = (r : ℤ) := by
    exact_mod_cast Nat.mod_add_div r k
  linarith

lemma mod_mem_rootsMod (c : ℤ) (k n r : ℕ) (hk : 0 < k) (hkn : k ∣ n) (hr : r ∈ rootsMod c n) :
    r % k ∈ rootsMod c k := by
  rw [mem_rootsMod] at hr ⊢
  refine ⟨Nat.mod_lt r hk, ?_⟩
  have h1 : (k : ℤ) ∣ (r : ℤ) ^ 3 - c := dvd_trans (by exact_mod_cast hkn) hr.2
  exact (dvd_cube_sub_congr _ _ _ c (natCast_mod_sub r k)).mpr h1

lemma eq_of_modEq_of_lt {n a b : ℕ} (h : a ≡ b [MOD n]) (ha : a < n) (hb : b < n) : a = b := by
  have h' : a % n = b % n := h
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h'

/-- Chinese remainder theorem for the cube roots. -/
lemma crt_roots (c : ℤ) (k m : ℕ) (hk : 0 < k) (hm : 0 < m) (hcop : Nat.Coprime k m)
    (f : ℕ → ℕ → ℂ) :
    ∑ r ∈ rootsMod c (k * m), f (r % k) (r % m)
      = ∑ r₁ ∈ rootsMod c k, ∑ r₂ ∈ rootsMod c m, f r₁ r₂ := by
  rw [← Finset.sum_product']
  apply Finset.sum_bij (fun r _ => (r % k, r % m))
  · intro r hr
    rw [Finset.mem_product]
    exact ⟨mod_mem_rootsMod c k (k * m) r hk (dvd_mul_right k m) hr,
      mod_mem_rootsMod c m (k * m) r hm (dvd_mul_left m k) hr⟩
  · intro r hr r' hr' h
    rw [Prod.mk.injEq] at h
    have h1 : r ≡ r' [MOD k] := h.1
    have h2 : r ≡ r' [MOD m] := h.2
    have h3 : r ≡ r' [MOD k * m] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h1, h2⟩
    exact eq_of_modEq_of_lt h3 ((mem_rootsMod _ _ _).mp hr).1 ((mem_rootsMod _ _ _).mp hr').1
  · rintro ⟨r₁, r₂⟩ h12
    rw [Finset.mem_product] at h12
    obtain ⟨h1, h2⟩ := h12
    rw [mem_rootsMod] at h1 h2
    have hxlt := Nat.chineseRemainder_lt_mul hcop r₁ r₂ hk.ne' hm.ne'
    have hx1 : ((Nat.chineseRemainder hcop r₁ r₂ : ℕ)) ≡ r₁ [MOD k] :=
      (Nat.chineseRemainder hcop r₁ r₂).2.1
    have hx2 : ((Nat.chineseRemainder hcop r₁ r₂ : ℕ)) ≡ r₂ [MOD m] :=
      (Nat.chineseRemainder hcop r₁ r₂).2.2
    obtain ⟨x, hx⟩ : ∃ x : ℕ, x = (Nat.chineseRemainder hcop r₁ r₂ : ℕ) := ⟨_, rfl⟩
    rw [← hx] at hxlt hx1 hx2
    have e1 : x % k = r₁ := by
      have h' : x % k = r₁ % k := hx1
      rwa [Nat.mod_eq_of_lt h1.1] at h'
    have e2 : x % m = r₂ := by
      have h' : x % m = r₂ % m := hx2
      rwa [Nat.mod_eq_of_lt h2.1] at h'
    refine ⟨x, ?_, by rw [e1, e2]⟩
    rw [mem_rootsMod]
    refine ⟨hxlt, ?_⟩
    have d1 : (k : ℤ) ∣ (x : ℤ) ^ 3 - c :=
      (dvd_cube_sub_congr _ _ _ c (Nat.modEq_iff_dvd.mp hx1)).mp h1.2
    have d2 : (m : ℤ) ∣ (x : ℤ) ^ 3 - c :=
      (dvd_cube_sub_congr _ _ _ c (Nat.modEq_iff_dvd.mp hx2)).mp h2.2
    have hcopZ : IsCoprime (k : ℤ) (m : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
    push_cast
    exact hcopZ.mul_dvd d1 d2
  · intro r hr
    rfl

lemma nu_mul (c : ℤ) (k m : ℕ) (hk : 0 < k) (hm : 0 < m) (hcop : Nat.Coprime k m) :
    nu c (k * m) = nu c k * nu c m := by
  have h := crt_roots c k m hk hm hcop (fun _ _ => 1)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
  unfold nu
  exact_mod_cast h

/-- `e(t) = exp(2πi t)`. -/
noncomputable def ee (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * t)

lemma ee_add (s t : ℝ) : ee (s + t) = ee s * ee t := by
  unfold ee
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma ee_int (n : ℤ) : ee (n : ℝ) = 1 := by
  unfold ee
  rw [← Complex.exp_int_mul_two_pi_mul_I n]
  congr 1
  push_cast
  ring

lemma norm_ee (t : ℝ) : ‖ee t‖ = 1 := by
  unfold ee
  have e : (2 * Real.pi * Complex.I * t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [e, Complex.norm_exp_ofReal_mul_I]

lemma ee_eq_of_sub_int (s t : ℝ) (n : ℤ) (h : s - t = n) : ee s = ee t := by
  have e : s = t + n := by linarith
  rw [e, ee_add, ee_int, mul_one]

lemma conj_ee (t : ℝ) : (starRingEnd ℂ) (ee t) = ee (-t) := by
  unfold ee
  rw [← Complex.exp_conj]
  congr 1
  have e : (2 * Real.pi * Complex.I * t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [e, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

/-- Exponential sum over the cube roots of `c` modulo `d`. -/
noncomputable def Sx (c : ℤ) (a : ℤ) (d : ℕ) : ℂ :=
  ∑ r ∈ rootsMod c d, ee ((a : ℝ) * r / d)

lemma norm_Sx_le (c a : ℤ) (d : ℕ) : ‖Sx c a d‖ ≤ nu c d := by
  unfold Sx nu
  calc ‖∑ r ∈ rootsMod c d, ee ((a : ℝ) * r / d)‖
      ≤ ∑ r ∈ rootsMod c d, ‖ee ((a : ℝ) * r / d)‖ := norm_sum_le _ _
    _ = ((rootsMod c d).card : ℝ) := by simp [norm_ee]

/-- The exponential sum only depends on `a` modulo `d`. -/
lemma Sx_congr (c : ℤ) (a a' : ℤ) (d : ℕ) (hd : 0 < d) (h : (d : ℤ) ∣ a - a') :
    Sx c a d = Sx c a' d := by
  unfold Sx
  apply Finset.sum_congr rfl
  intro r _
  obtain ⟨u, hu⟩ := h
  apply ee_eq_of_sub_int _ _ (u * r)
  have hd' : (d : ℝ) ≠ 0 := by positivity
  have hu' : (a : ℝ) - a' = d * u := by exact_mod_cast hu
  push_cast
  field_simp
  linear_combination (r : ℝ) * hu'

/-- Multiplicativity of the exponential sums. -/
lemma Sx_crt (c : ℤ) (k m : ℕ) (hk : 0 < k) (hm : 0 < m) (hcop : Nat.Coprime k m)
    (a a₁ a₂ : ℤ) (h1 : (k : ℤ) ∣ a₁ * m - a) (h2 : (m : ℤ) ∣ a₂ * k - a) :
    Sx c a (k * m) = Sx c a₁ k * Sx c a₂ m := by
  unfold Sx
  rw [Finset.sum_mul_sum,
    ← crt_roots c k m hk hm hcop (fun r₁ r₂ => ee ((a₁ : ℝ) * r₁ / k) * ee ((a₂ : ℝ) * r₂ / m))]
  apply Finset.sum_congr rfl
  intro r _
  rw [← ee_add]
  have hcopZ : IsCoprime (k : ℤ) (m : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
  have hrk : (r : ℤ) = ((r % k : ℕ) : ℤ) + (k : ℤ) * ((r / k : ℕ) : ℤ) := by
    exact_mod_cast (Nat.mod_add_div r k).symm
  have hrm : (r : ℤ) = ((r % m : ℕ) : ℤ) + (m : ℤ) * ((r / m : ℕ) : ℤ) := by
    exact_mod_cast (Nat.mod_add_div r m).symm
  obtain ⟨u, hu⟩ := h1
  obtain ⟨v, hv⟩ := h2
  have d1 : (k : ℤ) ∣ a * r - (a₁ * ((r % k : ℕ) : ℤ) * m + a₂ * ((r % m : ℕ) : ℤ) * k) := by
    refine ⟨-r * u + a₁ * m * ((r / k : ℕ) : ℤ) - a₂ * ((r % m : ℕ) : ℤ), ?_⟩
    linear_combination (-(r : ℤ)) * hu + (a₁ * m) * hrk
  have d2 : (m : ℤ) ∣ a * r - (a₁ * ((r % k : ℕ) : ℤ) * m + a₂ * ((r % m : ℕ) : ℤ) * k) := by
    refine ⟨-r * v + a₂ * k * ((r / m : ℕ) : ℤ) - a₁ * ((r % k : ℕ) : ℤ), ?_⟩
    linear_combination (-(r : ℤ)) * hv + (a₂ * k) * hrm
  obtain ⟨n, hn⟩ := hcopZ.mul_dvd d1 d2
  apply ee_eq_of_sub_int _ _ n
  have hk' : (k : ℝ) ≠ 0 := by positivity
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have hn' := congrArg (Int.cast : ℤ → ℝ) hn
  simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast] at hn'
  push_cast
  field_simp
  linear_combination hn'

lemma norm_Sx_mul_le (c : ℤ) (k m : ℕ) (hk : 0 < k) (hm : 0 < m) (hcop : Nat.Coprime k m)
    (a a₁ : ℤ) (h1 : (k : ℤ) ∣ a₁ * m - a) :
    ‖Sx c a (k * m)‖ ≤ ‖Sx c a₁ k‖ * nu c m := by
  have hcopZ : IsCoprime (k : ℤ) (m : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
  obtain ⟨u, v, huv⟩ := hcopZ
  have h2 : (m : ℤ) ∣ (a * u) * k - a := ⟨-(a * v), by linear_combination a * huv⟩
  rw [Sx_crt c k m hk hm hcop a a₁ (a * u) h1 h2, norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_Sx_le c _ m) (norm_nonneg _)

lemma sum_ee_range (k : ℕ) (hk : 0 < k) (t : ℤ) :
    ∑ b ∈ Finset.range k, ee ((b : ℝ) * t / k) = if (k : ℤ) ∣ t then (k : ℂ) else 0 := by
  have hk' : (k : ℝ) ≠ 0 := by positivity
  obtain ⟨z, hz⟩ : ∃ z : ℂ, z = ee ((t : ℝ) / k) := ⟨_, rfl⟩
  have hpow : ∀ b : ℕ, ee ((b : ℝ) * t / k) = z ^ b := by
    intro b
    rw [hz]
    unfold ee
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp_rw [hpow]
  have hzk : z ^ k = 1 := by
    rw [← hpow k]
    have e : (k : ℝ) * t / k = (t : ℝ) := by field_simp
    rw [e, ee_int]
  split_ifs with hdvd
  · obtain ⟨u, hu⟩ := hdvd
    have hz1 : z = 1 := by
      rw [hz, hu]
      push_cast
      have e : (k : ℝ) * u / k = (u : ℝ) := by field_simp
      rw [e, ee_int]
    rw [hz1]
    simp
  · have hz1 : z ≠ 1 := by
      intro h1
      rw [hz] at h1
      unfold ee at h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨n, hn⟩ := h1
      apply hdvd
      refine ⟨n, ?_⟩
      have h2 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero]
      have h3 : (((t : ℝ) / k : ℝ) : ℂ) = (n : ℂ) := by
        apply mul_left_cancel₀ h2
        rw [hn]
        ring
      have h4 : (t : ℝ) / k = n := by exact_mod_cast h3
      have h5 : (t : ℝ) = k * n := by
        field_simp at h4
        linarith
      exact_mod_cast h5
    rw [geom_sum_eq hz1, hzk, sub_self, zero_div]

/-- Second moment of the exponential sums over all frequencies. -/
lemma second_moment (c : ℤ) (k : ℕ) (hk : 0 < k) :
    ∑ b ∈ Finset.range k, ‖Sx c b k‖ ^ 2 = (k : ℝ) * nu c k := by
  have hk' : (k : ℝ) ≠ 0 := by positivity
  have h1 : ∀ b : ℕ, ((‖Sx c b k‖ ^ 2 : ℝ) : ℂ)
      = ∑ r ∈ rootsMod c k, ∑ r' ∈ rootsMod c k,
          ee ((b : ℝ) * (((r : ℤ) - (r' : ℤ) : ℤ) : ℝ) / k) := by
    intro b
    push_cast
    rw [← Complex.mul_conj']
    unfold Sx
    rw [map_sum, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro r' _
    rw [conj_ee, ← ee_add]
    congr 1
    push_cast
    ring
  have h2 : ((∑ b ∈ Finset.range k, ‖Sx c b k‖ ^ 2 : ℝ) : ℂ) = (((k : ℝ) * nu c k : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h3 : ∀ r ∈ rootsMod c k, ∑ b ∈ Finset.range k, ∑ r' ∈ rootsMod c k,
        ee ((b : ℝ) * (((r : ℤ) - (r' : ℤ) : ℤ) : ℝ) / k) = (k : ℂ) := by
      intro r hr
      rw [Finset.sum_comm]
      simp_rw [sum_ee_range k hk]
      rw [Finset.sum_eq_single r]
      · simp
      · intro r' hr' hne
        rw [if_neg]
        intro hdvd
        apply hne
        have h4 : r' ≡ r [MOD k] := Nat.modEq_iff_dvd.mpr hdvd
        exact eq_of_modEq_of_lt h4 ((mem_rootsMod _ _ _).mp hr').1 ((mem_rootsMod _ _ _).mp hr).1
      · intro h
        exact absurd hr h
    rw [Finset.sum_congr rfl h3, Finset.sum_const, nsmul_eq_mul]
    unfold nu
    push_cast
    ring
  exact_mod_cast h2

end roots

section fibers

lemma not_dvd_root (c : ℤ) (p : ℕ) (hpc : ¬ (p : ℤ) ∣ c) (r : ℤ)
    (h : (p : ℤ) ∣ r ^ 3 - c) : ¬ (p : ℤ) ∣ r := by
  intro hr
  apply hpc
  have h3 : (p : ℤ) ∣ r ^ 3 := dvd_pow hr three_ne_zero
  have := dvd_sub h3 h
  simpa using this

/-- Hensel step: if `p ∣ d` and `p ∤ 3c`, every root modulo `d` has exactly one lift modulo `p d`. -/
lemma nu_prime_mul_of_dvd (c : ℤ) (p d : ℕ) (hp : p.Prime) (hp3c : ¬ (p : ℤ) ∣ 3 * c)
    (hd : 0 < d) (hpd : p ∣ d) : nu c (p * d) = nu c d := by
  have hp3 : ¬ (p : ℤ) ∣ 3 := fun h => hp3c (dvd_mul_of_dvd_left h c)
  have hpc : ¬ (p : ℤ) ∣ c := fun h => hp3c (dvd_mul_of_dvd_right h 3)
  have hpp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  obtain ⟨d', hd'⟩ := hpd
  have hd'Z : (d : ℤ) = (p : ℤ) * (d' : ℤ) := by exact_mod_cast hd'
  have hpdZ : (p : ℤ) ∣ (d : ℤ) := ⟨d', hd'Z⟩
  unfold nu
  apply Finset.card_bij (fun r _ => r % d)
  · intro r hr
    exact mod_mem_rootsMod c d (p * d) r hd (dvd_mul_left d p) hr
  · intro r hr r' hr' h
    rw [mem_rootsMod] at hr hr'
    have hmod : (d : ℤ) ∣ (r' : ℤ) - r := Nat.modEq_iff_dvd.mp (show r ≡ r' [MOD d] from h)
    obtain ⟨j, hj⟩ := hmod
    have hr'eq : (r' : ℤ) = r + d * j := by linarith
    have h1 : ((p * d : ℕ) : ℤ) ∣ (r' : ℤ) ^ 3 - (r : ℤ) ^ 3 := by
      have := dvd_sub hr'.2 hr.2
      have e : (r' : ℤ) ^ 3 - c - ((r : ℤ) ^ 3 - c) = (r' : ℤ) ^ 3 - (r : ℤ) ^ 3 := by ring
      rwa [e] at this
    have h2 : ((p * d : ℕ) : ℤ) ∣ (d : ℤ) ^ 2 * (3 * r * j ^ 2 + d * j ^ 3) := by
      refine dvd_mul_of_dvd_left ⟨(d' : ℤ), ?_⟩ _
      push_cast
      rw [hd'Z]
      ring
    have h3 : ((p * d : ℕ) : ℤ) ∣ 3 * (r : ℤ) ^ 2 * d * j := by
      have e : (r' : ℤ) ^ 3 - (r : ℤ) ^ 3
          = 3 * (r : ℤ) ^ 2 * d * j + (d : ℤ) ^ 2 * (3 * r * j ^ 2 + d * j ^ 3) := by
        rw [hr'eq]
        ring
      rw [e] at h1
      exact (dvd_add_left h2).mp h1
    have h4 : (p : ℤ) ∣ 3 * (r : ℤ) ^ 2 * j := by
      have e1 : ((p * d : ℕ) : ℤ) = (d : ℤ) * p := by push_cast; ring
      have e2 : 3 * (r : ℤ) ^ 2 * d * j = (d : ℤ) * (3 * (r : ℤ) ^ 2 * j) := by ring
      rw [e1, e2] at h3
      exact (mul_dvd_mul_iff_left (by exact_mod_cast hd.ne')).mp h3
    have hpr : ¬ (p : ℤ) ∣ (r : ℤ) :=
      not_dvd_root c p hpc r (dvd_trans (by push_cast; exact dvd_mul_right _ _) hr.2)
    have h5 : (p : ℤ) ∣ j := by
      rcases hpp.dvd_or_dvd h4 with h | h
      · rcases hpp.dvd_or_dvd h with h | h
        · exact absurd h hp3
        · exact absurd (hpp.dvd_of_dvd_pow h) hpr
      · exact h
    obtain ⟨j', hj'⟩ := h5
    have h6 : ((p * d : ℕ) : ℤ) ∣ (r' : ℤ) - r := ⟨j', by rw [hj, hj']; push_cast; ring⟩
    exact eq_of_modEq_of_lt (Nat.modEq_iff_dvd.mpr h6) hr.1 hr'.1
  · intro r₀ hr₀
    rw [mem_rootsMod] at hr₀
    obtain ⟨κ, hκ⟩ := hr₀.2
    have hpr : ¬ (p : ℤ) ∣ (r₀ : ℤ) := not_dvd_root c p hpc r₀ (dvd_trans hpdZ hr₀.2)
    have hcop : IsCoprime (p : ℤ) (3 * (r₀ : ℤ) ^ 2) := by
      rw [Prime.coprime_iff_not_dvd hpp]
      intro h
      rcases hpp.dvd_or_dvd h with h | h
      · exact hp3 h
      · exact hpr (hpp.dvd_of_dvd_pow h)
    obtain ⟨v, u, huv⟩ := hcop
    have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hppos : (0 : ℤ) < p := by exact_mod_cast hp.pos
    have hi0 : 0 ≤ (-κ * u) % (p : ℤ) := Int.emod_nonneg _ hp0
    have hilt : (-κ * u) % (p : ℤ) < p := Int.emod_lt_of_pos _ hppos
    obtain ⟨i, hi⟩ : ∃ i : ℕ, (i : ℤ) = (-κ * u) % (p : ℤ) :=
      ⟨((-κ * u) % (p : ℤ)).toNat, Int.toNat_of_nonneg hi0⟩
    have hip : i < p := by
      have : (i : ℤ) < p := by rw [hi]; exact hilt
      exact_mod_cast this
    have hq : (i : ℤ) + (p : ℤ) * ((-κ * u) / (p : ℤ)) = -κ * u := by
      rw [hi, Int.emod_def]
      ring
    obtain ⟨q, hq'⟩ : ∃ q : ℤ, q = (-κ * u) / (p : ℤ) := ⟨_, rfl⟩
    rw [← hq'] at hq
    have hw : κ + 3 * (r₀ : ℤ) ^ 2 * i = (p : ℤ) * (κ * v - 3 * (r₀ : ℤ) ^ 2 * q) := by
      linear_combination (3 * (r₀ : ℤ) ^ 2) * hq - κ * huv
    refine ⟨r₀ + d * i, ?_, ?_⟩
    · rw [mem_rootsMod]
      refine ⟨?_, ?_⟩
      · calc r₀ + d * i < d + d * i := by omega
          _ = d * (i + 1) := by ring
          _ ≤ d * p := Nat.mul_le_mul_left d (by omega)
          _ = p * d := mul_comm _ _
      · refine ⟨(κ * v - 3 * (r₀ : ℤ) ^ 2 * q)
          + (d' : ℤ) * (3 * (r₀ : ℤ) * (i : ℤ) ^ 2 + (d : ℤ) * (i : ℤ) ^ 3), ?_⟩
        push_cast
        linear_combination hκ + (d : ℤ) * hw
          + ((d : ℤ) * (3 * (r₀ : ℤ) * (i : ℤ) ^ 2 + (d : ℤ) * (i : ℤ) ^ 3)) * hd'Z
    · show (r₀ + d * i) % d = r₀
      rw [Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt hr₀.1

lemma pow_key (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 2) (x : ZMod p) :
    x ^ (3 * (2 * (p / 3) + 1)) = x := by
  have h1 : 3 * (2 * (p / 3) + 1) = p + (p - 1) := by
    have := hp.out.two_le
    omega
  rw [h1, pow_add, ZMod.pow_card]
  have h2 : x * x ^ (p - 1) = x ^ p := by
    rw [← pow_succ', Nat.sub_add_cancel hp.out.one_le]
  rw [h2, ZMod.pow_card]

lemma nu_prime_eq_card (c : ℤ) (p : ℕ) [Fact p.Prime] :
    nu c p = (Finset.univ.filter (fun x : ZMod p => x ^ 3 = (c : ZMod p))).card := by
  unfold nu
  refine Finset.card_bij (t := Finset.univ.filter (fun x : ZMod p => x ^ 3 = (c : ZMod p)))
    (fun (r : ℕ) _ => ((r : ℕ) : ZMod p)) ?_ ?_ ?_
  · intro r hr
    rw [mem_rootsMod] at hr
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hr.2
    push_cast at this
    exact sub_eq_zero.mp this
  · intro r hr r' hr' h
    rw [mem_rootsMod] at hr hr'
    have := (ZMod.natCast_eq_natCast_iff' r r' p).mp h
    rwa [Nat.mod_eq_of_lt hr.1, Nat.mod_eq_of_lt hr'.1] at this
  · intro x hx
    rw [Finset.mem_filter] at hx
    refine ⟨x.val, ?_, ZMod.natCast_zmod_val x⟩
    rw [mem_rootsMod]
    refine ⟨ZMod.val_lt x, ?_⟩
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    push_cast
    rw [ZMod.natCast_zmod_val]
    exact sub_eq_zero.mpr hx.2

lemma nu_prime_two (c : ℤ) (p : ℕ) (hp : p.Prime) (hp3 : p % 3 = 2) : nu c p = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [nu_prime_eq_card, Finset.card_eq_one]
  refine ⟨(c : ZMod p) ^ (2 * (p / 3) + 1), ?_⟩
  ext x
  rw [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨_, hx⟩
    rw [← hx, ← pow_mul]
    exact (pow_key p hp3 x).symm
  · intro hx
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [hx, ← pow_mul, mul_comm]
    exact pow_key p hp3 _

lemma nu_split (c : ℤ) (p : ℕ) (h : Psplit c p) : nu c p = 3 := by
  obtain ⟨hp, hp1, hp3c, r, hr⟩ := h
  have : Fact p.Prime := ⟨hp⟩
  rw [nu_prime_eq_card]
  have hr0 : ((r : ZMod p)) ^ 3 = (c : ZMod p) := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hr
    push_cast at this
    exact sub_eq_zero.mp this
  have hc0 : (c : ZMod p) ≠ 0 := by
    intro h0
    apply hp3c
    exact dvd_mul_of_dvd_right ((ZMod.intCast_zmod_eq_zero_iff_dvd c p).mp h0) 3
  have hr00 : (r : ZMod p) ≠ 0 := by
    intro h0
    rw [h0] at hr0
    apply hc0
    rw [← hr0]
    ring
  obtain ⟨ω, hω3, hω1⟩ : ∃ ω : ZMod p, ω ^ 3 = 1 ∧ ω ≠ 1 := by
    have hcard : Nat.card (ZMod p)ˣ = p - 1 := by
      rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp]
    have h3 : 3 ∣ Nat.card (ZMod p)ˣ := by
      rw [hcard]
      have := hp.pos
      omega
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' 3 h3
    refine ⟨(u : ZMod p), ?_, ?_⟩
    · have := pow_orderOf_eq_one u
      rw [hu] at this
      have h4 := congrArg Units.val this
      rw [Units.val_pow_eq_pow_val, Units.val_one] at h4
      exact h4
    · intro h1
      have : u = 1 := Units.ext h1
      rw [this, orderOf_one] at hu
      omega
  have hω : ω ^ 2 + ω + 1 = 0 := by
    have h1 : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by
      have e : (ω - 1) * (ω ^ 2 + ω + 1) = ω ^ 3 - 1 := by ring
      rw [e, hω3, sub_self]
    exact (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hω1)
  have hω0 : ω ≠ 0 := by
    intro h0
    rw [h0] at hω3
    norm_num at hω3
  rw [Finset.card_eq_three]
  refine ⟨(r : ZMod p), (r : ZMod p) * ω, (r : ZMod p) * ω ^ 2, ?_, ?_, ?_, ?_⟩
  · intro h
    apply hω1
    have h2 : (r : ZMod p) * 1 = (r : ZMod p) * ω := by rw [mul_one]; exact h
    exact (mul_left_cancel₀ hr00 h2).symm
  · intro h
    have h2 : (r : ZMod p) * 1 = (r : ZMod p) * ω ^ 2 := by rw [mul_one]; exact h
    have h3 : ω ^ 2 = 1 := (mul_left_cancel₀ hr00 h2).symm
    apply hω1
    have h4 : ω ^ 3 = ω ^ 2 * ω := by ring
    rw [h4, h3, one_mul] at hω3
    exact hω3
  · intro h
    have h2 : ω = ω ^ 2 := mul_left_cancel₀ hr00 h
    apply hω1
    have h3 : ω * 1 = ω * ω := by rw [mul_one, ← pow_two]; exact h2
    exact (mul_left_cancel₀ hω0 h3).symm
  · ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hx
      have h1 : (x - r) * (x - r * ω) * (x - r * ω ^ 2) = 0 := by
        have e : (x - r) * (x - r * ω) * (x - r * ω ^ 2)
            = x ^ 3 - (r : ZMod p) ^ 3 * ω ^ 3 - x ^ 2 * r * (ω ^ 2 + ω + 1)
              + x * (r : ZMod p) ^ 2 * ω * (ω ^ 2 + ω + 1) := by ring
        rw [e, hω, hω3, hx, hr0]
        ring
      rcases mul_eq_zero.mp h1 with h | h
      · rcases mul_eq_zero.mp h with h | h
        · left; exact sub_eq_zero.mp h
        · right; left; exact sub_eq_zero.mp h
      · right; right; exact sub_eq_zero.mp h
    · rintro (h | h | h)
      · rw [h]; exact hr0
      · rw [h, mul_pow, hω3, mul_one, hr0]
      · rw [h, mul_pow, hr0]
        have e : (ω ^ 2) ^ 3 = (ω ^ 3) ^ 2 := by ring
        rw [e, hω3, one_pow, mul_one]

/-- Roots modulo `p d` for a prime `p ∤ 3c`. -/
lemma nu_prime_mul (c : ℤ) (p d : ℕ) (hp : p.Prime) (hp3c : ¬ (p : ℤ) ∣ 3 * c) (hd : 0 < d) :
    nu c (p * d) = (if p ∣ d then 1 else nu c p) * nu c d := by
  split_ifs with h
  · rw [one_mul]
    exact nu_prime_mul_of_dvd c p d hp hp3c hd h
  · exact nu_mul c p d hp.pos hd ((Nat.Prime.coprime_iff_not_dvd hp).mpr h)

lemma nu_two_mul (c : ℤ) (p d : ℕ) (hp : p.Prime) (hp3 : p % 3 = 2) (hp3c : ¬ (p : ℤ) ∣ 3 * c)
    (hd : 0 < d) : nu c (p * d) = nu c d := by
  rw [nu_prime_mul c p d hp hp3c hd, nu_prime_two c p hp hp3]
  simp

lemma nu_split_mul (c : ℤ) (q m : ℕ) (hq : Psplit c q) (hm : 0 < m) (hqm : ¬ q ∣ m) :
    nu c (q * m) = 3 * nu c m := by
  rw [nu_prime_mul c q m hq.1 hq.2.2.1 hm, if_neg hqm, nu_split c q hq]

lemma nu_split_mul_le (c : ℤ) (q d : ℕ) (hq : Psplit c q) (hd : 0 < d) :
    nu c (q * d) ≤ 3 * nu c d := by
  rw [nu_prime_mul c q d hq.1 hq.2.2.1 hd, nu_split c q hq]
  split_ifs <;> omega

lemma nu_zero (c : ℤ) : nu c 0 = 0 := by
  simp [nu, rootsMod]

end fibers
