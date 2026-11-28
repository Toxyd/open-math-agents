import Mathlib

namespace OMA477

/-- Cubing is injective modulo a prime `p ≡ 2 (mod 3)`. -/
lemma cube_inj_zmod (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 2) (a b : ZMod p)
    (h : a ^ 3 = b ^ 3) : a = b := by
  have key : ∀ x : ZMod p, x ^ (3 * (2 * (p / 3) + 1)) = x := by
    intro x
    have h1 : 3 * (2 * (p / 3) + 1) = p + (p - 1) := by
      have := hp.out.two_le
      omega
    rw [h1, pow_add, ZMod.pow_card]
    have h2 : x * x ^ (p - 1) = x ^ p := by
      rw [← pow_succ', Nat.sub_add_cancel hp.out.one_le]
    rw [h2, ZMod.pow_card]
  rw [← key a, ← key b, pow_mul, pow_mul, h]

lemma prime_dvd_sub_of_dvd_cube_sub (p : ℕ) (hp : p.Prime) (hp3 : p % 3 = 2) (u v : ℤ)
    (h : (p : ℤ) ∣ u ^ 3 - v ^ 3) : (p : ℤ) ∣ u - v := by
  have : Fact p.Prime := ⟨hp⟩
  have h1 : ((u ^ 3 - v ^ 3 : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h
  have h2 : ((u : ZMod p)) ^ 3 = (v : ZMod p) ^ 3 := by
    push_cast at h1
    exact sub_eq_zero.mp h1
  have h3 := cube_inj_zmod p hp3 _ _ h2
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
  push_cast
  exact sub_eq_zero.mpr h3


/-- Primes `p ≡ 1 (mod 3)`, `p ∤ 3c`, modulo which `c` is a cube. -/
def Psplit (c : ℤ) (p : ℕ) : Prop :=
  p.Prime ∧ p % 3 = 1 ∧ ¬ (p : ℤ) ∣ 3 * c ∧ ∃ r : ℤ, (p : ℤ) ∣ r ^ 3 - c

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

section srt
open Finset
lemma sum_rpow_tail (s : ℝ) (hs : 1 < s) (K M : ℕ) (hK : 1 ≤ K) (hKM : K ≤ M) :
    ∑ n ∈ Ico (K + 1) (M + 1), (n : ℝ) ^ (-s) ≤ (K : ℝ) ^ (1 - s) / (s - 1) := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hanti : AntitoneOn (fun x : ℝ => x ^ (-s)) (Set.Icc (K : ℝ) M) := by
    intro x hx y hy hxy
    exact Real.rpow_le_rpow_of_nonpos (hK0.trans_le hx.1) hxy (by linarith)
  have h1 := AntitoneOn.sum_le_integral_Ico hKM hanti
  have h2 : ∑ n ∈ Ico (K + 1) (M + 1), (n : ℝ) ^ (-s)
      = ∑ i ∈ Ico K M, ((i + 1 : ℕ) : ℝ) ^ (-s) :=
    (Finset.sum_Ico_add' (fun n : ℕ => (n : ℝ) ^ (-s)) K M 1).symm
  rw [h2]
  refine h1.trans ?_
  have hnot : (0 : ℝ) ∉ Set.uIcc (K : ℝ) M := by
    rw [Set.uIcc_of_le (by exact_mod_cast hKM)]
    intro h0
    linarith [h0.1]
  rw [integral_rpow (Or.inr ⟨by linarith, hnot⟩)]
  have hM0 : (0 : ℝ) ≤ (M : ℝ) ^ (-s + 1) := Real.rpow_nonneg (Nat.cast_nonneg M) _
  have e1 : -s + 1 = -(s - 1) := by ring
  have e2 : (1 : ℝ) - s = -s + 1 := by ring
  rw [e2, e1, div_neg, ← neg_div, neg_sub]
  rw [← e1]
  apply div_le_div_of_nonneg_right _ (by linarith)
  linarith


end srt

/-- Copy of the definition in the mean-value file. -/
noncomputable def Spairs (c : ℤ) (y : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 y) ×ˢ (Finset.range y)).filter
    (fun p => p.2 < p.1 ∧ (p.1 : ℤ) ∣ (p.2 : ℤ) ^ 3 - c)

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

section weights

/-- Primes of `Q` dividing `d` exactly once. -/
def exactSet (Q : Finset ℕ) (d : ℕ) : Finset ℕ := Q.filter (fun q => q ∣ d ∧ ¬ q ^ 2 ∣ d)

/-- Base weight: `ν(d) d^{-x}` on the integers coprime to `L`. -/
noncomputable def bw (c : ℤ) (L : ℕ) (x : ℝ) (d : ℕ) : ℝ :=
  if Nat.Coprime d L then (nu c d : ℝ) * (d : ℝ) ^ (-x) else 0

/-- Weight damped by `5/8` for each prime of `Q` dividing `d` exactly once. -/
noncomputable def Fw (c : ℤ) (L : ℕ) (x : ℝ) (Q : Finset ℕ) (d : ℕ) : ℝ :=
  (5 / 8 : ℝ) ^ (exactSet Q d).card * bw c L x d

lemma bw_nonneg (c : ℤ) (L : ℕ) (x : ℝ) (d : ℕ) : 0 ≤ bw c L x d := by
  unfold bw
  split_ifs
  · exact mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg d) _)
  · exact le_rfl

lemma bw_le (c : ℤ) (L : ℕ) (x : ℝ) (d : ℕ) : bw c L x d ≤ (nu c d : ℝ) * (d : ℝ) ^ (-x) := by
  unfold bw
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg d) _)

lemma summable_bw (c : ℤ) (L : ℕ) (x : ℝ)
    (hs : Summable (fun d : ℕ => (nu c d : ℝ) * (d : ℝ) ^ (-x))) : Summable (bw c L x) :=
  Summable.of_nonneg_of_le (bw_nonneg c L x) (bw_le c L x) hs

lemma Fw_nonneg (c : ℤ) (L : ℕ) (x : ℝ) (Q : Finset ℕ) (d : ℕ) : 0 ≤ Fw c L x Q d :=
  mul_nonneg (by positivity) (bw_nonneg c L x d)

lemma Fw_le (c : ℤ) (L : ℕ) (x : ℝ) (Q : Finset ℕ) (d : ℕ) : Fw c L x Q d ≤ bw c L x d := by
  unfold Fw
  have h1 : (5 / 8 : ℝ) ^ (exactSet Q d).card ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  calc (5 / 8 : ℝ) ^ (exactSet Q d).card * bw c L x d ≤ 1 * bw c L x d :=
        mul_le_mul_of_nonneg_right h1 (bw_nonneg c L x d)
    _ = bw c L x d := one_mul _

lemma summable_Fw (c : ℤ) (L : ℕ) (x : ℝ) (Q : Finset ℕ)
    (hs : Summable (fun d : ℕ => (nu c d : ℝ) * (d : ℝ) ^ (-x))) : Summable (Fw c L x Q) :=
  Summable.of_nonneg_of_le (Fw_nonneg c L x Q) (Fw_le c L x Q) (summable_bw c L x hs)

/-- Multiplying by a prime outside `Q` does not change the exact-division set. -/
lemma exactSet_mul (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime) (p : ℕ) (hp : p.Prime) (hpQ : p ∉ Q)
    (m : ℕ) : exactSet Q (p * m) = exactSet Q m := by
  unfold exactSet
  apply Finset.filter_congr
  intro q hq
  have hqp : q.Prime := hQ q hq
  have hne : q ≠ p := fun h => hpQ (h ▸ hq)
  have hcop : Nat.Coprime q p := (Nat.coprime_primes hqp hp).mpr hne
  have h1 : q ∣ p * m ↔ q ∣ m := hcop.dvd_mul_left
  have h2 : q ^ 2 ∣ p * m ↔ q ^ 2 ∣ m := (Nat.Coprime.pow_left 2 hcop).dvd_mul_left
  rw [h1, h2]

lemma exactSet_insert_card (Q : Finset ℕ) (q : ℕ) (hq : q ∉ Q) (d : ℕ) :
    (exactSet (insert q Q) d).card
      = (exactSet Q d).card + (if q ∣ d ∧ ¬ q ^ 2 ∣ d then 1 else 0) := by
  unfold exactSet
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]
    intro hmem
    exact hq (Finset.mem_filter.mp hmem).1
  · rfl

lemma bw_mul_split (c : ℤ) (L : ℕ) (x : ℝ) (q : ℕ) (hq : Psplit c q) (hqL : ¬ q ∣ L) (m : ℕ) :
    bw c L x (q * m) = (if q ∣ m then 1 else 3) * (q : ℝ) ^ (-x) * bw c L x m := by
  have hqp := hq.1
  have hcopq : Nat.Coprime q L := (Nat.Prime.coprime_iff_not_dvd hqp).mpr hqL
  have hiff : Nat.Coprime (q * m) L ↔ Nat.Coprime m L := by
    rw [Nat.coprime_mul_iff_left]
    exact ⟨fun h => h.2, fun h => ⟨hcopq, h⟩⟩
  unfold bw
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [nu_zero]
  by_cases hcop : Nat.Coprime m L
  · rw [if_pos (hiff.mpr hcop), if_pos hcop, nu_prime_mul c q m hqp hq.2.2.1 hm, nu_split c q hq]
    have e : ((q * m : ℕ) : ℝ) ^ (-x) = (q : ℝ) ^ (-x) * (m : ℝ) ^ (-x) := by
      push_cast
      exact Real.mul_rpow (Nat.cast_nonneg q) (Nat.cast_nonneg m)
    rw [e]
    split_ifs <;> push_cast <;> ring
  · rw [if_neg (fun h => hcop (hiff.mp h)), if_neg hcop, mul_zero]

lemma Fw_mul_split (c : ℤ) (L : ℕ) (x : ℝ) (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime) (q : ℕ)
    (hq : Psplit c q) (hqQ : q ∉ Q) (hqL : ¬ q ∣ L) (m : ℕ) :
    Fw c L x Q (q * m) = (if q ∣ m then 1 else 3) * (q : ℝ) ^ (-x) * Fw c L x Q m := by
  unfold Fw
  rw [exactSet_mul Q hQ q hq.1 hqQ m, bw_mul_split c L x q hq hqL m]
  ring

/-- Each split prime of `Q` saves a factor `1 - q^{-x}/2` on the damped sum. -/
lemma Fw_sum_le (c : ℤ) (L : ℕ) (x : ℝ) (hx : 1 < x)
    (hs : Summable (fun d : ℕ => (nu c d : ℝ) * (d : ℝ) ^ (-x))) :
    ∀ Q : Finset ℕ, (∀ q ∈ Q, Psplit c q ∧ ¬ q ∣ L ∧ 7 ≤ q) →
      ∑' d, Fw c L x Q d ≤ (∏ q ∈ Q, (1 - (q : ℝ) ^ (-x) / 2)) * ∑' d, bw c L x d := by
  classical
  intro Q
  induction Q using Finset.induction_on with
  | empty =>
    intro _
    rw [Finset.prod_empty, one_mul]
    apply le_of_eq
    apply tsum_congr
    intro d
    simp [Fw, exactSet]
  | insert q Q hqQ ih =>
    intro hQ
    obtain ⟨hqs, hqL, hq7⟩ := hQ q (Finset.mem_insert_self q Q)
    have hQ' : ∀ r ∈ Q, Psplit c r ∧ ¬ r ∣ L ∧ 7 ≤ r :=
      fun r hr => hQ r (Finset.mem_insert_of_mem hr)
    have hQp : ∀ r ∈ Q, r.Prime := fun r hr => (hQ' r hr).1.1
    have ih' := ih hQ'
    have hqp := hqs.1
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (q : ℝ) ^ (-x) := ⟨_, rfl⟩
    have ht0 : 0 < t := by rw [ht]; exact Real.rpow_pos_of_pos hq0 _
    have ht7 : t ≤ 1 / 7 := by
      have h7 : (7 : ℝ) ≤ q := by exact_mod_cast hq7
      have h1 : (q : ℝ) ^ (-x) ≤ (q : ℝ) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      rw [Real.rpow_neg_one] at h1
      have h2 : (q : ℝ)⁻¹ ≤ 1 / 7 := by
        rw [one_div]
        exact inv_anti₀ (by norm_num) h7
      rw [ht]
      linarith
    have hsF' := summable_Fw c L x Q hs
    have hF'0 := Fw_nonneg c L x Q
    obtain ⟨A', hA'⟩ : ∃ A' : ℝ, A' = ∑' d, Fw c L x Q d := ⟨_, rfl⟩
    have hA'0 : 0 ≤ A' := by rw [hA']; exact tsum_nonneg hF'0
    have hmul : ∀ m, Fw c L x Q (q * m) = (if q ∣ m then 1 else 3) * t * Fw c L x Q m := by
      intro m
      rw [ht]
      exact Fw_mul_split c L x Q hQp q hqs hqQ hqL m
    have hinj : Function.Injective (fun m : ℕ => q * m) :=
      fun a b hab => Nat.eq_of_mul_eq_mul_left hqp.pos hab
    -- the part supported on multiples of q
    have hsG : Summable (fun d => if q ∣ d then Fw c L x Q d else 0) := by
      refine Summable.of_nonneg_of_le (fun d => ?_) (fun d => ?_) hsF'
      · split_ifs
        · exact hF'0 d
        · exact le_rfl
      · split_ifs
        · exact le_rfl
        · exact hF'0 d
    have hG : ∑' d, (if q ∣ d then Fw c L x Q d else 0) ≤ 3 * t * A' := by
      have hsupp : Function.support (fun d => if q ∣ d then Fw c L x Q d else 0)
          ⊆ Set.range (fun m : ℕ => q * m) := by
        intro d hd
        rw [Function.mem_support] at hd
        by_cases hdvd : q ∣ d
        · obtain ⟨m', rfl⟩ := hdvd
          exact ⟨m', rfl⟩
        · rw [if_neg hdvd] at hd
          exact absurd rfl hd
      rw [← hinj.tsum_eq hsupp, hA', ← tsum_mul_left]
      have hsL : Summable (fun m : ℕ => (fun d => if q ∣ d then Fw c L x Q d else 0) (q * m)) :=
        hsG.comp_injective hinj
      refine hsL.tsum_le_tsum (fun m => ?_) (hsF'.mul_left _)
      show (if q ∣ q * m then Fw c L x Q (q * m) else 0) ≤ 3 * t * Fw c L x Q m
      rw [if_pos (dvd_mul_right q m), hmul m]
      have h1 : ((if q ∣ m then 1 else 3 : ℝ)) ≤ 3 := by split_ifs <;> norm_num
      have h2 : 0 ≤ t * Fw c L x Q m := mul_nonneg ht0.le (hF'0 m)
      nlinarith
    -- the part with q dividing exactly once
    have hsE : Summable (fun d => if q ∣ d ∧ ¬ q ^ 2 ∣ d then Fw c L x Q d else 0) := by
      refine Summable.of_nonneg_of_le (fun d => ?_) (fun d => ?_) hsF'
      · split_ifs
        · exact hF'0 d
        · exact le_rfl
      · split_ifs
        · exact le_rfl
        · exact hF'0 d
    have hE : 3 * t * (A' - 3 * t * A')
        ≤ ∑' d, (if q ∣ d ∧ ¬ q ^ 2 ∣ d then Fw c L x Q d else 0) := by
      have hsupp : Function.support (fun d => if q ∣ d ∧ ¬ q ^ 2 ∣ d then Fw c L x Q d else 0)
          ⊆ Set.range (fun m : ℕ => q * m) := by
        intro d hd
        rw [Function.mem_support] at hd
        by_cases hdvd : q ∣ d ∧ ¬ q ^ 2 ∣ d
        · obtain ⟨m', rfl⟩ := hdvd.1
          exact ⟨m', rfl⟩
        · rw [if_neg hdvd] at hd
          exact absurd rfl hd
      rw [← hinj.tsum_eq hsupp]
      have hterm : ∀ m : ℕ,
          (fun d => if q ∣ d ∧ ¬ q ^ 2 ∣ d then Fw c L x Q d else 0) (q * m)
            = 3 * t * (Fw c L x Q m - (if q ∣ m then Fw c L x Q m else 0)) := by
        intro m
        have hsq : q ^ 2 ∣ q * m ↔ q ∣ m := by
          rw [pow_two]
          exact Nat.mul_dvd_mul_iff_left hqp.pos
        show (if q ∣ q * m ∧ ¬ q ^ 2 ∣ q * m then Fw c L x Q (q * m) else 0) = _
        by_cases hm : q ∣ m
        · rw [if_neg (fun h => h.2 (hsq.mpr hm)), if_pos hm]
          ring
        · rw [if_pos ⟨dvd_mul_right q m, fun h => hm (hsq.mp h)⟩, hmul m, if_neg hm, if_neg hm]
          ring
      rw [tsum_congr hterm, tsum_mul_left, hsF'.tsum_sub hsG, ← hA']
      have h3 : 0 ≤ 3 * t := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hG h3]
    -- the damped sum for `insert q Q`
    have hFins : ∀ d, Fw c L x (insert q Q) d
        = Fw c L x Q d - 3 / 8 * (if q ∣ d ∧ ¬ q ^ 2 ∣ d then Fw c L x Q d else 0) := by
      intro d
      unfold Fw
      rw [exactSet_insert_card Q q hqQ d]
      split_ifs
      · rw [pow_succ]
        ring
      · rw [add_zero]
        ring
    rw [tsum_congr hFins, hsF'.tsum_sub (hsE.mul_left _), tsum_mul_left, ← hA',
      Finset.prod_insert hqQ, ← ht]
    rw [← hA'] at ih'
    have hprod0 : 0 ≤ ∏ r ∈ Q, (1 - (r : ℝ) ^ (-x) / 2) := by
      apply Finset.prod_nonneg
      intro r hr
      have hrp := (hQ' r hr).1.1
      have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hrp.one_le
      have : (r : ℝ) ^ (-x) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hr1 (by linarith)
      linarith
    have h5 : A' - 3 / 8 * (3 * t * (A' - 3 * t * A')) ≤ (1 - t / 2) * A' := by
      have h6 : 0 ≤ t * A' := mul_nonneg ht0.le hA'0
      have h7 : 0 ≤ t * A' * (1 / 7 - t) := mul_nonneg h6 (by linarith)
      nlinarith
    have h8 : 0 ≤ 1 - t / 2 := by linarith
    calc A' - 3 / 8 * ∑' d, (if q ∣ d ∧ ¬ q ^ 2 ∣ d then Fw c L x Q d else 0)
        ≤ A' - 3 / 8 * (3 * t * (A' - 3 * t * A')) := by linarith
      _ ≤ (1 - t / 2) * A' := h5
      _ ≤ (1 - t / 2) * ((∏ r ∈ Q, (1 - (r : ℝ) ^ (-x) / 2)) * ∑' d, bw c L x d) :=
          mul_le_mul_of_nonneg_left ih' h8
      _ = (1 - t / 2) * (∏ r ∈ Q, (1 - (r : ℝ) ^ (-x) / 2)) * ∑' d, bw c L x d := by ring

lemma prod_one_sub_le (f : ℕ → ℝ) :
    ∀ Q : Finset ℕ, (∀ q ∈ Q, 0 ≤ f q ∧ f q ≤ 1) →
      (∏ q ∈ Q, (1 - f q)) * (1 + ∑ q ∈ Q, f q) ≤ 1 := by
  classical
  intro Q
  induction Q using Finset.induction_on with
  | empty => intro _; simp
  | insert q Q hqQ ih =>
    intro hf
    obtain ⟨h0, h1⟩ := hf q (Finset.mem_insert_self q Q)
    have ih' := ih (fun r hr => hf r (Finset.mem_insert_of_mem hr))
    rw [Finset.prod_insert hqQ, Finset.sum_insert hqQ]
    have hS : 0 ≤ ∑ r ∈ Q, f r :=
      Finset.sum_nonneg (fun r hr => (hf r (Finset.mem_insert_of_mem hr)).1)
    have hP : 0 ≤ ∏ r ∈ Q, (1 - f r) :=
      Finset.prod_nonneg (fun r hr => by linarith [(hf r (Finset.mem_insert_of_mem hr)).2])
    have e : (1 - f q) * (1 + (f q + ∑ r ∈ Q, f r)) ≤ 1 + ∑ r ∈ Q, f r := by
      nlinarith [mul_nonneg h0 hS, mul_nonneg h0 h0]
    calc (1 - f q) * (∏ r ∈ Q, (1 - f r)) * (1 + (f q + ∑ r ∈ Q, f r))
        = (∏ r ∈ Q, (1 - f r)) * ((1 - f q) * (1 + (f q + ∑ r ∈ Q, f r))) := by ring
      _ ≤ (∏ r ∈ Q, (1 - f r)) * (1 + ∑ r ∈ Q, f r) := mul_le_mul_of_nonneg_left e hP
      _ ≤ 1 := ih'

end weights

section assembly

/-- A Bezout inverse of `L` modulo `d`. -/
def Linv (L d : ℕ) : ℤ := Int.gcdA L d

lemma Linv_spec (L d : ℕ) (h : Nat.Coprime L d) : (d : ℤ) ∣ (L : ℤ) * Linv L d - 1 := by
  have h1 := Int.gcd_eq_gcd_ab (L : ℤ) (d : ℤ)
  have h2 : (Int.gcd (L : ℤ) (d : ℤ) : ℤ) = 1 := by
    have h3 : Int.gcd (L : ℤ) (d : ℤ) = Nat.gcd L d := Int.gcd_natCast_natCast L d
    rw [h3, h]
    rfl
  unfold Linv
  refine ⟨-Int.gcdB L d, ?_⟩
  linear_combination h2 - h1

lemma nu_one (c : ℤ) : nu c 1 = 1 := by
  unfold nu rootsMod
  simp

lemma prodK_props (c : ℤ) : ∀ K : Finset ℕ, (∀ q ∈ K, Psplit c q ∧ 7 ≤ q) →
    0 < ∏ q ∈ K, q ∧ nu c (∏ q ∈ K, q) = 3 ^ K.card
      ∧ ((∏ q ∈ K, q : ℕ) : ℝ) ≤ (Nat.totient (∏ q ∈ K, q) : ℝ) * (75 / 64 : ℝ) ^ K.card := by
  classical
  intro K
  induction K using Finset.induction_on with
  | empty =>
    intro _
    simp [nu_one]
  | insert q K hqK ih =>
    intro hK
    obtain ⟨hqs, hq7⟩ := hK q (Finset.mem_insert_self q K)
    obtain ⟨h0, h1, h2⟩ := ih (fun r hr => hK r (Finset.mem_insert_of_mem hr))
    have hqp := hqs.1
    have hcop : Nat.Coprime q (∏ r ∈ K, r) := by
      apply Nat.Coprime.prod_right
      intro r hr
      have hrp := (hK r (Finset.mem_insert_of_mem hr)).1.1
      exact (Nat.coprime_primes hqp hrp).mpr (fun h => hqK (h ▸ hr))
    rw [Finset.prod_insert hqK, Finset.card_insert_of_notMem hqK]
    refine ⟨Nat.mul_pos hqp.pos h0, ?_, ?_⟩
    · rw [nu_mul c q _ hqp.pos h0 hcop, nu_split c q hqs, h1, pow_succ]
      ring
    · rw [Nat.totient_mul hcop, Nat.totient_prime hqp]
      have hq7' : (7 : ℝ) ≤ q := by exact_mod_cast hq7
      have e : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
        rw [Nat.cast_sub hqp.one_le]
        simp
      push_cast
      rw [e, pow_succ]
      have h3 : (q : ℝ) ≤ ((q : ℝ) - 1) * (75 / 64) := by linarith
      have h4 : (0 : ℝ) ≤ ((∏ r ∈ K, r : ℕ) : ℝ) := Nat.cast_nonneg _
      have h5 : (0 : ℝ) ≤ ((q : ℝ) - 1) * (75 / 64) := by nlinarith
      have h6 := mul_le_mul h3 h2 h4 h5
      push_cast at h6
      calc (q : ℝ) * ∏ r ∈ K, (r : ℝ)
          ≤ ((q : ℝ) - 1) * (75 / 64)
            * ((Nat.totient (∏ r ∈ K, r) : ℝ) * (75 / 64 : ℝ) ^ K.card) := h6
        _ = _ := by ring

lemma exact_decomp (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime) (d : ℕ) :
    (∏ q ∈ exactSet Q d, q) ∣ d
      ∧ Nat.Coprime (∏ q ∈ exactSet Q d, q) (d / ∏ q ∈ exactSet Q d, q) := by
  have hmem : ∀ q ∈ exactSet Q d, q.Prime ∧ q ∣ d ∧ ¬ q ^ 2 ∣ d := by
    intro q hq
    unfold exactSet at hq
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.mp hq
    exact ⟨hQ q h1, h2, h3⟩
  have hdvd : (∏ q ∈ exactSet Q d, q) ∣ d := by
    apply Finset.prod_primes_dvd
    · intro q hq
      exact Nat.prime_iff.mp (hmem q hq).1
    · intro q hq
      exact (hmem q hq).2.1
  refine ⟨hdvd, ?_⟩
  apply Nat.Coprime.prod_left
  intro q hq
  obtain ⟨hqp, hqd, hq2⟩ := hmem q hq
  rw [Nat.Prime.coprime_iff_not_dvd hqp]
  intro h
  apply hq2
  have hqk : q ∣ ∏ r ∈ exactSet Q d, r := Finset.dvd_prod_of_mem _ hq
  have h3 := Nat.mul_dvd_mul hqk h
  rw [Nat.mul_div_cancel' hdvd] at h3
  rwa [pow_two]

/-- Factorisation bound for the twisted exponential sum at `d = k m`. -/
lemma Sx_decomp_le (c : ℤ) (L : ℕ) (g : ℤ) (k m : ℕ) (hk : 0 < k) (hm : 0 < m)
    (hcop : Nat.Coprime k m) (hLk : Nat.Coprime L k) (hLd : Nat.Coprime L (k * m)) :
    ‖Sx c (g * Linv L (k * m)) (k * m)‖
      ≤ ‖Sx c ((((g : ZMod k) * ((L : ZMod k) * (m : ZMod k))⁻¹).val : ℕ) : ℤ) k‖ * nu c m := by
  have : NeZero k := ⟨hk.ne'⟩
  apply norm_Sx_mul_le c k m hk hm hcop
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ k).mp
  push_cast
  rw [ZMod.natCast_zmod_val]
  have hLu : IsUnit (L : ZMod k) := (ZMod.isUnit_iff_coprime L k).mpr hLk
  have hmu : IsUnit (m : ZMod k) := (ZMod.isUnit_iff_coprime m k).mpr hcop.symm
  have h1 : ((L : ZMod k) * (m : ZMod k))⁻¹ * ((L : ZMod k) * (m : ZMod k)) = 1 :=
    ZMod.inv_mul_of_unit _ (hLu.mul hmu)
  have h2 : (L : ZMod k) * ((Linv L (k * m) : ℤ) : ZMod k) = 1 := by
    have h3 := Linv_spec L (k * m) hLd
    have h4 : ((k : ℕ) : ℤ) ∣ (L : ℤ) * Linv L (k * m) - 1 :=
      dvd_trans (by push_cast; exact dvd_mul_right _ _) h3
    have h5 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ k).mpr h4
    push_cast at h5
    exact sub_eq_zero.mp h5
  have h6 : ((L : ZMod k) * (m : ZMod k))⁻¹ * (m : ZMod k)
      = ((Linv L (k * m) : ℤ) : ZMod k) := by
    calc ((L : ZMod k) * (m : ZMod k))⁻¹ * (m : ZMod k)
        = ((L : ZMod k) * (m : ZMod k))⁻¹ * (m : ZMod k)
          * ((L : ZMod k) * ((Linv L (k * m) : ℤ) : ZMod k)) := by rw [h2, mul_one]
      _ = (((L : ZMod k) * (m : ZMod k))⁻¹ * ((L : ZMod k) * (m : ZMod k)))
          * ((Linv L (k * m) : ℤ) : ZMod k) := by ring
      _ = ((Linv L (k * m) : ℤ) : ZMod k) := by rw [h1, one_mul]
  rw [mul_assoc, h6]
  ring

/-- Cauchy–Schwarz and the second moment over the invertible classes. -/
lemma unit_sum_le (c : ℤ) (k : ℕ) [NeZero k] (n : ℕ) (hν : nu c k = 3 ^ n)
    (hφ : (k : ℝ) ≤ (Nat.totient k : ℝ) * (75 / 64 : ℝ) ^ n) (G₀ L₀ : ZMod k)
    (hG : IsUnit G₀) (hL : IsUnit L₀) :
    ∑ β ∈ Finset.univ.filter (fun β : ZMod k => IsUnit β),
        ‖Sx c (((G₀ * (L₀ * β)⁻¹).val : ℕ) : ℤ) k‖
      ≤ (Nat.totient k : ℝ) * (5 / 8 : ℝ) ^ n * 3 ^ n := by
  classical
  have hk : 0 < k := NeZero.pos k
  obtain ⟨U, hU⟩ : ∃ U : Finset (ZMod k), U = Finset.univ.filter (fun β : ZMod k => IsUnit β) :=
    ⟨_, rfl⟩
  rw [← hU]
  have hUmem : ∀ β ∈ U, IsUnit β := by
    intro β hβ
    rw [hU] at hβ
    exact (Finset.mem_filter.mp hβ).2
  have hcard : (U.card : ℝ) ≤ Nat.totient k := by
    have h1 : U = Finset.univ.filter (fun β : ZMod k => Nat.Coprime β.val k) := by
      rw [hU]
      apply Finset.filter_congr
      intro β _
      rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
    have h2 : U.card = Nat.totient k := by
      rw [h1, ← Fintype.card_subtype, ← ZMod.card_units_eq_totient k]
      exact Fintype.card_congr ZMod.unitsEquivCoprime.symm
    rw [h2]
  have hcs := sq_sum_le_card_mul_sum_sq (s := U)
    (f := fun β : ZMod k => ‖Sx c (((G₀ * (L₀ * β)⁻¹).val : ℕ) : ℤ) k‖)
  have hinj : Set.InjOn (fun β : ZMod k => G₀ * (L₀ * β)⁻¹) (U : Set (ZMod k)) := by
    intro β hβ β' hβ' h
    have hb := hUmem β hβ
    have hb' := hUmem β' hβ'
    have hu := hL.mul hb
    have hu' := hL.mul hb'
    have h1 : (L₀ * β)⁻¹ = (L₀ * β')⁻¹ := by
      have h2 : G₀⁻¹ * (G₀ * (L₀ * β)⁻¹) = G₀⁻¹ * (G₀ * (L₀ * β')⁻¹) := congrArg _ h
      rw [← mul_assoc, ← mul_assoc, ZMod.inv_mul_of_unit G₀ hG, one_mul, one_mul] at h2
      exact h2
    have h3 : L₀ * β = L₀ * β' := by
      calc L₀ * β = L₀ * β * ((L₀ * β')⁻¹ * (L₀ * β')) := by
            rw [ZMod.inv_mul_of_unit _ hu', mul_one]
        _ = (L₀ * β * (L₀ * β)⁻¹) * (L₀ * β') := by rw [← h1]; ring
        _ = L₀ * β' := by rw [ZMod.mul_inv_of_unit _ hu, one_mul]
    have h4 : L₀⁻¹ * (L₀ * β) = L₀⁻¹ * (L₀ * β') := congrArg _ h3
    rw [← mul_assoc, ← mul_assoc, ZMod.inv_mul_of_unit L₀ hL, one_mul, one_mul] at h4
    exact h4
  have hsq : ∑ β ∈ U, ‖Sx c (((G₀ * (L₀ * β)⁻¹).val : ℕ) : ℤ) k‖ ^ 2 ≤ (k : ℝ) * nu c k := by
    have h1 : ∑ β ∈ U, ‖Sx c (((G₀ * (L₀ * β)⁻¹).val : ℕ) : ℤ) k‖ ^ 2
        = ∑ γ ∈ U.image (fun β : ZMod k => G₀ * (L₀ * β)⁻¹),
            ‖Sx c ((γ.val : ℕ) : ℤ) k‖ ^ 2 :=
      (Finset.sum_image (f := fun γ : ZMod k => ‖Sx c ((γ.val : ℕ) : ℤ) k‖ ^ 2) hinj).symm
    have h2 : ∑ γ ∈ U.image (fun β : ZMod k => G₀ * (L₀ * β)⁻¹),
          ‖Sx c ((γ.val : ℕ) : ℤ) k‖ ^ 2
        ≤ ∑ γ : ZMod k, ‖Sx c ((γ.val : ℕ) : ℤ) k‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun γ _ _ => sq_nonneg _)
    have h3 : ∑ γ : ZMod k, ‖Sx c ((γ.val : ℕ) : ℤ) k‖ ^ 2
        = ∑ b ∈ Finset.range k, ‖Sx c (b : ℤ) k‖ ^ 2 := by
      apply Finset.sum_bij (fun (γ : ZMod k) _ => γ.val)
      · intro γ _
        exact Finset.mem_range.mpr (ZMod.val_lt γ)
      · intro γ _ γ' _ h
        exact ZMod.val_injective k h
      · intro b hb
        exact ⟨(b : ZMod k), Finset.mem_univ _, ZMod.val_cast_of_lt (Finset.mem_range.mp hb)⟩
      · intro γ _
        rfl
    rw [h1]
    refine h2.trans ?_
    rw [h3]
    have h4 := second_moment c k hk
    exact h4.le
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = ∑ β ∈ U, ‖Sx c (((G₀ * (L₀ * β)⁻¹).val : ℕ) : ℤ) k‖ := ⟨_, rfl⟩
  rw [← hT] at hcs ⊢
  have hT0 : 0 ≤ T := by
    rw [hT]
    exact Finset.sum_nonneg (fun β _ => norm_nonneg _)
  have hφ0 : (0 : ℝ) ≤ Nat.totient k := Nat.cast_nonneg _
  have hkey : T ^ 2 ≤ ((Nat.totient k : ℝ) * (5 / 8 : ℝ) ^ n * 3 ^ n) ^ 2 := by
    have h5 : T ^ 2 ≤ (Nat.totient k : ℝ) * ((k : ℝ) * nu c k) :=
      hcs.trans (mul_le_mul hcard hsq (Finset.sum_nonneg (fun β _ => sq_nonneg _)) hφ0)
    rw [hν] at h5
    push_cast at h5
    have h6 : (Nat.totient k : ℝ) * ((k : ℝ) * 3 ^ n)
        ≤ (Nat.totient k : ℝ) * (((Nat.totient k : ℝ) * (75 / 64 : ℝ) ^ n) * 3 ^ n) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hφ (by positivity)) hφ0
    have e : (Nat.totient k : ℝ) * (((Nat.totient k : ℝ) * (75 / 64 : ℝ) ^ n) * 3 ^ n)
        = ((Nat.totient k : ℝ) * (5 / 8 : ℝ) ^ n * 3 ^ n) ^ 2 := by
      have e1 : (75 / 64 : ℝ) ^ n = ((5 / 8 : ℝ) ^ n) ^ 2 * 3 ^ n := by
        rw [← pow_mul, mul_comm n 2, pow_mul, ← mul_pow]
        norm_num
      rw [e1]
      ring
    linarith
  exact (pow_le_pow_iff_left₀ hT0 (by positivity) two_ne_zero).mp hkey

end assembly

section assembly2

open Classical in
/-- The weight on the cofactor `m` for a given exact set `K`. -/
noncomputable def aK (c : ℤ) (L : ℕ) (Q K : Finset ℕ) (m : ℕ) : ℝ :=
  if Nat.Coprime ((∏ q ∈ K, q) * m) L ∧ exactSet Q ((∏ q ∈ K, q) * m) = K
  then (nu c m : ℝ) else 0

lemma aK_nonneg (c : ℤ) (L : ℕ) (Q K : Finset ℕ) (m : ℕ) : 0 ≤ aK c L Q K m := by
  unfold aK
  split_ifs
  · exact Nat.cast_nonneg _
  · exact le_rfl

lemma aK_le (c : ℤ) (L : ℕ) (Q K : Finset ℕ) (m : ℕ) : aK c L Q K m ≤ nu c m := by
  unfold aK
  split_ifs
  · exact le_rfl
  · exact Nat.cast_nonneg _

lemma aK_inv (c : ℤ) (L : ℕ) (Q K : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime) (p : ℕ) (hp : p.Prime)
    (hp3 : p % 3 = 2) (hp3c : ¬ (p : ℤ) ∣ 3 * c) (hpL : ¬ p ∣ L) (hpQ : p ∉ Q) (m : ℕ) :
    aK c L Q K (p * m) = aK c L Q K m := by
  unfold aK
  have e : (∏ q ∈ K, q) * (p * m) = p * ((∏ q ∈ K, q) * m) := by ring
  have hcopp : Nat.Coprime p L := (Nat.Prime.coprime_iff_not_dvd hp).mpr hpL
  have h1 : Nat.Coprime (p * ((∏ q ∈ K, q) * m)) L ↔ Nat.Coprime ((∏ q ∈ K, q) * m) L := by
    rw [Nat.coprime_mul_iff_left]
    exact ⟨fun h => h.2, fun h => ⟨hcopp, h⟩⟩
  rw [e, exactSet_mul Q hQ p hp hpQ]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [nu_zero]
  · rw [nu_two_mul c p m hp hp3 hp3c hm]
    by_cases hc : Nat.Coprime ((∏ q ∈ K, q) * m) L ∧ exactSet Q ((∏ q ∈ K, q) * m) = K
    · rw [if_pos hc, if_pos ⟨h1.mpr hc.1, hc.2⟩]
    · rw [if_neg hc, if_neg (fun h => hc ⟨h1.mp h.1, h.2⟩)]

lemma aK_supp (c : ℤ) (L : ℕ) (Q K : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime) (hK : 0 < ∏ q ∈ K, q)
    (m : ℕ) (h : aK c L Q K m ≠ 0) : Nat.Coprime (∏ q ∈ K, q) m := by
  unfold aK at h
  by_cases hc : Nat.Coprime ((∏ q ∈ K, q) * m) L ∧ exactSet Q ((∏ q ∈ K, q) * m) = K
  · have h1 := (exact_decomp Q hQ ((∏ q ∈ K, q) * m)).2
    rw [hc.2, Nat.mul_div_cancel_left m hK] at h1
    exact h1
  · rw [if_neg hc] at h
    exact absurd rfl h

/-- Contribution of the moduli with a given exact set `K`. -/
lemma K_bound (c : ℤ) (L : ℕ) (g : ℤ) (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, Psplit c q ∧ ¬ q ∣ L ∧ 7 ≤ q ∧ ¬ (q : ℤ) ∣ g) (K : Finset ℕ) (hKQ : K ⊆ Q)
    (x : ℝ) (hs : Summable (fun d : ℕ => (nu c d : ℝ) * (d : ℝ) ^ (-x)))
    (hV : ∀ β : ZMod (∏ q ∈ K, q), IsUnit β →
      ∑' m : ℕ, (if (m : ZMod (∏ q ∈ K, q)) = β then aK c L Q K m * (m : ℝ) ^ (-x) else 0)
        ≤ 2 / (Nat.totient (∏ q ∈ K, q)) * ∑' m : ℕ, aK c L Q K m * (m : ℝ) ^ (-x))
    (Y : ℕ) :
    ∑ d ∈ (Finset.Icc 1 Y).filter (fun d => Nat.Coprime d L ∧ exactSet Q d = K),
        ‖Sx c (g * Linv L d) d‖ * (d : ℝ) ^ (-x)
      ≤ 2 * ∑' d : ℕ, (if exactSet Q d = K then Fw c L x Q d else 0) := by
  classical
  have hQp : ∀ q ∈ Q, q.Prime := fun q hq => (hQ q hq).1.1
  obtain ⟨hk0', hνk', hφk'⟩ := prodK_props c K
    (fun q hq => ⟨(hQ q (hKQ hq)).1, (hQ q (hKQ hq)).2.2.1⟩)
  have haKsupp := aK_supp c L Q K hQp hk0'
  have haKdef : ∀ m, aK c L Q K m = if Nat.Coprime ((∏ q ∈ K, q) * m) L
      ∧ exactSet Q ((∏ q ∈ K, q) * m) = K then (nu c m : ℝ) else 0 := fun _ => rfl
  have hLk' : Nat.Coprime L (∏ q ∈ K, q) := by
    apply Nat.Coprime.prod_right
    intro q hq
    exact ((Nat.Prime.coprime_iff_not_dvd (hQp q (hKQ hq))).mpr (hQ q (hKQ hq)).2.1).symm
  have hgk' : IsCoprime g ((∏ q ∈ K, q : ℕ) : ℤ) := by
    push_cast
    apply IsCoprime.prod_right
    intro q hq
    have hqp := Nat.prime_iff_prime_int.mp (hQp q (hKQ hq))
    exact ((Prime.coprime_iff_not_dvd hqp).mpr (hQ q (hKQ hq)).2.2.2).symm
  have hdec : ∀ d, exactSet Q d = K → (∏ q ∈ K, q) ∣ d
      ∧ Nat.Coprime (∏ q ∈ K, q) (d / ∏ q ∈ K, q) := by
    intro d hd
    have := exact_decomp Q hQp d
    rwa [hd] at this
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = K.card := ⟨_, rfl⟩
  rw [← hn] at hνk' hφk'
  obtain ⟨k, hkdef⟩ : ∃ k : ℕ, k = ∏ q ∈ K, q := ⟨_, rfl⟩
  rw [← hkdef] at hV hk0' hνk' hφk' haKsupp haKdef hLk' hgk' hdec
  have : NeZero k := ⟨hk0'.ne'⟩
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk0'
  have hLu : IsUnit (L : ZMod k) := (ZMod.isUnit_iff_coprime L k).mpr hLk'
  have hGu : IsUnit ((g : ℤ) : ZMod k) := by
    obtain ⟨u, v, huv⟩ := hgk'
    have h1 := congrArg (Int.cast : ℤ → ZMod k) huv
    push_cast at h1
    rw [ZMod.natCast_self, mul_zero, add_zero] at h1
    exact IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact h1)
  obtain ⟨fΓ, hfΓ⟩ : ∃ fΓ : ZMod k → ℝ, fΓ = fun β =>
      ‖Sx c ((((g : ZMod k) * ((L : ZMod k) * β)⁻¹).val : ℕ) : ℤ) k‖ := ⟨_, rfl⟩
  have hfΓa : ∀ β, fΓ β = ‖Sx c ((((g : ZMod k) * ((L : ZMod k) * β)⁻¹).val : ℕ) : ℤ) k‖ :=
    fun _ => by rw [hfΓ]
  have hfΓ0 : ∀ β, 0 ≤ fΓ β := fun β => by rw [hfΓa]; exact norm_nonneg _
  have hfΓle : ∀ β, fΓ β ≤ nu c k := fun β => by rw [hfΓa]; exact norm_Sx_le c _ k
  have hrp0 : ∀ m : ℕ, 0 ≤ (m : ℝ) ^ (-x) := fun m => Real.rpow_nonneg (Nat.cast_nonneg m) _
  have hsa : Summable (fun m : ℕ => aK c L Q K m * (m : ℝ) ^ (-x)) :=
    Summable.of_nonneg_of_le (fun m => mul_nonneg (aK_nonneg c L Q K m) (hrp0 m))
      (fun m => mul_le_mul_of_nonneg_right (aK_le c L Q K m) (hrp0 m)) hs
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = ∑' m : ℕ, aK c L Q K m * (m : ℝ) ^ (-x) := ⟨_, rfl⟩
  rw [← hD] at hV
  have hD0 : 0 ≤ D := by
    rw [hD]
    exact tsum_nonneg (fun m => mul_nonneg (aK_nonneg c L Q K m) (hrp0 m))
  obtain ⟨G, hG⟩ : ∃ G : ℕ → ℝ, G = fun m : ℕ =>
      (k : ℝ) ^ (-x) * (fΓ (m : ZMod k) * (aK c L Q K m * (m : ℝ) ^ (-x))) := ⟨_, rfl⟩
  have hGa : ∀ m, G m = (k : ℝ) ^ (-x) * (fΓ (m : ZMod k) * (aK c L Q K m * (m : ℝ) ^ (-x))) :=
    fun _ => by rw [hG]
  have hkx0 : 0 ≤ (k : ℝ) ^ (-x) := Real.rpow_nonneg hkR.le _
  have hG0 : ∀ m, 0 ≤ G m := by
    intro m
    rw [hGa]
    exact mul_nonneg hkx0 (mul_nonneg (hfΓ0 _) (mul_nonneg (aK_nonneg c L Q K m) (hrp0 m)))
  have hGs : Summable G := by
    refine Summable.of_nonneg_of_le hG0 (fun m => ?_)
      ((hsa.mul_left (nu c k : ℝ)).mul_left ((k : ℝ) ^ (-x)))
    rw [hGa]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hfΓle _)
      (mul_nonneg (aK_nonneg c L Q K m) (hrp0 m))) hkx0
  -- step 1: the finite sum is at most the series of `G`
  have hstep1 : ∑ d ∈ (Finset.Icc 1 Y).filter (fun d => Nat.Coprime d L ∧ exactSet Q d = K),
        ‖Sx c (g * Linv L d) d‖ * (d : ℝ) ^ (-x) ≤ ∑' m, G m := by
    have hterm : ∀ d ∈ (Finset.Icc 1 Y).filter (fun d => Nat.Coprime d L ∧ exactSet Q d = K),
        ‖Sx c (g * Linv L d) d‖ * (d : ℝ) ^ (-x) ≤ G (d / k) := by
      intro d hd
      obtain ⟨hd1, hdL, hdK⟩ := Finset.mem_filter.mp hd
      have hd1' := (Finset.mem_Icc.mp hd1).1
      obtain ⟨hkd, hcop⟩ := hdec d hdK
      obtain ⟨m, hm⟩ := hkd
      have hm0 : 0 < m := by
        rcases Nat.eq_zero_or_pos m with rfl | h
        · rw [mul_zero] at hm
          omega
        · exact h
      have hdiv : d / k = m := by rw [hm]; exact Nat.mul_div_cancel_left m hk0'
      rw [hdiv] at hcop ⊢
      have hS := Sx_decomp_le c L g k m hk0' hm0 hcop hLk' (by rw [← hm]; exact hdL.symm)
      rw [← hm] at hS
      have haK : aK c L Q K m = nu c m := by
        rw [haKdef, ← hm, if_pos ⟨hdL, hdK⟩]
      have hdx : (d : ℝ) ^ (-x) = (k : ℝ) ^ (-x) * (m : ℝ) ^ (-x) := by
        rw [hm]
        push_cast
        exact Real.mul_rpow (Nat.cast_nonneg k) (Nat.cast_nonneg m)
      rw [hGa, hfΓa, haK, hdx]
      calc ‖Sx c (g * Linv L d) d‖ * ((k : ℝ) ^ (-x) * (m : ℝ) ^ (-x))
          ≤ (‖Sx c ((((g : ZMod k) * ((L : ZMod k) * (m : ZMod k))⁻¹).val : ℕ) : ℤ) k‖
              * nu c m) * ((k : ℝ) ^ (-x) * (m : ℝ) ^ (-x)) :=
            mul_le_mul_of_nonneg_right hS (mul_nonneg hkx0 (hrp0 m))
        _ = _ := by ring
    have hinjF : Set.InjOn (fun d : ℕ => d / k)
        ((Finset.Icc 1 Y).filter (fun d => Nat.Coprime d L ∧ exactSet Q d = K) : Set ℕ) := by
      intro d hd d' hd' h
      have h1 := (hdec d (Finset.mem_filter.mp hd).2.2).1
      have h2 := (hdec d' (Finset.mem_filter.mp hd').2.2).1
      have h3 : d / k = d' / k := h
      rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, h3]
    calc ∑ d ∈ (Finset.Icc 1 Y).filter (fun d => Nat.Coprime d L ∧ exactSet Q d = K),
          ‖Sx c (g * Linv L d) d‖ * (d : ℝ) ^ (-x)
        ≤ ∑ d ∈ (Finset.Icc 1 Y).filter (fun d => Nat.Coprime d L ∧ exactSet Q d = K),
            G (d / k) := Finset.sum_le_sum hterm
      _ = ∑ m ∈ ((Finset.Icc 1 Y).filter
            (fun d => Nat.Coprime d L ∧ exactSet Q d = K)).image (fun d : ℕ => d / k), G m :=
          (Finset.sum_image (f := G) hinjF).symm
      _ ≤ ∑' m, G m := hGs.sum_le_tsum _ (fun m _ => hG0 m)
  -- step 2: split the series of `G` according to the class of `m`
  have hVs : ∀ β : ZMod k,
      Summable (fun m : ℕ => if (m : ZMod k) = β then aK c L Q K m * (m : ℝ) ^ (-x) else 0) := by
    intro β
    refine Summable.of_nonneg_of_le (fun m => ?_) (fun m => ?_) hsa
    · split_ifs
      · exact mul_nonneg (aK_nonneg c L Q K m) (hrp0 m)
      · exact le_rfl
    · split_ifs
      · exact le_rfl
      · exact mul_nonneg (aK_nonneg c L Q K m) (hrp0 m)
  have hstep2 : ∑' m, G m = (k : ℝ) ^ (-x) * ∑ β : ZMod k, fΓ β
      * ∑' m : ℕ, (if (m : ZMod k) = β then aK c L Q K m * (m : ℝ) ^ (-x) else 0) := by
    have e1 : ∀ m : ℕ, G m = (k : ℝ) ^ (-x) * ∑ β : ZMod k, fΓ β
        * (if (m : ZMod k) = β then aK c L Q K m * (m : ℝ) ^ (-x) else 0) := by
      intro m
      rw [hGa, Finset.sum_eq_single (m : ZMod k)]
      · rw [if_pos rfl]
      · intro β _ hβ
        rw [if_neg (fun h => hβ h.symm), mul_zero]
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [tsum_congr e1, tsum_mul_left]
    congr 1
    rw [Summable.tsum_finsetSum]
    · apply Finset.sum_congr rfl
      intro β _
      rw [tsum_mul_left]
    · intro β _
      exact (hVs β).mul_left _
  -- step 3: equidistribution and Cauchy–Schwarz
  have hφpos : (0 : ℝ) < Nat.totient k := by exact_mod_cast Nat.totient_pos.mpr hk0'
  have hstep3 : ∑ β : ZMod k, fΓ β
      * ∑' m : ℕ, (if (m : ZMod k) = β then aK c L Q K m * (m : ℝ) ^ (-x) else 0)
      ≤ 2 * ((5 / 8 : ℝ) ^ n * 3 ^ n) * D := by
    have hzero : ∀ β : ZMod k, ¬ IsUnit β →
        ∑' m : ℕ, (if (m : ZMod k) = β then aK c L Q K m * (m : ℝ) ^ (-x) else 0) = 0 := by
      intro β hβ
      have : ∀ m : ℕ, (if (m : ZMod k) = β then aK c L Q K m * (m : ℝ) ^ (-x) else 0) = 0 := by
        intro m
        split_ifs with hm
        · by_cases ha : aK c L Q K m = 0
          · rw [ha, zero_mul]
          · exfalso
            apply hβ
            rw [← hm]
            exact (ZMod.isUnit_iff_coprime m k).mpr (haKsupp m ha).symm
        · rfl
      rw [tsum_congr this, tsum_zero]
    have h1 : ∑ β : ZMod k, fΓ β
          * ∑' m : ℕ, (if (m : ZMod k) = β then aK c L Q K m * (m : ℝ) ^ (-x) else 0)
        ≤ ∑ β : ZMod k, (if IsUnit β then fΓ β else 0) * (2 / (Nat.totient k) * D) := by
      apply Finset.sum_le_sum
      intro β _
      by_cases hβ : IsUnit β
      · rw [if_pos hβ]
        exact mul_le_mul_of_nonneg_left (hV β hβ) (hfΓ0 β)
      · rw [if_neg hβ, hzero β hβ, mul_zero, zero_mul]
    have h2 : ∑ β : ZMod k, (if IsUnit β then fΓ β else 0)
        ≤ (Nat.totient k : ℝ) * (5 / 8 : ℝ) ^ n * 3 ^ n := by
      rw [← Finset.sum_filter]
      have := unit_sum_le c k n hνk' hφk' ((g : ℤ) : ZMod k) (L : ZMod k) hGu hLu
      simp only [hfΓa]
      exact this
    refine h1.trans ?_
    rw [← Finset.sum_mul]
    have h3 : 0 ≤ 2 / (Nat.totient k : ℝ) * D := by positivity
    calc (∑ β : ZMod k, (if IsUnit β then fΓ β else 0)) * (2 / (Nat.totient k) * D)
        ≤ ((Nat.totient k : ℝ) * (5 / 8 : ℝ) ^ n * 3 ^ n) * (2 / (Nat.totient k) * D) :=
          mul_le_mul_of_nonneg_right h2 h3
      _ = 2 * ((5 / 8 : ℝ) ^ n * 3 ^ n) * D := by
          field_simp
  -- step 4: back to the moduli `d = k m`
  obtain ⟨H, hH⟩ : ∃ H : ℕ → ℝ, H = fun d => if exactSet Q d = K then Fw c L x Q d else 0 :=
    ⟨_, rfl⟩
  have hHa : ∀ d, H d = if exactSet Q d = K then Fw c L x Q d else 0 := fun _ => by rw [hH]
  have hH0 : ∀ d, 0 ≤ H d := by
    intro d
    rw [hHa]
    split_ifs
    · exact Fw_nonneg c L x Q d
    · exact le_rfl
  have hHs : Summable H := by
    refine Summable.of_nonneg_of_le hH0 (fun d => ?_) (summable_Fw c L x Q hs)
    rw [hHa]
    split_ifs
    · exact le_rfl
    · exact Fw_nonneg c L x Q d
  have hstep4 : (k : ℝ) ^ (-x) * ((5 / 8 : ℝ) ^ n * 3 ^ n * D) ≤ ∑' d, H d := by
    have e2 : ∀ m : ℕ, (k : ℝ) ^ (-x) * ((5 / 8 : ℝ) ^ n * 3 ^ n * (aK c L Q K m * (m : ℝ) ^ (-x)))
        = H (k * m) := by
      intro m
      rw [hHa, haKdef]
      by_cases hc : Nat.Coprime (k * m) L ∧ exactSet Q (k * m) = K
      · rw [if_pos hc, if_pos hc.2]
        unfold Fw bw
        rw [hc.2, if_pos hc.1, ← hn]
        have hkm : (((k * m : ℕ) : ℝ)) ^ (-x) = (k : ℝ) ^ (-x) * (m : ℝ) ^ (-x) := by
          push_cast
          exact Real.mul_rpow (Nat.cast_nonneg k) (Nat.cast_nonneg m)
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · simp [nu_zero]
        · have hcop : Nat.Coprime k m := by
            have := (hdec (k * m) hc.2).2
            rwa [Nat.mul_div_cancel_left m hk0'] at this
          rw [nu_mul c k m hk0' hm hcop, hνk', hkm]
          push_cast
          ring
      · rw [if_neg hc, zero_mul, mul_zero, mul_zero]
        by_cases he : exactSet Q (k * m) = K
        · rw [if_pos he]
          unfold Fw bw
          rw [if_neg (fun h => hc ⟨h, he⟩), mul_zero]
        · rw [if_neg he]
    have hinj : Function.Injective (fun m : ℕ => k * m) :=
      fun a b hab => Nat.eq_of_mul_eq_mul_left hk0' hab
    calc (k : ℝ) ^ (-x) * ((5 / 8 : ℝ) ^ n * 3 ^ n * D)
        = ∑' m : ℕ, (k : ℝ) ^ (-x)
            * ((5 / 8 : ℝ) ^ n * 3 ^ n * (aK c L Q K m * (m : ℝ) ^ (-x))) := by
          rw [tsum_mul_left, tsum_mul_left, hD]
      _ = ∑' m : ℕ, H (k * m) := tsum_congr e2
      _ ≤ ∑' d, H d := tsum_comp_le_tsum_of_inj hHs hH0 hinj
  calc ∑ d ∈ (Finset.Icc 1 Y).filter (fun d => Nat.Coprime d L ∧ exactSet Q d = K),
        ‖Sx c (g * Linv L d) d‖ * (d : ℝ) ^ (-x)
      ≤ ∑' m, G m := hstep1
    _ = (k : ℝ) ^ (-x) * ∑ β : ZMod k, fΓ β
          * ∑' m : ℕ, (if (m : ZMod k) = β then aK c L Q K m * (m : ℝ) ^ (-x) else 0) := hstep2
    _ ≤ (k : ℝ) ^ (-x) * (2 * ((5 / 8 : ℝ) ^ n * 3 ^ n) * D) :=
        mul_le_mul_of_nonneg_left hstep3 hkx0
    _ = 2 * ((k : ℝ) ^ (-x) * ((5 / 8 : ℝ) ^ n * 3 ^ n * D)) := by ring
    _ ≤ 2 * ∑' d, H d := by linarith
    _ = 2 * ∑' d : ℕ, (if exactSet Q d = K then Fw c L x Q d else 0) := by
        rw [tsum_congr hHa]

end assembly2

section coreThm

lemma exists_finset_sum_ge (Pr : ℕ → Prop) [DecidablePred Pr]
    (hns : ¬ Summable (fun p : ℕ => if Pr p then (1 : ℝ) / p else 0)) (E : Finset ℕ) (M : ℝ) :
    ∃ P : Finset ℕ, (∀ p ∈ P, Pr p ∧ p ∉ E) ∧ M ≤ ∑ p ∈ P, (1 : ℝ) / p := by
  classical
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ, g = fun p : ℕ => if Pr p then (1 : ℝ) / p else 0 := ⟨_, rfl⟩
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
  refine ⟨(Finset.range n).filter (fun p => Pr p ∧ p ∉ E), ?_, ?_⟩
  · intro p hp
    exact (Finset.mem_filter.mp hp).2
  · refine hn.trans (le_of_eq ?_)
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    rw [hg', hg]
    dsimp only
    by_cases hE : p ∈ E
    · rw [if_pos hE, if_neg (fun h => h.2 hE)]
    · rw [if_neg hE]
      by_cases hc : Pr p
      · rw [if_pos hc, if_pos ⟨hc, hE⟩]
      · rw [if_neg hc, if_neg (fun h => hc h.1)]

lemma equidist' (k : ℕ) (hk : 0 < k) (hk3 : Nat.Coprime 3 k) (E : Finset ℕ) (ε : ℝ)
    (hε : 0 < ε) :
    ∃ (P : Finset ℕ) (η : ℝ), 0 < η ∧ (∀ p ∈ P, p.Prime ∧ p % 3 = 2 ∧ p ∉ E) ∧
      ∀ x : ℝ, 1 < x → x < 1 + η → ∀ a : ℕ → ℝ, (∀ m, 0 ≤ a m) →
        Summable (fun m : ℕ => a m * (m : ℝ) ^ (-x)) → (∀ p ∈ P, ∀ m, a (p * m) = a m) →
        ∀ β : ZMod k, IsUnit β →
          ∑' m : ℕ, (if (m : ZMod k) = β then a m * (m : ℝ) ^ (-x) else 0)
            ≤ (1 + ε) / k.totient * ∑' m : ℕ, a m * (m : ℝ) ^ (-x) := by
  have : NeZero k := ⟨hk.ne'⟩
  exact equidist k hk3 E ε hε

open Classical in
/-- **Core estimate** (logarithmic Hooley bound): the twisted exponential sums over the cube
roots of `c` are `o(1/(x-1))` in Dirichlet-series average. -/
theorem core_bound (c : ℤ) (hc0 : c ≠ 0) (C : ℝ)
    (hC : ∀ y : ℕ, ((Spairs c y).card : ℝ) ≤ C * y)
    (hsplit : ¬ Summable (fun p : ℕ => if Psplit c p then (1 : ℝ) / p else 0))
    (L : ℕ) (hL : 0 < L) (g : ℤ) (hg : g ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ x : ℝ, 1 < x → x < 1 + η → ∀ Y : ℕ,
      ∑ d ∈ (Finset.Icc 1 Y).filter (fun d => Nat.Coprime d L),
        ‖Sx c (g * Linv L d) d‖ * (d : ℝ) ^ (-x) ≤ ε / (x - 1) := by
  have hC1 : 1 ≤ C := by
    have h1 := hC 1
    rw [card_Spairs_eq] at h1
    simp [nu_one] at h1
    exact h1
  have hCpos : 0 < C := by linarith
  -- the split primes
  obtain ⟨Q, hQ1, hQ2⟩ := exists_finset_sum_ge (Psplit c) hsplit
    (Finset.range (max 7 (max (L + 1) (g.natAbs + 1)))) (16 * C / ε)
  have hQ : ∀ q ∈ Q, Psplit c q ∧ ¬ q ∣ L ∧ 7 ≤ q ∧ ¬ (q : ℤ) ∣ g := by
    intro q hq
    obtain ⟨h1, h2⟩ := hQ1 q hq
    rw [Finset.mem_range, not_lt] at h2
    have h7 : 7 ≤ q := (le_max_left _ _).trans h2
    have hL' : L + 1 ≤ q := ((le_max_left _ _).trans (le_max_right _ _)).trans h2
    have hg' : g.natAbs + 1 ≤ q := ((le_max_right _ _).trans (le_max_right _ _)).trans h2
    refine ⟨h1, ?_, h7, ?_⟩
    · intro h
      have := Nat.le_of_dvd hL h
      omega
    · intro h
      have h3 : q ∣ g.natAbs := Int.natCast_dvd.mp h
      have := Nat.le_of_dvd (Int.natAbs_pos.mpr hg) h3
      omega
  have hQp : ∀ q ∈ Q, q.Prime := fun q hq => (hQ q hq).1.1
  -- the equidistribution data for each `K ⊆ Q`
  obtain ⟨E, hE⟩ : ∃ E : Finset ℕ, E = Finset.range (3 * c.natAbs * L + 1) := ⟨_, rfl⟩
  have hEprop : ∀ p : ℕ, p ∉ E → ¬ (p : ℤ) ∣ 3 * c ∧ ¬ p ∣ L := by
    intro p hp
    rw [hE, Finset.mem_range, not_lt] at hp
    have hcpos : 0 < c.natAbs := Int.natAbs_pos.mpr hc0
    constructor
    · intro h
      have h3 : p ∣ (3 * c).natAbs := Int.natCast_dvd.mp h
      rw [Int.natAbs_mul] at h3
      have h4 : (3 : ℤ).natAbs = 3 := rfl
      rw [h4] at h3
      have h5 := Nat.le_of_dvd (by omega) h3
      have h6 : 3 * c.natAbs ≤ 3 * c.natAbs * L := Nat.le_mul_of_pos_right _ hL
      omega
    · intro h
      have h5 := Nat.le_of_dvd hL h
      have h6 : L ≤ 3 * c.natAbs * L := by
        calc L = 1 * L := (one_mul L).symm
          _ ≤ 3 * c.natAbs * L := Nat.mul_le_mul_right L (by omega)
      omega
  have hKdata : ∀ K : Finset ℕ, ∃ (P : Finset ℕ) (η : ℝ), 0 < η ∧ (K ⊆ Q →
      (∀ p ∈ P, p.Prime ∧ p % 3 = 2 ∧ p ∉ E) ∧
      ∀ x : ℝ, 1 < x → x < 1 + η → ∀ a : ℕ → ℝ, (∀ m, 0 ≤ a m) →
        Summable (fun m : ℕ => a m * (m : ℝ) ^ (-x)) → (∀ p ∈ P, ∀ m, a (p * m) = a m) →
        ∀ β : ZMod (∏ q ∈ K, q), IsUnit β →
          ∑' m : ℕ, (if (m : ZMod (∏ q ∈ K, q)) = β then a m * (m : ℝ) ^ (-x) else 0)
            ≤ (1 + 1) / (∏ q ∈ K, q).totient * ∑' m : ℕ, a m * (m : ℝ) ^ (-x)) := by
    intro K
    by_cases hKQ : K ⊆ Q
    · have hk0 : 0 < ∏ q ∈ K, q := Finset.prod_pos (fun q hq => (hQp q (hKQ hq)).pos)
      have hk3 : Nat.Coprime 3 (∏ q ∈ K, q) := by
        apply Nat.Coprime.prod_right
        intro q hq
        have hq1 := (hQ q (hKQ hq)).1
        rw [Nat.coprime_primes Nat.prime_three hq1.1]
        intro h
        have := hq1.2.1
        omega
      obtain ⟨P, η, hη, hP, hmain⟩ := equidist' (∏ q ∈ K, q) hk0 hk3 E 1 one_pos
      exact ⟨P, η, hη, fun _ => ⟨hP, hmain⟩⟩
    · exact ⟨∅, 1, one_pos, fun h => absurd h hKQ⟩
  choose Pf ηf hηf hPf using hKdata
  obtain ⟨ηQ, hηQ, hηQb⟩ := rpow_neg_ge Q
  have hne : (Q.powerset).Nonempty := ⟨∅, Finset.empty_mem_powerset Q⟩
  obtain ⟨η₁, hη₁def⟩ : ∃ η₁ : ℝ, η₁ = (Q.powerset).inf' hne ηf := ⟨_, rfl⟩
  have hη₁pos : 0 < η₁ := by
    rw [hη₁def, Finset.lt_inf'_iff]
    intro K _
    exact hηf K
  have hη₁le : ∀ K ∈ Q.powerset, η₁ ≤ ηf K := by
    intro K hK
    rw [hη₁def]
    exact Finset.inf'_le _ hK
  refine ⟨min (min 1 ηQ) η₁, lt_min (lt_min one_pos hηQ) hη₁pos, ?_⟩
  intro x hx1 hx2 Y
  have hxa : x < 1 + 1 := lt_of_lt_of_le hx2 (by linarith [min_le_left (min 1 ηQ) η₁, min_le_left 1 ηQ])
  have hxb : x < 1 + ηQ := lt_of_lt_of_le hx2 (by linarith [min_le_left (min 1 ηQ) η₁, min_le_right 1 ηQ])
  have hxc : x < 1 + η₁ := lt_of_lt_of_le hx2 (by linarith [min_le_right (min 1 ηQ) η₁])
  have hxpos : 0 < x - 1 := by linarith
  obtain ⟨hs, hsbound⟩ := nu_series c C hC x hx1 (by linarith)
  -- split according to the exact set
  have hmaps : ∀ d ∈ (Finset.Icc 1 Y).filter (fun d => Nat.Coprime d L),
      exactSet Q d ∈ Q.powerset := by
    intro d _
    rw [Finset.mem_powerset]
    exact Finset.filter_subset _ _
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hKb : ∀ K ∈ Q.powerset,
      ∑ d ∈ ((Finset.Icc 1 Y).filter (fun d => Nat.Coprime d L)).filter
          (fun d => exactSet Q d = K), ‖Sx c (g * Linv L d) d‖ * (d : ℝ) ^ (-x)
        ≤ 2 * ∑' d : ℕ, (if exactSet Q d = K then Fw c L x Q d else 0) := by
    intro K hK
    have hKQ : K ⊆ Q := Finset.mem_powerset.mp hK
    obtain ⟨hP, hmain⟩ := hPf K hKQ
    rw [Finset.filter_filter]
    apply K_bound c L g Q hQ K hKQ x hs
    intro β hβ
    have hinv : ∀ p ∈ Pf K, ∀ m, aK c L Q K (p * m) = aK c L Q K m := by
      intro p hp m
      obtain ⟨hpp, hp3, hpE⟩ := hP p hp
      obtain ⟨h3c, hpL⟩ := hEprop p hpE
      have hpQ : p ∉ Q := by
        intro h
        have := (hQ p h).1.2.1
        omega
      exact aK_inv c L Q K hQp p hpp hp3 h3c hpL hpQ m
    have hsa : Summable (fun m : ℕ => aK c L Q K m * (m : ℝ) ^ (-x)) :=
      Summable.of_nonneg_of_le
        (fun m => mul_nonneg (aK_nonneg c L Q K m) (Real.rpow_nonneg (Nat.cast_nonneg m) _))
        (fun m => mul_le_mul_of_nonneg_right (aK_le c L Q K m)
          (Real.rpow_nonneg (Nat.cast_nonneg m) _)) hs
    have h1 := hmain x hx1 (lt_of_lt_of_le hxc (by linarith [hη₁le K hK]))
      (aK c L Q K) (aK_nonneg c L Q K) hsa hinv β hβ
    have e : ((1 : ℝ) + 1) = 2 := by norm_num
    rw [e] at h1
    exact h1
  refine (Finset.sum_le_sum hKb).trans ?_
  rw [← Finset.mul_sum]
  have hsF := summable_Fw c L x Q hs
  have hsumK : ∑ K ∈ Q.powerset, ∑' d : ℕ, (if exactSet Q d = K then Fw c L x Q d else 0)
      = ∑' d : ℕ, Fw c L x Q d := by
    rw [← Summable.tsum_finsetSum]
    · apply tsum_congr
      intro d
      rw [Finset.sum_ite_eq,
        if_pos (Finset.mem_powerset.mpr (show exactSet Q d ⊆ Q from Finset.filter_subset _ _))]
    · intro K _
      refine Summable.of_nonneg_of_le (fun d => ?_) (fun d => ?_) hsF
      · split_ifs
        · exact Fw_nonneg c L x Q d
        · exact le_rfl
      · split_ifs
        · exact le_rfl
        · exact Fw_nonneg c L x Q d
  rw [hsumK]
  have hFw := Fw_sum_le c L x hx1 hs Q (fun q hq => ⟨(hQ q hq).1, (hQ q hq).2.1, (hQ q hq).2.2.1⟩)
  have hbw : ∑' d, bw c L x d ≤ 2 * C / (x - 1) :=
    ((summable_bw c L x hs).tsum_le_tsum (bw_le c L x) hs).trans hsbound
  -- the product over `Q` is small
  have hf : ∀ q ∈ Q, 0 ≤ (q : ℝ) ^ (-x) / 2 ∧ (q : ℝ) ^ (-x) / 2 ≤ 1 := by
    intro q hq
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (hQp q hq).one_le
    have h1 : (q : ℝ) ^ (-x) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hq1 (by linarith)
    have h0 : 0 ≤ (q : ℝ) ^ (-x) := Real.rpow_nonneg (by linarith) _
    constructor <;> linarith
  have hprod := prod_one_sub_le (fun q : ℕ => (q : ℝ) ^ (-x) / 2) Q hf
  have hsumQ : 4 * C / ε ≤ ∑ q ∈ Q, (q : ℝ) ^ (-x) / 2 := by
    have h1 : ∑ q ∈ Q, (1 : ℝ) / q / 4 ≤ ∑ q ∈ Q, (q : ℝ) ^ (-x) / 2 := by
      apply Finset.sum_le_sum
      intro q hq
      have := hηQb q hq (hQp q hq).pos x hx1 hxb
      have hq0 : (0 : ℝ) < q := by exact_mod_cast (hQp q hq).pos
      have e : (1 : ℝ) / q / 4 = 1 / (2 * (q : ℝ)) / 2 := by
        field_simp
        ring
      rw [e]
      linarith
    have h2 : ∑ q ∈ Q, (1 : ℝ) / q / 4 = (∑ q ∈ Q, (1 : ℝ) / q) / 4 := by
      rw [Finset.sum_div]
    have h3 : 4 * C / ε = 16 * C / ε / 4 := by ring
    rw [h3]
    linarith
  obtain ⟨Pi0, hPi0⟩ : ∃ Pi0 : ℝ, Pi0 = ∏ q ∈ Q, (1 - (q : ℝ) ^ (-x) / 2) := ⟨_, rfl⟩
  rw [← hPi0] at hFw hprod
  have hPi0nn : 0 ≤ Pi0 := by
    rw [hPi0]
    exact Finset.prod_nonneg (fun q hq => by linarith [(hf q hq).2])
  have hPismall : Pi0 * (4 * C / ε) ≤ 1 := by
    have h1 : Pi0 * (4 * C / ε) ≤ Pi0 * (1 + ∑ q ∈ Q, (q : ℝ) ^ (-x) / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hPi0nn
    linarith
  have hbw0 : 0 ≤ ∑' d, bw c L x d := tsum_nonneg (bw_nonneg c L x)
  have hfinal : 2 * (Pi0 * (2 * C / (x - 1))) ≤ ε / (x - 1) := by
    have e : 2 * (Pi0 * (2 * C / (x - 1))) = (Pi0 * (4 * C / ε)) * (ε / (x - 1)) := by
      field_simp
      ring
    rw [e]
    have h4 : 0 ≤ ε / (x - 1) := by positivity
    calc (Pi0 * (4 * C / ε)) * (ε / (x - 1)) ≤ 1 * (ε / (x - 1)) :=
          mul_le_mul_of_nonneg_right hPismall h4
      _ = ε / (x - 1) := one_mul _
  calc 2 * ∑' d : ℕ, Fw c L x Q d
      ≤ 2 * (Pi0 * ∑' d, bw c L x d) := by linarith
    _ ≤ 2 * (Pi0 * (2 * C / (x - 1))) := by
        have := mul_le_mul_of_nonneg_left hbw hPi0nn
        linarith
    _ ≤ ε / (x - 1) := hfinal

end coreThm

section sieveClasses

/-- The quantity `3 d (4 e (c - (d (m - j))^3) - d^3)`, a square modulo `ℓ` for bad pairs. -/
def Wf (c m e : ℤ) (d j : ℤ) : ℤ := 3 * d * (4 * e * (c - (d * (m - j)) ^ 3) - d ^ 3)

lemma Wf_sub_dvd (c m e : ℤ) (d j j' n : ℤ) (h : n ∣ j - j') :
    n ∣ Wf c m e d j - Wf c m e d j' := by
  obtain ⟨u, hu⟩ := h
  refine ⟨12 * e * d * (d * u) * ((d * (m - j')) ^ 2 + (d * (m - j')) * (d * (m - j))
    + (d * (m - j)) ^ 2), ?_⟩
  unfold Wf
  have hj : j = j' + n * u := by linarith
  rw [hj]
  ring

/-- Admissible arc index `j` for the modulus `d` at the prime `ℓ`. -/
def adm (c m e : ℤ) (ℓ d j : ℕ) : Prop :=
  ∃ z : ℤ, (ℓ : ℤ) ∣ Wf c m e d j - z ^ 2

lemma adm_congr (c m e : ℤ) (ℓ d j j' : ℕ) (h : (ℓ : ℤ) ∣ (j : ℤ) - j') :
    adm c m e ℓ d j → adm c m e ℓ d j' := by
  rintro ⟨z, hz⟩
  refine ⟨z, ?_⟩
  have h1 := Wf_sub_dvd c m e d j j' ℓ h
  have h2 := dvd_sub hz h1
  have e1 : Wf c m e d j - z ^ 2 - (Wf c m e d j - Wf c m e d j') = Wf c m e d j' - z ^ 2 := by
    ring
  rwa [e1] at h2

lemma adm_mod (c m e : ℤ) (ℓ d j n : ℕ) (hn : ℓ ∣ n) (h : adm c m e ℓ d j) :
    adm c m e ℓ d (j % n) := by
  apply adm_congr c m e ℓ d j (j % n) _ h
  have h1 : (n : ℤ) ∣ ((j % n : ℕ) : ℤ) - (j : ℤ) := natCast_mod_sub j n
  have h2 : (ℓ : ℤ) ∣ ((j % n : ℕ) : ℤ) - (j : ℤ) := dvd_trans (by exact_mod_cast hn) h1
  have h3 := dvd_neg.mpr h2
  have e1 : -(((j % n : ℕ) : ℤ) - (j : ℤ)) = (j : ℤ) - ((j % n : ℕ) : ℤ) := by ring
  rwa [e1] at h3

lemma prime_not_dvd_twelve (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓ5 : 5 ≤ ℓ) : ¬ (ℓ : ℤ) ∣ 12 := by
  intro h
  have h1 : ℓ ∣ 12 := by exact_mod_cast h
  have h2 : ℓ ∣ 2 * (2 * 3) := h1
  rcases (Nat.Prime.dvd_mul hℓ).mp h2 with h3 | h3
  · have := Nat.le_of_dvd (by norm_num) h3
    omega
  · rcases (Nat.Prime.dvd_mul hℓ).mp h3 with h4 | h4
    · have := Nat.le_of_dvd (by norm_num) h4
      omega
    · have := Nat.le_of_dvd (by norm_num) h4
      omega

open Classical in
/-- At most `(ℓ + 1) / 2` residues `a` modulo `ℓ` are admissible. -/
lemma adm_card_le (c m e : ℤ) (he : e ^ 2 = 1) (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓ3 : ℓ % 3 = 2)
    (hℓ5 : 5 ≤ ℓ) (d : ℕ) (hd : ¬ ℓ ∣ d) :
    ((Finset.range ℓ).filter (adm c m e ℓ d)).card ≤ (ℓ + 1) / 2 := by
  have hpp : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.mp hℓ
  have hodd : ℓ % 2 = 1 := by
    rcases Nat.Prime.eq_two_or_odd hℓ with h | h
    · omega
    · exact h
  have hred : ∀ a ∈ (Finset.range ℓ).filter (adm c m e ℓ d),
      ∃ w : ℕ, w < (ℓ + 1) / 2 ∧ (ℓ : ℤ) ∣ Wf c m e d a - (w : ℤ) ^ 2 := by
    intro a ha
    obtain ⟨z, hz⟩ := (Finset.mem_filter.mp ha).2
    have hℓ0 : (ℓ : ℤ) ≠ 0 := by exact_mod_cast hℓ.ne_zero
    have hℓpos : (0 : ℤ) < ℓ := by exact_mod_cast hℓ.pos
    have h0 : 0 ≤ z % (ℓ : ℤ) := Int.emod_nonneg _ hℓ0
    have h1 : z % (ℓ : ℤ) < ℓ := Int.emod_lt_of_pos _ hℓpos
    obtain ⟨y, hy⟩ : ∃ y : ℕ, (y : ℤ) = z % (ℓ : ℤ) := ⟨(z % (ℓ : ℤ)).toNat, Int.toNat_of_nonneg h0⟩
    have hylt : y < ℓ := by
      have : (y : ℤ) < ℓ := by rw [hy]; exact h1
      exact_mod_cast this
    have hzy : (ℓ : ℤ) ∣ z - y := by
      rw [hy, Int.emod_def]
      exact ⟨z / (ℓ : ℤ), by ring⟩
    have hzy2 : (ℓ : ℤ) ∣ z ^ 2 - (y : ℤ) ^ 2 := by
      have e1 : z ^ 2 - (y : ℤ) ^ 2 = (z - y) * (z + y) := by ring
      rw [e1]
      exact dvd_mul_of_dvd_left hzy _
    by_cases hsmall : y < (ℓ + 1) / 2
    · refine ⟨y, hsmall, ?_⟩
      have := dvd_add hz hzy2
      have e1 : Wf c m e d a - z ^ 2 + (z ^ 2 - (y : ℤ) ^ 2) = Wf c m e d a - (y : ℤ) ^ 2 := by
        ring
      rwa [e1] at this
    · refine ⟨ℓ - y, by omega, ?_⟩
      have hcast : ((ℓ - y : ℕ) : ℤ) = (ℓ : ℤ) - y := by
        rw [Nat.cast_sub hylt.le]
      rw [hcast]
      have h3 : (ℓ : ℤ) ∣ (y : ℤ) ^ 2 - ((ℓ : ℤ) - y) ^ 2 :=
        ⟨2 * (y : ℤ) - ℓ, by ring⟩
      have := dvd_add (dvd_add hz hzy2) h3
      have e1 : Wf c m e d a - z ^ 2 + (z ^ 2 - (y : ℤ) ^ 2)
          + ((y : ℤ) ^ 2 - ((ℓ : ℤ) - y) ^ 2) = Wf c m e d a - ((ℓ : ℤ) - y) ^ 2 := by ring
      rwa [e1] at this
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℕ, ∀ a ∈ (Finset.range ℓ).filter (adm c m e ℓ d),
      f a < (ℓ + 1) / 2 ∧ (ℓ : ℤ) ∣ Wf c m e d a - (f a : ℤ) ^ 2 := by
    refine ⟨fun a => if h : ∃ w : ℕ, w < (ℓ + 1) / 2 ∧ (ℓ : ℤ) ∣ Wf c m e d a - (w : ℤ) ^ 2
      then Classical.choose h else 0, ?_⟩
    intro a ha
    have h := hred a ha
    simp only [dif_pos h]
    exact Classical.choose_spec h
  have hcard : ((Finset.range ℓ).filter (adm c m e ℓ d)).card ≤ (Finset.range ((ℓ + 1) / 2)).card := by
    apply Finset.card_le_card_of_injOn f
    · intro a ha
      exact Finset.mem_coe.mpr (Finset.mem_range.mpr (hf a ha).1)
    · intro a ha a' ha' hfa
      have ha1 := Finset.mem_coe.mp ha
      have ha1' := Finset.mem_coe.mp ha'
      have h1 := (hf a ha1).2
      have h2 := (hf a' ha1').2
      have hfa' : f a = f a' := hfa
      rw [hfa'] at h1
      have h3 := dvd_sub h1 h2
      have e1 : Wf c m e d a - (f a' : ℤ) ^ 2 - (Wf c m e d a' - (f a' : ℤ) ^ 2)
          = 12 * (e * ((d : ℤ) * (((d : ℤ) * (m - a')) ^ 3 - ((d : ℤ) * (m - a)) ^ 3))) := by
        unfold Wf
        ring
      rw [e1] at h3
      have hne : ¬ (ℓ : ℤ) ∣ e := by
        intro h
        have h4 : (ℓ : ℤ) ∣ e ^ 2 := dvd_pow h two_ne_zero
        rw [he] at h4
        have h5 : ℓ ∣ 1 := by exact_mod_cast h4
        have := Nat.le_of_dvd one_pos h5
        omega
      have hnd : ¬ (ℓ : ℤ) ∣ (d : ℤ) := by
        intro h
        exact hd (by exact_mod_cast h)
      have h4 : (ℓ : ℤ) ∣ ((d : ℤ) * (m - a')) ^ 3 - ((d : ℤ) * (m - a)) ^ 3 := by
        rcases hpp.dvd_or_dvd h3 with h | h
        · exact absurd h (prime_not_dvd_twelve ℓ hℓ hℓ5)
        · rcases hpp.dvd_or_dvd h with h | h
          · exact absurd h hne
          · rcases hpp.dvd_or_dvd h with h | h
            · exact absurd h hnd
            · exact h
      have h5 := prime_dvd_sub_of_dvd_cube_sub ℓ hℓ hℓ3 _ _ h4
      have e2 : (d : ℤ) * (m - a') - (d : ℤ) * (m - a) = (d : ℤ) * ((a : ℤ) - a') := by ring
      rw [e2] at h5
      have h6 : (ℓ : ℤ) ∣ (a : ℤ) - a' := by
        rcases hpp.dvd_or_dvd h5 with h | h
        · exact absurd h hnd
        · exact h
      have hlt := Finset.mem_range.mp (Finset.mem_filter.mp ha1).1
      have hlt' := Finset.mem_range.mp (Finset.mem_filter.mp ha1').1
      have h7 : (a : ℤ) - a' = 0 := by
        apply Int.eq_zero_of_abs_lt_dvd h6
        rw [abs_lt]
        constructor <;> omega
      omega
  rw [Finset.card_range] at hcard
  exact hcard

open Classical in
/-- Chinese remainder count of the admissible arc indices modulo `L = ∏ S`. -/
lemma jclass_card_le (c m e : ℤ) (he : e ^ 2 = 1) (d : ℕ) :
    ∀ S : Finset ℕ, (∀ ℓ ∈ S, ℓ.Prime ∧ ℓ % 3 = 2 ∧ 5 ≤ ℓ ∧ ¬ ℓ ∣ d) →
      (((Finset.range (∏ ℓ ∈ S, ℓ)).filter (fun j => ∀ ℓ ∈ S, adm c m e ℓ d j)).card : ℝ)
        ≤ ∏ ℓ ∈ S, (((ℓ : ℝ) + 1) / 2) := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    simp
  | insert ℓ S hℓS ih =>
    intro hS
    obtain ⟨hℓp, hℓ3, hℓ5, hℓd⟩ := hS ℓ (Finset.mem_insert_self ℓ S)
    have hS' : ∀ ℓ' ∈ S, ℓ'.Prime ∧ ℓ' % 3 = 2 ∧ 5 ≤ ℓ' ∧ ¬ ℓ' ∣ d :=
      fun ℓ' h => hS ℓ' (Finset.mem_insert_of_mem h)
    have ih' := ih hS'
    have hcop : Nat.Coprime ℓ (∏ ℓ' ∈ S, ℓ') := by
      apply Nat.Coprime.prod_right
      intro ℓ' h
      exact (Nat.coprime_primes hℓp (hS' ℓ' h).1).mpr (fun h2 => hℓS (h2 ▸ h))
    have hL'pos : 0 < ∏ ℓ' ∈ S, ℓ' := Finset.prod_pos (fun ℓ' h => (hS' ℓ' h).1.pos)
    rw [Finset.prod_insert hℓS, Finset.prod_insert hℓS]
    have hinj : ((Finset.range (ℓ * ∏ ℓ' ∈ S, ℓ')).filter
          (fun j => ∀ ℓ'' ∈ insert ℓ S, adm c m e ℓ'' d j)).card
        ≤ (((Finset.range ℓ).filter (adm c m e ℓ d)) ×ˢ
            ((Finset.range (∏ ℓ' ∈ S, ℓ')).filter (fun j => ∀ ℓ' ∈ S, adm c m e ℓ' d j))).card := by
      apply Finset.card_le_card_of_injOn (fun j => (j % ℓ, j % ∏ ℓ' ∈ S, ℓ'))
      · intro j hj
        obtain ⟨hj1, hj2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hj)
        rw [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_filter,
          Finset.mem_range, Finset.mem_range]
        refine ⟨⟨Nat.mod_lt j hℓp.pos, ?_⟩, ⟨Nat.mod_lt j hL'pos, ?_⟩⟩
        · exact adm_mod c m e ℓ d j ℓ (dvd_refl ℓ) (hj2 ℓ (Finset.mem_insert_self ℓ S))
        · intro ℓ' h
          exact adm_mod c m e ℓ' d j _ (Finset.dvd_prod_of_mem _ h)
            (hj2 ℓ' (Finset.mem_insert_of_mem h))
      · intro j hj j' hj' h
        have hj1 := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).1
        have hj1' := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hj')).1
        rw [Prod.mk.injEq] at h
        have h1 : j ≡ j' [MOD ℓ] := h.1
        have h2 : j ≡ j' [MOD ∏ ℓ' ∈ S, ℓ'] := h.2
        exact eq_of_modEq_of_lt ((Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h1, h2⟩) hj1 hj1'
    rw [Finset.card_product] at hinj
    have h1 := adm_card_le c m e he ℓ hℓp hℓ3 hℓ5 d hℓd
    have h2 : (((Finset.range ℓ).filter (adm c m e ℓ d)).card : ℝ) ≤ ((ℓ : ℝ) + 1) / 2 := by
      have h3 : (((ℓ + 1) / 2 : ℕ) : ℝ) ≤ ((ℓ : ℝ) + 1) / 2 := by
        have := Nat.div_mul_le_self (ℓ + 1) 2
        have h4 : ((((ℓ + 1) / 2 : ℕ) : ℝ)) * 2 ≤ (ℓ : ℝ) + 1 := by exact_mod_cast this
        linarith
      exact (by exact_mod_cast h1 : (((Finset.range ℓ).filter (adm c m e ℓ d)).card : ℝ)
        ≤ (((ℓ + 1) / 2 : ℕ) : ℝ)).trans h3
    calc (((Finset.range (ℓ * ∏ ℓ' ∈ S, ℓ')).filter
          (fun j => ∀ ℓ'' ∈ insert ℓ S, adm c m e ℓ'' d j)).card : ℝ)
        ≤ (((Finset.range ℓ).filter (adm c m e ℓ d)).card : ℝ)
          * (((Finset.range (∏ ℓ' ∈ S, ℓ')).filter
              (fun j => ∀ ℓ' ∈ S, adm c m e ℓ' d j)).card : ℝ) := by exact_mod_cast hinj
      _ ≤ (((ℓ : ℝ) + 1) / 2) * ∏ ℓ' ∈ S, (((ℓ' : ℝ) + 1) / 2) :=
          mul_le_mul h2 ih' (Nat.cast_nonneg _) (by positivity)

end sieveClasses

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



end OMA477
