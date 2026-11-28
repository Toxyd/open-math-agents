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


open Polynomial NumberField

/-- The polynomial `X^3 - c` over `ℚ`. -/
noncomputable def fpoly (c : ℤ) : ℚ[X] := X ^ 3 - C (c : ℚ)

lemma fpoly_monic (c : ℤ) : (fpoly c).Monic := monic_X_pow_sub_C _ (by norm_num)

lemma fpoly_ne_zero (c : ℤ) : fpoly c ≠ 0 := (fpoly_monic c).ne_zero

lemma fpoly_irreducible (c : ℤ) (hc : ¬ ∃ m : ℤ, m ^ 3 = c) : Irreducible (fpoly c) := by
  unfold fpoly
  apply X_pow_sub_C_irreducible_of_prime Nat.prime_three
  intro b hb
  have hint : IsIntegral ℤ b := by
    refine ⟨X ^ 3 - C c, monic_X_pow_sub_C _ (by norm_num), ?_⟩
    simp only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, hb]
    simp
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  apply hc
  refine ⟨y, ?_⟩
  have : ((y ^ 3 : ℤ) : ℚ) = (c : ℚ) := by
    push_cast
    rw [← hb, ← hy]; rfl
  exact_mod_cast this

section field

variable (c : ℤ) [hirr : Fact (Irreducible (fpoly c))]

/-- The cubic field `ℚ(θ)`, `θ^3 = c`. -/
abbrev Kc := AdjoinRoot (fpoly c)

/-- The generator `θ`. -/
noncomputable def theta : Kc c := AdjoinRoot.root (fpoly c)

lemma theta_cube : (theta c) ^ 3 = (algebraMap ℚ (Kc c) (c : ℚ)) := by
  have h := AdjoinRoot.eval₂_root (fpoly c)
  unfold fpoly at h
  simp only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C] at h
  exact sub_eq_zero.mp h

lemma norm_sub_theta (a : ℚ) :
    Algebra.norm ℚ (algebraMap ℚ (Kc c) a - theta c) = a ^ 3 - c := by
  classical
  let pb := AdjoinRoot.powerBasis (fpoly_ne_zero c)
  have hgen : pb.gen = theta c := AdjoinRoot.powerBasis_gen (fpoly_ne_zero c)
  have hmin : minpoly ℚ pb.gen = fpoly c := by
    have h1 : minpoly ℚ (AdjoinRoot.root (fpoly c)) = fpoly c * C (fpoly c).leadingCoeff⁻¹ :=
      AdjoinRoot.minpoly_root (fpoly_ne_zero c)
    have h2 : fpoly c * C (fpoly c).leadingCoeff⁻¹ = fpoly c := by
      rw [(fpoly_monic c).leadingCoeff]; simp
    exact (congrArg (minpoly ℚ) hgen).trans (h1.trans h2)
  have h0 := Algebra.norm_eq_matrix_det pb.basis (algebraMap ℚ (Kc c) a - theta c)
  refine h0.trans ?_
  have h3 : Algebra.leftMulMatrix pb.basis (algebraMap ℚ (Kc c) a - theta c)
      = Matrix.scalar (Fin pb.dim) a - Algebra.leftMulMatrix pb.basis pb.gen := by
    rw [map_sub, hgen]
    congr 1
    exact AlgHom.commutes _ a
  rw [h3, ← Matrix.eval_charpoly, charpoly_leftMulMatrix]
  have h4 : eval a (fpoly c) = a ^ 3 - c := by simp [fpoly]
  exact (congrArg (eval a) hmin).trans h4

lemma theta_integral : IsIntegral ℤ (theta c) := by
  refine ⟨X ^ 3 - C c, monic_X_pow_sub_C _ (by norm_num), ?_⟩
  simp only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]
  rw [theta_cube]
  simp

/-- `θ` as an algebraic integer. -/
noncomputable def thetaO : 𝓞 (Kc c) := ⟨theta c, theta_integral c⟩

lemma coe_thetaO : ((thetaO c : 𝓞 (Kc c)) : Kc c) = theta c := rfl

lemma thetaO_cube : (thetaO c) ^ 3 = (c : 𝓞 (Kc c)) := by
  apply RingOfIntegers.ext
  have h := theta_cube c
  push_cast
  change theta c ^ 3 = ((c : 𝓞 (Kc c)) : Kc c)
  rw [h]
  simp

lemma norm_int_sub (a : ℤ) :
    Algebra.norm ℤ ((a : 𝓞 (Kc c)) - thetaO c) = a ^ 3 - c := by
  have h := Algebra.coe_norm_int ((a : 𝓞 (Kc c)) - thetaO c)
  have h2 : (((a : 𝓞 (Kc c)) - thetaO c : 𝓞 (Kc c)) : Kc c)
      = algebraMap ℚ (Kc c) (a : ℚ) - theta c := by
    simp [coe_thetaO]
  rw [h2, norm_sub_theta] at h
  exact_mod_cast h

lemma finrank_Kc : Module.finrank ℚ (Kc c) = 3 := by
  have h := (AdjoinRoot.powerBasis (fpoly_ne_zero c)).finrank
  rw [AdjoinRoot.powerBasis_dim] at h
  rw [h]
  unfold fpoly
  exact natDegree_X_pow_sub_C

lemma norm_int (d : ℤ) : Algebra.norm ℤ (d : 𝓞 (Kc c)) = d ^ 3 := by
  have h := Algebra.coe_norm_int (d : 𝓞 (Kc c))
  have h2 : ((d : 𝓞 (Kc c)) : Kc c) = algebraMap ℚ (Kc c) (d : ℚ) := by simp
  rw [h2, Algebra.norm_algebraMap, finrank_Kc] at h
  exact_mod_cast h

/-- The cofactor `a^2 + a θ + θ^2` of `a - θ` in `a^3 - c`. -/
noncomputable def wO (a : ℤ) : 𝓞 (Kc c) := (a : 𝓞 (Kc c)) ^ 2 + a * thetaO c + (thetaO c) ^ 2

lemma sub_mul_wO (a : ℤ) :
    ((a : 𝓞 (Kc c)) - thetaO c) * wO c a = ((a ^ 3 - c : ℤ) : 𝓞 (Kc c)) := by
  have h := thetaO_cube c
  unfold wO
  push_cast
  linear_combination (-1 : 𝓞 (Kc c)) * h

lemma norm_wO (a : ℤ) (ha : a ^ 3 - c ≠ 0) : Algebra.norm ℤ (wO c a) = (a ^ 3 - c) ^ 2 := by
  have h := congrArg (Algebra.norm ℤ) (sub_mul_wO c a)
  rw [map_mul, norm_int_sub, norm_int] at h
  have h3 : (a ^ 3 - c) * Algebra.norm ℤ (wO c a) = (a ^ 3 - c) * (a ^ 3 - c) ^ 2 := by
    rw [h]; ring
  exact mul_left_cancel₀ ha h3


lemma absNorm_dvd_of_mem (I : Ideal (𝓞 (Kc c))) (x : 𝓞 (Kc c)) (hx : x ∈ I) :
    (Ideal.absNorm I : ℤ) ∣ Algebra.norm ℤ x := by
  have h1 : Ideal.span {x} ≤ I := (Ideal.span_singleton_le_iff_mem I).mpr hx
  have h2 := Ideal.absNorm_dvd_absNorm_of_le h1
  rw [Ideal.absNorm_span_singleton] at h2
  exact Int.natCast_dvd.mpr h2


end field

section split

variable (c : ℤ) [hirr : Fact (Irreducible (fpoly c))]

/-- A proper ideal containing a rational prime `p` and an integer `n` forces `p ∣ n`. -/
lemma int_dvd_of_mem (P : Ideal (𝓞 (Kc c))) (hP : P ≠ ⊤) (p : ℕ) (hp : p.Prime)
    (hpP : ((p : ℤ) : 𝓞 (Kc c)) ∈ P) (n : ℤ) (hn : (n : 𝓞 (Kc c)) ∈ P) : (p : ℤ) ∣ n := by
  by_contra hnd
  have hcop : IsCoprime (p : ℤ) n := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have h2 : ¬ p ∣ n.natAbs := fun h => hnd (Int.natCast_dvd.mpr h)
    have h3 := (Nat.Prime.coprime_iff_not_dvd hp).mpr h2
    simpa [Int.gcd] using h3
  obtain ⟨a, b, hab⟩ := hcop
  apply hP
  rw [Ideal.eq_top_iff_one]
  have h1 : ((a * p + b * n : ℤ) : 𝓞 (Kc c)) ∈ P := by
    push_cast
    exact P.add_mem (P.mul_mem_left _ hpP) (P.mul_mem_left _ hn)
  rw [hab] at h1
  simpa using h1

lemma natCast_mem_of_absNorm (P : Ideal (𝓞 (Kc c))) (p : ℕ) (hN : Ideal.absNorm P = p) :
    ((p : ℤ) : 𝓞 (Kc c)) ∈ P := by
  have := Ideal.absNorm_mem P
  rw [hN] at this
  simpa using this

/-- A prime ideal of prime norm `p` gives a cube root of `c` modulo `p`. -/
lemma exists_root_of_absNorm_prime (P : Ideal (𝓞 (Kc c))) (hP : P ≠ ⊤) (p : ℕ) (hp : p.Prime)
    (hN : Ideal.absNorm P = p) :
    ∃ r : ℕ, r < p ∧ ((r : ℤ) : 𝓞 (Kc c)) - thetaO c ∈ P ∧ (p : ℤ) ∣ (r : ℤ) ^ 3 - c := by
  have hpP := natCast_mem_of_absNorm c P p hN
  have hfin : Finite (𝓞 (Kc c) ⧸ P) := by
    rw [← Ideal.absNorm_ne_zero_iff, hN]; exact hp.ne_zero
  let f : Fin p → 𝓞 (Kc c) ⧸ P := fun i => Ideal.Quotient.mk P (((i : ℕ) : ℤ) : 𝓞 (Kc c))
  have hinj : Function.Injective f := by
    intro i j hij
    have h1 : ((((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) : ℤ) : 𝓞 (Kc c)) ∈ P := by
      push_cast
      exact Ideal.Quotient.eq.mp hij
    have h2 := int_dvd_of_mem c P hP p hp hpP _ h1
    have hi := i.isLt
    have hj := j.isLt
    have h3 : ((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) = 0 := by
      apply Int.eq_zero_of_abs_lt_dvd h2
      rw [abs_lt]; constructor <;> omega
    exact Fin.ext (by omega)
  have hcard : Nat.card (𝓞 (Kc c) ⧸ P) ≤ Nat.card (Fin p) := by
    rw [Nat.card_fin]
    have : Ideal.absNorm P = Nat.card (𝓞 (Kc c) ⧸ P) := by
      rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
    omega
  have hbij := hinj.bijective_of_nat_card_le hcard
  obtain ⟨i, hi⟩ := hbij.2 (Ideal.Quotient.mk P (thetaO c))
  have hmem : (((i : ℕ) : ℤ) : 𝓞 (Kc c)) - thetaO c ∈ P := Ideal.Quotient.eq.mp hi
  refine ⟨i, i.isLt, hmem, ?_⟩
  apply int_dvd_of_mem c P hP p hp hpP
  have := P.mul_mem_right (wO c ((i : ℕ) : ℤ)) hmem
  rw [sub_mul_wO] at this
  exact this

/-- Two prime ideals of the same prime norm `p ∤ 3c` attached to the same root coincide. -/
lemma prime_unique_of_root (P₁ P₂ : Ideal (𝓞 (Kc c))) (h1 : P₁.IsPrime) (h2 : P₂.IsPrime)
    (p : ℕ) (hp : p.Prime) (hN1 : Ideal.absNorm P₁ = p) (hN2 : Ideal.absNorm P₂ = p)
    (hp3c : ¬ (p : ℤ) ∣ 3 * c) (r : ℤ)
    (hr1 : (r : 𝓞 (Kc c)) - thetaO c ∈ P₁) (hr2 : (r : 𝓞 (Kc c)) - thetaO c ∈ P₂) :
    P₁ = P₂ := by
  by_contra hne
  have h10 : P₁ ≠ ⊥ := by
    rintro rfl
    rw [Ideal.absNorm_bot] at hN1
    exact hp.ne_zero hN1.symm
  have h20 : P₂ ≠ ⊥ := by
    rintro rfl
    rw [Ideal.absNorm_bot] at hN2
    exact hp.ne_zero hN2.symm
  have hmax1 : P₁.IsMaximal := h1.isMaximal h10
  have hmax2 : P₂.IsMaximal := h2.isMaximal h20
  have hcop : P₁ ⊔ P₂ = ⊤ := Ideal.IsMaximal.coprime_of_ne hmax1 hmax2 hne
  have hmul : P₁ * P₂ = P₁ ⊓ P₂ := Ideal.mul_eq_inf_of_coprime hcop
  have hpP1 := natCast_mem_of_absNorm c P₁ p hN1
  have hpP2 := natCast_mem_of_absNorm c P₂ p hN2
  have key : ∀ a : ℤ, (a : 𝓞 (Kc c)) - thetaO c ∈ P₁ → (a : 𝓞 (Kc c)) - thetaO c ∈ P₂ →
      ((p : ℤ) ^ 2) ∣ a ^ 3 - c := by
    intro a ha1 ha2
    have hmem : (a : 𝓞 (Kc c)) - thetaO c ∈ P₁ * P₂ := by
      rw [hmul]; exact ⟨ha1, ha2⟩
    have := absNorm_dvd_of_mem c (P₁ * P₂) _ hmem
    rw [map_mul, hN1, hN2, norm_int_sub] at this
    have e : ((p * p : ℕ) : ℤ) = (p : ℤ) ^ 2 := by push_cast; ring
    rw [e] at this
    exact this
  have k1 := key r hr1 hr2
  have k2 := key (r + p)
    (by
      have : ((r + p : ℤ) : 𝓞 (Kc c)) - thetaO c
          = ((r : 𝓞 (Kc c)) - thetaO c) + ((p : ℤ) : 𝓞 (Kc c)) := by push_cast; ring
      rw [this]; exact P₁.add_mem hr1 hpP1)
    (by
      have : ((r + p : ℤ) : 𝓞 (Kc c)) - thetaO c
          = ((r : 𝓞 (Kc c)) - thetaO c) + ((p : ℤ) : 𝓞 (Kc c)) := by push_cast; ring
      rw [this]; exact P₂.add_mem hr2 hpP2)
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have k3 : (p : ℤ) * (p : ℤ) ∣ (p : ℤ) * (3 * r ^ 2 + 3 * r * p + (p : ℤ) ^ 2) := by
    have := dvd_sub k2 k1
    have e : (r + (p : ℤ)) ^ 3 - c - (r ^ 3 - c)
        = (p : ℤ) * (3 * r ^ 2 + 3 * r * p + (p : ℤ) ^ 2) := by ring
    have e2 : (p : ℤ) ^ 2 = (p : ℤ) * (p : ℤ) := by ring
    rw [e] at this
    exact e2 ▸ this
  have k4 : (p : ℤ) ∣ 3 * r ^ 2 + 3 * r * p + (p : ℤ) ^ 2 :=
    (mul_dvd_mul_iff_left hp0).mp k3
  have k5 : (p : ℤ) ∣ 3 * r ^ 2 := by
    have h : (p : ℤ) ∣ 3 * r * p + (p : ℤ) ^ 2 := ⟨3 * r + p, by ring⟩
    have := dvd_sub k4 h
    have e : 3 * r ^ 2 + 3 * r * p + (p : ℤ) ^ 2 - (3 * r * p + (p : ℤ) ^ 2) = 3 * r ^ 2 := by ring
    rw [e] at this
    exact this
  have hpp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rcases hpp.dvd_or_dvd k5 with h | h
  · exact hp3c (dvd_mul_of_dvd_left h c)
  · have hr : (p : ℤ) ∣ r := hpp.dvd_of_dvd_pow h
    have h4 : (p : ℤ) ∣ r ^ 3 - c := dvd_trans (dvd_pow_self _ two_ne_zero) k1
    have h5 : (p : ℤ) ∣ c := by
      have h3 : (p : ℤ) ∣ r ^ 3 := dvd_pow hr three_ne_zero
      have := dvd_sub h3 h4
      simpa using this
    exact hp3c (dvd_mul_of_dvd_right h5 3)

lemma absNorm_dvd_cube (P : Ideal (𝓞 (Kc c))) (p : ℕ)
    (hpP : ((p : ℤ) : 𝓞 (Kc c)) ∈ P) : Ideal.absNorm P ∣ p ^ 3 := by
  have := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem P).mpr hpP)
  rw [Ideal.absNorm_span_singleton, norm_int] at this
  simpa [Int.natAbs_pow] using this

/-- The norm of a prime ideal above `p` is `p ^ f` with `1 ≤ f ≤ 3`. -/
lemma absNorm_eq_pow (P : Ideal (𝓞 (Kc c))) (hP : P ≠ ⊤) (p : ℕ) (hp : p.Prime)
    (hpP : ((p : ℤ) : 𝓞 (Kc c)) ∈ P) :
    ∃ f : ℕ, 1 ≤ f ∧ f ≤ 3 ∧ Ideal.absNorm P = p ^ f := by
  obtain ⟨k, hk, hk2⟩ := (Nat.dvd_prime_pow hp).mp (absNorm_dvd_cube c P p hpP)
  refine ⟨k, ?_, hk, hk2⟩
  rcases Nat.eq_zero_or_pos k with rfl | h
  · rw [pow_zero] at hk2
    exact absurd (Ideal.absNorm_eq_one_iff.mp hk2) hP
  · exact h

/-- At most three prime ideals contain a given rational prime. -/
lemma card_primes_over_le (p : ℕ) (hp : p.Prime) (s : Finset (Ideal (𝓞 (Kc c))))
    (hs : ∀ P ∈ s, P.IsPrime ∧ ((p : ℤ) : 𝓞 (Kc c)) ∈ P) : s.card ≤ 3 := by
  have hp0 : ((p : ℤ) : 𝓞 (Kc c)) ≠ 0 := by
    exact_mod_cast hp.ne_zero
  have hne : ∀ P ∈ s, P ≠ ⊥ := by
    intro P hP h
    have := (hs P hP).2
    rw [h] at this
    exact hp0 (by simpa using this)
  have hdvd : ∏ P ∈ s, P ∣ Ideal.span {((p : ℤ) : 𝓞 (Kc c))} := by
    apply Finset.prod_primes_dvd
    · intro P hP; exact Ideal.prime_of_isPrime (hne P hP) (hs P hP).1
    · intro P hP
      rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
      exact (hs P hP).2
  have h1 := map_dvd Ideal.absNorm hdvd
  rw [map_prod, Ideal.absNorm_span_singleton, norm_int] at h1
  have h1' : ∏ P ∈ s, Ideal.absNorm P ∣ p ^ 3 := by simpa [Int.natAbs_pow] using h1
  have h2 : ∀ P ∈ s, p ≤ Ideal.absNorm P := by
    intro P hP
    obtain ⟨f, hf1, _, hf⟩ := absNorm_eq_pow c P (hs P hP).1.ne_top p hp (hs P hP).2
    rw [hf]
    exact Nat.le_self_pow (by omega) p
  have h3 : p ^ s.card ≤ ∏ P ∈ s, Ideal.absNorm P := by
    calc p ^ s.card = ∏ _P ∈ s, p := by simp
      _ ≤ ∏ P ∈ s, Ideal.absNorm P := Finset.prod_le_prod (fun _ _ => Nat.zero_le _) h2
  have h4 : ∏ P ∈ s, Ideal.absNorm P ≤ p ^ 3 := Nat.le_of_dvd (pow_pos hp.pos 3) h1'
  exact (Nat.pow_le_pow_iff_right hp.one_lt).mp (h3.trans h4)

/-- Every nonzero prime ideal contains a rational prime. -/
lemma exists_prime_mem (P : Ideal (𝓞 (Kc c))) (hP : P.IsPrime) (hP0 : P ≠ ⊥) :
    ∃ p : ℕ, p.Prime ∧ ((p : ℤ) : 𝓞 (Kc c)) ∈ P := by
  have key : ∀ n : ℕ, n ≠ 0 → n ≠ 1 → (n : 𝓞 (Kc c)) ∈ P →
      ∃ p : ℕ, p.Prime ∧ ((p : ℤ) : 𝓞 (Kc c)) ∈ P := by
    intro n
    refine Nat.recOnMul (motive := fun n => n ≠ 0 → n ≠ 1 → (n : 𝓞 (Kc c)) ∈ P →
      ∃ p : ℕ, p.Prime ∧ ((p : ℤ) : 𝓞 (Kc c)) ∈ P) ?_ ?_ ?_ ?_ n
    · intro h; exact absurd rfl h
    · intro _ h; exact absurd rfl h
    · intro p hp _ _ h; exact ⟨p, hp, by simpa using h⟩
    · intro a b iha ihb h0 h1 h
      have hab : (a : 𝓞 (Kc c)) * (b : 𝓞 (Kc c)) ∈ P := by simpa using h
      rcases hP.mem_or_mem hab with ha | hb
      · have ha0 : a ≠ 0 := by rintro rfl; simp at h0
        have ha1 : a ≠ 1 := by
          rintro rfl
          apply hP.ne_top
          rw [Ideal.eq_top_iff_one]
          simpa using ha
        exact iha ha0 ha1 ha
      · have hb0 : b ≠ 0 := by rintro rfl; simp at h0
        have hb1 : b ≠ 1 := by
          rintro rfl
          apply hP.ne_top
          rw [Ideal.eq_top_iff_one]
          simpa using hb
        exact ihb hb0 hb1 hb
  have hN0 : Ideal.absNorm P ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact hP0
  have hN1 : Ideal.absNorm P ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]; exact hP.ne_top
  exact key _ hN0 hN1 (Ideal.absNorm_mem P)

end split

/-- Ideals of bounded norm are at most linearly many (from Mathlib's asymptotic count). -/
lemma ideal_count_le (K : Type*) [Field K] [NumberField K] :
    ∃ C : ℝ, ∀ y : ℕ, 1 ≤ y →
      ((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) y).toFinset.card : ℝ) ≤ C * y := by
  have h := NumberField.Ideal.tendsto_norm_le_div_atTop K
  set κ : ℝ := (2 ^ InfinitePlace.nrRealPlaces K * (2 * Real.pi) ^ InfinitePlace.nrComplexPlaces K
    * Units.regulator K * classNumber K) / (Units.torsionOrder K * Real.sqrt |(discr K : ℝ)|) with hκ
  have hev := h.eventually_lt_const (lt_add_one _)
  obtain ⟨s₀, hs₀⟩ := Filter.eventually_atTop.mp hev
  set Y₀ : ℕ := max 1 ⌈s₀⌉₊ with hY₀
  have hY1 : 1 ≤ Y₀ := le_max_left _ _
  have key : ∀ y : ℕ, Y₀ ≤ y →
      ((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) y).toFinset.card : ℝ) ≤ (κ + 1) * y := by
    intro y hy
    have hy1 : 1 ≤ y := hY1.trans hy
    have hy0 : (0 : ℝ) < y := by exact_mod_cast hy1
    have hs : s₀ ≤ (y : ℝ) :=
      (Nat.le_ceil s₀).trans (by exact_mod_cast (le_max_right 1 ⌈s₀⌉₊).trans hy)
    have h1 := hs₀ (y : ℝ) hs
    have e : (Nat.card {I : Ideal (𝓞 K) // (Ideal.absNorm I : ℝ) ≤ (y : ℝ)} : ℝ)
        = ((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) y).toFinset.card : ℝ) := by
      congr 1
      have e1 : {I : Ideal (𝓞 K) | (Ideal.absNorm I : ℝ) ≤ (y : ℝ)}
          = {I : Ideal (𝓞 K) | Ideal.absNorm I ≤ y} := by
        ext I
        simp only [Set.mem_ofPred_eq, Nat.cast_le]
      have e2 : Nat.card {I : Ideal (𝓞 K) // (Ideal.absNorm I : ℝ) ≤ (y : ℝ)}
          = Set.ncard {I : Ideal (𝓞 K) | (Ideal.absNorm I : ℝ) ≤ (y : ℝ)} :=
        Nat.card_coe_set_eq _
      rw [e2, e1, Set.ncard_eq_toFinset_card _ (Ideal.finite_setOfPred_absNorm_le y)]
    rw [e] at h1
    rw [div_lt_iff₀ hy0] at h1
    exact h1.le
  refine ⟨(|κ| + 1) * Y₀, ?_⟩
  intro y hy
  have hy0 : (0 : ℝ) < y := by exact_mod_cast hy
  have hY0 : (1 : ℝ) ≤ Y₀ := by exact_mod_cast hY1
  have hk : κ + 1 ≤ |κ| + 1 := by linarith [le_abs_self κ]
  have hkpos : 0 ≤ |κ| + 1 := by positivity
  rcases le_or_gt Y₀ y with h1 | h1
  · calc ((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) y).toFinset.card : ℝ)
        ≤ (κ + 1) * y := key y h1
      _ ≤ (|κ| + 1) * y := mul_le_mul_of_nonneg_right hk hy0.le
      _ = (|κ| + 1) * 1 * y := by ring
      _ ≤ (|κ| + 1) * Y₀ * y := by gcongr
  · have hsub : (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) y).toFinset
        ⊆ (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) Y₀).toFinset := by
      intro I hI
      rw [Set.Finite.mem_toFinset] at hI ⊢
      exact le_trans hI h1.le
    calc ((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) y).toFinset.card : ℝ)
        ≤ ((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) Y₀).toFinset.card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ (κ + 1) * Y₀ := key Y₀ (le_refl _)
      _ ≤ (|κ| + 1) * Y₀ := mul_le_mul_of_nonneg_right hk (by positivity)
      _ = (|κ| + 1) * Y₀ * 1 := by ring
      _ ≤ (|κ| + 1) * Y₀ * y := by
          have : (1 : ℝ) ≤ y := by exact_mod_cast hy
          gcongr


section idealsums

variable (K : Type*) [Field K] [NumberField K]

open Classical in
/-- Nonzero ideals of norm at most `Y`. -/
noncomputable def idealsLe (Y : ℕ) : Finset (Ideal (𝓞 K)) :=
  (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) Y).toFinset.filter (fun I => I ≠ ⊥)

lemma mem_idealsLe (Y : ℕ) (I : Ideal (𝓞 K)) :
    I ∈ idealsLe K Y ↔ Ideal.absNorm I ≤ Y ∧ I ≠ ⊥ := by
  classical
  simp [idealsLe]

open Classical in
/-- Nonzero prime ideals of norm at most `Y`. -/
noncomputable def primesLe (Y : ℕ) : Finset (Ideal (𝓞 K)) :=
  (idealsLe K Y).filter (fun I => I.IsPrime)

lemma mem_primesLe (Y : ℕ) (P : Ideal (𝓞 K)) :
    P ∈ primesLe K Y ↔ (Ideal.absNorm P ≤ Y ∧ P ≠ ⊥) ∧ P.IsPrime := by
  classical
  simp [primesLe, mem_idealsLe]

lemma absNorm_pos' (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) : 0 < Ideal.absNorm I :=
  Nat.pos_of_ne_zero (by rwa [Ne, Ideal.absNorm_eq_zero_iff])

lemma two_le_absNorm (P : Ideal (𝓞 K)) (hP : P.IsPrime) (hP0 : P ≠ ⊥) : 2 ≤ Ideal.absNorm P := by
  have h0 := absNorm_pos' K P hP0
  have h1 : Ideal.absNorm P ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]; exact hP.ne_top
  omega

open Classical in
/-- `log N(I)` is at most the sum of `log N(P)` over prime powers `P ^ j` dividing `I`. -/
lemma log_absNorm_le (Y : ℕ) (I : Ideal (𝓞 K)) (hI : I ∈ idealsLe K Y) :
    Real.log (Ideal.absNorm I) ≤ ∑ P ∈ primesLe K Y, ∑ j ∈ Finset.Icc 1 Y,
      (if P ^ j ∣ I then Real.log (Ideal.absNorm P) else 0) := by
  classical
  obtain ⟨hIY, hI0⟩ := (mem_idealsLe K Y I).mp hI
  set F := UniqueFactorizationMonoid.normalizedFactors I with hF
  have hprod : I = ∏ P ∈ F.toFinset, P ^ F.count P := by
    rw [← Finset.prod_multiset_count]
    exact (Ideal.prod_normalizedFactors_eq_self hI0).symm
  have hNpos := absNorm_pos' K I hI0
  have hmemF : ∀ P ∈ F.toFinset, P.IsPrime ∧ P ≠ ⊥ ∧ P ∣ I := by
    intro P hP
    rw [Multiset.mem_toFinset] at hP
    have hpr := UniqueFactorizationMonoid.prime_of_normalized_factor P hP
    exact ⟨Ideal.isPrime_of_prime hpr, hpr.ne_zero,
      UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP⟩
  have hpowdvd : ∀ P ∈ F.toFinset, P ^ F.count P ∣ I := by
    intro P hP
    have := Finset.dvd_prod_of_mem (fun P => P ^ F.count P) hP
    rwa [← hprod] at this
  have hlog : Real.log (Ideal.absNorm I)
      = ∑ P ∈ F.toFinset, (F.count P : ℝ) * Real.log (Ideal.absNorm P) := by
    have h1 : Ideal.absNorm I = ∏ P ∈ F.toFinset, Ideal.absNorm P ^ F.count P := by
      conv_lhs => rw [hprod]
      rw [map_prod]
      simp only [map_pow]
    rw [h1]
    push_cast
    rw [Real.log_prod]
    · apply Finset.sum_congr rfl
      intro P _
      rw [Real.log_pow]
    · intro P hP
      have := absNorm_pos' K P (hmemF P hP).2.1
      positivity
  rw [hlog]
  have hsub : F.toFinset ⊆ primesLe K Y := by
    intro P hP
    obtain ⟨h1, h2, h3⟩ := hmemF P hP
    rw [mem_primesLe]
    refine ⟨⟨?_, h2⟩, h1⟩
    exact (Nat.le_of_dvd hNpos (map_dvd Ideal.absNorm h3)).trans hIY
  have hnn : ∀ (P : Ideal (𝓞 K)) (j : ℕ),
      0 ≤ (if P ^ j ∣ I then Real.log (Ideal.absNorm P) else 0) := by
    intro P j
    split_ifs
    · exact Real.log_natCast_nonneg _
    · exact le_rfl
  calc ∑ P ∈ F.toFinset, (F.count P : ℝ) * Real.log (Ideal.absNorm P)
      ≤ ∑ P ∈ F.toFinset, ∑ j ∈ Finset.Icc 1 Y,
          (if P ^ j ∣ I then Real.log (Ideal.absNorm P) else 0) := by
        apply Finset.sum_le_sum
        intro P hP
        obtain ⟨h1, h2, h3⟩ := hmemF P hP
        have hcount : F.count P ≤ Y := by
          have hd : Ideal.absNorm P ^ F.count P ∣ Ideal.absNorm I := by
            have := map_dvd Ideal.absNorm (hpowdvd P hP)
            rwa [map_pow] at this
          have h2le := two_le_absNorm K P h1 h2
          have h4 : 2 ^ F.count P ≤ Ideal.absNorm I :=
            (Nat.pow_le_pow_left h2le _).trans (Nat.le_of_dvd hNpos hd)
          have h5 : F.count P < 2 ^ F.count P := Nat.lt_two_pow_self
          omega
        calc (F.count P : ℝ) * Real.log (Ideal.absNorm P)
            = ∑ _j ∈ Finset.Icc 1 (F.count P), Real.log (Ideal.absNorm P) := by simp
          _ = ∑ j ∈ Finset.Icc 1 (F.count P),
                (if P ^ j ∣ I then Real.log (Ideal.absNorm P) else 0) := by
              apply Finset.sum_congr rfl
              intro j hj
              rw [if_pos]
              exact dvd_trans (pow_dvd_pow P (Finset.mem_Icc.mp hj).2) (hpowdvd P hP)
          _ ≤ ∑ j ∈ Finset.Icc 1 Y, (if P ^ j ∣ I then Real.log (Ideal.absNorm P) else 0) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl hcount)
                (fun j _ _ => hnn P j)
    _ ≤ ∑ P ∈ primesLe K Y, ∑ j ∈ Finset.Icc 1 Y,
          (if P ^ j ∣ I then Real.log (Ideal.absNorm P) else 0) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun P _ _ => Finset.sum_nonneg (fun j _ => hnn P j))

/-- The convolution inequality `∑ log N(I) N(I)^{-x} ≤ (∑ log N(P) N(P)^{-jx}) (∑ N(J)^{-x})`. -/
lemma sum_log_le (Y : ℕ) (x : ℝ) :
    ∑ I ∈ idealsLe K Y, Real.log (Ideal.absNorm I) * ((Ideal.absNorm I : ℝ)) ^ (-x)
      ≤ (∑ P ∈ primesLe K Y, ∑ j ∈ Finset.Icc 1 Y,
          Real.log (Ideal.absNorm P) * (((Ideal.absNorm P : ℝ)) ^ j) ^ (-x))
        * ∑ J ∈ idealsLe K Y, ((Ideal.absNorm J : ℝ)) ^ (-x) := by
  classical
  have hnn : ∀ I : Ideal (𝓞 K), 0 ≤ ((Ideal.absNorm I : ℝ)) ^ (-x) :=
    fun I => Real.rpow_nonneg (Nat.cast_nonneg _) _
  calc ∑ I ∈ idealsLe K Y, Real.log (Ideal.absNorm I) * ((Ideal.absNorm I : ℝ)) ^ (-x)
      ≤ ∑ I ∈ idealsLe K Y, (∑ P ∈ primesLe K Y, ∑ j ∈ Finset.Icc 1 Y,
          (if P ^ j ∣ I then Real.log (Ideal.absNorm P) else 0))
            * ((Ideal.absNorm I : ℝ)) ^ (-x) :=
        Finset.sum_le_sum (fun I hI =>
          mul_le_mul_of_nonneg_right (log_absNorm_le K Y I hI) (hnn I))
    _ = ∑ P ∈ primesLe K Y, ∑ j ∈ Finset.Icc 1 Y, Real.log (Ideal.absNorm P)
          * ∑ I ∈ (idealsLe K Y).filter (fun I => P ^ j ∣ I), ((Ideal.absNorm I : ℝ)) ^ (-x) := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro P _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.mul_sum, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro I _
        split_ifs <;> simp
    _ ≤ ∑ P ∈ primesLe K Y, ∑ j ∈ Finset.Icc 1 Y, Real.log (Ideal.absNorm P)
          * ((((Ideal.absNorm P : ℝ)) ^ j) ^ (-x)
            * ∑ J ∈ idealsLe K Y, ((Ideal.absNorm J : ℝ)) ^ (-x)) := by
        apply Finset.sum_le_sum
        intro P hP
        apply Finset.sum_le_sum
        intro j _
        apply mul_le_mul_of_nonneg_left _ (Real.log_natCast_nonneg _)
        obtain ⟨⟨_, hP0⟩, hPp⟩ := (mem_primesLe K Y P).mp hP
        have hP0' : P ≠ 0 := by rw [Ideal.zero_eq_bot]; exact hP0
        have hpow0 : P ^ j ≠ 0 := pow_ne_zero j hP0'
        have hinj : Function.Injective (fun J : Ideal (𝓞 K) => P ^ j * J) :=
          mul_right_injective₀ hpow0
        calc ∑ I ∈ (idealsLe K Y).filter (fun I => P ^ j ∣ I), ((Ideal.absNorm I : ℝ)) ^ (-x)
            ≤ ∑ I ∈ (idealsLe K Y).image (fun J => P ^ j * J),
                ((Ideal.absNorm I : ℝ)) ^ (-x) := by
              apply Finset.sum_le_sum_of_subset_of_nonneg
              · intro I hI
                rw [Finset.mem_filter] at hI
                obtain ⟨hI1, J, rfl⟩ := hI
                rw [Finset.mem_image]
                refine ⟨J, ?_, rfl⟩
                rw [mem_idealsLe] at hI1 ⊢
                obtain ⟨h1, h2⟩ := hI1
                have hJ0 : J ≠ ⊥ := by
                  rintro rfl
                  apply h2
                  simp
                refine ⟨?_, hJ0⟩
                rw [map_mul] at h1
                have hpos : 0 < Ideal.absNorm (P ^ j) :=
                  absNorm_pos' K _ (by rw [← Ideal.zero_eq_bot]; exact hpow0)
                exact (Nat.le_mul_of_pos_left _ hpos).trans h1
              · intro I _ _
                exact hnn I
          _ = ∑ J ∈ idealsLe K Y, ((Ideal.absNorm (P ^ j * J) : ℝ)) ^ (-x) :=
              Finset.sum_image (fun a _ b _ h => hinj h)
          _ = (((Ideal.absNorm P : ℝ)) ^ j) ^ (-x)
                * ∑ J ∈ idealsLe K Y, ((Ideal.absNorm J : ℝ)) ^ (-x) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro J _
              rw [map_mul, map_pow]
              push_cast
              rw [Real.mul_rpow (by positivity) (by positivity)]
    _ = (∑ P ∈ primesLe K Y, ∑ j ∈ Finset.Icc 1 Y,
          Real.log (Ideal.absNorm P) * (((Ideal.absNorm P : ℝ)) ^ j) ^ (-x))
        * ∑ J ∈ idealsLe K Y, ((Ideal.absNorm J : ℝ)) ^ (-x) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro P _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        ring

/-- Coefficients of the Dedekind zeta function. -/
noncomputable def acoef (n : ℕ) : ℕ := Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n}

lemma sum_idealsLe_eq (Y : ℕ) (f : ℕ → ℝ) :
    ∑ I ∈ idealsLe K Y, f (Ideal.absNorm I) = ∑ n ∈ Finset.Icc 1 Y, (acoef K n : ℝ) * f n := by
  classical
  have hmaps : ∀ I ∈ idealsLe K Y, Ideal.absNorm I ∈ Finset.Icc 1 Y := by
    intro I hI
    obtain ⟨h1, h2⟩ := (mem_idealsLe K Y I).mp hI
    rw [Finset.mem_Icc]
    exact ⟨absNorm_pos' K I h2, h1⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_congr rfl
  intro n hn
  obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.mp hn
  have hcard : acoef K n = ((idealsLe K Y).filter (fun I => Ideal.absNorm I = n)).card := by
    unfold acoef
    change Nat.card ↥{I : Ideal (𝓞 K) | Ideal.absNorm I = n} = _
    rw [Nat.card_coe_set_eq, ← Set.ncard_coe_finset]
    congr 1
    ext I
    simp only [Set.mem_ofPred_eq, Finset.coe_filter, mem_idealsLe]
    constructor
    · intro h
      refine ⟨⟨by omega, ?_⟩, h⟩
      rintro rfl
      rw [Ideal.absNorm_bot] at h
      omega
    · intro h; exact h.2
  rw [hcard, ← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro I hI
  rw [(Finset.mem_filter.mp hI).2]

lemma acoef_sum_le : ∃ C : ℝ, 0 ≤ C ∧
    ∀ Y : ℕ, (∑ n ∈ Finset.Icc 1 Y, (acoef K n : ℝ)) ≤ C * Y := by
  classical
  obtain ⟨C, hC⟩ := ideal_count_le K
  have hC0 : 0 ≤ C := by
    have := hC 1 le_rfl
    have h2 : (0 : ℝ) ≤ ((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) 1).toFinset.card : ℝ) :=
      Nat.cast_nonneg _
    simp only [Nat.cast_one, mul_one] at this
    linarith
  refine ⟨C, hC0, fun Y => ?_⟩
  rcases Nat.eq_zero_or_pos Y with rfl | hY
  · simp
  have h1 := sum_idealsLe_eq K Y (fun _ => 1)
  simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at h1
  rw [← h1]
  have h2 : (idealsLe K Y).card ≤ (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) Y).toFinset.card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  calc ((idealsLe K Y).card : ℝ)
      ≤ ((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) Y).toFinset.card : ℝ) := by
        exact_mod_cast h2
    _ ≤ C * Y := hC Y hY

/-- The Dedekind zeta function on the real axis, as a real series. -/
noncomputable def zetaR (x : ℝ) : ℝ := ∑' n : ℕ, (acoef K n : ℝ) / (n : ℝ) ^ x

lemma summable_zetaR (x : ℝ) (hx : 1 < x) :
    Summable (fun n : ℕ => (acoef K n : ℝ) / (n : ℝ) ^ x) := by
  apply LSeries.summable_real_of_abscissaOfAbsConv_lt
  have h1 : LSeries.abscissaOfAbsConv (fun n : ℕ => ((acoef K n : ℝ) : ℂ)) ≤ 1 := by
    refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy => ?_
    obtain ⟨C, hC0, hC⟩ := acoef_sum_le K
    refine LSeriesSummable_of_sum_norm_bigO_and_nonneg (f := fun n => (acoef K n : ℝ))
      (r := 1) ?_ (fun n => Nat.cast_nonneg _) zero_le_one (by simpa using hy)
    refine Asymptotics.IsBigO.of_bound C (Filter.Eventually.of_forall fun n => ?_)
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun k _ => Nat.cast_nonneg _), Real.rpow_one,
      Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact hC n
  exact h1.trans_lt (by exact_mod_cast hx)

lemma dedekindZeta_eq_zetaR (x : ℝ) (hx : 1 < x) :
    NumberField.dedekindZeta K (x : ℂ) = ((zetaR K x : ℝ) : ℂ) := by
  unfold NumberField.dedekindZeta LSeries zetaR
  rw [Complex.ofReal_tsum]
  refine tsum_congr fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · have hx0 : x ≠ 0 := by linarith
    simp [LSeries.term_zero, Real.zero_rpow hx0]
  · rw [LSeries.term_of_ne_zero hn]
    push_cast
    rw [Complex.ofReal_cpow (Nat.cast_nonneg n)]
    simp [acoef]

lemma tendsto_zetaR :
    Filter.Tendsto (fun x : ℝ => (x - 1) * zetaR K x) (nhdsWithin 1 (Set.Ioi 1))
      (nhds (NumberField.dedekindZeta_residue K)) := by
  have h := NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT K
  have h2 := (Complex.continuous_re.tendsto _).comp h
  simp only [Complex.ofReal_re] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  simp only [Function.comp_apply]
  rw [dedekindZeta_eq_zetaR K x hx]
  have : ((x : ℂ) - 1) * ((zetaR K x : ℝ) : ℂ) = (((x - 1) * zetaR K x : ℝ) : ℂ) := by
    push_cast; ring
  rw [this, Complex.ofReal_re]

lemma sum_le_zetaR (Y : ℕ) (x : ℝ) (hx : 1 < x) :
    ∑ J ∈ idealsLe K Y, ((Ideal.absNorm J : ℝ)) ^ (-x) ≤ zetaR K x := by
  have h1 := sum_idealsLe_eq K Y (fun n => (n : ℝ) ^ (-x))
  rw [h1]
  have h2 : ∀ n : ℕ, (acoef K n : ℝ) * (n : ℝ) ^ (-x) = (acoef K n : ℝ) / (n : ℝ) ^ x := by
    intro n
    rw [Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]
  simp_rw [h2]
  exact (summable_zetaR K x hx).sum_le_tsum _
    (fun n _ => div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))

/-- Finite-difference bound: the truncated zeta sums at `x` and `x + h` differ by at most
`h * B * ζ(x)` when `B` bounds the prime-ideal sum. -/
lemma zeta_diff_le (Y : ℕ) (x h B : ℝ) (hx : 1 < x) (hh : 0 < h)
    (hB : ∑ P ∈ primesLe K Y, ∑ j ∈ Finset.Icc 1 Y,
          Real.log (Ideal.absNorm P) * (((Ideal.absNorm P : ℝ)) ^ j) ^ (-x) ≤ B) :
    ∑ n ∈ Finset.Icc 1 Y, (acoef K n : ℝ) / (n : ℝ) ^ x
      ≤ ∑ n ∈ Finset.Icc 1 Y, (acoef K n : ℝ) / (n : ℝ) ^ (x + h) + h * B * zetaR K x := by
  have h1 : ∑ n ∈ Finset.Icc 1 Y, (acoef K n : ℝ) / (n : ℝ) ^ x
      - ∑ n ∈ Finset.Icc 1 Y, (acoef K n : ℝ) / (n : ℝ) ^ (x + h)
      ≤ h * ∑ n ∈ Finset.Icc 1 Y, (acoef K n : ℝ) * (Real.log n * (n : ℝ) ^ (-x)) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
    have e1 : (n : ℝ) ^ (x + h) = (n : ℝ) ^ x * (n : ℝ) ^ h := Real.rpow_add hnpos x h
    have hxpos : 0 < (n : ℝ) ^ x := Real.rpow_pos_of_pos hnpos x
    have hhpos : 0 < (n : ℝ) ^ h := Real.rpow_pos_of_pos hnpos h
    have e2 : (n : ℝ) ^ (-x) = ((n : ℝ) ^ x)⁻¹ := Real.rpow_neg hnpos.le x
    have key : 1 - ((n : ℝ) ^ h)⁻¹ ≤ h * Real.log n := by
      have h3 : ((n : ℝ) ^ h)⁻¹ = Real.exp (-(h * Real.log n)) := by
        rw [Real.rpow_def_of_pos hnpos, ← Real.exp_neg]
        congr 1
        ring
      rw [h3]
      have := Real.add_one_le_exp (-(h * Real.log n))
      linarith
    rw [e1, e2]
    have e3 : (acoef K n : ℝ) / (n : ℝ) ^ x - (acoef K n : ℝ) / ((n : ℝ) ^ x * (n : ℝ) ^ h)
        = (acoef K n : ℝ) * ((n : ℝ) ^ x)⁻¹ * (1 - ((n : ℝ) ^ h)⁻¹) := by
      field_simp
    rw [e3]
    have hnn : 0 ≤ (acoef K n : ℝ) * ((n : ℝ) ^ x)⁻¹ := by positivity
    calc (acoef K n : ℝ) * ((n : ℝ) ^ x)⁻¹ * (1 - ((n : ℝ) ^ h)⁻¹)
        ≤ (acoef K n : ℝ) * ((n : ℝ) ^ x)⁻¹ * (h * Real.log n) :=
          mul_le_mul_of_nonneg_left key hnn
      _ = h * ((acoef K n : ℝ) * (Real.log n * ((n : ℝ) ^ x)⁻¹)) := by ring
  have h2 : ∑ I ∈ idealsLe K Y, Real.log (Ideal.absNorm I) * ((Ideal.absNorm I : ℝ)) ^ (-x)
      = ∑ n ∈ Finset.Icc 1 Y, (acoef K n : ℝ) * (Real.log n * (n : ℝ) ^ (-x)) :=
    sum_idealsLe_eq K Y (fun n => Real.log n * (n : ℝ) ^ (-x))
  have h3 := sum_log_le K Y x
  have h4 := sum_le_zetaR K Y x hx
  have hP0 : 0 ≤ ∑ P ∈ primesLe K Y, ∑ j ∈ Finset.Icc 1 Y,
      Real.log (Ideal.absNorm P) * (((Ideal.absNorm P : ℝ)) ^ j) ^ (-x) :=
    Finset.sum_nonneg (fun P _ => Finset.sum_nonneg (fun j _ =>
      mul_nonneg (Real.log_natCast_nonneg _) (Real.rpow_nonneg (by positivity) _)))
  have hJ0 : 0 ≤ ∑ J ∈ idealsLe K Y, ((Ideal.absNorm J : ℝ)) ^ (-x) :=
    Finset.sum_nonneg (fun J _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have h5 : ∑ n ∈ Finset.Icc 1 Y, (acoef K n : ℝ) * (Real.log n * (n : ℝ) ^ (-x))
      ≤ B * zetaR K x := by
    rw [← h2]
    exact h3.trans (mul_le_mul hB h4 hJ0 (hP0.trans hB))
  have h6 := mul_le_mul_of_nonneg_left h5 hh.le
  linarith

end idealsums

/-- Primes `p ≡ 1 (mod 3)`, `p ∤ 3c`, modulo which `c` is a cube. -/
def Psplit (c : ℤ) (p : ℕ) : Prop :=
  p.Prime ∧ p % 3 = 1 ∧ ¬ (p : ℤ) ∣ 3 * c ∧ ∃ r : ℤ, (p : ℤ) ∣ r ^ 3 - c

lemma geom_tail_le (b : ℝ) (hb : 2 ≤ b) (m Y : ℕ) :
    ∑ j ∈ Finset.Ico m Y, (b⁻¹) ^ j ≤ 2 * (b⁻¹) ^ m := by
  have hbpos : 0 < b := by linarith
  have h0 : 0 ≤ b⁻¹ := by positivity
  have h1 : b⁻¹ ≤ 1 / 2 := by
    rw [inv_le_comm₀ hbpos (by norm_num)]
    norm_num
    exact hb
  have h2 := geom_sum_Ico_le_of_lt_one (m := m) (n := Y) h0 (by linarith : b⁻¹ < 1)
  refine h2.trans ?_
  rw [div_le_iff₀ (by linarith)]
  have : 0 ≤ (b⁻¹) ^ m := by positivity
  nlinarith

open Classical in
/-- The per-prime majorant of the prime-ideal sum. -/
noncomputable def Gmaj (c : ℤ) (x : ℝ) (p : ℕ) : ℝ :=
  18 * Real.log p / (p : ℝ) ^ 2 + (if (p : ℤ) ∣ 3 * c then 3 * Real.log p else 0)
    + (if p % 3 = 2 then Real.log p * (p : ℝ) ^ (-x) else 0)
    + 3 * (if Psplit c p then Real.log p * (p : ℝ) ^ (-x) else 0)

section split2

variable (c : ℤ) [hirr : Fact (Irreducible (fpoly c))]

lemma primeIdeal_term_le (P : Ideal (𝓞 (Kc c))) (hP : P.IsPrime) (p : ℕ) (hp : p.Prime)
    (hpP : ((p : ℤ) : 𝓞 (Kc c)) ∈ P) (Y : ℕ) (x : ℝ) (hx : 1 ≤ x) :
    ∑ j ∈ Finset.Icc 1 Y, Real.log (Ideal.absNorm P) * (((Ideal.absNorm P : ℝ)) ^ j) ^ (-x)
      ≤ (if Ideal.absNorm P = p then Real.log p * (p : ℝ) ^ (-x) else 0)
        + 6 * Real.log p / (p : ℝ) ^ 2 := by
  obtain ⟨f, hf1, hf3, hf⟩ := absNorm_eq_pow c P hP.ne_top p hp hpP
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hlogp : 0 ≤ Real.log p := Real.log_natCast_nonneg p
  have hterm : ∀ (q : ℝ), 1 ≤ q → ∀ j : ℕ, (q ^ j) ^ (-x) ≤ (q⁻¹) ^ j := by
    intro q hq j
    have h1 : (1 : ℝ) ≤ q ^ j := one_le_pow₀ hq
    calc (q ^ j) ^ (-x) ≤ (q ^ j) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
      _ = (q⁻¹) ^ j := by rw [Real.rpow_neg_one, inv_pow]
  have hIcc : Finset.Icc 1 Y = Finset.Ico 1 (Y + 1) := by
    ext j
    rw [Finset.mem_Icc, Finset.mem_Ico]
    omega
  by_cases hf1' : f = 1
  · have hN : Ideal.absNorm P = p := by rw [hf, hf1', pow_one]
    rw [if_pos hN, hN]
    have hsub : Finset.Icc 1 Y ⊆ insert 1 (Finset.Ico 2 (Y + 1)) := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      rw [Finset.mem_insert, Finset.mem_Ico]
      omega
    have hnn : ∀ j : ℕ, 0 ≤ Real.log p * (((p : ℝ)) ^ j) ^ (-x) :=
      fun j => mul_nonneg hlogp (Real.rpow_nonneg (by positivity) _)
    have htail : ∑ j ∈ Finset.Ico 2 (Y + 1), Real.log p * (((p : ℝ)) ^ j) ^ (-x)
        ≤ Real.log p * (2 * ((p : ℝ)⁻¹) ^ 2) := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ hlogp
      calc ∑ j ∈ Finset.Ico 2 (Y + 1), (((p : ℝ)) ^ j) ^ (-x)
          ≤ ∑ j ∈ Finset.Ico 2 (Y + 1), ((p : ℝ)⁻¹) ^ j :=
            Finset.sum_le_sum (fun j _ => hterm p (by linarith) j)
        _ ≤ 2 * ((p : ℝ)⁻¹) ^ 2 := geom_tail_le p hp2 2 (Y + 1)
    have e : Real.log p * (2 * ((p : ℝ)⁻¹) ^ 2) = 2 * Real.log p / (p : ℝ) ^ 2 := by
      rw [inv_pow]; ring
    have h6 : 2 * Real.log p / (p : ℝ) ^ 2 ≤ 6 * Real.log p / (p : ℝ) ^ 2 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith
    calc ∑ j ∈ Finset.Icc 1 Y, Real.log p * (((p : ℝ)) ^ j) ^ (-x)
        ≤ ∑ j ∈ insert 1 (Finset.Ico 2 (Y + 1)), Real.log p * (((p : ℝ)) ^ j) ^ (-x) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => hnn j)
      _ = Real.log p * (((p : ℝ)) ^ 1) ^ (-x)
            + ∑ j ∈ Finset.Ico 2 (Y + 1), Real.log p * (((p : ℝ)) ^ j) ^ (-x) := by
          rw [Finset.sum_insert]
          simp
      _ ≤ Real.log p * (p : ℝ) ^ (-x) + 6 * Real.log p / (p : ℝ) ^ 2 := by
          rw [pow_one]
          linarith
  · have hf2 : 2 ≤ f := by omega
    have hNne : Ideal.absNorm P ≠ p := by
      rw [hf]
      intro h
      exact hf1' (Nat.pow_right_injective hp.two_le (h.trans (pow_one p).symm))
    rw [if_neg hNne, zero_add]
    have hq : ((Ideal.absNorm P : ℕ) : ℝ) = (p : ℝ) ^ f := by rw [hf]; push_cast; rfl
    have hq1 : (1 : ℝ) ≤ (p : ℝ) ^ f := one_le_pow₀ (by linarith)
    have hlogq : Real.log (Ideal.absNorm P) ≤ 3 * Real.log p := by
      rw [hq, Real.log_pow]
      have : (f : ℝ) ≤ 3 := by exact_mod_cast hf3
      nlinarith
    have hb : (2 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
    have hqp : (p : ℝ) ^ 2 ≤ (p : ℝ) ^ f := pow_le_pow_right₀ (by linarith) hf2
    calc ∑ j ∈ Finset.Icc 1 Y,
          Real.log (Ideal.absNorm P) * (((Ideal.absNorm P : ℝ)) ^ j) ^ (-x)
        ≤ ∑ j ∈ Finset.Icc 1 Y, (3 * Real.log p) * (((p : ℝ) ^ 2)⁻¹) ^ j := by
          apply Finset.sum_le_sum
          intro j _
          apply mul_le_mul hlogq _ (Real.rpow_nonneg (by positivity) _) (by positivity)
          rw [hq]
          calc (((p : ℝ) ^ f) ^ j) ^ (-x) ≤ (((p : ℝ) ^ f)⁻¹) ^ j := hterm _ hq1 j
            _ ≤ (((p : ℝ) ^ 2)⁻¹) ^ j := by
                apply pow_le_pow_left₀ (by positivity)
                exact inv_anti₀ (by positivity) hqp
      _ = (3 * Real.log p) * ∑ j ∈ Finset.Ico 1 (Y + 1), (((p : ℝ) ^ 2)⁻¹) ^ j := by
          rw [Finset.mul_sum, hIcc]
      _ ≤ (3 * Real.log p) * (2 * (((p : ℝ) ^ 2)⁻¹) ^ 1) :=
          mul_le_mul_of_nonneg_left (geom_tail_le _ hb 1 (Y + 1)) (by positivity)
      _ = 6 * Real.log p / (p : ℝ) ^ 2 := by rw [pow_one]; ring

open Classical in
/-- A rational prime contained in a nonzero prime ideal. -/
noncomputable def ratPrime (P : Ideal (𝓞 (Kc c))) : ℕ :=
  if h : P.IsPrime ∧ P ≠ ⊥ then Classical.choose (exists_prime_mem c P h.1 h.2) else 0

lemma ratPrime_spec (P : Ideal (𝓞 (Kc c))) (hP : P.IsPrime) (hP0 : P ≠ ⊥) :
    (ratPrime c P).Prime ∧ ((ratPrime c P : ℤ) : 𝓞 (Kc c)) ∈ P := by
  unfold ratPrime
  rw [dif_pos ⟨hP, hP0⟩]
  exact Classical.choose_spec (exists_prime_mem c P hP hP0)

open Classical in
/-- The sum over prime ideal powers is bounded by a sum over rational primes. -/
lemma primeIdeal_sum_le (Y : ℕ) (x : ℝ) (hx : 1 ≤ x) :
    ∑ P ∈ primesLe (Kc c) Y, ∑ j ∈ Finset.Icc 1 Y,
        Real.log (Ideal.absNorm P) * (((Ideal.absNorm P : ℝ)) ^ j) ^ (-x)
      ≤ ∑ p ∈ (Finset.range (Y + 1)).filter Nat.Prime, Gmaj c x p := by
  have hmaps : ∀ P ∈ primesLe (Kc c) Y,
      ratPrime c P ∈ (Finset.range (Y + 1)).filter Nat.Prime := by
    intro P hP
    obtain ⟨⟨hN, hP0⟩, hPp⟩ := (mem_primesLe (Kc c) Y P).mp hP
    obtain ⟨h1, h2⟩ := ratPrime_spec c P hPp hP0
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, h1⟩
    obtain ⟨f, hf1, _, hf⟩ := absNorm_eq_pow c P hPp.ne_top _ h1 h2
    have : ratPrime c P ≤ Ideal.absNorm P := by
      rw [hf]; exact Nat.le_self_pow (by omega) _
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_le_sum
  intro p hp
  obtain ⟨_, hpp⟩ := Finset.mem_filter.mp hp
  unfold Gmaj
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.log p * (p : ℝ) ^ (-x) := ⟨_, rfl⟩
  rw [← hL]
  obtain ⟨s, hs⟩ : ∃ s : Finset (Ideal (𝓞 (Kc c))),
      s = (primesLe (Kc c) Y).filter (fun P => ratPrime c P = p) := ⟨_, rfl⟩
  rw [← hs]
  have hsP : ∀ P ∈ s, P.IsPrime ∧ ((p : ℤ) : 𝓞 (Kc c)) ∈ P := by
    intro P hP
    rw [hs] at hP
    obtain ⟨hP1, hP2⟩ := Finset.mem_filter.mp hP
    obtain ⟨⟨hN, hP0⟩, hPp⟩ := (mem_primesLe (Kc c) Y P).mp hP1
    obtain ⟨h1, h2⟩ := ratPrime_spec c P hPp hP0
    rw [hP2] at h2
    exact ⟨hPp, h2⟩
  have hcard : s.card ≤ 3 := card_primes_over_le c p hpp s hsP
  have hlogp : 0 ≤ Real.log p := Real.log_natCast_nonneg p
  have hL0 : 0 ≤ L := by
    rw [hL]; exact mul_nonneg hlogp (Real.rpow_nonneg (Nat.cast_nonneg p) _)
  have hLle : L ≤ Real.log p := by
    have h1 : (p : ℝ) ^ (-x) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hpp.one_le) (by linarith)
    rw [hL]
    calc Real.log p * (p : ℝ) ^ (-x) ≤ Real.log p * 1 := mul_le_mul_of_nonneg_left h1 hlogp
      _ = Real.log p := mul_one _
  obtain ⟨s', hs'⟩ : ∃ s' : Finset (Ideal (𝓞 (Kc c))),
      s' = s.filter (fun P => Ideal.absNorm P = p) := ⟨_, rfl⟩
  have step1 : ∑ P ∈ s, ∑ j ∈ Finset.Icc 1 Y,
        Real.log (Ideal.absNorm P) * (((Ideal.absNorm P : ℝ)) ^ j) ^ (-x)
      ≤ (s'.card : ℝ) * L + 18 * Real.log p / (p : ℝ) ^ 2 := by
    have h6 : 0 ≤ 6 * Real.log p / (p : ℝ) ^ 2 := by positivity
    calc ∑ P ∈ s, ∑ j ∈ Finset.Icc 1 Y,
          Real.log (Ideal.absNorm P) * (((Ideal.absNorm P : ℝ)) ^ j) ^ (-x)
        ≤ ∑ P ∈ s, ((if Ideal.absNorm P = p then L else 0) + 6 * Real.log p / (p : ℝ) ^ 2) := by
          apply Finset.sum_le_sum
          intro P hP
          have := primeIdeal_term_le c P (hsP P hP).1 p hpp (hsP P hP).2 Y x hx
          rw [← hL] at this
          exact this
      _ = (s'.card : ℝ) * L + (s.card : ℝ) * (6 * Real.log p / (p : ℝ) ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← hs', Finset.sum_const,
            Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
      _ ≤ (s'.card : ℝ) * L + 18 * Real.log p / (p : ℝ) ^ 2 := by
          have h3 : (s.card : ℝ) ≤ 3 := by exact_mod_cast hcard
          have := mul_le_mul_of_nonneg_right h3 h6
          have e : 3 * (6 * Real.log p / (p : ℝ) ^ 2) = 18 * Real.log p / (p : ℝ) ^ 2 := by ring
          linarith
  have hs'card : s'.card ≤ 3 := by
    rw [hs']; exact (Finset.card_le_card (Finset.filter_subset _ _)).trans hcard
  have hs'P : ∀ P ∈ s', P.IsPrime ∧ ((p : ℤ) : 𝓞 (Kc c)) ∈ P ∧ Ideal.absNorm P = p := by
    intro P hP
    rw [hs'] at hP
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hP
    exact ⟨(hsP P h1).1, (hsP P h1).2, h2⟩
  have hc3 : (s'.card : ℝ) ≤ 3 := by exact_mod_cast hs'card
  have hnn3 : 0 ≤ 3 * (if Psplit c p then L else 0) := by
    split_ifs
    · linarith
    · norm_num
  have hnn2 : 0 ≤ (if p % 3 = 2 then L else 0) := by
    split_ifs
    · exact hL0
    · exact le_rfl
  have key : (s'.card : ℝ) * L ≤ (if (p : ℤ) ∣ 3 * c then 3 * Real.log p else 0)
      + (if p % 3 = 2 then L else 0) + 3 * (if Psplit c p then L else 0) := by
    by_cases h3c : (p : ℤ) ∣ 3 * c
    · rw [if_pos h3c]
      have h1 : (s'.card : ℝ) * L ≤ 3 * Real.log p := by nlinarith
      linarith
    · rw [if_neg h3c, zero_add]
      rcases Finset.eq_empty_or_nonempty s' with hemp | ⟨P₀, hP₀⟩
      · rw [hemp]
        simp only [Finset.card_empty, Nat.cast_zero, zero_mul]
        linarith
      · obtain ⟨hP₀p, hP₀m, hP₀N⟩ := hs'P P₀ hP₀
        obtain ⟨r₀, _, _, hr₀dvd⟩ :=
          exists_root_of_absNorm_prime c P₀ hP₀p.ne_top p hpp hP₀N
        have hmod : p % 3 = 1 ∨ p % 3 = 2 := by
          have h0 : p % 3 ≠ 0 := by
            intro h0
            have h3 : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
            have h4 : 3 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hpp).mp h3
            apply h3c
            rw [← h4]
            exact dvd_mul_right _ _
          omega
        rcases hmod with h1 | h2
        · have hsp : Psplit c p := ⟨hpp, h1, h3c, r₀, hr₀dvd⟩
          rw [if_neg (by omega), if_pos hsp, zero_add]
          nlinarith
        · rw [if_pos h2]
          have hc1 : s'.card ≤ 1 := by
            rw [Finset.card_le_one]
            intro P₁ hP₁ P₂ hP₂
            obtain ⟨h1p, h1m, h1N⟩ := hs'P P₁ hP₁
            obtain ⟨h2p, h2m, h2N⟩ := hs'P P₂ hP₂
            obtain ⟨r₁, _, hr₁mem, hr₁dvd⟩ :=
              exists_root_of_absNorm_prime c P₁ h1p.ne_top p hpp h1N
            obtain ⟨r₂, _, hr₂mem, hr₂dvd⟩ :=
              exists_root_of_absNorm_prime c P₂ h2p.ne_top p hpp h2N
            have hd : (p : ℤ) ∣ (r₁ : ℤ) ^ 3 - (r₂ : ℤ) ^ 3 := by
              have := dvd_sub hr₁dvd hr₂dvd
              have e : (r₁ : ℤ) ^ 3 - c - ((r₂ : ℤ) ^ 3 - c) = (r₁ : ℤ) ^ 3 - (r₂ : ℤ) ^ 3 := by
                ring
              rwa [e] at this
            obtain ⟨k, hk⟩ := prime_dvd_sub_of_dvd_cube_sub p hpp h2 _ _ hd
            have hmem2 : (((r₁ : ℕ) : ℤ) : 𝓞 (Kc c)) - thetaO c ∈ P₂ := by
              have e : (((r₁ : ℕ) : ℤ) : 𝓞 (Kc c)) - thetaO c
                  = ((((r₂ : ℕ) : ℤ) : 𝓞 (Kc c)) - thetaO c)
                    + ((p : ℤ) : 𝓞 (Kc c)) * ((k : ℤ) : 𝓞 (Kc c)) := by
                have h9 : ((r₁ : ℕ) : ℤ) = (r₂ : ℤ) + p * k := by linarith
                rw [h9]
                push_cast
                ring
              rw [e]
              exact P₂.add_mem hr₂mem (P₂.mul_mem_right _ h2m)
            exact prime_unique_of_root c P₁ P₂ h1p h2p p hpp h1N h2N h3c _ hr₁mem hmem2
          have hc1' : (s'.card : ℝ) ≤ 1 := by exact_mod_cast hc1
          nlinarith
  linarith

end split2

section upper

open ArithmeticFunction ArithmeticFunction.vonMangoldt Complex LSeries DirichletCharacter

open scoped LSeries.notation

/-- Upper-bound companion of Mathlib's `LSeries_residueClass_lower_bound`. -/
lemma residueClass_upper_bound {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) :
    ∃ C : ℝ, ∀ {x : ℝ} (_ : x ∈ Set.Ioc 1 2),
      ∑' n, residueClass a n / (n : ℝ) ^ x ≤ (q.totient : ℝ)⁻¹ / (x - 1) + C := by
  have H {x : ℝ} (hx : 1 < x) :
      ∑' n, residueClass a n / (n : ℝ) ^ x =
        (LFunctionResidueClassAux a x).re + (q.totient : ℝ)⁻¹ / (x - 1) := by
    refine ofReal_injective ?_
    simp only [ofReal_tsum, ofReal_div, ofReal_cpow (Nat.cast_nonneg _), ofReal_natCast,
      ofReal_add, ofReal_inv, ofReal_sub, ofReal_one]
    simp_rw [← LFunctionResidueClassAux_real ha hx,
      eqOn_LFunctionResidueClassAux ha <| Set.mem_ofPred.mpr (ofReal_re x ▸ hx), sub_add_cancel,
      LSeries, term]
    refine tsum_congr fun n ↦ ?_
    split_ifs with hn
    · simp only [hn, residueClass_apply_zero, ofReal_zero, zero_div]
    · rfl
  have : ContinuousOn (fun x : ℝ ↦ (LFunctionResidueClassAux a x).re) (Set.Icc 1 2) :=
    continuous_re.continuousOn.comp (t := Set.univ) (continuousOn_LFunctionResidueClassAux a)
      (fun ⦃x⦄ a ↦ trivial) |>.comp continuous_ofReal.continuousOn fun x hx ↦ by
        simpa only [Set.mem_ofPred_eq, ofReal_re] using hx.1
  obtain ⟨C, hC⟩ := bddAbove_def.mp <| IsCompact.bddAbove_image isCompact_Icc this
  replace hC {x : ℝ} (hx : x ∈ Set.Icc 1 2) : (LFunctionResidueClassAux a x).re ≤ C :=
    hC (LFunctionResidueClassAux a x).re <|
      Set.mem_image_of_mem (fun x : ℝ ↦ (LFunctionResidueClassAux a x).re) hx
  refine ⟨C, fun {x} hx ↦ ?_⟩
  rw [H hx.1, add_comm]
  have := hC (Set.mem_Icc_of_Ioc hx)
  linarith

end upper

lemma sumS1 (s : Finset ℕ) :
    ∑ p ∈ s, 18 * Real.log p / (p : ℝ) ^ 2 ≤ ∑' n : ℕ, 36 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
  have hsum : Summable (fun n : ℕ => 36 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num)).mul_left 36
  have hterm : ∀ n : ℕ, 18 * Real.log n / (n : ℝ) ^ 2 ≤ 36 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
      have h1 := Real.log_le_rpow_div hnpos.le (by norm_num : (0 : ℝ) < 1 / 2)
      have h1' : Real.log n ≤ 2 * (n : ℝ) ^ (1 / 2 : ℝ) := h1.trans (le_of_eq (by ring))
      have h2 : (n : ℝ) ^ 2 = (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) := by
        rw [← Real.rpow_add hnpos, show (1 / 2 : ℝ) + 3 / 2 = (2 : ℕ) by norm_num,
          Real.rpow_natCast]
      have h3 : 0 < (n : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hnpos _
      have h4 : 0 < (n : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hnpos _
      rw [h2, div_le_iff₀ (by positivity)]
      have e : 36 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ * ((n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ))
          = 36 * (n : ℝ) ^ (1 / 2 : ℝ) := by field_simp
      rw [e]
      linarith
  calc ∑ p ∈ s, 18 * Real.log p / (p : ℝ) ^ 2
      ≤ ∑ p ∈ s, 36 * ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ := Finset.sum_le_sum (fun p _ => hterm p)
    _ ≤ ∑' n : ℕ, 36 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ :=
        hsum.sum_le_tsum s (fun n _ => by positivity)

lemma sumS2 (c : ℤ) (hc0 : c ≠ 0) (s : Finset ℕ) :
    ∑ p ∈ s, (if (p : ℤ) ∣ 3 * c then 3 * Real.log p else 0)
      ≤ ∑ p ∈ Finset.range (3 * c.natAbs + 1), 3 * Real.log p := by
  rw [← Finset.sum_filter]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hp
    rw [Finset.mem_range]
    have h3 : p ∣ (3 * c).natAbs := Int.natCast_dvd.mp h2
    have h4 : (3 * c).natAbs = 3 * c.natAbs := by rw [Int.natAbs_mul]; rfl
    have h5 : 0 < c.natAbs := Int.natAbs_pos.mpr hc0
    rw [h4] at h3
    have := Nat.le_of_dvd (by omega) h3
    omega
  · intro p _ _
    have := Real.log_natCast_nonneg p
    positivity

lemma sumS3 (x : ℝ) (hx : 1 < x) (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    ∑ p ∈ s, (if p % 3 = 2 then Real.log p * (p : ℝ) ^ (-x) else 0)
      ≤ ∑' n : ℕ, ArithmeticFunction.vonMangoldt.residueClass (2 : ZMod 3) n / (n : ℝ) ^ x := by
  have hsum : Summable (fun n : ℕ =>
      ArithmeticFunction.vonMangoldt.residueClass (2 : ZMod 3) n / (n : ℝ) ^ x) :=
    LSeries.summable_real_of_abscissaOfAbsConv_lt
      ((ArithmeticFunction.vonMangoldt.abscissaOfAbsConv_residueClass_le_one (2 : ZMod 3)).trans_lt
        (by exact_mod_cast hx))
  have hnn : ∀ n : ℕ,
      0 ≤ ArithmeticFunction.vonMangoldt.residueClass (2 : ZMod 3) n / (n : ℝ) ^ x :=
    fun n => div_nonneg (ArithmeticFunction.vonMangoldt.residueClass_nonneg _ n)
      (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  calc ∑ p ∈ s, (if p % 3 = 2 then Real.log p * (p : ℝ) ^ (-x) else 0)
      ≤ ∑ p ∈ s, ArithmeticFunction.vonMangoldt.residueClass (2 : ZMod 3) p / (p : ℝ) ^ x := by
        apply Finset.sum_le_sum
        intro p hp
        split_ifs with h2
        · have hpp := hs p hp
          have h3 : ((p : ℕ) : ZMod 3) = 2 := by
            have : ((p : ℕ) : ZMod 3) = ((2 : ℕ) : ZMod 3) :=
              (ZMod.natCast_eq_natCast_iff' p 2 3).mpr (by omega)
            simpa using this
          have h4 : ArithmeticFunction.vonMangoldt.residueClass (2 : ZMod 3) p = Real.log p := by
            rw [ArithmeticFunction.vonMangoldt.residueClass,
              Set.indicator_of_mem (show p ∈ {n : ℕ | (n : ZMod 3) = 2} from h3)]
            exact ArithmeticFunction.vonMangoldt_apply_prime hpp
          rw [h4, Real.rpow_neg (Nat.cast_nonneg p), div_eq_mul_inv]
        · exact hnn p
    _ ≤ _ := hsum.sum_le_tsum s (fun n _ => hnn n)

open Classical in
lemma sumS4 (c : ℤ) (x : ℝ) (hx : 1 < x) (z : ℕ) (τ : ℝ)
    (hsum : Summable (fun p : ℕ => if Psplit c p then (1 : ℝ) / p else 0))
    (hz : ∑' p : ℕ, (if Psplit c p then (1 : ℝ) / p else 0)
        - ∑ p ∈ Finset.range z, (if Psplit c p then (1 : ℝ) / p else 0) ≤ τ)
    (Y : ℕ) (s : Finset ℕ) (hs : s ⊆ Finset.range (Y + 1)) :
    ∑ p ∈ s, (if Psplit c p then Real.log p * (p : ℝ) ^ (-x) else 0)
      ≤ ∑ p ∈ Finset.range z, Real.log p + (1 / (x - 1)) * τ := by
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ, g = fun p : ℕ => if Psplit c p then (1 : ℝ) / p else 0 :=
    ⟨_, rfl⟩
  rw [← hg] at hsum hz
  have hg0 : ∀ p, 0 ≤ g p := by
    intro p
    rw [hg]
    dsimp only
    split_ifs
    · positivity
    · exact le_rfl
  have hδ : 0 < x - 1 := by linarith
  have hterm : ∀ p : ℕ, (if Psplit c p then Real.log p * (p : ℝ) ^ (-x) else 0)
      ≤ (if p < z then Real.log p else 0) + (1 / (x - 1)) * (if z ≤ p then g p else 0) := by
    intro p
    by_cases hsp : Psplit c p
    · rw [if_pos hsp]
      have hpp := hsp.1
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
  have hA : ∑ p ∈ Finset.range (Y + 1), (if p < z then Real.log p else 0)
      ≤ ∑ p ∈ Finset.range z, Real.log p := by
    rw [← Finset.sum_filter]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      rw [Finset.mem_filter] at hp
      rw [Finset.mem_range]
      exact hp.2
    · intro p _ _
      exact Real.log_natCast_nonneg p
  have hB : ∑ p ∈ Finset.range (Y + 1), (if z ≤ p then g p else 0) ≤ τ := by
    obtain ⟨N, hN⟩ : ∃ N : ℕ, N = max (Y + 1) z := ⟨_, rfl⟩
    have hN1 : Y + 1 ≤ N := by rw [hN]; exact le_max_left _ _
    have hN2 : z ≤ N := by rw [hN]; exact le_max_right _ _
    have e1 : ∀ p : ℕ, (if z ≤ p then g p else 0) + (if p < z then g p else 0) = g p := by
      intro p
      by_cases h : p < z
      · rw [if_neg (by omega), if_pos h, zero_add]
      · rw [if_pos (by omega), if_neg h, add_zero]
    have h1 : ∑ p ∈ Finset.range (Y + 1), (if z ≤ p then g p else 0)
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
  calc ∑ p ∈ s, (if Psplit c p then Real.log p * (p : ℝ) ^ (-x) else 0)
      ≤ ∑ p ∈ Finset.range (Y + 1),
          (if Psplit c p then Real.log p * (p : ℝ) ^ (-x) else 0) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hs
        intro p _ _
        split_ifs
        · exact mul_nonneg (Real.log_natCast_nonneg p) (Real.rpow_nonneg (Nat.cast_nonneg p) _)
        · exact le_rfl
    _ ≤ ∑ p ∈ Finset.range (Y + 1), ((if p < z then Real.log p else 0)
          + (1 / (x - 1)) * (if z ≤ p then g p else 0)) :=
        Finset.sum_le_sum (fun p _ => hterm p)
    _ = ∑ p ∈ Finset.range (Y + 1), (if p < z then Real.log p else 0)
          + (1 / (x - 1)) * ∑ p ∈ Finset.range (Y + 1), (if z ≤ p then g p else 0) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ ∑ p ∈ Finset.range z, Real.log p + (1 / (x - 1)) * τ := by
        have := mul_le_mul_of_nonneg_left hB (by positivity : (0 : ℝ) ≤ 1 / (x - 1))
        linarith

open Classical in
/-- **Block L4.** For a non-cube `c`, the primes `p ≡ 1 (mod 3)` modulo which `c` is a cube
have a divergent sum of reciprocals. -/
theorem split_not_summable (c : ℤ) (hc : ¬ ∃ m : ℤ, m ^ 3 = c) :
    ¬ Summable (fun p : ℕ => if Psplit c p then (1 : ℝ) / p else 0) := by
  intro hsum
  have : Fact (Irreducible (fpoly c)) := ⟨fpoly_irreducible c hc⟩
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hc ⟨0, by norm_num⟩
  have hκpos := NumberField.dedekindZeta_residue_pos (Kc c)
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = NumberField.dedekindZeta_residue (Kc c) := ⟨_, rfl⟩
  rw [← hκ] at hκpos
  have ht := tendsto_zetaR (Kc c)
  rw [← hκ] at ht
  obtain ⟨η, hη, hηb⟩ : ∃ η > 0, ∀ y : ℝ, 1 < y → y < 1 + η →
      |(y - 1) * zetaR (Kc c) y - κ| < κ / 100 := by
    rw [Metric.tendsto_nhdsWithin_nhds] at ht
    obtain ⟨η, hη, h⟩ := ht (κ / 100) (by positivity)
    refine ⟨η, hη, fun y hy1 hy2 => ?_⟩
    have := h (Set.mem_Ioi.mpr hy1) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    rwa [Real.dist_eq] at this
  obtain ⟨z, hz⟩ : ∃ z : ℕ, ∑' p : ℕ, (if Psplit c p then (1 : ℝ) / p else 0)
      - ∑ p ∈ Finset.range z, (if Psplit c p then (1 : ℝ) / p else 0) ≤ 1 / 100 := by
    have h1 := hsum.hasSum.tendsto_sum_nat
    have h2 := h1.eventually (lt_mem_nhds
      (show ∑' p : ℕ, (if Psplit c p then (1 : ℝ) / p else 0) - 1 / 100
        < ∑' p : ℕ, (if Psplit c p then (1 : ℝ) / p else 0) by linarith))
    obtain ⟨z, hz⟩ := h2.exists
    exact ⟨z, by linarith⟩
  obtain ⟨C₅, hC₅⟩ := residueClass_upper_bound (q := 3) (a := (2 : ZMod 3))
    (isUnit_iff_exists_inv.mpr ⟨2, by decide⟩)
  obtain ⟨Ca, hCa⟩ : ∃ Ca : ℝ, Ca = ∑' n : ℕ, 36 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := ⟨_, rfl⟩
  obtain ⟨Cb, hCb⟩ : ∃ Cb : ℝ, Cb = ∑ p ∈ Finset.range (3 * c.natAbs + 1), 3 * Real.log p :=
    ⟨_, rfl⟩
  obtain ⟨Cz, hCz⟩ : ∃ Cz : ℝ, Cz = ∑ p ∈ Finset.range z, Real.log p := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = max 1 (Ca + Cb + C₅ + 3 * Cz) := ⟨_, rfl⟩
  have hC1 : 1 ≤ C := by rw [hC]; exact le_max_left _ _
  have hC2 : Ca + Cb + C₅ + 3 * Cz ≤ C := by rw [hC]; exact le_max_right _ _
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = min (η / 2) (min (1 / 2) (1 / (100 * C))) := ⟨_, rfl⟩
  have hδpos : 0 < δ := by
    rw [hδ]
    refine lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have hδ1 : δ ≤ η / 2 := by rw [hδ]; exact min_le_left _ _
  have hδ2 : δ ≤ 1 / 2 := by rw [hδ]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hδ3 : δ ≤ 1 / (100 * C) := by rw [hδ]; exact (min_le_right _ _).trans (min_le_right _ _)
  have hδC : δ * C ≤ 1 / 100 := by
    have h1 : δ * C ≤ 1 / (100 * C) * C := mul_le_mul_of_nonneg_right hδ3 (by linarith)
    have e : 1 / (100 * C) * C = 1 / 100 := by field_simp
    linarith
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = 1 + δ := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : ℝ, h = δ / 2 := ⟨_, rfl⟩
  have hx1 : 1 < x := by linarith
  have hx2 : x ≤ 2 := by linarith
  have hhpos : 0 < h := by rw [hh]; positivity
  have ex : x - 1 = δ := by rw [hx]; ring
  have exh : x + h - 1 = 3 / 2 * δ := by rw [hx, hh]; ring
  have hu := hηb x hx1 (by linarith)
  have hv := hηb (x + h) (by linarith) (by rw [hx, hh]; linarith)
  rw [abs_lt, ex] at hu
  rw [abs_lt, exh] at hv
  obtain ⟨ζ1, hζ1⟩ : ∃ ζ1 : ℝ, ζ1 = zetaR (Kc c) x := ⟨_, rfl⟩
  obtain ⟨ζ2, hζ2⟩ : ∃ ζ2 : ℝ, ζ2 = zetaR (Kc c) (x + h) := ⟨_, rfl⟩
  rw [← hζ1] at hu
  rw [← hζ2] at hv
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = C + 53 / 100 / δ := ⟨_, rfl⟩
  have hPB : ∀ Y : ℕ, ∑ P ∈ primesLe (Kc c) Y, ∑ j ∈ Finset.Icc 1 Y,
      Real.log (Ideal.absNorm P) * (((Ideal.absNorm P : ℝ)) ^ j) ^ (-x) ≤ B := by
    intro Y
    refine (primeIdeal_sum_le c Y x hx1.le).trans ?_
    obtain ⟨s, hs⟩ : ∃ s : Finset ℕ, s = (Finset.range (Y + 1)).filter Nat.Prime := ⟨_, rfl⟩
    rw [← hs]
    have hsP : ∀ p ∈ s, p.Prime := fun p hp => by
      rw [hs] at hp; exact (Finset.mem_filter.mp hp).2
    have h1 := sumS1 s
    have h2 := sumS2 c hc0 s
    have h3 := (sumS3 x hx1 s hsP).trans (hC₅ ⟨hx1, hx2⟩)
    have h4 := sumS4 c x hx1 z (1 / 100) hsum hz Y s (by rw [hs]; exact Finset.filter_subset _ _)
    unfold Gmaj
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have e3 : ((Nat.totient 3 : ℕ) : ℝ)⁻¹ / (x - 1) = 1 / 2 / δ := by
      rw [Nat.totient_prime Nat.prime_three, ex]
      norm_num
    rw [e3] at h3
    rw [ex] at h4
    have e5 : 1 / 2 / δ + 3 * (1 / δ * (1 / 100)) = 53 / 100 / δ := by
      field_simp
      ring
    rw [← hCa] at h1
    rw [← hCb] at h2
    rw [← hCz] at h4
    rw [hB]
    linarith
  have hmain : ζ1 ≤ ζ2 + h * B * ζ1 := by
    have hf0 : ∀ n : ℕ, 0 ≤ (acoef (Kc c) n : ℝ) / (n : ℝ) ^ x :=
      fun n => div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    rw [hζ1]
    apply Real.tsum_le_of_sum_range_le hf0
    intro N
    have h1 := zeta_diff_le (Kc c) N x h B hx1 hhpos (hPB N)
    have h2 : ∑ n ∈ Finset.Icc 1 N, (acoef (Kc c) n : ℝ) / (n : ℝ) ^ (x + h) ≤ ζ2 := by
      rw [hζ2]
      exact (summable_zetaR (Kc c) (x + h) (by linarith)).sum_le_tsum _
        (fun n _ => div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    have h3 : ∑ n ∈ Finset.range N, (acoef (Kc c) n : ℝ) / (n : ℝ) ^ x
        ≤ ∑ n ∈ Finset.Icc 1 N, (acoef (Kc c) n : ℝ) / (n : ℝ) ^ x := by
      rw [← Finset.sum_filter_of_ne (p := fun n => n ≠ 0)]
      · apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro n hn
          rw [Finset.mem_filter, Finset.mem_range] at hn
          rw [Finset.mem_Icc]
          omega
        · intro n _ _
          exact hf0 n
      · intro n _ hne h0
        apply hne
        rw [h0]
        have : (0 : ℝ) ^ x = 0 := Real.zero_rpow (by linarith)
        simp [this]
    rw [← hζ1] at h1 ⊢
    linarith
  have e6 : δ * (h * B * ζ1) = (δ * C / 2 + 53 / 200) * (δ * ζ1) := by
    rw [hh, hB]
    field_simp
    ring
  have h7 := mul_le_mul_of_nonneg_left hmain hδpos.le
  rw [mul_add, e6] at h7
  have hζpos : 0 ≤ δ * ζ1 := by linarith [hu.1]
  have h8 : (δ * C / 2 + 53 / 200) * (δ * ζ1) ≤ (1 / 200 + 53 / 200) * (δ * ζ1) := by
    apply mul_le_mul_of_nonneg_right _ hζpos
    linarith
  linarith [hu.1, hu.2, hv.1, hv.2]



end OMA477
