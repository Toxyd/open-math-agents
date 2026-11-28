import Mathlib

namespace OMA477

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

/-- The ideal `(d, r - θ)`. -/
noncomputable def Idr (d r : ℤ) : Ideal (𝓞 (Kc c)) :=
  Ideal.span {(d : 𝓞 (Kc c)), (r : 𝓞 (Kc c)) - thetaO c}

/-- The ideal `(d, r^2 + r θ + θ^2)`. -/
noncomputable def Idr' (d r : ℤ) : Ideal (𝓞 (Kc c)) :=
  Ideal.span {(d : 𝓞 (Kc c)), wO c r}

lemma absNorm_dvd_of_mem (I : Ideal (𝓞 (Kc c))) (x : 𝓞 (Kc c)) (hx : x ∈ I) :
    (Ideal.absNorm I : ℤ) ∣ Algebra.norm ℤ x := by
  have h1 : Ideal.span {x} ≤ I := (Ideal.span_singleton_le_iff_mem I).mpr hx
  have h2 := Ideal.absNorm_dvd_absNorm_of_le h1
  rw [Ideal.absNorm_span_singleton] at h2
  exact Int.natCast_dvd.mpr h2

lemma d_mem_Idr (d r : ℤ) : (d : 𝓞 (Kc c)) ∈ Idr c d r :=
  Ideal.subset_span (by simp)

lemma sub_mem_Idr (d r : ℤ) : (r : 𝓞 (Kc c)) - thetaO c ∈ Idr c d r :=
  Ideal.subset_span (by simp)

/-- Upper bound: the norm of `(d, r - θ)` divides `27 c^2 d`. -/
lemma absNorm_Idr_dvd (d r k : ℤ) (hk : r ^ 3 - c = d * k) :
    (Ideal.absNorm (Idr c d r) : ℤ) ∣ 27 * c ^ 2 * d := by
  set N : ℤ := (Ideal.absNorm (Idr c d r) : ℤ) with hN
  have h1 : N ∣ d ^ 3 := by
    have := absNorm_dvd_of_mem c _ _ (d_mem_Idr c d r)
    rwa [norm_int] at this
  have h2 : N ∣ d * k := by
    have := absNorm_dvd_of_mem c _ _ (sub_mem_Idr c d r)
    rwa [norm_int_sub, hk] at this
  have h3 : N ∣ (r + d) ^ 3 - c := by
    have hmem : ((r + d : ℤ) : 𝓞 (Kc c)) - thetaO c ∈ Idr c d r := by
      have : ((r + d : ℤ) : 𝓞 (Kc c)) - thetaO c
          = ((r : 𝓞 (Kc c)) - thetaO c) + (d : 𝓞 (Kc c)) := by push_cast; ring
      rw [this]
      exact Ideal.add_mem _ (sub_mem_Idr c d r) (d_mem_Idr c d r)
    have := absNorm_dvd_of_mem c _ _ hmem
    rwa [norm_int_sub] at this
  have h4 : N ∣ d * (3 * r ^ 2 + 3 * r * d + d ^ 2) := by
    have e : d * (3 * r ^ 2 + 3 * r * d + d ^ 2) = ((r + d) ^ 3 - c) - d * k := by
      rw [← hk]; ring
    rw [e]
    exact dvd_sub h3 h2
  have hc : c = r ^ 3 - d * k := by linarith
  have key : 27 * c ^ 2 * d
      = d * (3 * r ^ 2 + 3 * r * d + d ^ 2)
          * ((3 * r ^ 2 + 3 * r * d + d ^ 2) ^ 2
            - 3 * (3 * r ^ 2 + 3 * r * d + d ^ 2) * (d * (3 * r + d)) + 3 * (d * (3 * r + d)) ^ 2)
        - d ^ 3 * (d * (3 * r + d) ^ 3 - 27 * k ^ 2) - d * k * (54 * r ^ 3 * d) := by
    rw [hc]; ring
  rw [key]
  exact dvd_sub (dvd_sub (Dvd.dvd.mul_right h4 _) (Dvd.dvd.mul_right h1 _)) (Dvd.dvd.mul_right h2 _)

lemma d_mem_Idr' (d r : ℤ) : (d : 𝓞 (Kc c)) ∈ Idr' c d r :=
  Ideal.subset_span (by simp)

lemma wO_mem_Idr' (d r : ℤ) : wO c r ∈ Idr' c d r :=
  Ideal.subset_span (by simp)

/-- The norm of `(d, r^2 + r θ + θ^2)` divides `27 c^2 d^2`. -/
lemma absNorm_Idr'_dvd (hcube : ∀ a : ℤ, a ^ 3 - c ≠ 0) (d r k : ℤ) (hk : r ^ 3 - c = d * k) :
    (Ideal.absNorm (Idr' c d r) : ℤ) ∣ 27 * c ^ 2 * d ^ 2 := by
  set N : ℤ := (Ideal.absNorm (Idr' c d r) : ℤ) with hN
  have h1 : N ∣ d ^ 3 := by
    have := absNorm_dvd_of_mem c _ _ (d_mem_Idr' c d r)
    rwa [norm_int] at this
  have h2 : N ∣ (d * k) ^ 2 := by
    have := absNorm_dvd_of_mem c _ _ (wO_mem_Idr' c d r)
    rwa [norm_wO c r (hcube r), hk] at this
  have h3 : N ∣ ((r + d) ^ 3 - c) ^ 2 := by
    have hmem : wO c (r + d) ∈ Idr' c d r := by
      have : wO c (r + d) = wO c r
          + (d : 𝓞 (Kc c)) * (2 * (r : 𝓞 (Kc c)) + d + thetaO c) := by
        unfold wO; push_cast; ring
      rw [this]
      exact Ideal.add_mem _ (wO_mem_Idr' c d r) (Ideal.mul_mem_right _ _ (d_mem_Idr' c d r))
    have := absNorm_dvd_of_mem c _ _ hmem
    rwa [norm_wO c (r + d) (hcube (r + d))] at this
  have e3 : ((r + d) ^ 3 - c) ^ 2 = d ^ 2 * (k + (3 * r ^ 2 + 3 * r * d + d ^ 2)) ^ 2 := by
    have : (r + d) ^ 3 - c = d * (k + (3 * r ^ 2 + 3 * r * d + d ^ 2)) := by
      have : (r + d) ^ 3 - c = (r ^ 3 - c) + d * (3 * r ^ 2 + 3 * r * d + d ^ 2) := by ring
      rw [this, hk]; ring
    rw [this]; ring
  rw [e3] at h3
  have hc : c = r ^ 3 - d * k := by linarith
  have key : 27 * c ^ 2 * d ^ 2
      = (d * k) ^ 2 * (3 * (3 * r ^ 2 + 3 * r * d + d ^ 2) + 2 * k)
        + d ^ 2 * (k + (3 * r ^ 2 + 3 * r * d + d ^ 2)) ^ 2
            * ((3 * r ^ 2 + 3 * r * d + d ^ 2) - 2 * k)
        + d ^ 3 * (-54 * r ^ 3 * k + 27 * d * k ^ 2 - 27 * r ^ 4 * (3 * r + d)
            - 9 * r ^ 2 * d * (3 * r + d) ^ 2 - d ^ 2 * (3 * r + d) ^ 3) := by
    rw [hc]; ring
  rw [key]
  exact dvd_add (dvd_add (Dvd.dvd.mul_right h2 _) (Dvd.dvd.mul_right h3 _)) (Dvd.dvd.mul_right h1 _)

lemma Idr_mul_Idr'_le (d r k : ℤ) (hk : r ^ 3 - c = d * k) :
    Idr c d r * Idr' c d r ≤ Ideal.span {(d : 𝓞 (Kc c))} := by
  rw [Ideal.mul_le]
  intro x hx y hy
  obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.mp hx
  obtain ⟨a', b', rfl⟩ := Ideal.mem_span_pair.mp hy
  rw [Ideal.mem_span_singleton]
  have hxw : ((r : 𝓞 (Kc c)) - thetaO c) * wO c r = (d : 𝓞 (Kc c)) * (k : 𝓞 (Kc c)) := by
    rw [sub_mul_wO, hk]; push_cast; ring
  refine ⟨a * a' * d + a * b' * wO c r + b * a' * ((r : 𝓞 (Kc c)) - thetaO c) + b * b' * k, ?_⟩
  linear_combination (b * b') * hxw

/-- Lower bound: `d` divides `27 c^2` times the norm of `(d, r - θ)`. -/
lemma dvd_absNorm_Idr (hcube : ∀ a : ℤ, a ^ 3 - c ≠ 0) (d r k : ℤ) (hd : d ≠ 0)
    (hk : r ^ 3 - c = d * k) :
    d ∣ 27 * c ^ 2 * (Ideal.absNorm (Idr c d r) : ℤ) := by
  have h1 := Ideal.absNorm_dvd_absNorm_of_le (Idr_mul_Idr'_le c d r k hk)
  rw [map_mul, Ideal.absNorm_span_singleton, norm_int] at h1
  have h2 : d ^ 3 ∣ (Ideal.absNorm (Idr c d r) : ℤ) * (Ideal.absNorm (Idr' c d r) : ℤ) := by
    have h3 : ((d ^ 3).natAbs : ℤ) ∣ ((Ideal.absNorm (Idr c d r) * Ideal.absNorm (Idr' c d r) : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.mpr h1
    rw [Int.natCast_natAbs, abs_dvd] at h3
    exact_mod_cast h3
  have h4 := absNorm_Idr'_dvd c hcube d r k hk
  have h5 : d ^ 3 ∣ (Ideal.absNorm (Idr c d r) : ℤ) * (27 * c ^ 2 * d ^ 2) :=
    h2.trans (mul_dvd_mul_left _ h4)
  have h6 : d ^ 2 * d ∣ d ^ 2 * (27 * c ^ 2 * (Ideal.absNorm (Idr c d r) : ℤ)) := by
    have e1 : d ^ 2 * d = d ^ 3 := by ring
    have e2 : d ^ 2 * (27 * c ^ 2 * (Ideal.absNorm (Idr c d r) : ℤ))
        = (Ideal.absNorm (Idr c d r) : ℤ) * (27 * c ^ 2 * d ^ 2) := by ring
    rw [e1, e2]; exact h5
  exact (mul_dvd_mul_iff_left (pow_ne_zero 2 hd)).mp h6

/-- The least positive integer lying in `I` (zero if there is none). -/
noncomputable def nzero (I : Ideal (𝓞 (Kc c))) : ℕ :=
  sInf {n : ℕ | 0 < n ∧ ((n : ℤ) : 𝓞 (Kc c)) ∈ I}

lemma nzero_spec (I : Ideal (𝓞 (Kc c))) (h : ∃ n : ℕ, 0 < n ∧ ((n : ℤ) : 𝓞 (Kc c)) ∈ I) :
    0 < nzero c I ∧ ((nzero c I : ℤ) : 𝓞 (Kc c)) ∈ I :=
  Nat.sInf_mem (s := {n : ℕ | 0 < n ∧ ((n : ℤ) : 𝓞 (Kc c)) ∈ I}) h

lemma nzero_dvd (I : Ideal (𝓞 (Kc c))) (h : ∃ n : ℕ, 0 < n ∧ ((n : ℤ) : 𝓞 (Kc c)) ∈ I)
    (m : ℤ) (hm : (m : 𝓞 (Kc c)) ∈ I) : (nzero c I : ℤ) ∣ m := by
  obtain ⟨hpos, hmem⟩ := nzero_spec c I h
  set n := nzero c I with hn
  have hn0 : (0 : ℤ) < n := by exact_mod_cast hpos
  by_contra hnd
  have hs0 : m % (n : ℤ) ≠ 0 := fun h0 => hnd (Int.dvd_of_emod_eq_zero h0)
  have hs1 : 0 ≤ m % (n : ℤ) := Int.emod_nonneg _ hn0.ne'
  have hs2 : m % (n : ℤ) < n := Int.emod_lt_of_pos _ hn0
  have hsmem : ((m % (n : ℤ) : ℤ) : 𝓞 (Kc c)) ∈ I := by
    have e : m % (n : ℤ) = m - n * (m / n) := Int.emod_def m n
    rw [e]
    push_cast
    exact Ideal.sub_mem _ hm (Ideal.mul_mem_right _ _ hmem)
  have hle : n ≤ (m % (n : ℤ)).toNat := by
    apply Nat.sInf_le
    refine ⟨?_, ?_⟩
    · have : 0 < m % (n : ℤ) := lt_of_le_of_ne hs1 (Ne.symm hs0)
      omega
    · rw [Int.toNat_of_nonneg hs1]; exact hsmem
  omega

/-- The constant `27 c^2`. -/
def Mc : ℕ := 27 * c.natAbs ^ 2

omit hirr in
lemma Mc_cast : ((Mc c : ℕ) : ℤ) = 27 * c ^ 2 := by
  unfold Mc; push_cast; rw [sq_abs]

/-- All the facts about the ideal attached to a pair `(d, r)` with `d | r^3 - c`. -/
lemma pair_facts (hcube : ∀ a : ℤ, a ^ 3 - c ≠ 0) (d r : ℕ) (hd : 0 < d)
    (hdiv : (d : ℤ) ∣ (r : ℤ) ^ 3 - c) :
    Ideal.absNorm (Idr c d r) ∣ Mc c * d ∧ d ∣ Mc c * Ideal.absNorm (Idr c d r)
      ∧ 0 < Ideal.absNorm (Idr c d r) ∧ 0 < nzero c (Idr c d r)
      ∧ ((nzero c (Idr c d r) : ℤ) : 𝓞 (Kc c)) ∈ Idr c d r
      ∧ d ≤ Mc c * (Mc c * nzero c (Idr c d r)) := by
  have hc0 : c ≠ 0 := by
    intro h0
    apply hcube 0
    rw [h0]; ring
  have hM : 0 < Mc c := by
    unfold Mc
    have := Int.natAbs_pos.mpr hc0
    positivity
  obtain ⟨k, hk⟩ := hdiv
  have h1 : Ideal.absNorm (Idr c d r) ∣ Mc c * d := by
    have := absNorm_Idr_dvd c (d : ℤ) (r : ℤ) k hk
    rw [← Mc_cast] at this
    exact_mod_cast this
  have h2 : d ∣ Mc c * Ideal.absNorm (Idr c d r) := by
    have := dvd_absNorm_Idr c hcube (d : ℤ) (r : ℤ) k (by exact_mod_cast hd.ne') hk
    rw [← Mc_cast] at this
    exact_mod_cast this
  have h3 : 0 < Ideal.absNorm (Idr c d r) := by
    rcases Nat.eq_zero_or_pos (Ideal.absNorm (Idr c d r)) with h0 | h0
    · rw [h0, zero_dvd_iff] at h1
      have : 0 < Mc c * d := Nat.mul_pos hM hd
      omega
    · exact h0
  have hne : ∃ n : ℕ, 0 < n ∧ ((n : ℤ) : 𝓞 (Kc c)) ∈ Idr c d r :=
    ⟨d, hd, d_mem_Idr c d r⟩
  obtain ⟨h4, h5⟩ := nzero_spec c _ hne
  set n₀ := nzero c (Idr c d r) with hn₀
  have h6 : (n₀ : ℤ) ∣ (d : ℤ) := nzero_dvd c _ hne d (d_mem_Idr c d r)
  have heq : Idr c (n₀ : ℤ) (r : ℤ) = Idr c (d : ℤ) (r : ℤ) := by
    apply le_antisymm
    · unfold Idr
      rw [Ideal.span_le]
      intro x hx
      rcases hx with rfl | rfl
      · exact h5
      · exact sub_mem_Idr c d r
    · unfold Idr
      rw [Ideal.span_le]
      intro x hx
      rcases hx with rfl | rfl
      · obtain ⟨q, hq⟩ := h6
        rw [hq]
        push_cast
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
      · exact Ideal.subset_span (by simp)
  have h7 : Ideal.absNorm (Idr c d r) ∣ Mc c * n₀ := by
    obtain ⟨q, hq⟩ := h6
    have hk' : (r : ℤ) ^ 3 - c = (n₀ : ℤ) * (q * k) := by rw [hk, hq]; ring
    have := absNorm_Idr_dvd c (n₀ : ℤ) (r : ℤ) (q * k) hk'
    rw [heq, ← Mc_cast] at this
    exact_mod_cast this
  have h8 : d ∣ Mc c * (Mc c * n₀) := h2.trans (Nat.mul_dvd_mul_left _ h7)
  exact ⟨h1, h2, h3, h4, h5, Nat.le_of_dvd (by positivity) h8⟩

/-- The encoding of a pair `(d, r)` by its ideal and two bounded integers. -/
noncomputable def Phi (p : ℕ × ℕ) : Ideal (𝓞 (Kc c)) × ℕ × ℕ :=
  (Idr c p.1 p.2, Mc c * Ideal.absNorm (Idr c p.1 p.2) / p.1, p.2 / nzero c (Idr c p.1 p.2))

open Classical in
/-- Pairs `(d, r)` with `1 ≤ d ≤ y`, `r < d` and `d ∣ r^3 - c`. -/
noncomputable def Spairs (c : ℤ) (y : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 y) ×ˢ (Finset.range y)).filter
    (fun p => p.2 < p.1 ∧ (p.1 : ℤ) ∣ (p.2 : ℤ) ^ 3 - c)

omit hirr in
lemma mem_Spairs (y : ℕ) (p : ℕ × ℕ) (hp : p ∈ Spairs c y) :
    0 < p.1 ∧ p.1 ≤ y ∧ p.2 < p.1 ∧ (p.1 : ℤ) ∣ (p.2 : ℤ) ^ 3 - c := by
  classical
  unfold Spairs at hp
  obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.mp hp
  obtain ⟨h4, _⟩ := Finset.mem_product.mp h1
  obtain ⟨h5, h6⟩ := Finset.mem_Icc.mp h4
  exact ⟨by omega, h6, h2, h3⟩

omit hirr in
lemma Mc_pos (hcube : ∀ a : ℤ, a ^ 3 - c ≠ 0) : 0 < Mc c := by
  have hc0 : c ≠ 0 := by
    intro h0
    apply hcube 0
    rw [h0]; ring
  unfold Mc
  have := Int.natAbs_pos.mpr hc0
  positivity

theorem card_Spairs_le (hcube : ∀ a : ℤ, a ^ 3 - c ≠ 0) (y : ℕ) :
    (Spairs c y).card
      ≤ (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 (Kc c)) (Mc c * y)).toFinset.card
        * ((Mc c * Mc c + 1) * (Mc c * Mc c + 1)) := by
  classical
  have hM := Mc_pos c hcube
  set T := (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 (Kc c)) (Mc c * y)).toFinset
    ×ˢ (Finset.range (Mc c * Mc c + 1) ×ˢ Finset.range (Mc c * Mc c + 1)) with hT
  have hcard : T.card = (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 (Kc c)) (Mc c * y)).toFinset.card
      * ((Mc c * Mc c + 1) * (Mc c * Mc c + 1)) := by
    rw [hT, Finset.card_product, Finset.card_product, Finset.card_range]
  rw [← hcard]
  apply Finset.card_le_card_of_injOn (Phi c)
  · intro p hp
    obtain ⟨hd, hdy, hr, hdiv⟩ := mem_Spairs c y p hp
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := pair_facts c hcube p.1 p.2 hd hdiv
    have hNle : Ideal.absNorm (Idr c p.1 p.2) ≤ Mc c * p.1 :=
      Nat.le_of_dvd (Nat.mul_pos hM hd) h1
    refine Finset.mem_product.mpr ⟨?_, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
    · rw [Set.Finite.mem_toFinset]
      exact hNle.trans (Nat.mul_le_mul_left _ hdy)
    · rw [Finset.mem_range]
      apply Nat.lt_succ_of_le
      apply Nat.div_le_of_le_mul
      calc Mc c * Ideal.absNorm (Idr c p.1 p.2) ≤ Mc c * (Mc c * p.1) :=
            Nat.mul_le_mul_left _ hNle
        _ = p.1 * (Mc c * Mc c) := by ring
    · rw [Finset.mem_range]
      apply Nat.lt_succ_of_le
      apply Nat.div_le_of_le_mul
      calc p.2 ≤ p.1 := hr.le
        _ ≤ Mc c * (Mc c * nzero c (Idr c p.1 p.2)) := h6
        _ = nzero c (Idr c p.1 p.2) * (Mc c * Mc c) := by ring
  · intro p hp p' hp' heq
    obtain ⟨hd, hdy, hr, hdiv⟩ := mem_Spairs c y p hp
    obtain ⟨hd', hdy', hr', hdiv'⟩ := mem_Spairs c y p' hp'
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := pair_facts c hcube p.1 p.2 hd hdiv
    obtain ⟨h1', h2', h3', h4', h5', h6'⟩ := pair_facts c hcube p'.1 p'.2 hd' hdiv'
    have hI : Idr c (p.1 : ℤ) (p.2 : ℤ) = Idr c (p'.1 : ℤ) (p'.2 : ℤ) := congrArg Prod.fst heq
    have hq : Mc c * Ideal.absNorm (Idr c p.1 p.2) / p.1
        = Mc c * Ideal.absNorm (Idr c p'.1 p'.2) / p'.1 := congrArg (fun z => z.2.1) heq
    have ht : p.2 / nzero c (Idr c p.1 p.2) = p'.2 / nzero c (Idr c p'.1 p'.2) :=
      congrArg (fun z => z.2.2) heq
    rw [← hI] at hq ht h2' h5'
    set A := Mc c * Ideal.absNorm (Idr c p.1 p.2) with hA
    have hApos : 0 < A := Nat.mul_pos hM h3
    have e1 : p.1 * (A / p.1) = A := Nat.mul_div_cancel' h2
    have e2 : p'.1 * (A / p'.1) = A := Nat.mul_div_cancel' h2'
    have hqpos : 0 < A / p.1 := Nat.div_pos (Nat.le_of_dvd hApos h2) hd
    have hdd : p.1 = p'.1 := by
      rw [← hq] at e2
      exact Nat.eq_of_mul_eq_mul_right hqpos (e1.trans e2.symm)
    have hne : ∃ n : ℕ, 0 < n ∧ ((n : ℤ) : 𝓞 (Kc c)) ∈ Idr c (p.1 : ℤ) (p.2 : ℤ) :=
      ⟨p.1, hd, d_mem_Idr c p.1 p.2⟩
    have hmem1 := sub_mem_Idr c (p.1 : ℤ) (p.2 : ℤ)
    have hmem2 := sub_mem_Idr c (p'.1 : ℤ) (p'.2 : ℤ)
    rw [← hI] at hmem2
    have hdiff : (((p'.2 : ℤ) - (p.2 : ℤ) : ℤ) : 𝓞 (Kc c)) ∈ Idr c (p.1 : ℤ) (p.2 : ℤ) := by
      have : (((p'.2 : ℤ) - (p.2 : ℤ) : ℤ) : 𝓞 (Kc c))
          = (((p'.2 : ℤ) : 𝓞 (Kc c)) - thetaO c) - (((p.2 : ℤ) : 𝓞 (Kc c)) - thetaO c) := by
        push_cast; ring
      rw [this]
      exact Ideal.sub_mem _ hmem2 hmem1
    have hdvd := nzero_dvd c _ hne _ hdiff
    have hmod : p.2 % nzero c (Idr c p.1 p.2) = p'.2 % nzero c (Idr c p.1 p.2) :=
      (Nat.modEq_iff_dvd.mpr hdvd)
    have hrr : p.2 = p'.2 := by
      calc p.2 = nzero c (Idr c p.1 p.2) * (p.2 / nzero c (Idr c p.1 p.2))
            + p.2 % nzero c (Idr c p.1 p.2) := (Nat.div_add_mod _ _).symm
        _ = nzero c (Idr c p.1 p.2) * (p'.2 / nzero c (Idr c p.1 p.2))
            + p'.2 % nzero c (Idr c p.1 p.2) := by rw [ht, hmod]
        _ = p'.2 := Nat.div_add_mod _ _
    exact Prod.ext hdd hrr

end field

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

/-- (MV): the number of pairs `(d, r)` with `d ≤ y`, `r < d`, `d ∣ r^3 - c` is `O(y)`. -/
theorem MV (c : ℤ) (hc : ¬ ∃ m : ℤ, m ^ 3 = c) :
    ∃ C : ℝ, ∀ y : ℕ, ((Spairs c y).card : ℝ) ≤ C * y := by
  have : Fact (Irreducible (fpoly c)) := ⟨fpoly_irreducible c hc⟩
  have hcube : ∀ a : ℤ, a ^ 3 - c ≠ 0 := fun a h => hc ⟨a, by linarith⟩
  obtain ⟨C, hC⟩ := ideal_count_le (Kc c)
  refine ⟨C * Mc c * ((Mc c * Mc c + 1) * (Mc c * Mc c + 1)), fun y => ?_⟩
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · simp [Spairs]
  · have h1 := card_Spairs_le c hcube y
    have h2 := hC (Mc c * y) (Nat.mul_pos (Mc_pos c hcube) hy)
    have h3 : ((Spairs c y).card : ℝ)
        ≤ ((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 (Kc c)) (Mc c * y)).toFinset.card : ℝ)
          * (((Mc c * Mc c + 1) * (Mc c * Mc c + 1) : ℕ) : ℝ) := by exact_mod_cast h1
    refine h3.trans ?_
    calc ((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 (Kc c)) (Mc c * y)).toFinset.card : ℝ)
          * (((Mc c * Mc c + 1) * (Mc c * Mc c + 1) : ℕ) : ℝ)
        ≤ (C * ((Mc c * y : ℕ) : ℝ)) * (((Mc c * Mc c + 1) * (Mc c * Mc c + 1) : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = C * Mc c * (((Mc c * Mc c + 1) * (Mc c * Mc c + 1) : ℕ) : ℝ) * y := by
          push_cast; ring
      _ = C * Mc c * ((Mc c * Mc c + 1) * (Mc c * Mc c + 1)) * y := by push_cast; ring


end OMA477
