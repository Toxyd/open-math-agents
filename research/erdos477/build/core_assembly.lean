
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
