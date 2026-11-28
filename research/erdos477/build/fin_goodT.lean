
section goodT

open Classical in
lemma bc_dirichlet (c : ℤ) (hc0 : c ≠ 0) (Cc : ℝ)
    (hCc : ∀ y : ℕ, ((Spairs c y).card : ℝ) ≤ Cc * y)
    (hsplit : ¬ Summable (fun p : ℕ => if Psplit c p then (1 : ℝ) / p else 0))
    (A : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ x : ℝ, 1 < x → x < 1 + η → ∀ Y : ℕ,
      ∑ d ∈ Finset.Icc 1 Y, (∑ m ∈ Finset.Icc (-(A : ℤ)) A, ∑ e ∈ ({1, -1} : Finset ℤ),
          (((rootsMod c d).filter (badRoot c m e d)).card : ℝ)) * (d : ℝ) ^ (-x)
        ≤ (∑ _m ∈ Finset.Icc (-(A : ℤ)) A, ∑ _e ∈ ({1, -1} : Finset ℤ), (1 : ℝ))
          * (ε / (x - 1)) := by
  have hall : ∀ m e : ℤ, ∃ η : ℝ, 0 < η ∧ (e ^ 2 = 1 → ∀ x : ℝ, 1 < x → x < 1 + η → ∀ Y : ℕ,
      ∑ d ∈ Finset.Icc 1 Y,
        (((rootsMod c d).filter (badRoot c m e d)).card : ℝ) * (d : ℝ) ^ (-x)
        ≤ ε / (x - 1)) := by
    intro m e
    by_cases he : e ^ 2 = 1
    · obtain ⟨η, hη, h⟩ := bad_pairs_bound c hc0 Cc hCc hsplit m e he ε hε
      exact ⟨η, hη, fun _ => h⟩
    · exact ⟨1, one_pos, fun h => absurd h he⟩
  choose ηf hηf hηfb using hall
  have hne : ((Finset.Icc (-(A : ℤ)) A) ×ˢ ({1, -1} : Finset ℤ)).Nonempty :=
    ⟨(0, 1), by
      rw [Finset.mem_product, Finset.mem_Icc]
      refine ⟨⟨by omega, by omega⟩, by simp⟩⟩
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = ((Finset.Icc (-(A : ℤ)) A) ×ˢ ({1, -1} : Finset ℤ)).inf' hne
      (fun p => ηf p.1 p.2) := ⟨_, rfl⟩
  have hηpos : 0 < η := by
    rw [hηdef, Finset.lt_inf'_iff]
    intro p _
    exact hηf p.1 p.2
  have hηle : ∀ m ∈ Finset.Icc (-(A : ℤ)) A, ∀ e ∈ ({1, -1} : Finset ℤ), η ≤ ηf m e := by
    intro m hm e he
    rw [hηdef]
    have hmem : (m, e) ∈ (Finset.Icc (-(A : ℤ)) A) ×ˢ ({1, -1} : Finset ℤ) :=
      Finset.mem_product.mpr ⟨hm, he⟩
    exact Finset.inf'_le (fun p : ℤ × ℤ => ηf p.1 p.2) hmem
  refine ⟨η, hηpos, ?_⟩
  intro x hx1 hx2 Y
  have e1 : ∑ d ∈ Finset.Icc 1 Y, (∑ m ∈ Finset.Icc (-(A : ℤ)) A, ∑ e ∈ ({1, -1} : Finset ℤ),
        (((rootsMod c d).filter (badRoot c m e d)).card : ℝ)) * (d : ℝ) ^ (-x)
      = ∑ m ∈ Finset.Icc (-(A : ℤ)) A, ∑ e ∈ ({1, -1} : Finset ℤ), ∑ d ∈ Finset.Icc 1 Y,
          (((rootsMod c d).filter (badRoot c m e d)).card : ℝ) * (d : ℝ) ^ (-x) := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [Finset.sum_comm]
  rw [e1, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro m hm
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro e he
  rw [one_mul]
  have he2 : e ^ 2 = 1 := by
    rcases Finset.mem_insert.mp he with h | h
    · rw [h]; norm_num
    · rw [Finset.mem_singleton.mp h]; norm_num
  exact hηfb m e he2 x hx1 (lt_of_lt_of_le hx2 (by linarith [hηle m hm e he])) Y

open Classical in
/-- **Final analytic statement.** For finitely many non-cubes simultaneously, some `T` has
few bad shifts with a large divisor. -/
theorem exists_good_T (C : Finset ℤ) (hC : ∀ c ∈ C, ¬ ∃ m : ℤ, m ^ 3 = c) (A : ℤ → ℕ)
    (hA : ∀ c ∈ C, 0 < A c) (k : ℕ) (hk : 0 < k)
    (hMV : ∀ c ∈ C, ∃ Cc : ℝ, ∀ y : ℕ, ((Spairs c y).card : ℝ) ≤ Cc * y)
    (hsplit : ∀ c ∈ C, ¬ Summable (fun p : ℕ => if Psplit c p then (1 : ℝ) / p else 0)) :
    ∃ T : ℕ, 0 < T ∧ k * ∑ c ∈ C, (LargeBad c T (A c)).card ≤ T := by
  by_contra hcon
  push Not at hcon
  have hc0 : ∀ c ∈ C, c ≠ 0 := by
    intro c hc h0
    exact hC c hc ⟨0, by rw [h0]; ring⟩
  -- constants from the mean value theorem
  have hMV' : ∀ c : ℤ, ∃ Cc : ℝ, ∀ y : ℕ, c ∈ C → ((Spairs c y).card : ℝ) ≤ Cc * y := by
    intro c
    by_cases hc : c ∈ C
    · obtain ⟨Cc, h⟩ := hMV c hc
      exact ⟨Cc, fun y _ => h y⟩
    · exact ⟨0, fun _ h => absurd h hc⟩
  choose Cf hCf' using hMV'
  have hCf : ∀ c ∈ C, ∀ y : ℕ, ((Spairs c y).card : ℝ) ≤ Cf c * y :=
    fun c hc y => hCf' c y hc
  have hCf0 : ∀ c ∈ C, 0 ≤ Cf c := by
    intro c hc
    have h1 := hCf c hc 1
    have h2 : (0 : ℝ) ≤ ((Spairs c 1).card : ℝ) := Nat.cast_nonneg _
    simp only [Nat.cast_one, mul_one] at h1
    linarith
  -- the weights
  obtain ⟨bc, hbc⟩ : ∃ bc : ℤ → ℕ → ℝ, bc = fun c d =>
      ∑ m ∈ Finset.Icc (-(A c : ℤ)) (A c), ∑ e ∈ ({1, -1} : Finset ℤ),
        (((rootsMod c d).filter (badRoot c m e d)).card : ℝ) := ⟨_, rfl⟩
  have hbca : ∀ c d, bc c d = ∑ m ∈ Finset.Icc (-(A c : ℤ)) (A c), ∑ e ∈ ({1, -1} : Finset ℤ),
      (((rootsMod c d).filter (badRoot c m e d)).card : ℝ) := fun _ _ => by rw [hbc]
  have hbc0 : ∀ c d, 0 ≤ bc c d := by
    intro c d
    rw [hbca]
    exact Finset.sum_nonneg (fun m _ => Finset.sum_nonneg (fun e _ => Nat.cast_nonneg _))
  obtain ⟨b, hb⟩ : ∃ b : ℕ → ℝ, b = fun d => ∑ c ∈ C, bc c d := ⟨_, rfl⟩
  have hba : ∀ d, b d = ∑ c ∈ C, bc c d := fun _ => by rw [hb]
  have hb0 : ∀ d, 0 ≤ b d := by
    intro d
    rw [hba]
    exact Finset.sum_nonneg (fun c _ => hbc0 c d)
  obtain ⟨Jc, hJc⟩ : ∃ Jc : ℤ → ℝ, Jc = fun c =>
      ∑ _m ∈ Finset.Icc (-(A c : ℤ)) (A c), ∑ _e ∈ ({1, -1} : Finset ℤ), (1 : ℝ) := ⟨_, rfl⟩
  have hJca : ∀ c, Jc c = ∑ _m ∈ Finset.Icc (-(A c : ℤ)) (A c),
      ∑ _e ∈ ({1, -1} : Finset ℤ), (1 : ℝ) := fun _ => by rw [hJc]
  have hJc0 : ∀ c, 0 ≤ Jc c := by
    intro c
    rw [hJca]
    exact Finset.sum_nonneg (fun m _ => Finset.sum_nonneg (fun e _ => zero_le_one))
  obtain ⟨J, hJ⟩ : ∃ J : ℝ, J = ∑ c ∈ C, Jc c := ⟨_, rfl⟩
  have hJ0 : 0 ≤ J := by rw [hJ]; exact Finset.sum_nonneg (fun c _ => hJc0 c)
  obtain ⟨U, hU⟩ : ∃ U : ℝ, U = ∑ c ∈ C, Jc c * Cf c := ⟨_, rfl⟩
  have hU0 : 0 ≤ U := by
    rw [hU]
    exact Finset.sum_nonneg (fun c hc => mul_nonneg (hJc0 c) (hCf0 c hc))
  -- partial sums of `bc` in terms of `Nbad`
  have hpart : ∀ c (Y : ℕ), ∑ d ∈ Finset.Icc 1 Y, bc c d
      = ∑ m ∈ Finset.Icc (-(A c : ℤ)) (A c), ∑ e ∈ ({1, -1} : Finset ℤ),
          (Nbad c m e Y : ℝ) := by
    intro c Y
    simp only [hbca, Nbad]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    push_cast
    rfl
  -- upper bound for the partial sums
  have hUb : ∀ Y : ℕ, ∑ d ∈ Finset.Icc 1 Y, b d ≤ U * Y := by
    intro Y
    simp only [hba]
    rw [Finset.sum_comm, hU, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro c hc
    rw [hpart c Y, hJca, Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro m _
    rw [Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro e _
    rw [one_mul]
    have h1 : (Nbad c m e Y : ℝ) ≤ ((Spairs c Y).card : ℝ) := by
      rw [card_Spairs_eq]
      unfold Nbad nu
      exact_mod_cast Finset.sum_le_sum (fun d _ => Finset.card_filter_le _ _)
    exact h1.trans (hCf c hc Y)
  -- large-bad shifts are counted by the partial sums at `2 T`
  obtain ⟨T₁, hT₁⟩ : ∃ T₁ : ℕ, T₁ = ∑ c ∈ C, c.natAbs + 1 := ⟨_, rfl⟩
  have hLB : ∀ T : ℕ, T₁ ≤ T →
      ((∑ c ∈ C, (LargeBad c T (A c)).card : ℕ) : ℝ) ≤ ∑ d ∈ Finset.Icc 1 (2 * T), b d := by
    intro T hT
    simp only [hba]
    rw [Finset.sum_comm]
    push_cast
    apply Finset.sum_le_sum
    intro c hc
    rw [hpart c (2 * T)]
    have hnat : c.natAbs ≤ T ^ 3 := by
      have h1 : c.natAbs ≤ ∑ c' ∈ C, c'.natAbs :=
        Finset.single_le_sum (f := fun c' : ℤ => c'.natAbs) (fun _ _ => Nat.zero_le _) hc
      have h2 : T ≤ T ^ 3 := by
        have hT1 : 1 ≤ T := by omega
        calc T = T ^ 1 := (pow_one T).symm
          _ ≤ T ^ 3 := Nat.pow_le_pow_right hT1 (by norm_num)
      omega
    have h3 := largeBad_card_le c (hC c hc) T (A c) (hA c hc) hnat
    exact_mod_cast h3
  -- parameters
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = 2 * (k : ℝ) := ⟨_, rfl⟩
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hκpos : 0 < κ := by rw [hκ]; positivity
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℕ, Λ = 2 * (⌈2 * κ * U⌉₊ + 1) := ⟨_, rfl⟩
  have hΛ2 : 2 ≤ Λ := by omega
  have hΛU : 2 * κ * U ≤ Λ := by
    have h1 : 2 * κ * U ≤ (⌈2 * κ * U⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈2 * κ * U⌉₊ : ℕ) : ℝ) ≤ (Λ : ℝ) := by
      have : ⌈2 * κ * U⌉₊ ≤ Λ := by omega
      exact_mod_cast this
    linarith
  have hΛR : (2 : ℝ) ≤ Λ := by exact_mod_cast hΛ2
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ℕ, i₀ = T₁ + 1 := ⟨_, rfl⟩
  have hLo : ∀ i : ℕ, i₀ ≤ i → (Λ : ℝ) ^ i / κ ≤ ∑ d ∈ Finset.Icc 1 (Λ ^ i), b d := by
    intro i hi
    have hi1 : 1 ≤ i := by omega
    obtain ⟨T, hTdef⟩ : ∃ T : ℕ, T = (⌈2 * κ * U⌉₊ + 1) * Λ ^ (i - 1) := ⟨_, rfl⟩
    have h2T : 2 * T = Λ ^ i := by
      rw [hTdef, ← mul_assoc, ← hΛ]
      have : Λ ^ i = Λ * Λ ^ (i - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hi1]
      rw [this]
    have hTbig : T₁ ≤ T := by
      have h1 : i - 1 < 2 ^ (i - 1) := Nat.lt_two_pow_self
      have h2 : 2 ^ (i - 1) ≤ Λ ^ (i - 1) := Nat.pow_le_pow_left hΛ2 _
      have h3 : Λ ^ (i - 1) ≤ T := by
        rw [hTdef]
        exact Nat.le_mul_of_pos_left _ (by omega)
      omega
    have hTpos : 0 < T := by omega
    have h4 := hcon T hTpos
    have h5 := hLB T hTbig
    rw [h2T] at h5
    have h6 : (T : ℝ) < (k : ℝ) * ((∑ c ∈ C, (LargeBad c T (A c)).card : ℕ) : ℝ) := by
      exact_mod_cast h4
    have h7 : (T : ℝ) < (k : ℝ) * ∑ d ∈ Finset.Icc 1 (Λ ^ i), b d :=
      lt_of_lt_of_le h6 (mul_le_mul_of_nonneg_left h5 hkR.le)
    have h8 : (Λ : ℝ) ^ i = 2 * (T : ℝ) := by
      have : ((Λ ^ i : ℕ) : ℝ) = ((2 * T : ℕ) : ℝ) := by rw [h2T]
      push_cast at this
      exact this
    rw [h8, hκ, div_le_iff₀ (by positivity)]
    linarith
  -- the Dirichlet bound
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 1 / (8 * κ * Λ * (J + 1)) := ⟨_, rfl⟩
  have hεpos : 0 < ε := by rw [hε]; positivity
  have hdir : ∀ c : ℤ, ∃ η : ℝ, 0 < η ∧ (c ∈ C → ∀ x : ℝ, 1 < x → x < 1 + η → ∀ Y : ℕ,
      ∑ d ∈ Finset.Icc 1 Y, bc c d * (d : ℝ) ^ (-x) ≤ Jc c * (ε / (x - 1))) := by
    intro c
    by_cases hc : c ∈ C
    · obtain ⟨η, hη, h⟩ := bc_dirichlet c (hc0 c hc) (Cf c) (hCf c hc) (hsplit c hc) (A c) ε hεpos
      refine ⟨η, hη, fun _ x hx1 hx2 Y => ?_⟩
      have := h x hx1 hx2 Y
      simp only [hbca, hJca]
      exact this
    · exact ⟨1, one_pos, fun h => absurd h hc⟩
  choose ηc hηc hηcb using hdir
  have hCne : C.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have := hcon 1 one_pos
    rw [hemp] at this
    simp at this
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = C.inf' hCne ηc := ⟨_, rfl⟩
  have hηpos : 0 < η := by
    rw [hηdef, Finset.lt_inf'_iff]
    intro c _
    exact hηc c
  have hηle : ∀ c ∈ C, η ≤ ηc c := by
    intro c hc
    rw [hηdef]
    exact Finset.inf'_le _ hc
  obtain ⟨Mf, hMf⟩ : ∃ Mf : ℕ, Mf = max (2 * i₀ + 1) (⌈1 / η⌉₊ + 1) := ⟨_, rfl⟩
  have hMf1 : 2 * i₀ + 1 ≤ Mf := by rw [hMf]; exact le_max_left _ _
  have hMf2 : ⌈1 / η⌉₊ + 1 ≤ Mf := by rw [hMf]; exact le_max_right _ _
  have hMfpos : 0 < Mf := by omega
  have hMfR : (0 : ℝ) < Mf := by exact_mod_cast hMfpos
  have hinvMf : 1 / (Mf : ℝ) < η := by
    have h1 : 1 / η ≤ (⌈1 / η⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈1 / η⌉₊ : ℕ) : ℝ) + 1 ≤ Mf := by exact_mod_cast hMf2
    have h3 : 1 / η < Mf := by linarith
    rw [div_lt_iff₀ hMfR]
    rw [div_lt_iff₀ hηpos] at h3
    linarith
  have hlow := blocks_lower b hb0 U κ hκpos Λ hΛ2 hΛU i₀ hUb hLo Mf hMfpos Mf (by omega) le_rfl
  have hx1 : (1 : ℝ) < 1 + 1 / (Mf : ℝ) := by
    have : 0 < 1 / (Mf : ℝ) := by positivity
    linarith
  have hupp : ∑ d ∈ Finset.Icc 1 (Λ ^ Mf), b d * (d : ℝ) ^ (-(1 + 1 / (Mf : ℝ)))
      ≤ J * (ε * Mf) := by
    simp only [hba, Finset.sum_mul]
    rw [Finset.sum_comm, hJ, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro c hc
    have h1 := hηcb c hc (1 + 1 / (Mf : ℝ)) hx1 (by linarith [hηle c hc]) (Λ ^ Mf)
    have e1 : ε / (1 + 1 / (Mf : ℝ) - 1) = ε * Mf := by
      rw [show (1 + 1 / (Mf : ℝ) - 1) = 1 / (Mf : ℝ) by ring]
      field_simp
    rw [e1] at h1
    exact h1
  have hfin : J * (ε * Mf) ≤ (Mf : ℝ) / (8 * κ * Λ) := by
    rw [hε]
    have h1 : J / (J + 1) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    have e1 : J * (1 / (8 * κ * Λ * (J + 1)) * Mf) = (J / (J + 1)) * ((Mf : ℝ) / (8 * κ * Λ)) := by
      field_simp
    rw [e1]
    have h2 : 0 ≤ (Mf : ℝ) / (8 * κ * Λ) := by positivity
    nlinarith
  have hchain : ((Mf : ℝ) - i₀) / (2 * κ * Λ) ≤ (Mf : ℝ) / (8 * κ * Λ) :=
    hlow.trans (hupp.trans hfin)
  have hpos : (0 : ℝ) < 8 * κ * Λ := by positivity
  have e2 : ((Mf : ℝ) - i₀) / (2 * κ * Λ) = (4 * ((Mf : ℝ) - i₀)) / (8 * κ * Λ) := by
    field_simp
    ring
  rw [e2, div_le_div_iff_of_pos_right hpos] at hchain
  have h9 : (2 * (i₀ : ℝ) + 1) ≤ Mf := by exact_mod_cast hMf1
  linarith

end goodT
