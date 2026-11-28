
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
