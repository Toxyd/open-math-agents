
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
