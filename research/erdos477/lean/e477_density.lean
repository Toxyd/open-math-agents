import Mathlib

namespace OMA477

open Classical in
/-- The set of bad shifts for `c` in `[-T, T]`. -/
noncomputable def badSet (c : ℤ) (T : ℕ) : Finset ℤ :=
  (Finset.Icc (-(T : ℤ)) T).filter (fun t => ∃ u v : ℤ, c - t ^ 3 = u ^ 3 - v ^ 3)

/-- Density form of Theorem A of PROOF.md: for every non-cube `c` and every `k`,
`k * #(bad shifts in [-T, T]) ≤ T` for all large `T`. -/
def DensityZero : Prop :=
  ∀ c : ℤ, (¬ ∃ m : ℤ, m ^ 3 = c) → ∀ k : ℕ, ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
    k * (badSet c T).card ≤ T

/-- Corollary B of PROOF.md: density zero of the bad sets gives simultaneous avoidance. -/
theorem avoid_of_density (h : DensityZero) (C : Finset ℤ)
    (hC : ∀ c ∈ C, ¬ ∃ m : ℤ, m ^ 3 = c) :
    ∃ t : ℤ, ∀ c ∈ C, ¬ ∃ u v : ℤ, c - t ^ 3 = u ^ 3 - v ^ 3 := by
  classical
  by_cases hne : C.card = 0
  · refine ⟨0, fun c hc => ?_⟩
    rw [Finset.card_eq_zero] at hne
    simp [hne] at hc
  have hk : 0 < C.card := Nat.pos_of_ne_zero hne
  have hex : ∀ c : ℤ, ∃ T₀ : ℕ, c ∈ C → ∀ T : ℕ, T₀ ≤ T → C.card * (badSet c T).card ≤ T := by
    intro c
    by_cases hc : c ∈ C
    · obtain ⟨T₀, hT₀⟩ := h c (hC c hc) C.card
      exact ⟨T₀, fun _ => hT₀⟩
    · exact ⟨0, fun h' => absurd h' hc⟩
  choose T₀ hT₀ using hex
  set T := C.sup T₀ with hT
  by_contra hcon
  push_neg at hcon
  have hsub : Finset.Icc (-(T : ℤ)) T ⊆ C.biUnion (fun c => badSet c T) := by
    intro t ht
    obtain ⟨c, hc, hbad⟩ := hcon t
    exact Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_filter.mpr ⟨ht, hbad⟩⟩
  have hcard : (Finset.Icc (-(T : ℤ)) T).card = 2 * T + 1 := by
    rw [Int.card_Icc]
    have : (T : ℤ) + 1 - -(T : ℤ) = ((2 * T + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [this, Int.toNat_natCast]
  have h1 : 2 * T + 1 ≤ ∑ c ∈ C, (badSet c T).card := by
    rw [← hcard]
    exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have h2 : C.card * ∑ c ∈ C, (badSet c T).card ≤ C.card * T := by
    rw [Finset.mul_sum]
    calc ∑ c ∈ C, C.card * (badSet c T).card ≤ ∑ _c ∈ C, T :=
          Finset.sum_le_sum (fun c hc => hT₀ c hc T (Finset.le_sup hc))
      _ = C.card * T := by rw [Finset.sum_const, smul_eq_mul]
  have h3 : ∑ c ∈ C, (badSet c T).card ≤ T := Nat.le_of_mul_le_mul_left h2 hk
  omega

#print axioms avoid_of_density

end OMA477
