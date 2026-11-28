
open Classical in
/-- Copy of the definition in the chain file. -/
noncomputable def LargeBad (c : ℤ) (T A : ℕ) : Finset ℤ :=
  (Finset.Icc (-(T : ℤ)) T).filter (fun t => ∃ d s : ℤ, ((T / A : ℕ) : ℤ) < d ∧ d ∣ c - t ^ 3
    ∧ 4 * |c - t ^ 3| = d * (d ^ 2 + 3 * s ^ 2))
