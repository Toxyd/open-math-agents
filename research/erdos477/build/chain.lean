section chain

-- Greedy criterion: adapted from Lemma 1.7 of the pipeline-math note (tiling-complement.pdf)
-- and its Lean formalization by Codex in plby/lean-proofs (Erdos477/Tiling.lean).

def IsPacking (A B : Set ℤ) : Prop :=
  ∀ a ∈ A, ∀ a' ∈ A, ∀ b ∈ B, ∀ b' ∈ B, a + b = a' + b' → a = a'

def Covers (A B : Set ℤ) (n : ℤ) : Prop :=
  ∃ a ∈ A, ∃ b ∈ B, a + b = n

def Cubes : Set ℤ := Set.range (fun k : ℤ => k ^ 3)

/-- The avoidance hypothesis for cubes: the open core. -/
def AvoidFinite : Prop :=
  ∀ C : Finset ℤ, (∀ c ∈ C, ¬ ∃ m : ℤ, m ^ 3 = c) →
    ∃ t : ℤ, ∀ c ∈ C, ¬ ∃ u v : ℤ, c - t ^ 3 = u ^ 3 - v ^ 3

lemma extend_packing (hB : AvoidFinite) (A : Finset ℤ) (hA : IsPacking (A : Set ℤ) Cubes)
    (n : ℤ) :
    ∃ A' : Finset ℤ, A ⊆ A' ∧ IsPacking (A' : Set ℤ) Cubes ∧ Covers (A' : Set ℤ) Cubes n := by
  classical
  by_cases hc : Covers (A : Set ℤ) Cubes n
  · exact ⟨A, Finset.Subset.refl A, hA, hc⟩
  let C := A.image (fun a => n - a)
  have hC : ∀ c ∈ C, ¬ ∃ m : ℤ, m ^ 3 = c := by
    rintro c hcC ⟨m, hm⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hcC
    exact hc ⟨a, ha, n - a, ⟨m, hm⟩, by omega⟩
  obtain ⟨t, havoid⟩ := hB C hC
  have hnew : ∀ a ∈ A, ¬ ∃ u v : ℤ, n - a - t ^ 3 = u ^ 3 - v ^ 3 := fun a ha =>
    havoid (n - a) (Finset.mem_image.mpr ⟨a, ha, rfl⟩)
  refine ⟨insert (n - t ^ 3) A, Finset.subset_insert _ _, ?_, ?_⟩
  · rintro a ha a' ha' _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ heq
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha ha'
    rcases ha with rfl | ha <;> rcases ha' with rfl | ha'
    · rfl
    · exact False.elim (hnew a' ha' ⟨v, u, by linarith⟩)
    · exact False.elim (hnew a ha ⟨u, v, by linarith⟩)
    · exact hA a ha a' ha' _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ heq
  · exact ⟨n - t ^ 3, by simp, t ^ 3, ⟨t, rfl⟩, by ring⟩

lemma exists_tiling (hB : AvoidFinite) :
    ∃ A : Set ℤ, IsPacking A Cubes ∧ ∀ n, Covers A Cubes n := by
  classical
  let State := {A : Finset ℤ // IsPacking (A : Set ℤ) Cubes}
  have step : ∀ A : State, ∀ n : ℤ,
      ∃ A' : State, A.val ⊆ A'.val ∧ Covers (A'.val : Set ℤ) Cubes n := by
    intro A n
    obtain ⟨A', hsub, hpack, hcover⟩ := extend_packing hB A.val A.property n
    exact ⟨⟨A', hpack⟩, hsub, hcover⟩
  choose next hnext using step
  let initial : State := ⟨∅, by simp [IsPacking]⟩
  let s : ℕ → State := fun k =>
    Nat.rec initial (fun k A => next A (Equiv.intEquivNat.symm k)) k
  have hs (k : ℕ) : (s k).val ⊆ (s (k + 1)).val ∧
      Covers ((s (k + 1)).val : Set ℤ) Cubes (Equiv.intEquivNat.symm k) :=
    hnext (s k) (Equiv.intEquivNat.symm k)
  have hmono : Monotone (fun k => (s k).val) :=
    monotone_nat_of_le_succ (fun k => (hs k).1)
  refine ⟨{a | ∃ k, a ∈ (s k).val}, ?_, ?_⟩
  · rintro a ⟨i, hi⟩ a' ⟨j, hj⟩ b hb b' hb' heq
    exact (s (max i j)).property a (hmono (le_max_left i j) hi)
      a' (hmono (le_max_right i j) hj) b hb b' hb' heq
  · intro n
    obtain ⟨k, rfl⟩ := Equiv.intEquivNat.symm.surjective n
    obtain ⟨a, ha, b, hb, hab⟩ := (hs k).2
    exact ⟨a, ⟨k + 1, ha⟩, b, hb, hab⟩

/-- If simultaneous avoidance holds for cubes, the statement of the X^3 variant is false. -/
theorem disproof_of_avoid (hB : AvoidFinite) :
    ¬ (type_of% @Erdos477.erdos_477.variants.X_pow_three) := by
  intro h
  obtain ⟨A, hpack, hcov⟩ := exists_tiling hB
  obtain ⟨z, hz⟩ := h A
  apply hz
  obtain ⟨a, ha, b, hb, hab⟩ := hcov z
  have hrange : Set.range (fun x : ℤ => Polynomial.eval x (Polynomial.X ^ 3 : Polynomial ℤ)) = Cubes := by
    ext y; simp [Cubes]
  refine ⟨(a, b), ⟨⟨ha, by rw [hrange]; exact hb⟩, hab.symm⟩, ?_⟩
  rintro ⟨a', b'⟩ ⟨⟨ha', hb'⟩, heq⟩
  rw [hrange] at hb'
  simp only at ha' hb' heq
  have haa : a' = a := hpack a' ha' a ha b' hb' b hb (by linarith)
  ext
  · exact haa
  · simp only; linarith


/-- The whole problem is reduced to the large divisors. -/
theorem disproof_of_largeRange (h : ∀ c : ℤ, (¬ ∃ m : ℤ, m ^ 3 = c) → LargeRange c) :
    ¬ (type_of% @Erdos477.erdos_477.variants.X_pow_three) :=
  disproof_of_avoid (fun C hC => avoid_of_density (densityZero_of_largeRange h) C hC)

#print axioms disproof_of_largeRange

end chain
