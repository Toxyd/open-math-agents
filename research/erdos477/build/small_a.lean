section smallrange

open Finset

open Classical in
/-- Shifts `t ∈ [-T, T]` that are bad through a divisor `d ≤ D`. -/
noncomputable def SmallBad (c : ℤ) (T D : ℕ) : Finset ℤ :=
  (Finset.Icc (-(T : ℤ)) T).filter (fun t => ∃ d s : ℤ, 1 ≤ d ∧ d ≤ D ∧ d ∣ c - t ^ 3
    ∧ 4 * |c - t ^ 3| = d * (d ^ 2 + 3 * s ^ 2))

/-- `κ = (c - r^3) / d` for a pair `p = (d, r)`. -/
def kap (c : ℤ) (p : ℕ × ℕ) : ℤ := (c - (p.2 : ℤ) ^ 3) / (p.1 : ℤ)

/-- First value of `m` to consider for the pair `p`. -/
def aT (T : ℕ) (p : ℕ × ℕ) : ℤ := -((T / p.1 : ℕ) : ℤ) - 1

/-- Number of values of `m` to consider for the pair `p`. -/
def XT (T : ℕ) (p : ℕ × ℕ) : ℕ := 2 * (T / p.1) + 2

open Classical in
/-- The indices `j < X` at which `F` is nine times a square. -/
noncomputable def Bset (c : ℤ) (T : ℕ) (p : ℕ × ℕ) (e : ℤ) : Finset ℕ :=
  (range (XT T p)).filter (fun j => ∃ s : ℤ,
    Fint (p.1 : ℤ) (p.2 : ℤ) (kap c p) e (aT T p + j) = 9 * s ^ 2)

noncomputable def bT (c : ℤ) (T : ℕ) (p : ℕ × ℕ) : ℕ :=
  (Bset c T p 1).card + (Bset c T p (-1)).card

/-- The shift attached to the pair `p` and the index `j`. -/
def gT (T : ℕ) (p : ℕ × ℕ) (j : ℕ) : ℤ := (p.2 : ℤ) + (p.1 : ℤ) * (aT T p + j)

/-- Every bad shift with a divisor `d ≤ D` comes from a pair `(d, r)`, a sign and an index. -/
lemma smallBad_subset (c : ℤ) (T D : ℕ) :
    SmallBad c T D ⊆ (Spairs c D).biUnion (fun p =>
      (Bset c T p 1).image (gT T p) ∪ (Bset c T p (-1)).image (gT T p)) := by
  classical
  intro t ht
  unfold SmallBad at ht
  obtain ⟨hIcc, d, s, hd1, hdD, hdvd, heq⟩ := mem_filter.mp ht
  obtain ⟨htl, htu⟩ := mem_Icc.mp hIcc
  have hd0 : (0 : ℤ) < d := by linarith
  set dn : ℕ := d.toNat with hdn
  have hdn' : (dn : ℤ) = d := Int.toNat_of_nonneg hd0.le
  have hr0 : 0 ≤ t % d := Int.emod_nonneg t hd0.ne'
  have hr1 : t % d < d := Int.emod_lt_of_pos t hd0
  set r : ℕ := (t % d).toNat with hr
  have hr' : (r : ℤ) = t % d := Int.toNat_of_nonneg hr0
  set m : ℤ := t / d with hm
  have htrm : t = (r : ℤ) + d * m := by
    rw [hr', hm]; exact (Int.emod_add_mul_ediv t d).symm
  have hdn_pos : 0 < dn := by
    have : (0 : ℤ) < (dn : ℤ) := by rw [hdn']; exact hd0
    exact_mod_cast this
  have hdnD : dn ≤ D := by
    have : (dn : ℤ) ≤ (D : ℤ) := by rw [hdn']; exact hdD
    exact_mod_cast this
  have hrdn : r < dn := by
    have : (r : ℤ) < (dn : ℤ) := by rw [hr', hdn']; exact hr1
    exact_mod_cast this
  have hdvd2 : d ∣ (r : ℤ) ^ 3 - c := by
    have e1 : (r : ℤ) ^ 3 - c = -(c - t ^ 3) - d * (m * (t ^ 2 + t * r + (r : ℤ) ^ 2)) := by
      rw [htrm]; ring
    rw [e1]
    exact dvd_sub (dvd_neg.mpr hdvd) (dvd_mul_right _ _)
  set p : ℕ × ℕ := (dn, r) with hp
  have hpS : p ∈ Spairs c D := by
    unfold Spairs
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hdn_pos, hdnD⟩, mem_range.mpr (show r < D from lt_of_lt_of_le hrdn hdnD)⟩,
      hrdn, ?_⟩
    show ((dn : ℕ) : ℤ) ∣ ((r : ℕ) : ℤ) ^ 3 - c
    rw [hdn']; exact hdvd2
  -- the quotient `q = T / d` and the bounds on `m`
  set q : ℕ := T / dn with hq
  have hq1 : d * (q : ℤ) ≤ T := by
    have : dn * q ≤ T := Nat.mul_div_le T dn
    rw [← hdn']; exact_mod_cast this
  have hq2 : (T : ℤ) < d * ((q : ℤ) + 1) := by
    have : T < dn * (q + 1) := Nat.lt_mul_div_succ T hdn_pos
    rw [← hdn']; exact_mod_cast this
  have hm1 : d * m ≤ t := by
    have := Int.ediv_mul_le t hd0.ne'
    rw [hm]; linarith [mul_comm (t / d) d]
  have hm2 : t < d * (m + 1) := by
    have := Int.lt_ediv_add_one_mul_self t hd0
    rw [hm]; linarith [mul_comm (t / d + 1) d]
  have hmq : m ≤ q := by
    by_contra h
    rw [not_le] at h
    have h1 : (q : ℤ) + 1 ≤ m := h
    have := mul_le_mul_of_nonneg_left h1 hd0.le
    linarith
  have hmq' : -(q : ℤ) - 1 ≤ m := by
    by_contra h
    rw [not_le] at h
    have h1 : m + 1 ≤ -(q : ℤ) - 1 := by linarith
    have := mul_le_mul_of_nonneg_left h1 hd0.le
    nlinarith
  have haT : aT T p = -(q : ℤ) - 1 := rfl
  have hXT : XT T p = 2 * q + 2 := rfl
  set j : ℕ := (m - aT T p).toNat with hj
  have hj' : (j : ℤ) = m - aT T p := Int.toNat_of_nonneg (by rw [haT]; linarith)
  have hjX : j < XT T p := by
    have : (j : ℤ) < ((XT T p : ℕ) : ℤ) := by
      rw [hj', haT, hXT]; push_cast; linarith
    exact_mod_cast this
  have hgt : gT T p j = t := by
    unfold gT
    rw [hj']
    show ((r : ℕ) : ℤ) + ((dn : ℕ) : ℤ) * (aT T p + (m - aT T p)) = t
    rw [hdn', htrm]; ring
  -- the value of `F`
  have hκ : kap c p * d = c - (r : ℤ) ^ 3 := by
    unfold kap
    show (c - ((r : ℕ) : ℤ) ^ 3) / ((dn : ℕ) : ℤ) * d = c - (r : ℤ) ^ 3
    rw [hdn']
    exact Int.ediv_mul_cancel (by
      have := dvd_neg.mpr hdvd2
      rwa [neg_sub] at this)
  have hF : ∀ e : ℤ, 4 * (e * (c - t ^ 3)) = d * (d ^ 2 + 3 * s ^ 2) →
      Fint (p.1 : ℤ) (p.2 : ℤ) (kap c p) e (aT T p + j) = 9 * s ^ 2 := by
    intro e he
    have hmm : aT T p + (j : ℤ) = m := by rw [hj']; ring
    rw [hmm]
    show Fint ((dn : ℕ) : ℤ) ((r : ℕ) : ℤ) (kap c p) e m = 9 * s ^ 2
    rw [hdn']
    unfold Fint
    set u : ℤ := kap c p - 3 * (r : ℤ) ^ 2 * m - 3 * (r : ℤ) * d * m ^ 2 - d ^ 2 * m ^ 3 with hu
    have hdu : d * u = c - t ^ 3 := by
      rw [hu, htrm]
      linear_combination hκ
    have h1 : d * (4 * e * u) = d * (d ^ 2 + 3 * s ^ 2) := by
      rw [← he, ← hdu]; ring
    have h2 := mul_left_cancel₀ hd0.ne' h1
    linear_combination 3 * h2
  refine mem_biUnion.mpr ⟨p, hpS, ?_⟩
  by_cases hpos : 0 < c - t ^ 3
  · refine mem_union_left _ (mem_image.mpr ⟨j, ?_, hgt⟩)
    unfold Bset
    refine mem_filter.mpr ⟨mem_range.mpr hjX, s, hF 1 ?_⟩
    rw [one_mul, ← heq, abs_of_pos hpos]
  · refine mem_union_right _ (mem_image.mpr ⟨j, ?_, hgt⟩)
    unfold Bset
    refine mem_filter.mpr ⟨mem_range.mpr hjX, s, hF (-1) ?_⟩
    rw [not_lt] at hpos
    rw [← heq, abs_of_nonpos hpos]; ring

lemma smallBad_card_le (c : ℤ) (T D : ℕ) :
    (SmallBad c T D).card ≤ ∑ p ∈ Spairs c D, bT c T p := by
  classical
  refine (card_le_card (smallBad_subset c T D)).trans ?_
  refine card_biUnion_le.trans (sum_le_sum (fun p _ => ?_))
  refine (card_union_le _ _).trans ?_
  unfold bT
  exact Nat.add_le_add card_image_le card_image_le

end smallrange
