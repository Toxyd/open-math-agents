import Mathlib

namespace OMA477

open Finset
open ArithmeticFunction (vonMangoldt)



lemma sum_range_mul_eq (f : ℕ → ℤ) (l n : ℕ) :
    ∑ j ∈ range (l * n), f j = ∑ k ∈ range n, ∑ i ∈ range l, f (l * k + i) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]

lemma periodic_mul (g : ℤ → ℤ) (l : ℕ) (hper : ∀ m, g (m + l) = g m) (m : ℤ) (t : ℕ) :
    g (m + l * t) = g m := by
  induction t with
  | zero => simp
  | succ t ih =>
    have : m + (l : ℤ) * ((t + 1 : ℕ) : ℤ) = (m + l * t) + l := by push_cast; ring
    rw [this, hper, ih]

/-- A bounded function whose sums over `q` consecutive integers vanish has all its
interval sums bounded by `q`. -/
lemma abs_sum_le_of_complete_zero (f : ℤ → ℤ) (q : ℕ) (hq0 : 0 < q) (hbd : ∀ m, |f m| ≤ 1)
    (hzero : ∀ a : ℤ, ∑ j ∈ range q, f (a + j) = 0) :
    ∀ (X : ℕ) (a : ℤ), |∑ j ∈ range X, f (a + j)| ≤ q := by
  intro X
  induction X using Nat.strong_induction_on with
  | _ X ih =>
    intro a
    by_cases hX : X ≤ q
    · calc |∑ j ∈ range X, f (a + j)| ≤ ∑ j ∈ range X, |f (a + j)| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ range X, (1 : ℤ) := sum_le_sum (fun j _ => hbd _)
        _ = X := by simp
        _ ≤ q := by exact_mod_cast hX
    · rw [not_le] at hX
      have hq : X = q + (X - q) := by omega
      rw [hq, sum_range_add, hzero a, zero_add]
      have h2 : ∑ x ∈ range (X - q), f (a + ((q + x : ℕ) : ℤ))
          = ∑ x ∈ range (X - q), f ((a + q) + x) := by
        refine sum_congr rfl (fun x _ => ?_)
        congr 1; push_cast; ring
      rw [h2]
      exact ih (X - q) (by omega) (a + q)

lemma sum_range_zmod (n : ℕ) [NeZero n] (φ : ZMod n → ℤ) :
    ∑ k ∈ range n, φ (k : ZMod n) = ∑ x : ZMod n, φ x := by
  refine sum_nbij' (fun k => (k : ZMod n)) (fun x => x.val) ?_ ?_ ?_ ?_ ?_
  · intro a _; exact mem_univ _
  · intro x _; exact mem_range.mpr (ZMod.val_lt x)
  · intro a ha; exact ZMod.val_cast_of_lt (mem_range.mp ha)
  · intro x _; exact ZMod.natCast_zmod_val x
  · intro a _; rfl

/-- For `l` coprime to the period `n`, the points `b + l k`, `k < n`, form a complete system. -/
lemma sum_coprime_mul (h : ℤ → ℤ) (n l : ℕ) (hn : 0 < n) (hcop : Nat.Coprime l n)
    (hper : ∀ m, h (m + n) = h m) (b : ℤ) :
    ∑ k ∈ range n, h (b + l * k) = ∑ i ∈ range n, h (b + i) := by
  have : NeZero n := ⟨hn.ne'⟩
  let H : ZMod n → ℤ := fun x => h (b + x.val)
  have key : ∀ j : ℕ, h (b + j) = H (j : ZMod n) := by
    intro j
    simp only [H, ZMod.val_natCast]
    have hj : (j : ℤ) = ((j % n : ℕ) : ℤ) + n * ((j / n : ℕ) : ℤ) := by
      exact_mod_cast (Nat.mod_add_div j n).symm
    rw [hj, ← add_assoc, periodic_mul h n hper]
  have h1 : ∑ k ∈ range n, h (b + l * k) = ∑ k ∈ range n, H ((l : ZMod n) * (k : ZMod n)) := by
    refine sum_congr rfl (fun k _ => ?_)
    have := key (l * k)
    push_cast at this
    exact this
  have h2 : ∑ i ∈ range n, h (b + i) = ∑ i ∈ range n, H (i : ZMod n) :=
    sum_congr rfl (fun i _ => key i)
  rw [h1, h2, sum_range_zmod n (fun x => H ((l : ZMod n) * x)), sum_range_zmod n H]
  let u : (ZMod n)ˣ := ZMod.unitOfCoprime l hcop
  have hu : ((u : (ZMod n)ˣ) : ZMod n) = (l : ZMod n) := ZMod.coe_unitOfCoprime l hcop
  rw [← hu]
  exact Equiv.sum_comp (Units.mulLeft u) H

/-- Complete sums of a product of two periodic functions with coprime periods vanish as soon
as one of the two has vanishing complete sums. -/
lemma offdiag_complete_zero (g h : ℤ → ℤ) (l n : ℕ) (hn : 0 < n) (hcop : l.Coprime n)
    (hperg : ∀ m, g (m + l) = g m) (hperh : ∀ m, h (m + n) = h m)
    (hzero : ∀ a : ℤ, ∑ i ∈ range n, h (a + i) = 0) (a : ℤ) :
    ∑ j ∈ range (l * n), g (a + j) * h (a + j) = 0 := by
  rw [sum_range_mul_eq (fun j => g (a + j) * h (a + j)) l n, sum_comm]
  refine sum_eq_zero (fun i _ => ?_)
  have h1 : ∀ k ∈ range n, g (a + ((l * k + i : ℕ) : ℤ)) * h (a + ((l * k + i : ℕ) : ℤ))
      = g (a + i) * h ((a + i) + l * k) := by
    intro k _
    have e : a + ((l * k + i : ℕ) : ℤ) = (a + i) + l * k := by push_cast; ring
    rw [e, periodic_mul g l hperg]
  rw [sum_congr rfl h1, ← mul_sum, sum_coprime_mul h n l hn hcop hperh, hzero, mul_zero]

/-- If each block of `l` consecutive integers contains at most one zero of `f`, then an
interval of length `X` contains at most `X / l + 1` zeros. -/
lemma card_zero_le (f : ℤ → ℤ) (l : ℕ)
    (hroot : ∀ a : ℤ, ∑ i ∈ range l, (if f (a + i) = 0 then 1 else 0) ≤ 1) :
    ∀ (X : ℕ) (a : ℤ), l * ∑ j ∈ range X, (if f (a + j) = 0 then 1 else 0) ≤ X + l := by
  intro X
  induction X using Nat.strong_induction_on with
  | _ X ih =>
    intro a
    by_cases hX : X ≤ l
    · have : ∑ j ∈ range X, (if f (a + j) = 0 then 1 else 0)
          ≤ ∑ j ∈ range l, (if f (a + j) = 0 then 1 else 0) :=
        sum_le_sum_of_subset (range_mono hX)
      calc l * ∑ j ∈ range X, (if f (a + j) = 0 then 1 else 0) ≤ l * 1 :=
            Nat.mul_le_mul_left l (this.trans (hroot a))
        _ ≤ X + l := by omega
    · rw [not_le] at hX
      by_cases hl : l = 0
      · subst hl; simp
      have hq : X = l + (X - l) := by omega
      rw [hq, sum_range_add, Nat.mul_add]
      have h2 : ∑ x ∈ range (X - l), (if f (a + ((l + x : ℕ) : ℤ)) = 0 then 1 else 0)
          = ∑ x ∈ range (X - l), (if f ((a + l) + x) = 0 then 1 else 0) := by
        refine sum_congr rfl (fun x _ => ?_)
        have e : a + ((l + x : ℕ) : ℤ) = (a + l) + x := by push_cast; ring
        rw [e]
      rw [h2]
      have h3 := ih (X - l) (by omega) (a + l)
      have h4 := Nat.mul_le_mul_left l (hroot a)
      omega

/-- Abstract square sieve. `g l` is `l`-periodic, bounded by 1, has vanishing complete sums
and at most one zero per period; the periods are pairwise coprime. If on `B ⊆ [0, X)` the sum
of the `g l` equals `#P` minus the number of vanishing terms, then `B` is small. -/
theorem abstract_sieve (P : Finset ℕ) (g : ℕ → ℤ → ℤ) (lmin lmax : ℕ)
    (hmin : ∀ l ∈ P, lmin ≤ l) (hmax : ∀ l ∈ P, l ≤ lmax)
    (hpos : ∀ l ∈ P, 0 < l)
    (hcop : ∀ l ∈ P, ∀ l' ∈ P, l ≠ l' → Nat.Coprime l l')
    (hper : ∀ l ∈ P, ∀ m, g l (m + l) = g l m)
    (hbd : ∀ l ∈ P, ∀ m, |g l m| ≤ 1)
    (hzero : ∀ l ∈ P, ∀ a : ℤ, ∑ i ∈ range l, g l (a + i) = 0)
    (hroot : ∀ l ∈ P, ∀ a : ℤ, ∑ i ∈ range l, (if g l (a + i) = 0 then 1 else 0) ≤ 1)
    (a : ℤ) (X : ℕ) (B : Finset ℕ) (hB : B ⊆ range X)
    (hgood : ∀ j ∈ B, ∑ l ∈ P, g l (a + j)
      = (P.card : ℤ) - ((∑ l ∈ P, (if g l (a + j) = 0 then 1 else 0) : ℕ) : ℤ)) :
    lmin * P.card * B.card ≤ 2 * P.card * (X + lmax) + 4 * lmin * (X + P.card * lmax ^ 2) := by
  classical
  set Z : ℕ → ℕ := fun j => ∑ l ∈ P, (if g l (a + j) = 0 then 1 else 0) with hZ
  set N : ℕ → ℤ := fun j => ∑ l ∈ P, g l (a + j) with hN
  set B₁ := B.filter (fun j => P.card ≤ 2 * Z j) with hB₁
  set B₂ := B.filter (fun j => ¬ P.card ≤ 2 * Z j) with hB₂
  have hcard : B₁.card + B₂.card = B.card := card_filter_add_card_filter_not _
  -- Step 1
  have step1 : lmin * (P.card * B₁.card) ≤ 2 * (P.card * (X + lmax)) := by
    have h1 : P.card * B₁.card ≤ ∑ j ∈ range X, 2 * Z j := by
      calc P.card * B₁.card = ∑ _j ∈ B₁, P.card := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ j ∈ B₁, 2 * Z j := sum_le_sum (fun j hj => (mem_filter.mp hj).2)
        _ ≤ ∑ j ∈ range X, 2 * Z j :=
          sum_le_sum_of_subset ((filter_subset _ _).trans hB)
    have h2 : ∑ j ∈ range X, 2 * Z j
        = 2 * ∑ l ∈ P, ∑ j ∈ range X, (if g l (a + j) = 0 then 1 else 0) := by
      rw [← mul_sum, sum_comm]
    have h3 : lmin * ∑ l ∈ P, ∑ j ∈ range X, (if g l (a + j) = 0 then 1 else 0)
        ≤ P.card * (X + lmax) := by
      rw [mul_sum]
      calc ∑ l ∈ P, lmin * ∑ j ∈ range X, (if g l (a + j) = 0 then 1 else 0)
          ≤ ∑ _l ∈ P, (X + lmax) := by
            refine sum_le_sum (fun l hl => ?_)
            calc lmin * ∑ j ∈ range X, (if g l (a + j) = 0 then 1 else 0)
                ≤ l * ∑ j ∈ range X, (if g l (a + j) = 0 then 1 else 0) :=
                  Nat.mul_le_mul_right _ (hmin l hl)
              _ ≤ X + l := card_zero_le (g l) l (hroot l hl) X a
              _ ≤ X + lmax := Nat.add_le_add_left (hmax l hl) X
        _ = P.card * (X + lmax) := by rw [sum_const, smul_eq_mul]
    calc lmin * (P.card * B₁.card) ≤ lmin * ∑ j ∈ range X, 2 * Z j := Nat.mul_le_mul_left _ h1
      _ = 2 * (lmin * ∑ l ∈ P, ∑ j ∈ range X, (if g l (a + j) = 0 then 1 else 0)) := by
          rw [h2]; ring
      _ ≤ 2 * (P.card * (X + lmax)) := Nat.mul_le_mul_left _ h3
  -- Step 2
  have hsq : ∀ l ∈ P, ∀ m, g l m * g l m ≤ 1 := by
    intro l hl m
    have := hbd l hl m
    have h1 := abs_le.mp this
    nlinarith [h1.1, h1.2]
  have hpair : ∀ l ∈ P, ∀ l' ∈ P, ∑ j ∈ range X, g l (a + j) * g l' (a + j)
      ≤ (if l = l' then (X : ℤ) else 0) + (lmax : ℤ) ^ 2 := by
    intro l hl l' hl'
    by_cases hll : l = l'
    · subst hll
      rw [if_pos rfl]
      calc ∑ j ∈ range X, g l (a + j) * g l (a + j) ≤ ∑ _j ∈ range X, (1 : ℤ) :=
            sum_le_sum (fun j _ => hsq l hl _)
        _ = X := by simp
        _ ≤ (X : ℤ) + (lmax : ℤ) ^ 2 := by nlinarith [sq_nonneg (lmax : ℤ)]
    · rw [if_neg hll, zero_add]
      have hq0 : 0 < l * l' := Nat.mul_pos (hpos l hl) (hpos l' hl')
      have hb : ∀ m, |g l m * g l' m| ≤ 1 := by
        intro m
        rw [abs_mul]
        have h1 := hbd l hl m
        have h2 := hbd l' hl' m
        nlinarith [abs_nonneg (g l m), abs_nonneg (g l' m)]
      have hz : ∀ b : ℤ, ∑ j ∈ range (l * l'), g l (b + j) * g l' (b + j) = 0 := fun b =>
        offdiag_complete_zero (g l) (g l') l l' (hpos l' hl') (hcop l hl l' hl' hll)
          (hper l hl) (hper l' hl') (hzero l' hl') b
      have h3 := abs_sum_le_of_complete_zero (fun m => g l m * g l' m) (l * l') hq0 hb hz X a
      have h4 : ((l * l' : ℕ) : ℤ) ≤ (lmax : ℤ) ^ 2 := by
        have : l * l' ≤ lmax ^ 2 := by
          rw [pow_two]; exact Nat.mul_le_mul (hmax l hl) (hmax l' hl')
        exact_mod_cast this
      exact (le_abs_self _).trans (h3.trans h4)
  have hN2 : ∑ j ∈ range X, N j ^ 2 ≤ (P.card : ℤ) * X + (P.card : ℤ) ^ 2 * (lmax : ℤ) ^ 2 := by
    have e : ∑ j ∈ range X, N j ^ 2
        = ∑ l ∈ P, ∑ l' ∈ P, ∑ j ∈ range X, g l (a + j) * g l' (a + j) := by
      simp only [hN, pow_two, sum_mul_sum]
      rw [sum_comm]
      refine sum_congr rfl (fun l _ => ?_)
      rw [sum_comm]
    rw [e]
    calc ∑ l ∈ P, ∑ l' ∈ P, ∑ j ∈ range X, g l (a + j) * g l' (a + j)
        ≤ ∑ l ∈ P, ∑ l' ∈ P, ((if l = l' then (X : ℤ) else 0) + (lmax : ℤ) ^ 2) :=
          sum_le_sum (fun l hl => sum_le_sum (fun l' hl' => hpair l hl l' hl'))
      _ = ∑ l ∈ P, ((X : ℤ) + P.card * (lmax : ℤ) ^ 2) := by
          refine sum_congr rfl (fun l hl => ?_)
          rw [sum_add_distrib, sum_ite_eq, if_pos hl, sum_const, nsmul_eq_mul]
      _ = (P.card : ℤ) * X + (P.card : ℤ) ^ 2 * (lmax : ℤ) ^ 2 := by
          rw [sum_const, nsmul_eq_mul]; ring
  have step2z : (P.card : ℤ) ^ 2 * B₂.card
      ≤ 4 * ((P.card : ℤ) * X + (P.card : ℤ) ^ 2 * (lmax : ℤ) ^ 2) := by
    have h1 : ∀ j ∈ B₂, (P.card : ℤ) ^ 2 ≤ 4 * N j ^ 2 := by
      intro j hj
      obtain ⟨hjB, hjlt⟩ := mem_filter.mp hj
      have hg := hgood j hjB
      have hlt : (2 * Z j : ℤ) < P.card := by
        rw [not_le] at hjlt; exact_mod_cast hjlt
      have hNj : N j = (P.card : ℤ) - (Z j : ℤ) := hg
      have hZ0 : (0 : ℤ) ≤ Z j := Int.natCast_nonneg _
      nlinarith
    calc (P.card : ℤ) ^ 2 * B₂.card = ∑ _j ∈ B₂, (P.card : ℤ) ^ 2 := by
          rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ j ∈ B₂, 4 * N j ^ 2 := sum_le_sum h1
      _ ≤ ∑ j ∈ range X, 4 * N j ^ 2 :=
          sum_le_sum_of_subset_of_nonneg ((filter_subset _ _).trans hB)
            (fun j _ _ => by positivity)
      _ = 4 * ∑ j ∈ range X, N j ^ 2 := by rw [mul_sum]
      _ ≤ 4 * ((P.card : ℤ) * X + (P.card : ℤ) ^ 2 * (lmax : ℤ) ^ 2) :=
          mul_le_mul_of_nonneg_left hN2 (by norm_num)
  have step2 : P.card * B₂.card ≤ 4 * (X + P.card * lmax ^ 2) := by
    by_cases hP : P.card = 0
    · simp [hP]
    have hPpos : (0 : ℤ) < P.card := by exact_mod_cast Nat.pos_of_ne_zero hP
    have : (P.card : ℤ) * ((P.card : ℤ) * B₂.card)
        ≤ (P.card : ℤ) * (4 * ((X : ℤ) + (P.card : ℤ) * (lmax : ℤ) ^ 2)) := by
      calc (P.card : ℤ) * ((P.card : ℤ) * B₂.card) = (P.card : ℤ) ^ 2 * B₂.card := by ring
        _ ≤ 4 * ((P.card : ℤ) * X + (P.card : ℤ) ^ 2 * (lmax : ℤ) ^ 2) := step2z
        _ = (P.card : ℤ) * (4 * ((X : ℤ) + (P.card : ℤ) * (lmax : ℤ) ^ 2)) := by ring
    have h5 := le_of_mul_le_mul_left this hPpos
    exact_mod_cast h5
  calc lmin * P.card * B.card = lmin * (P.card * B₁.card) + lmin * (P.card * B₂.card) := by
        rw [← hcard]; ring
    _ ≤ 2 * (P.card * (X + lmax)) + lmin * (4 * (X + P.card * lmax ^ 2)) :=
        Nat.add_le_add step1 (Nat.mul_le_mul_left _ step2)
    _ = 2 * P.card * (X + lmax) + 4 * lmin * (X + P.card * lmax ^ 2) := by ring

/-- Lemma 1 of PROOF.md: for a prime `l ≡ 2 (mod 3)`, `l ≥ 5`, the map
`a ↦ 3 (4 e (c - a^3) / b - b^2)` is a bijection of `ZMod l`. -/
lemma phi_bijective (l : ℕ) [hl : Fact l.Prime] (hl3 : l % 3 = 2) (hl5 : 5 ≤ l)
    (c e b : ZMod l) (he : e ≠ 0) (hb : b ≠ 0) :
    Function.Bijective (fun a : ZMod l => 3 * (4 * e * (c - a ^ 3) * b⁻¹ - b ^ 2)) := by
  have key : ∀ x : ZMod l, x ^ (3 * (2 * (l / 3) + 1)) = x := by
    intro x
    have h1 : 3 * (2 * (l / 3) + 1) = l + (l - 1) := by have := hl.out.two_le; omega
    have h2 : x * x ^ (l - 1) = x ^ l := by rw [← pow_succ', Nat.sub_add_cancel hl.out.one_le]
    rw [h1, pow_add, ZMod.pow_card, h2, ZMod.pow_card]
  have h2 : (2 : ZMod l) ≠ 0 := by
    intro h
    have : (l : ℕ) ∣ 2 := (ZMod.natCast_eq_zero_iff 2 l).mp (by exact_mod_cast h)
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have h3 : (3 : ZMod l) ≠ 0 := by
    intro h
    have : (l : ℕ) ∣ 3 := (ZMod.natCast_eq_zero_iff 3 l).mp (by exact_mod_cast h)
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have h4 : (4 : ZMod l) ≠ 0 := by
    have : (4 : ZMod l) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  apply Finite.injective_iff_bijective.mp
  intro a a' h
  simp only at h
  have hcube : a ^ 3 = a' ^ 3 := by
    have h5 := mul_left_cancel₀ h3 h
    have h6 : 4 * e * (c - a ^ 3) * b⁻¹ = 4 * e * (c - a' ^ 3) * b⁻¹ := by linear_combination h5
    have h7 := mul_right_cancel₀ (inv_ne_zero hb) h6
    have h8 := mul_left_cancel₀ (mul_ne_zero h4 he) h7
    linear_combination -h8
  rw [← key a, ← key a', pow_mul, pow_mul, hcube]


/-- The polynomial `F(m) = 3 (4 e (c - t^3)/d - d^2)` with `t = r + d m`, written with
`κ = (c - r^3)/d` so that it has integer coefficients. -/
def Fint (d r κ e : ℤ) (m : ℤ) : ℤ :=
  3 * (4 * e * (κ - 3 * r ^ 2 * m - 3 * r * d * m ^ 2 - d ^ 2 * m ^ 3) - d ^ 2)

lemma Fint_cast (l : ℕ) (d r κ e m : ℤ) :
    ((Fint d r κ e m : ℤ) : ZMod l) = 3 * (4 * (e : ZMod l) * ((κ : ZMod l)
      - 3 * (r : ZMod l) ^ 2 * (m : ZMod l) - 3 * (r : ZMod l) * (d : ZMod l) * (m : ZMod l) ^ 2
      - (d : ZMod l) ^ 2 * (m : ZMod l) ^ 3) - (d : ZMod l) ^ 2) := by
  simp only [Fint]; push_cast; ring

/-- Reduction of `F` modulo a prime `l ≡ 2 (mod 3)` not dividing `6c` is a bijection of `ZMod l`,
whether or not `l` divides `d`. -/
lemma Fbar_bijective (l : ℕ) [hl : Fact l.Prime] (hl3 : l % 3 = 2) (hl5 : 5 ≤ l)
    (c d r κ e : ZMod l) (hc : c = r ^ 3 + d * κ) (hc0 : c ≠ 0) (he : e ^ 2 = 1) :
    Function.Bijective (fun x : ZMod l =>
      3 * (4 * e * (κ - 3 * r ^ 2 * x - 3 * r * d * x ^ 2 - d ^ 2 * x ^ 3) - d ^ 2)) := by
  have he0 : e ≠ 0 := by
    rintro rfl
    simp at he
  have h2 : (2 : ZMod l) ≠ 0 := by
    intro h
    have : (l : ℕ) ∣ 2 := (ZMod.natCast_eq_zero_iff 2 l).mp (by exact_mod_cast h)
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have h3 : (3 : ZMod l) ≠ 0 := by
    intro h
    have : (l : ℕ) ∣ 3 := (ZMod.natCast_eq_zero_iff 3 l).mp (by exact_mod_cast h)
    have := Nat.le_of_dvd (by norm_num) this
    omega
  by_cases hd : d = 0
  · subst hd
    have hr : r ≠ 0 := by
      rintro rfl
      apply hc0
      rw [hc]; ring
    apply Finite.injective_iff_bijective.mp
    intro x y h
    simp only at h
    have key : (2 * 2 * 3 * 3 * e * r ^ 2) * (x - y) = 0 := by linear_combination (-1 : ZMod l) * h
    rcases mul_eq_zero.mp key with h' | h'
    · exact absurd h' (by
        have := pow_ne_zero 2 hr
        simp only [mul_eq_zero, not_or]
        exact ⟨⟨⟨⟨⟨h2, h2⟩, h3⟩, h3⟩, he0⟩, this⟩)
    · exact sub_eq_zero.mp h'
  · have hφ := phi_bijective l hl3 hl5 c e d he0 hd
    have haff : Function.Bijective (fun x : ZMod l => r + d * x) := by
      apply Finite.injective_iff_bijective.mp
      intro x y h
      simp only at h
      exact mul_left_cancel₀ hd (add_left_cancel h)
    have hcomp : (fun x : ZMod l =>
        3 * (4 * e * (κ - 3 * r ^ 2 * x - 3 * r * d * x ^ 2 - d ^ 2 * x ^ 3) - d ^ 2))
        = (fun a : ZMod l => 3 * (4 * e * (c - a ^ 3) * d⁻¹ - d ^ 2)) ∘ (fun x => r + d * x) := by
      funext x
      simp only [Function.comp]
      have e1 : c - (r + d * x) ^ 3 = d * (κ - 3 * r ^ 2 * x - 3 * r * d * x ^ 2 - d ^ 2 * x ^ 3) := by
        rw [hc]; ring
      rw [e1, show 4 * e * (d * (κ - 3 * r ^ 2 * x - 3 * r * d * x ^ 2 - d ^ 2 * x ^ 3)) * d⁻¹
        = 4 * e * (κ - 3 * r ^ 2 * x - 3 * r * d * x ^ 2 - d ^ 2 * x ^ 3) * (d * d⁻¹) by ring,
        mul_inv_cancel₀ hd, mul_one]
    rw [hcomp]
    exact hφ.comp haff


/-- The sieve weight: Legendre symbol of `F(m)` modulo `l` (zero when `l` is not prime). -/
noncomputable def gsym (d r κ e : ℤ) (l : ℕ) (m : ℤ) : ℤ :=
  if h : l.Prime then @legendreSym l ⟨h⟩ (Fint d r κ e m) else 0

/-- `F` reduced modulo `l`. -/
def Fbar (l : ℕ) (d r κ e : ℤ) (x : ZMod l) : ZMod l :=
  3 * (4 * (e : ZMod l) * ((κ : ZMod l) - 3 * (r : ZMod l) ^ 2 * x
    - 3 * (r : ZMod l) * (d : ZMod l) * x ^ 2 - (d : ZMod l) ^ 2 * x ^ 3) - (d : ZMod l) ^ 2)

lemma gsym_eq (l : ℕ) [hl : Fact l.Prime] (d r κ e m : ℤ) :
    gsym d r κ e l m = quadraticChar (ZMod l) (Fbar l d r κ e (m : ZMod l)) := by
  unfold gsym
  rw [dif_pos hl.out]
  unfold legendreSym Fbar
  rw [Fint_cast]

lemma quadraticChar_abs_le (l : ℕ) [Fact l.Prime] (y : ZMod l) :
    |(quadraticChar (ZMod l) y : ℤ)| ≤ 1 := by
  by_cases hy : y = 0
  · subst hy; simp
  · rcases quadraticChar_dichotomy hy with h | h <;> rw [h] <;> simp

section props

variable (l : ℕ) [hl : Fact l.Prime] (c d r κ e : ℤ)

include hl in
lemma gsym_per (m : ℤ) : gsym d r κ e l (m + l) = gsym d r κ e l m := by
  rw [gsym_eq, gsym_eq]
  congr 2
  push_cast
  simp

include hl in
lemma gsym_bd (m : ℤ) : |gsym d r κ e l m| ≤ 1 := by
  rw [gsym_eq]; exact quadraticChar_abs_le l _

include hl in
lemma gsym_zero (hl3 : l % 3 = 2) (hl5 : 5 ≤ l) (hκ : c - r ^ 3 = d * κ) (he : e ^ 2 = 1)
    (hc : ¬ (l : ℤ) ∣ c) (a : ℤ) : ∑ i ∈ range l, gsym d r κ e l (a + i) = 0 := by
  have : NeZero l := ⟨hl.out.ne_zero⟩
  have hbij : Function.Bijective (Fbar l d r κ e) := by
    have hc' : (c : ZMod l) = (r : ZMod l) ^ 3 + (d : ZMod l) * (κ : ZMod l) := by
      have : c = r ^ 3 + d * κ := by linarith
      rw [this]; push_cast; ring
    have hc0 : (c : ZMod l) ≠ 0 := fun h => hc ((ZMod.intCast_zmod_eq_zero_iff_dvd c l).mp h)
    have he' : (e : ZMod l) ^ 2 = 1 := by
      have := congrArg (Int.cast : ℤ → ZMod l) he
      push_cast at this
      exact this
    exact Fbar_bijective l hl3 hl5 (c : ZMod l) d r κ e hc' hc0 he'
  have h1 : ∑ i ∈ range l, gsym d r κ e l (a + i)
      = ∑ i ∈ range l, (quadraticChar (ZMod l) (Fbar l d r κ e ((a : ZMod l) + (i : ZMod l))) : ℤ) := by
    refine sum_congr rfl (fun i _ => ?_)
    rw [gsym_eq]
    push_cast
    rfl
  rw [h1, sum_range_zmod l (fun x => (quadraticChar (ZMod l) (Fbar l d r κ e ((a : ZMod l) + x)) : ℤ))]
  have e1 : ∑ x : ZMod l, (quadraticChar (ZMod l) (Fbar l d r κ e ((a : ZMod l) + x)) : ℤ)
      = ∑ x : ZMod l, (quadraticChar (ZMod l) (Fbar l d r κ e x) : ℤ) :=
    Equiv.sum_comp (Equiv.addLeft (a : ZMod l))
      (fun x => (quadraticChar (ZMod l) (Fbar l d r κ e x) : ℤ))
  have e2 : ∑ x : ZMod l, (quadraticChar (ZMod l) (Fbar l d r κ e x) : ℤ)
      = ∑ y : ZMod l, (quadraticChar (ZMod l) y : ℤ) :=
    Equiv.sum_comp (Equiv.ofBijective (Fbar l d r κ e) hbij)
      (fun y => (quadraticChar (ZMod l) y : ℤ))
  rw [e1, e2]
  apply quadraticChar_sum_zero
  rw [ZMod.ringChar_zmod_n]
  omega

include hl in
lemma gsym_root (hl3 : l % 3 = 2) (hl5 : 5 ≤ l) (hκ : c - r ^ 3 = d * κ) (he : e ^ 2 = 1)
    (hc : ¬ (l : ℤ) ∣ c) (a : ℤ) :
    ∑ i ∈ range l, (if gsym d r κ e l (a + i) = 0 then 1 else 0) ≤ 1 := by
  have hbij : Function.Bijective (Fbar l d r κ e) := by
    have hc' : (c : ZMod l) = (r : ZMod l) ^ 3 + (d : ZMod l) * (κ : ZMod l) := by
      have : c = r ^ 3 + d * κ := by linarith
      rw [this]; push_cast; ring
    have hc0 : (c : ZMod l) ≠ 0 := fun h => hc ((ZMod.intCast_zmod_eq_zero_iff_dvd c l).mp h)
    have he' : (e : ZMod l) ^ 2 = 1 := by
      have := congrArg (Int.cast : ℤ → ZMod l) he
      push_cast at this
      exact this
    exact Fbar_bijective l hl3 hl5 (c : ZMod l) d r κ e hc' hc0 he'
  rw [sum_boole]
  simp only [Nat.cast_id]
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨hi1, hi2⟩ := mem_filter.mp hi
  obtain ⟨hj1, hj2⟩ := mem_filter.mp hj
  rw [gsym_eq, quadraticChar_eq_zero_iff] at hi2 hj2
  have h := hbij.1 (hi2.trans hj2.symm)
  push_cast at h
  have h' : ((i : ℕ) : ZMod l) = ((j : ℕ) : ZMod l) := add_left_cancel h
  have := (ZMod.natCast_eq_natCast_iff' i j l).mp h'
  rwa [Nat.mod_eq_of_lt (mem_range.mp hi1), Nat.mod_eq_of_lt (mem_range.mp hj1)] at this

include hl in
/-- On a square value the weight is `0` or `1`. -/
lemma gsym_square (m s : ℤ) (h : Fint d r κ e m = 9 * s ^ 2) :
    gsym d r κ e l m = 1 - (if gsym d r κ e l m = 0 then 1 else 0) := by
  have hg : gsym d r κ e l m = legendreSym l ((3 * s) ^ 2) := by
    unfold gsym
    rw [dif_pos hl.out, h]
    congr 1; ring
  by_cases h0 : ((3 * s : ℤ) : ZMod l) = 0
  · have : gsym d r κ e l m = 0 := by
      rw [hg, legendreSym.eq_zero_iff]
      push_cast at h0 ⊢
      rw [h0]; ring
    rw [if_pos this, this]; ring
  · have : gsym d r κ e l m = 1 := by rw [hg]; exact legendreSym.sq_one' l h0
    rw [this]; simp

end props

/-- Square sieve for the polynomial `F` (Lemma 2 of PROOF.md, uniform form): among `X`
consecutive integers `m`, those with `F(m) = 9 s^2` are few. -/
theorem square_sieve (c d r κ e : ℤ) (hκ : c - r ^ 3 = d * κ) (he : e ^ 2 = 1)
    (P : Finset ℕ) (lmin lmax : ℕ) (hmin : ∀ l ∈ P, lmin ≤ l) (hmax : ∀ l ∈ P, l ≤ lmax)
    (hP : ∀ l ∈ P, l.Prime ∧ l % 3 = 2 ∧ 5 ≤ l ∧ ¬ (l : ℤ) ∣ c)
    (a : ℤ) (X : ℕ) (B : Finset ℕ) (hB : B ⊆ range X)
    (hbad : ∀ j ∈ B, ∃ s : ℤ, Fint d r κ e (a + j) = 9 * s ^ 2) :
    lmin * P.card * B.card ≤ 2 * P.card * (X + lmax) + 4 * lmin * (X + P.card * lmax ^ 2) := by
  refine abstract_sieve P (gsym d r κ e) lmin lmax hmin hmax ?_ ?_ ?_ ?_ ?_ ?_ a X B hB ?_
  · intro l hl; exact (hP l hl).1.pos
  · intro l hl l' hl' hne
    exact (Nat.coprime_primes (hP l hl).1 (hP l' hl').1).mpr hne
  · intro l hl m
    have : Fact l.Prime := ⟨(hP l hl).1⟩
    exact gsym_per l d r κ e m
  · intro l hl m
    have : Fact l.Prime := ⟨(hP l hl).1⟩
    exact gsym_bd l d r κ e m
  · intro l hl b
    have : Fact l.Prime := ⟨(hP l hl).1⟩
    exact gsym_zero l c d r κ e (hP l hl).2.1 (hP l hl).2.2.1 hκ he (hP l hl).2.2.2 b
  · intro l hl b
    have : Fact l.Prime := ⟨(hP l hl).1⟩
    exact gsym_root l c d r κ e (hP l hl).2.1 (hP l hl).2.2.1 hκ he (hP l hl).2.2.2 b
  · intro j hj
    obtain ⟨s, hs⟩ := hbad j hj
    have h1 : ∀ l ∈ P, gsym d r κ e l (a + j)
        = 1 - (if gsym d r κ e l (a + j) = 0 then 1 else 0) := by
      intro l hl
      have : Fact l.Prime := ⟨(hP l hl).1⟩
      exact gsym_square l d r κ e (a + j) s hs
    rw [sum_congr rfl h1, sum_sub_distrib]
    simp



/-- Quantitative supply of primes `≡ 2 (mod 3)`: for some exponent `n`, every interval
`(Λ, Λ^n]` with `Λ` large contains at least `Λ` of them. -/
def PrimesQuant : Prop :=
  ∃ n : ℕ, ∃ Λ₀ : ℕ, ∀ Λ : ℕ, Λ₀ ≤ Λ →
    Λ ≤ ((Finset.Ioc Λ (Λ ^ n)).filter (fun l => l.Prime ∧ l % 3 = 2)).card

/-- Lemma 2 of PROOF.md in its final uniform form: among `X` consecutive integers `m`, at most
`(6 X + 6 Λ^(2n+1)) / Λ` have `F(m) = 9 s^2`, for every large `Λ`. -/
theorem small_bound (hQ : PrimesQuant) (c : ℤ) (hc : c ≠ 0) :
    ∃ n Λ₀ : ℕ, ∀ Λ : ℕ, Λ₀ ≤ Λ → ∀ d r κ e : ℤ, c - r ^ 3 = d * κ → e ^ 2 = 1 →
      ∀ (a : ℤ) (X : ℕ) (B : Finset ℕ), B ⊆ range X →
        (∀ j ∈ B, ∃ s : ℤ, Fint d r κ e (a + j) = 9 * s ^ 2) →
        Λ * B.card ≤ 6 * X + 6 * Λ ^ (2 * n + 1) := by
  obtain ⟨n, Λ₀, hQ⟩ := hQ
  refine ⟨n, max Λ₀ (max 5 c.natAbs), ?_⟩
  intro Λ hΛ d r κ e hκ he a X B hB hbad
  have hΛ0 : Λ₀ ≤ Λ := (le_max_left _ _).trans hΛ
  have hΛ5 : 5 ≤ Λ := ((le_max_left _ _).trans (le_max_right _ _)).trans hΛ
  have hΛc : c.natAbs ≤ Λ := ((le_max_right _ _).trans (le_max_right _ _)).trans hΛ
  set P := (Finset.Ioc Λ (Λ ^ n)).filter (fun l => l.Prime ∧ l % 3 = 2) with hPdef
  have hPcard : Λ ≤ P.card := hQ Λ hΛ0
  have hmem : ∀ l ∈ P, Λ < l ∧ l ≤ Λ ^ n ∧ l.Prime ∧ l % 3 = 2 := by
    intro l hl
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hl
    obtain ⟨h3, h4⟩ := Finset.mem_Ioc.mp h1
    exact ⟨h3, h4, h2.1, h2.2⟩
  have hP : ∀ l ∈ P, l.Prime ∧ l % 3 = 2 ∧ 5 ≤ l ∧ ¬ (l : ℤ) ∣ c := by
    intro l hl
    obtain ⟨h1, _, h3, h4⟩ := hmem l hl
    refine ⟨h3, h4, by omega, ?_⟩
    intro hdvd
    have h5 : l ∣ c.natAbs := Int.natCast_dvd.mp hdvd
    have h6 := Nat.le_of_dvd (Int.natAbs_pos.mpr hc) h5
    omega
  have key := square_sieve c d r κ e hκ he P Λ (Λ ^ n)
    (fun l hl => (hmem l hl).1.le) (fun l hl => (hmem l hl).2.1) hP a X B hB hbad
  have hPpos : 0 < P.card := by omega
  have hΛ1 : 1 ≤ Λ := by omega
  have hpow : Λ ^ n ≤ Λ ^ (2 * n + 1) := Nat.pow_le_pow_right hΛ1 (by omega)
  have hpow2 : Λ * (Λ ^ n) ^ 2 = Λ ^ (2 * n + 1) := by ring
  have h1 : P.card * (Λ * B.card) ≤ P.card * (6 * X + 6 * Λ ^ (2 * n + 1)) := by
    calc P.card * (Λ * B.card) = Λ * P.card * B.card := by ring
      _ ≤ 2 * P.card * (X + Λ ^ n) + 4 * Λ * (X + P.card * (Λ ^ n) ^ 2) := key
      _ = 2 * P.card * X + 2 * P.card * Λ ^ n + 4 * (Λ * X) + 4 * P.card * (Λ * (Λ ^ n) ^ 2) := by
          ring
      _ ≤ 2 * P.card * X + 2 * P.card * Λ ^ (2 * n + 1) + 4 * (P.card * X)
            + 4 * P.card * Λ ^ (2 * n + 1) := by
          rw [hpow2]
          have a1 : 2 * P.card * Λ ^ n ≤ 2 * P.card * Λ ^ (2 * n + 1) :=
            Nat.mul_le_mul_left _ hpow
          have a2 : 4 * (Λ * X) ≤ 4 * (P.card * X) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hPcard)
          omega
      _ = P.card * (6 * X + 6 * Λ ^ (2 * n + 1)) := by ring
  exact Nat.le_of_mul_le_mul_left h1 hPpos





/-- Chebyshev's constant: `ψ(x) ≤ c0 x`. -/
noncomputable def c0 : ℝ := Real.log 4 + 4

lemma c0_pos : 0 < c0 := by
  have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)
  unfold c0; linarith

lemma psi_range_le (M : ℕ) : ∑ k ∈ range M, vonMangoldt k ≤ c0 * M := by
  have h1 : ∑ k ∈ range M, vonMangoldt k ≤ Chebyshev.psi (M : ℝ) := by
    rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
    apply sum_le_sum_of_subset_of_nonneg
    · intro k hk
      simp only [mem_range] at hk
      simp only [mem_Icc]
      omega
    · intro _ _ _; exact ArithmeticFunction.vonMangoldt_nonneg
  exact h1.trans (Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg M))

lemma psi_range_nonneg (M : ℕ) : 0 ≤ ∑ k ∈ range M, vonMangoldt k :=
  sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)

/-- Discrete partial summation against `ψ(x) ≤ c0 x`. -/
lemma abel_ineq (a : ℕ → ℝ) (ha : Antitone a) (ha0 : ∀ n, 0 ≤ a n) (K : ℕ) :
    ∀ M, K ≤ M → ∑ n ∈ Ico K M, vonMangoldt n * a n
      ≤ c0 * (K * a K + ∑ n ∈ Ico K M, a n) := by
  have inv : ∀ M, K ≤ M →
      (c0 * M - ∑ k ∈ range M, vonMangoldt k + ∑ k ∈ range K, vonMangoldt k) * a M
        ≤ c0 * (K * a K + ∑ n ∈ Ico K M, a n) - ∑ n ∈ Ico K M, vonMangoldt n * a n := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base =>
      simp only [Ico_self, sum_empty, add_zero, sub_zero]
      ring_nf
      exact le_refl _
    | succ M hM ih =>
      rw [sum_Ico_succ_top hM, sum_Ico_succ_top hM, sum_range_succ]
      have hcoef : 0 ≤ c0 * ((M + 1 : ℕ) : ℝ)
          - (∑ k ∈ range M, vonMangoldt k + vonMangoldt M) + ∑ k ∈ range K, vonMangoldt k := by
        have h1 := psi_range_le (M + 1)
        rw [sum_range_succ] at h1
        have h2 := psi_range_nonneg K
        linarith
      have hmono : a (M + 1) ≤ a M := ha (Nat.le_succ M)
      have step := mul_le_mul_of_nonneg_left hmono hcoef
      push_cast at step ⊢
      nlinarith [ih, step]
  intro M hM
  have h := inv M hM
  have hcoef : 0 ≤ c0 * M - ∑ k ∈ range M, vonMangoldt k + ∑ k ∈ range K, vonMangoldt k := by
    have h1 := psi_range_le M
    have h2 := psi_range_nonneg K
    linarith
  have := mul_nonneg hcoef (ha0 M)
  linarith

lemma sum_inv_le (M : ℕ) : ∑ n ∈ Ico 1 M, ((n : ℝ))⁻¹ ≤ 1 + Real.log M := by
  have h1 : ∑ n ∈ Ico 1 M, ((n : ℝ))⁻¹ ≤ ∑ n ∈ Icc 1 M, ((n : ℝ))⁻¹ := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro n hn
      simp only [mem_Ico] at hn
      simp only [mem_Icc]
      omega
    · intro _ _ _; positivity
  have h2 : ((harmonic M : ℚ) : ℝ) = ∑ n ∈ Icc 1 M, ((n : ℝ))⁻¹ := by
    rw [harmonic_eq_sum_Icc]; push_cast; rfl
  rw [← h2] at h1
  exact h1.trans (harmonic_le_one_add_log M)

lemma sum_rpow_tail (s : ℝ) (hs : 1 < s) (K M : ℕ) (hK : 1 ≤ K) (hKM : K ≤ M) :
    ∑ n ∈ Ico (K + 1) (M + 1), (n : ℝ) ^ (-s) ≤ (K : ℝ) ^ (1 - s) / (s - 1) := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hanti : AntitoneOn (fun x : ℝ => x ^ (-s)) (Set.Icc (K : ℝ) M) := by
    intro x hx y hy hxy
    exact Real.rpow_le_rpow_of_nonpos (hK0.trans_le hx.1) hxy (by linarith)
  have h1 := AntitoneOn.sum_le_integral_Ico hKM hanti
  have h2 : ∑ n ∈ Ico (K + 1) (M + 1), (n : ℝ) ^ (-s)
      = ∑ i ∈ Ico K M, ((i + 1 : ℕ) : ℝ) ^ (-s) :=
    (Finset.sum_Ico_add' (fun n : ℕ => (n : ℝ) ^ (-s)) K M 1).symm
  rw [h2]
  refine h1.trans ?_
  have hnot : (0 : ℝ) ∉ Set.uIcc (K : ℝ) M := by
    rw [Set.uIcc_of_le (by exact_mod_cast hKM)]
    intro h0
    linarith [h0.1]
  rw [integral_rpow (Or.inr ⟨by linarith, hnot⟩)]
  have hM0 : (0 : ℝ) ≤ (M : ℝ) ^ (-s + 1) := Real.rpow_nonneg (Nat.cast_nonneg M) _
  have e1 : -s + 1 = -(s - 1) := by ring
  have e2 : (1 : ℝ) - s = -s + 1 := by ring
  rw [e2, e1, div_neg, ← neg_div, neg_sub]
  rw [← e1]
  apply div_le_div_of_nonneg_right _ (by linarith)
  linarith


/-- `n ↦ n^(-s)`, patched at `n = 0` so as to be antitone. -/
noncomputable def aS (s : ℝ) (n : ℕ) : ℝ := ((max n 1 : ℕ) : ℝ) ^ (-s)

lemma aS_nonneg (s : ℝ) (n : ℕ) : 0 ≤ aS s n := Real.rpow_nonneg (Nat.cast_nonneg _) _

lemma aS_antitone (s : ℝ) (hs : 0 ≤ s) : Antitone (aS s) := by
  intro m n hmn
  unfold aS
  have h1 : (0 : ℝ) < ((max m 1 : ℕ) : ℝ) := by
    have : 1 ≤ max m 1 := le_max_right _ _
    exact_mod_cast this
  have h2 : ((max m 1 : ℕ) : ℝ) ≤ ((max n 1 : ℕ) : ℝ) := by
    exact_mod_cast max_le_max hmn (le_refl 1)
  exact Real.rpow_le_rpow_of_nonpos h1 h2 (by linarith)

lemma aS_of_pos (s : ℝ) {n : ℕ} (hn : 1 ≤ n) : aS s n = (n : ℝ) ^ (-s) := by
  unfold aS; rw [max_eq_left hn]

lemma aS_le_one (s : ℝ) (hs : 1 ≤ s) (n : ℕ) : aS s n ≤ aS 1 n := by
  unfold aS
  have h1 : (1 : ℝ) ≤ ((max n 1 : ℕ) : ℝ) := by
    have : 1 ≤ max n 1 := le_max_right _ _
    exact_mod_cast this
  exact Real.rpow_le_rpow_of_exponent_le h1 (by linarith)

lemma tail_fin (s : ℝ) (hs : 1 < s) (K M : ℕ) (hK : 1 ≤ K) (hKM : K ≤ M) :
    ∑ n ∈ Ico K M, vonMangoldt n * aS s n ≤ c0 * ((K : ℝ) ^ (1 - s) * (2 + 1 / (s - 1))) := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have h1 := abel_ineq (aS s) (aS_antitone s (by linarith)) (aS_nonneg s) K M hKM
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ c0_pos.le)
  have e1 : (K : ℝ) * aS s K = (K : ℝ) ^ (1 - s) := by
    rw [aS_of_pos s hK, sub_eq_add_neg, Real.rpow_add hK0, Real.rpow_one]
  have e2 : aS s K ≤ (K : ℝ) ^ (1 - s) := by
    rw [aS_of_pos s hK]
    exact Real.rpow_le_rpow_of_exponent_le hK1 (by linarith)
  have hpos : 0 ≤ (K : ℝ) ^ (1 - s) / (s - 1) :=
    div_nonneg (Real.rpow_nonneg hK0.le _) (by linarith)
  have e3 : ∑ n ∈ Ico K M, aS s n ≤ (K : ℝ) ^ (1 - s) + (K : ℝ) ^ (1 - s) / (s - 1) := by
    rcases Nat.eq_or_lt_of_le hKM with h | h
    · subst h
      simp only [Ico_self, sum_empty]
      have := Real.rpow_nonneg hK0.le (1 - s)
      linarith
    · obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
      rw [sum_eq_sum_Ico_succ_bot h]
      have h4 : ∑ n ∈ Ico (K + 1) (M' + 1), aS s n = ∑ n ∈ Ico (K + 1) (M' + 1), (n : ℝ) ^ (-s) := by
        refine sum_congr rfl (fun n hn => aS_of_pos s ?_)
        have := (mem_Ico.mp hn).1
        omega
      rw [h4]
      have h5 := sum_rpow_tail s hs K M' hK (by omega)
      linarith
  rw [e1]
  have : (K : ℝ) ^ (1 - s) * (2 + 1 / (s - 1))
      = (K : ℝ) ^ (1 - s) + ((K : ℝ) ^ (1 - s) + (K : ℝ) ^ (1 - s) / (s - 1)) := by ring
  rw [this]
  linarith

lemma head_fin (K : ℕ) : ∑ n ∈ range K, vonMangoldt n * aS 1 n ≤ c0 * (2 + Real.log K) := by
  rw [← Nat.Ico_zero_eq_range]
  have h1 := abel_ineq (aS 1) (aS_antitone 1 (by norm_num)) (aS_nonneg 1) 0 K (Nat.zero_le K)
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ c0_pos.le)
  rcases Nat.eq_zero_or_pos K with h | h
  · subst h; simp
  · rw [sum_eq_sum_Ico_succ_bot h]
    have h4 : ∑ n ∈ Ico (0 + 1) K, aS 1 n = ∑ n ∈ Ico 1 K, ((n : ℝ))⁻¹ := by
      refine sum_congr rfl (fun n hn => ?_)
      have := (mem_Ico.mp hn).1
      rw [aS_of_pos 1 (by omega), Real.rpow_neg_one]
    rw [h4]
    have h5 := sum_inv_le K
    have h6 : aS 1 0 = 1 := by simp [aS]
    simp only [Nat.cast_zero, zero_mul, zero_add]
    rw [h6]
    linarith


open ArithmeticFunction.vonMangoldt in
/-- The von Mangoldt function on the class `2 mod 3`. -/
noncomputable abbrev rc (n : ℕ) : ℝ := residueClass (2 : ZMod 3) n

noncomputable def gS (s : ℝ) (n : ℕ) : ℝ := rc n / (n : ℝ) ^ s

lemma rc_nonneg (n : ℕ) : 0 ≤ rc n := ArithmeticFunction.vonMangoldt.residueClass_nonneg _ n

lemma rc_le (n : ℕ) : rc n ≤ vonMangoldt n := ArithmeticFunction.vonMangoldt.residueClass_le _ n

lemma gS_nonneg (s : ℝ) (n : ℕ) : 0 ≤ gS s n :=
  div_nonneg (rc_nonneg n) (Real.rpow_nonneg (Nat.cast_nonneg n) s)

lemma gS_zero (s : ℝ) : gS s 0 = 0 := by
  unfold gS rc
  rw [ArithmeticFunction.vonMangoldt.residueClass_apply_zero, zero_div]

lemma gS_le (s : ℝ) (n : ℕ) : gS s n ≤ vonMangoldt n * aS s n := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    rw [gS_zero]
    exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (aS_nonneg s 0)
  · rw [aS_of_pos s h, Real.rpow_neg (Nat.cast_nonneg n), gS, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (rc_le n)
      (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg n) s))

lemma bound_nonneg (s : ℝ) (hs : 1 < s) (K : ℕ) :
    0 ≤ c0 * ((K : ℝ) ^ (1 - s) * (2 + 1 / (s - 1))) := by
  have h1 : 0 ≤ (K : ℝ) ^ (1 - s) := Real.rpow_nonneg (Nat.cast_nonneg K) _
  have h2 : 0 ≤ 1 / (s - 1) := by apply div_nonneg <;> linarith
  have := c0_pos
  positivity

lemma gS_sum_Ico_le (s : ℝ) (hs : 1 < s) (K M : ℕ) (hK : 1 ≤ K) :
    ∑ n ∈ Ico K M, gS s n ≤ c0 * ((K : ℝ) ^ (1 - s) * (2 + 1 / (s - 1))) := by
  rcases le_or_gt K M with h | h
  · exact (sum_le_sum (fun n _ => gS_le s n)).trans (tail_fin s hs K M hK h)
  · rw [Ico_eq_empty (by omega), sum_empty]
    exact bound_nonneg s hs K

lemma gS_summable (s : ℝ) (hs : 1 < s) : Summable (gS s) := by
  refine summable_of_sum_range_le (c := c0 * (((1 : ℕ) : ℝ) ^ (1 - s) * (2 + 1 / (s - 1))))
    (gS_nonneg s) (fun n => ?_)
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    rw [range_zero, sum_empty]
    exact bound_nonneg s hs 1
  · rw [← Nat.Ico_zero_eq_range, sum_eq_sum_Ico_succ_bot h, gS_zero, zero_add]
    exact gS_sum_Ico_le s hs 1 n (le_refl 1)

lemma gS_tail_tsum (s : ℝ) (hs : 1 < s) (K : ℕ) (hK : 1 ≤ K) :
    ∑' i, gS s (i + K) ≤ c0 * ((K : ℝ) ^ (1 - s) * (2 + 1 / (s - 1))) := by
  refine Real.tsum_le_of_sum_range_le (fun n => gS_nonneg s _) (fun j => ?_)
  have h1 : ∑ i ∈ range j, gS s (i + K) = ∑ l ∈ Ico K (K + j), gS s l := by
    rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    exact sum_congr rfl (fun i _ => by rw [add_comm])
  rw [h1]
  exact gS_sum_Ico_le s hs K (K + j) hK

lemma gS_head (s : ℝ) (hs : 1 ≤ s) (K : ℕ) :
    ∑ n ∈ range K, gS s n ≤ c0 * (2 + Real.log K) := by
  refine (sum_le_sum (fun n _ => ?_)).trans (head_fin K)
  exact (gS_le s n).trans
    (mul_le_mul_of_nonneg_left (aS_le_one s hs n) ArithmeticFunction.vonMangoldt_nonneg)

/-- The contribution of prime powers that are not primes. -/
noncomputable def c3 : ℝ := ∑' n : ℕ, (if n.Prime then 0 else rc n) / n

lemma rc_prime_le (n K₂ : ℕ) (hn : n < K₂) (hn1 : 1 ≤ n) :
    (if n.Prime then rc n else 0) ≤ if n.Prime ∧ n % 3 = 2 then Real.log K₂ else 0 := by
  by_cases hp : n.Prime
  · rw [if_pos hp]
    by_cases h3 : n % 3 = 2
    · rw [if_pos ⟨hp, h3⟩]
      refine (rc_le n).trans ?_
      rw [ArithmeticFunction.vonMangoldt_apply_prime hp]
      exact Real.log_le_log (by exact_mod_cast hn1) (by exact_mod_cast hn.le)
    · rw [if_neg (fun h => h3 h.2)]
      have : rc n = 0 := by
        unfold rc ArithmeticFunction.vonMangoldt.residueClass
        apply Set.indicator_of_notMem
        intro hmem
        apply h3
        have h4 : (n : ZMod 3) = ((2 : ℕ) : ZMod 3) := by
          have : (n : ZMod 3) = 2 := hmem
          rw [this]; rfl
        exact (ZMod.natCast_eq_natCast_iff' n 2 3).mp h4
      rw [this]
  · rw [if_neg hp, if_neg (fun h => hp h.1)]

lemma gS_mid (s : ℝ) (hs : 1 ≤ s) (K₁ K₂ : ℕ) (hK₁ : 1 ≤ K₁) :
    ∑ n ∈ Ico K₁ K₂, gS s n
      ≤ (((Ico K₁ K₂).filter (fun n => n.Prime ∧ n % 3 = 2)).card : ℝ) * (Real.log K₂ / K₁)
        + c3 := by
  have hK₁0 : (0 : ℝ) < K₁ := by exact_mod_cast hK₁
  have hsum : Summable fun n : ℕ => (if n.Prime then 0 else rc n) / (n : ℝ) :=
    ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div (2 : ZMod 3)
  have hnn : ∀ n : ℕ, 0 ≤ (if n.Prime then 0 else rc n) / (n : ℝ) := by
    intro n
    apply div_nonneg _ (Nat.cast_nonneg n)
    split_ifs
    · exact le_refl _
    · exact rc_nonneg n
  have hlogK : 0 ≤ Real.log K₂ / K₁ := div_nonneg (Real.log_natCast_nonneg K₂) hK₁0.le
  have hterm : ∀ n ∈ Ico K₁ K₂, gS s n
      ≤ (if n.Prime ∧ n % 3 = 2 then Real.log K₂ / K₁ else 0)
        + (if n.Prime then 0 else rc n) / (n : ℝ) := by
    intro n hn
    obtain ⟨h1, h2⟩ := mem_Ico.mp hn
    have hn1 : 1 ≤ n := hK₁.trans h1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hpow : (n : ℝ) ≤ (n : ℝ) ^ s := by
      have := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ n by exact_mod_cast hn1) hs
      rwa [Real.rpow_one] at this
    have h3 : gS s n ≤ rc n / n := div_le_div_of_nonneg_left (rc_nonneg n) hn0 hpow
    have h4 : rc n / (n : ℝ) = (if n.Prime then rc n else 0) / n
        + (if n.Prime then 0 else rc n) / n := by
      split_ifs <;> ring
    have h5 : (if n.Prime then rc n else 0) / (n : ℝ)
        ≤ if n.Prime ∧ n % 3 = 2 then Real.log K₂ / K₁ else 0 := by
      have h6 := rc_prime_le n K₂ h2 hn1
      by_cases hc : n.Prime ∧ n % 3 = 2
      · rw [if_pos hc] at h6 ⊢
        have h7 : 0 ≤ (if n.Prime then rc n else 0) := by
          split_ifs
          · exact rc_nonneg n
          · exact le_refl _
        calc (if n.Prime then rc n else 0) / (n : ℝ) ≤ Real.log K₂ / n :=
              div_le_div_of_nonneg_right h6 hn0.le
          _ ≤ Real.log K₂ / K₁ :=
              div_le_div_of_nonneg_left (Real.log_natCast_nonneg K₂) hK₁0 (by exact_mod_cast h1)
      · rw [if_neg hc] at h6 ⊢
        exact div_nonpos_of_nonpos_of_nonneg h6 hn0.le
    linarith
  calc ∑ n ∈ Ico K₁ K₂, gS s n
      ≤ ∑ n ∈ Ico K₁ K₂, ((if n.Prime ∧ n % 3 = 2 then Real.log K₂ / K₁ else 0)
          + (if n.Prime then 0 else rc n) / (n : ℝ)) := sum_le_sum hterm
    _ = ∑ n ∈ Ico K₁ K₂, (if n.Prime ∧ n % 3 = 2 then Real.log K₂ / K₁ else 0)
          + ∑ n ∈ Ico K₁ K₂, (if n.Prime then 0 else rc n) / (n : ℝ) := sum_add_distrib
    _ ≤ (((Ico K₁ K₂).filter (fun n => n.Prime ∧ n % 3 = 2)).card : ℝ) * (Real.log K₂ / K₁)
          + c3 := by
        have e1 : ∑ n ∈ Ico K₁ K₂, (if n.Prime ∧ n % 3 = 2 then Real.log K₂ / K₁ else 0)
            = (((Ico K₁ K₂).filter (fun n => n.Prime ∧ n % 3 = 2)).card : ℝ)
              * (Real.log K₂ / K₁) := by
          rw [← sum_filter, sum_const, nsmul_eq_mul]
        have e2 : ∑ n ∈ Ico K₁ K₂, (if n.Prime then 0 else rc n) / (n : ℝ) ≤ c3 :=
          hsum.sum_le_tsum _ (fun n _ => hnn n)
        linarith


/-- Splitting the Dirichlet series of the class `2 mod 3` into head, middle and tail. -/
theorem core_ineq : ∃ C : ℝ, ∀ s : ℝ, 1 < s → s ≤ 2 → ∀ K₁ K₂ : ℕ, 1 ≤ K₁ → K₁ ≤ K₂ →
    2⁻¹ / (s - 1) - C ≤ c0 * (2 + Real.log K₁)
      + (((Ico K₁ K₂).filter (fun n => n.Prime ∧ n % 3 = 2)).card : ℝ) * (Real.log K₂ / K₁)
      + c0 * ((K₂ : ℝ) ^ (1 - s) * (2 + 1 / (s - 1))) := by
  obtain ⟨C, hC⟩ := ArithmeticFunction.vonMangoldt.LSeries_residueClass_lower_bound
    (q := 3) (a := (2 : ZMod 3)) (by decide)
  refine ⟨C + c3, ?_⟩
  intro s hs1 hs2 K₁ K₂ hK₁ hK
  have h := hC (x := s) ⟨hs1, hs2⟩
  have htot : ((Nat.totient 3 : ℕ) : ℝ) = 2 := by
    rw [Nat.totient_prime Nat.prime_three]; norm_num
  rw [htot] at h
  have h' : 2⁻¹ / (s - 1) - C ≤ ∑' n, gS s n := h
  have hsplit : ∑ n ∈ range K₂, gS s n + ∑' i, gS s (i + K₂) = ∑' n, gS s n :=
    Summable.sum_add_tsum_nat_add' ((summable_nat_add_iff K₂).mpr (gS_summable s hs1))
  have hrange : ∑ n ∈ range K₁, gS s n + ∑ n ∈ Ico K₁ K₂, gS s n = ∑ n ∈ range K₂, gS s n :=
    sum_range_add_sum_Ico _ hK
  have h1 := gS_head s hs1.le K₁
  have h2 := gS_mid s hs1.le K₁ K₂ hK₁
  have h3 := gS_tail_tsum s hs1 K₂ (hK₁.trans hK)
  linarith

lemma c0_le : c0 ≤ 5.4 := by
  unfold c0
  have h1 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have h2 := Real.log_two_lt_d9
  rw [h1]; linarith

lemma exp_neg_five_le : Real.exp (-5) ≤ 0.01 := by
  have h1 : Real.exp 5 = Real.exp 1 ^ 5 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h2 := Real.exp_one_gt_d9
  have h3 : (100 : ℝ) ≤ Real.exp 5 := by
    rw [h1]
    have : (2.7 : ℝ) ^ 5 ≤ Real.exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num) (by linarith) 5
    have h4 : (100 : ℝ) ≤ 2.7 ^ 5 := by norm_num
    linarith
  rw [Real.exp_neg]
  have hpos : (0 : ℝ) < Real.exp 5 := Real.exp_pos 5
  rw [inv_le_comm₀ hpos (by norm_num)]
  norm_num
  linarith

/-- Many primes `≡ 2 (mod 3)` in `[Λ, Λ^80)`. -/
theorem primes_mid : ∃ Λ₁ : ℕ, ∀ Λ : ℕ, Λ₁ ≤ Λ →
    Λ ≤ 160 * ((Ico Λ (Λ ^ 80)).filter (fun n => n.Prime ∧ n % 3 = 2)).card := by
  obtain ⟨C, hC⟩ := core_ineq
  set B : ℝ := max 1 (C + 11) with hB
  refine ⟨⌈Real.exp B⌉₊, ?_⟩
  intro Λ hΛ
  have hexp : Real.exp B ≤ Λ := (Nat.le_ceil _).trans (by exact_mod_cast hΛ)
  have hΛpos : (0 : ℝ) < Λ := (Real.exp_pos B).trans_le hexp
  have hΛ1 : 1 ≤ Λ := by exact_mod_cast hΛpos
  set L : ℝ := Real.log Λ with hL
  have hBL : B ≤ L := (Real.le_log_iff_exp_le hΛpos).mpr hexp
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hBL
  have hLC : C + 11 ≤ L := (le_max_right _ _).trans hBL
  have hL0 : 0 < L := by linarith
  set s : ℝ := 1 + 1 / (16 * L) with hs
  have hs1 : 1 < s := by
    have : 0 < 1 / (16 * L) := by positivity
    linarith
  have hs2 : s ≤ 2 := by
    have : 1 / (16 * L) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    linarith
  have hK : Λ ≤ Λ ^ 80 := by
    calc Λ = Λ ^ 1 := (pow_one Λ).symm
      _ ≤ Λ ^ 80 := Nat.pow_le_pow_right hΛ1 (by norm_num)
  have key := hC s hs1 hs2 Λ (Λ ^ 80) hΛ1 hK
  set N : ℝ := (((Ico Λ (Λ ^ 80)).filter (fun n => n.Prime ∧ n % 3 = 2)).card : ℝ) with hN
  have e1 : s - 1 = 1 / (16 * L) := by rw [hs]; ring
  have e2 : 2⁻¹ / (s - 1) = 8 * L := by rw [e1]; field_simp; ring
  have e3 : 1 / (s - 1) = 16 * L := by rw [e1]; field_simp
  have e4 : Real.log ((Λ ^ 80 : ℕ) : ℝ) = 80 * L := by
    push_cast
    rw [Real.log_pow]; norm_num
    rfl
  have e5 : (((Λ ^ 80 : ℕ) : ℝ)) ^ (1 - s) = Real.exp (-5) := by
    have hpos : (0 : ℝ) < ((Λ ^ 80 : ℕ) : ℝ) := by positivity
    rw [Real.rpow_def_of_pos hpos, e4]
    congr 1
    have : 1 - s = -(1 / (16 * L)) := by rw [hs]; ring
    rw [this]; field_simp; ring
  rw [e2, e3, e4, e5] at key
  have hc0 := c0_le
  have hc0p := c0_pos
  have he5 := exp_neg_five_le
  have he5p : 0 < Real.exp (-5) := Real.exp_pos _
  have hA : c0 * (2 + L) ≤ 5.4 * (2 + L) := mul_le_mul_of_nonneg_right hc0 (by linarith)
  have hBb : c0 * (Real.exp (-5) * (2 + 16 * L)) ≤ 5.4 * (0.01 * (2 + 16 * L)) := by
    apply mul_le_mul hc0 _ (by positivity) (by norm_num)
    exact mul_le_mul_of_nonneg_right he5 (by linarith)
  have hmain : 0.736 * L ≤ N * (80 * L / Λ) := by linarith
  have h80 : N * (80 * L / Λ) = (80 * N / Λ) * L := by ring
  rw [h80] at hmain
  have h2 : 0.736 ≤ 80 * N / Λ := le_of_mul_le_mul_right hmain hL0
  rw [le_div_iff₀ hΛpos] at h2
  have h3 : (Λ : ℝ) ≤ 160 * N := by linarith
  rw [hN] at h3
  exact_mod_cast h3

/-- Quantitative supply of primes `≡ 2 (mod 3)` (statement `PrimesQuant` of the sieve file). -/
theorem primesQuant : ∃ n : ℕ, ∃ Λ₀ : ℕ, ∀ Λ : ℕ, Λ₀ ≤ Λ →
    Λ ≤ ((Finset.Ioc Λ (Λ ^ n)).filter (fun l => l.Prime ∧ l % 3 = 2)).card := by
  obtain ⟨Λ₁, h⟩ := primes_mid
  refine ⟨160, max Λ₁ 160, ?_⟩
  intro Λ hΛ
  have hΛ1 : Λ₁ ≤ Λ := (le_max_left _ _).trans hΛ
  have hΛ160 : 160 ≤ Λ := (le_max_right _ _).trans hΛ
  have hsq : Λ₁ ≤ Λ ^ 2 := hΛ1.trans (by nlinarith)
  have h1 := h (Λ ^ 2) hsq
  have hsub : (Ico (Λ ^ 2) ((Λ ^ 2) ^ 80)).filter (fun n => n.Prime ∧ n % 3 = 2)
      ⊆ (Finset.Ioc Λ (Λ ^ 160)).filter (fun l => l.Prime ∧ l % 3 = 2) := by
    intro l hl
    obtain ⟨h2, h3⟩ := mem_filter.mp hl
    obtain ⟨h4, h5⟩ := mem_Ico.mp h2
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_, ?_⟩, h3⟩
    · have : Λ < Λ ^ 2 := by nlinarith
      omega
    · rw [← pow_mul] at h5
      exact h5.le
  have h6 := card_le_card hsub
  have h7 : Λ * 160 ≤ Λ ^ 2 := by nlinarith
  have h8 : Λ * 160 ≤ 160 * ((Finset.Ioc Λ (Λ ^ 160)).filter
      (fun l => l.Prime ∧ l % 3 = 2)).card :=
    h7.trans (h1.trans (Nat.mul_le_mul_left 160 h6))
  omega


/-- Lemma 2 of PROOF.md, unconditional: among `X` consecutive integers `m`, at most
`(6 X + 6 Λ^(2n+1)) / Λ` have `F(m) = 9 s^2`, for every large `Λ`. -/
theorem small_bound_uncond (c : ℤ) (hc : c ≠ 0) :
    ∃ n Λ₀ : ℕ, ∀ Λ : ℕ, Λ₀ ≤ Λ → ∀ d r κ e : ℤ, c - r ^ 3 = d * κ → e ^ 2 = 1 →
      ∀ (a : ℤ) (X : ℕ) (B : Finset ℕ), B ⊆ range X →
        (∀ j ∈ B, ∃ s : ℤ, Fint d r κ e (a + j) = 9 * s ^ 2) →
        Λ * B.card ≤ 6 * X + 6 * Λ ^ (2 * n + 1) :=
  small_bound primesQuant c hc


end OMA477
