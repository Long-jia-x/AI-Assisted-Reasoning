import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb

/- SPDX-License-Identifier: Apache-2.0
Supplement to Corollary 1.2. This file was added after the platform submission.

Adapted from Takuma Hasegawa and contributors, KuhakuLabs/erdos-661,
https://github.com/KuhakuLabs/erdos-661/tree/4e6e6ecdc945a752f88923ff28960a6fc72b146c/lean4
The two-squares estimate comes from SumTwoSquares.lean. The unconditional
splitting argument and lattice estimate come from 661.lean, lines 46-78
and 116-232. The original licence notice is preserved in
documentation/GRID_NOTICES.md.
Modified to use the frozen plane, the existing proof import and Lean 4.36.0.
Unrelated declarations and the import of HeightBridge have been omitted.
The final connection to Cross661.minimum and the two-sided estimate are new.
See documentation/SOURCES_AND_RIGHTS.md and repo/LICENSE.
-/

/-
Copyright 2025 The Formal Conjectures Authors.
Copyright 2026 The Formal Conjectures Authors.
SPDX-License-Identifier: Apache-2.0
-/

/-!
# An upper bound for the number of sums of two squares

The grid construction for Erdős problem 661 needs the upper bound in the
Landau–Ramanujan theorem. The proof here uses only finite sums.

Let `b` indicate the positive integers representable as sums of two squares.
Comparing Dirichlet convolutions on prime powers bounds the square of
`∑ n ≤ X, b n / n` by a constant times the harmonic number at `X²`.
The pointwise inequality `b n * log n ≤ 2 * (Λ * b) n` then lets us use
Chebyshev's bound for the sum of the von Mangoldt function.
-/

namespace Erdos661.TwoSq

open Finset ArithmeticFunction
open scoped ArithmeticFunction.zeta Classical

/-! ## Multiplicative functions -/

/-- Indicator of positive sums of two squares. -/
noncomputable def b : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≠ 0 ∧ (∃ a b : ℕ, n = a ^ 2 + b ^ 2) then 1 else 0, by simp⟩

/-- The real character modulo four. -/
noncomputable def chi4 : ArithmeticFunction ℝ :=
  ⟨fun n => (ZMod.χ₄ n : ℝ), by simp⟩

/-- Indicator of positive squares and their doubles.
The second case accounts for odd powers of two. -/
noncomputable def squareOrTwiceSquare : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≠ 0 ∧ (IsSquare n ∨ ∃ k : ℕ, n = 2 * k ^ 2) then 1 else 0, by simp⟩

theorem b_apply (n : ℕ) :
    b n = if n ≠ 0 ∧ (∃ a b : ℕ, n = a ^ 2 + b ^ 2) then 1 else 0 := rfl

theorem chi4_apply (n : ℕ) : chi4 n = (ZMod.χ₄ n : ℝ) := rfl

theorem squareOrTwiceSquare_apply (n : ℕ) :
    squareOrTwiceSquare n =
      if n ≠ 0 ∧ (IsSquare n ∨ ∃ k : ℕ, n = 2 * k ^ 2) then 1 else 0 := rfl

theorem b_nonneg (n : ℕ) : 0 ≤ b n := by
  rw [b_apply]
  split <;> simp

theorem squareOrTwiceSquare_nonneg (n : ℕ) : 0 ≤ squareOrTwiceSquare n := by
  rw [squareOrTwiceSquare_apply]
  split <;> simp

private theorem even_exponents_mul {m n : ℕ} (h : m.Coprime n) (P : ℕ → Prop) :
    (∀ p ∈ (m * n).primeFactors, P p → Even ((m * n).factorization p)) ↔
      (∀ p ∈ m.primeFactors, P p → Even (m.factorization p)) ∧
      (∀ p ∈ n.primeFactors, P p → Even (n.factorization p)) := by
  rw [h.primeFactors_mul, Finset.forall_mem_union]
  apply and_congr
  · exact forall_congr' fun p => forall_congr' fun hp => by
      rw [Nat.factorization_eq_of_coprime_left h
        (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hp)]
  · exact forall_congr' fun p => forall_congr' fun hp => by
      rw [Nat.factorization_eq_of_coprime_right h
        (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hp)]

private theorem multiplicative_of_even_exponents (f : ArithmeticFunction ℝ) (P : ℕ → Prop)
    (h : ∀ n : ℕ, n ≠ 0 →
      f n = if (∀ p ∈ n.primeFactors, P p → Even (n.factorization p)) then 1 else 0) :
    f.IsMultiplicative := by
  refine IsMultiplicative.iff_ne_zero.mpr ⟨by simp [h 1 one_ne_zero], ?_⟩
  intro m n hm hn hmn
  simp only [h _ (mul_ne_zero hm hn), h _ hm, h _ hn, even_exponents_mul hmn,
    ite_and, ite_mul, one_mul, zero_mul]

/-- Only primes congruent to 3 modulo 4 need even exponents.
Zero is a sum of two squares, although the arithmetic function `b` vanishes there. -/
theorem sum_two_squares_iff_even_exponents (n : ℕ) :
    (∃ a b : ℕ, n = a ^ 2 + b ^ 2) ↔
      ∀ p ∈ n.primeFactors, HMod.hMod p 4 = 3 → Even (n.factorization p) := by
  rw [Nat.eq_sq_add_sq_iff]
  exact forall_congr' fun p => forall_congr' fun hp => by
    rw [Nat.padicValNat_def, Nat.factorization_def _ (Nat.prime_of_mem_primeFactors hp)]

theorem b_multiplicative : b.IsMultiplicative := by
  apply multiplicative_of_even_exponents b (fun p => HMod.hMod p 4 = 3)
  intro n hn
  simp only [b_apply, hn, ne_eq, not_false_eq_true, true_and,
    sum_two_squares_iff_even_exponents]
  split <;> simp_all

theorem chi4_multiplicative : chi4.IsMultiplicative := by
  refine ⟨by simp [chi4_apply], ?_⟩
  intro m n _
  simp [chi4_apply, map_mul]

/-- Only the exponent of two may be odd. This criterion includes zero,
where the indicator `squareOrTwiceSquare` vanishes. -/
theorem square_or_twice_square_iff_even_exponents (n : ℕ) :
    (IsSquare n ∨ ∃ k : ℕ, n = 2 * k ^ 2) ↔
      ∀ p ∈ n.primeFactors, p ≠ 2 → Even (n.factorization p) := by
  constructor
  · rintro (hsq | ⟨k, rfl⟩) p hp hp₂
    · exact Nat.isSquare_iff_even_factorization.mp hsq p (Nat.prime_of_mem_primeFactors hp)
    · have hk : k ^ 2 ≠ 0 := right_ne_zero_of_mul (Nat.mem_primeFactors.mp hp).2.2
      rw [Nat.factorization_mul (by decide) hk, Finsupp.add_apply, Nat.prime_two.factorization,
        Finsupp.single_eq_of_ne hp₂, zero_add]
      exact Nat.isSquare_iff_even_factorization.mp ⟨k, pow_two k⟩ p
        (Nat.prime_of_mem_primeFactors hp)
  · intro h
    have even_other (p : ℕ) (hp₂ : p ≠ 2) : Even (n.factorization p) := by
      by_cases hp : p ∈ n.primeFactors
      · exact h p hp hp₂
      · rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hp
        simp [hp]
    by_cases h₂ : Even (n.factorization 2)
    · left
      apply Nat.isSquare_iff_even_factorization.mpr
      intro p _
      rcases eq_or_ne p 2 with rfl | hp₂
      · exact h₂
      · exact even_other p hp₂
    · right
      have hd : 2 ∣ n := Nat.dvd_of_factorization_pos (by
        intro hz
        exact h₂ (by simp [hz]))
      have hs : IsSquare (n / 2) := by
        apply Nat.isSquare_iff_even_factorization.mpr
        intro p _
        rw [Nat.factorization_div hd, Finsupp.tsub_apply, Nat.prime_two.factorization]
        rcases eq_or_ne p 2 with rfl | hp₂
        · rw [Finsupp.single_eq_same, Nat.even_iff]
          rw [Nat.even_iff] at h₂
          omega
        · simpa [Finsupp.single_eq_of_ne hp₂] using even_other p hp₂
      obtain ⟨k, hk⟩ := hs.exists_sq
      exact ⟨k, by rw [← hk, Nat.mul_div_cancel' hd]⟩

theorem squareOrTwiceSquare_multiplicative : squareOrTwiceSquare.IsMultiplicative := by
  apply multiplicative_of_even_exponents squareOrTwiceSquare (fun p => p ≠ 2)
  intro n hn
  simp only [squareOrTwiceSquare_apply, hn, ne_eq, not_false_eq_true, true_and,
    square_or_twice_square_iff_even_exponents]
  split <;> simp_all

/-! ## A convolution majorant for pairs of sums of two squares -/

private theorem b_le_one (n : ℕ) : b n ≤ 1 := by
  rw [b_apply]
  split <;> simp

private theorem convolution_prime_pow (f g : ArithmeticFunction ℝ) {p : ℕ}
    (hp : p.Prime) (k : ℕ) :
    (f * g) (p ^ k) = ∑ i ∈ range (k + 1), f (p ^ i) * g (p ^ (k - i)) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun x y => f x * g y),
    Nat.sum_divisors_prime_pow hp]
  refine sum_congr rfl fun i hi => ?_
  rw [Nat.pow_div (Nat.le_of_lt_succ (mem_range.mp hi)) hp.pos]

private theorem zeta_chi4_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (ζ * chi4) (p ^ k) = ∑ i ∈ range (k + 1), (chi4 p) ^ i := by
  rw [coe_zeta_mul_apply, Nat.sum_divisors_prime_pow hp]
  simp only [chi4_apply, Nat.cast_pow, map_pow, Int.cast_pow]

/-- At a split prime the divisor sum already dominates the entire convolution. -/
private theorem conv_le_split_prime {p : ℕ} (hp : p.Prime) (h : HMod.hMod p 4 = 1) (k : ℕ) :
    (b * b) (p ^ k) ≤ (squareOrTwiceSquare * (ζ * chi4)) (p ^ k) := by
  have eval (j : ℕ) : (ζ * chi4) (p ^ j) = (j : ℝ) + 1 := by
    rw [zeta_chi4_prime_pow hp, chi4_apply, ZMod.χ₄_nat_one_mod_four h]
    simp
  rw [convolution_prime_pow b b hp, convolution_prime_pow squareOrTwiceSquare _ hp]
  calc
    _ ≤ ∑ _i ∈ range (k + 1), (1 : ℝ) := by
      refine sum_le_sum fun i _ => ?_
      exact (mul_le_of_le_one_left (b_nonneg _) (b_le_one _)).trans (b_le_one _)
    _ = squareOrTwiceSquare (p ^ 0) * (ζ * chi4) (p ^ (k - 0)) := by
      rw [eval]
      simp [squareOrTwiceSquare_apply]
    _ ≤ _ := by
      refine single_le_sum
        (f := fun i => squareOrTwiceSquare (p ^ i) * (ζ * chi4) (p ^ (k - i)))
        (fun i _ => mul_nonneg (squareOrTwiceSquare_nonneg _) ?_) (a := 0) (by simp)
      rw [eval]
      positivity

private theorem b_inert_prime_pow_eq_zero_of_odd {p j : ℕ} (hp : p.Prime)
    (hmod : HMod.hMod p 4 = 3) (hj : Odd j) : b (p ^ j) = 0 := by
  obtain ⟨i, rfl⟩ := hj
  rw [b_apply, ite_eq_right]
  rintro ⟨_, rep⟩
  have hmem : p ∈ (p ^ (2 * i + 1)).primeFactors := by
    rw [Nat.primeFactors_prime_pow (Nat.succ_ne_zero _) hp]
    exact mem_singleton_self _
  have heven := (sum_two_squares_iff_even_exponents _).mp rep p hmem hmod
  rw [Nat.factorization_pow_self hp] at heven
  exact Nat.not_even_iff_odd.mpr ⟨i, rfl⟩ heven

/-- At two and the inert primes we can bound each convolution term separately. -/
private theorem conv_le_nonsplit_prime {p : ℕ} (hp : p.Prime)
    (h : p = 2 ∨ HMod.hMod p 4 = 3) (k : ℕ) :
    (b * b) (p ^ k) ≤ (squareOrTwiceSquare * (ζ * chi4)) (p ^ k) := by
  have bounds (j : ℕ) :
      b (p ^ j) ≤ squareOrTwiceSquare (p ^ j) ∧ b (p ^ j) ≤ (ζ * chi4) (p ^ j) := by
    rw [zeta_chi4_prime_pow hp]
    rcases h with rfl | h
    · have sq : squareOrTwiceSquare (2 ^ j) = 1 := by
        rw [squareOrTwiceSquare_apply, ite_eq_left]
        refine ⟨pow_ne_zero j hp.ne_zero, ?_⟩
        rcases Nat.even_or_odd j with hj | ⟨i, rfl⟩
        · exact Or.inl (hj.isSquare_pow _)
        · exact Or.inr ⟨2 ^ i, by rw [pow_succ', mul_comm 2 i, pow_mul]⟩
      have chi : chi4 2 = 0 := by
        norm_num [chi4_apply, ZMod.χ₄_nat_eq_if_mod_four]
      rw [sq, chi, sum_range_succ']
      simpa using b_le_one (2 ^ j)
    · rw [chi4_apply, ZMod.χ₄_nat_three_mod_four h, Int.cast_neg, Int.cast_one,
        ← Fin.sum_univ_eq_sum_range (fun i => (-1 : ℝ) ^ i), Fin.sum_neg_one_pow]
      simp only [Nat.even_add_one, ite_not]
      by_cases hj : Even j
      · have sq : squareOrTwiceSquare (p ^ j) = 1 := by
          rw [squareOrTwiceSquare_apply,
            ite_eq_left ⟨pow_ne_zero j hp.ne_zero, Or.inl (hj.isSquare_pow _)⟩]
        rw [sq, ite_eq_left hj]
        exact ⟨b_le_one _, b_le_one _⟩
      · rw [b_inert_prime_pow_eq_zero_of_odd hp h (Nat.not_even_iff_odd.mp hj), ite_eq_right hj]
        exact ⟨squareOrTwiceSquare_nonneg _, le_rfl⟩
  rw [convolution_prime_pow b b hp, convolution_prime_pow squareOrTwiceSquare _ hp]
  exact sum_le_sum fun i _ =>
    mul_le_mul (bounds i).1 (bounds (k - i)).2 (b_nonneg _) (squareOrTwiceSquare_nonneg _)

/-- Bound the ordered factorizations of n into two positive sums of two squares. -/
theorem conv_le (n : ℕ) :
    (b * b) n ≤ (squareOrTwiceSquare * (ζ * chi4)) n := by
  by_cases hn : n = 0
  · simp [hn]
  have hl := b_multiplicative.mul b_multiplicative
  have hr := squareOrTwiceSquare_multiplicative.mul
    (isMultiplicative_zeta.natCast.mul chi4_multiplicative)
  rw [hl.multiplicative_factorization _ hn, hr.multiplicative_factorization _ hn]
  refine prod_le_prod₀ (fun p _ => ?_) (fun p hmem => ?_)
  · simp only [ArithmeticFunction.mul_apply]
    exact sum_nonneg fun _ _ => mul_nonneg (b_nonneg _) (b_nonneg _)
  · have hp : p.Prime := Nat.prime_of_mem_primeFactors hmem
    rcases hp.eq_two_or_odd with h | h
    · exact conv_le_nonsplit_prime hp (Or.inl h) _
    rcases Nat.odd_mod_four_iff.mp h with h | h
    · exact conv_le_split_prime hp h _
    · exact conv_le_nonsplit_prime hp (Or.inr h) _

/-! ## A harmonic sum bounded by a square root of a logarithm -/

/-- Dropping the scale and the cutoff on the squares gives a finite initial sum of ζ(2). -/
private theorem scaled_squares_harmonic_le (X a : ℕ) (ha : 0 < a) :
    (∑ n ∈ Icc 1 X with (∃ k : ℕ, n = a * k ^ 2), (n : ℝ)⁻¹) ≤ 2 := by
  let f : ℕ → ℕ := fun k => a * k ^ 2
  have hf : Function.Injective f := fun k l h =>
    (sq_eq_sq₀ (Nat.zero_le k) (Nat.zero_le l)).mp (mul_left_cancel₀ ha.ne' h)
  have hsub : (Icc 1 X).filter (fun n => ∃ k : ℕ, n = a * k ^ 2) ⊆
      (Ioo 0 (X + 1)).image f := by
    intro n hn
    obtain ⟨hn, k, rfl⟩ := mem_filter.mp hn
    obtain ⟨hlo, hhi⟩ := mem_Icc.mp hn
    refine mem_image.mpr ⟨k, mem_Ioo.mpr ⟨?_, ?_⟩, rfl⟩
    · exact Nat.pos_of_ne_zero (by rintro rfl; simp at hlo)
    · exact Nat.lt_succ_of_le ((Nat.le_self_pow (by decide : 2 ≠ 0) k).trans
        ((Nat.le_mul_of_pos_left _ ha).trans hhi))
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans ?_
  rw [sum_image hf.injOn]
  have hseries : (∑ k ∈ Ioo 0 (X + 1), ((k : ℝ) ^ 2)⁻¹) ≤ 2 := by
    simpa using sum_Ioo_inv_sq_le (α := ℝ) 0 (X + 1)
  refine le_trans (sum_le_sum fun k hk => ?_) hseries
  have hk₀ := (mem_Ioo.mp hk).1
  apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
  exact_mod_cast Nat.le_mul_of_pos_left (k ^ 2) ha

theorem squareOrTwiceSquare_harmonic_le (X : ℕ) :
    (∑ n ∈ Icc 1 X, squareOrTwiceSquare n / n) ≤ 4 := by
  have h := add_le_add (scaled_squares_harmonic_le X 1 (by decide))
    (scaled_squares_harmonic_le X 2 (by decide))
  rw [sum_filter, sum_filter, ← sum_add_distrib] at h
  refine le_trans (sum_le_sum fun n hn => ?_) (h.trans (by norm_num))
  rw [squareOrTwiceSquare_apply, ite_div, one_div, zero_div]
  split
  · rename_i hsq
    rcases hsq.2 with hsq | htwice
    · obtain ⟨k, hk⟩ := hsq.exists_sq
      rw [ite_eq_left (show ∃ k : ℕ, n = 1 * k ^ 2 from ⟨k, by simpa using hk⟩)]
      exact le_add_of_nonneg_right (by positivity)
    · rw [ite_eq_left htwice]
      exact le_add_of_nonneg_left (by positivity)
  · positivity

/-- Divide the convolution by the product before summing. -/
theorem sum_conv_div (X : ℕ) (f g : ArithmeticFunction ℝ) :
    (∑ n ∈ Icc 1 X, (f * g) n / n) =
      ∑ i ∈ Icc 1 X, f i / i * (∑ j ∈ Icc 1 (X / i), g j / j) := by
  let reciprocal (a : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
    ⟨fun n => a n / n, by simp⟩
  have h := sum_Ioc_mul_eq_sum_sum (reciprocal f) (reciprocal g) X
  simp only [← Icc_add_one_left_eq_Ioc, zero_add] at h
  refine Eq.trans ?_ h
  refine sum_congr rfl fun n _ => ?_
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply, Finset.sum_div]
  refine sum_congr rfl fun p hp => ?_
  change _ = f p.1 / p.1 * (g p.2 / p.2)
  rw [← (Nat.mem_divisorsAntidiagonal.mp hp).1, Nat.cast_mul, div_mul_div_comm]

/-- Apart from the first term, each positive term cancels against a preceding negative term. -/
theorem chi4_harmonic_le (X : ℕ) :
    (∑ n ∈ Icc 1 X, chi4 n / n) ≤ 1 := by
  induction X using Nat.strong_induction_on with
  | ind X ih =>
    by_cases hX : X ≤ 1
    · interval_cases X <;> norm_num [chi4_apply]
    by_cases hpos : HMod.hMod X 4 = 1
    · obtain ⟨k, rfl⟩ : ∃ k, X = k + 3 := ⟨X - 3, by omega⟩
      rw [sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega),
        sum_Icc_succ_top (by omega)]
      have h₁ : chi4 (k + 1) = -1 := by
        rw [chi4_apply, ZMod.χ₄_nat_three_mod_four (by omega)]
        norm_num
      have h₂ : chi4 (k + 2) = 0 := by
        rw [chi4_apply, ZMod.χ₄_nat_eq_if_mod_four, ite_eq_left (by omega)]
        simp
      have h₃ : chi4 (k + 3) = 1 := by
        rw [chi4_apply, ZMod.χ₄_nat_one_mod_four hpos]
        norm_num
      rw [h₁, h₂, h₃, zero_div, add_zero, neg_div]
      have hfrac : 1 / (↑(k + 3) : ℝ) ≤ 1 / ↑(k + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : k + 1 ≤ k + 3))
      linarith [ih k (by omega)]
    · obtain ⟨k, rfl⟩ : ∃ k, X = k + 1 := ⟨X - 1, by omega⟩
      have hnonpos : chi4 (k + 1) ≤ 0 := by
        rw [chi4_apply, ZMod.χ₄_nat_eq_if_mod_four, ite_eq_right hpos]
        split <;> norm_num
      rw [sum_Icc_succ_top (by omega)]
      exact (add_le_of_nonpos_right
        (div_nonpos_of_nonpos_of_nonneg hnonpos (by positivity))).trans (ih k (by omega))

/-- Summing the character first leaves an ordinary harmonic number. -/
theorem zeta_chi4_harmonic_le {Y X : ℕ} (hYX : Y ≤ X) :
    (∑ n ∈ Icc 1 Y, (ζ * chi4) n / n) ≤ (harmonic X : ℝ) := by
  rw [sum_conv_div, harmonic_eq_sum_Icc, Rat.cast_sum]
  simp only [Rat.cast_inv, Rat.cast_natCast]
  refine le_trans (b := ∑ n ∈ Icc 1 Y, (n : ℝ)⁻¹) ?_ ?_
  · refine sum_le_sum fun n hn => ?_
    rw [ArithmeticFunction.natCoe_apply, zeta_apply_ne (Nat.ne_of_gt (mem_Icc.mp hn).1),
      Nat.cast_one, one_div]
    exact mul_le_of_le_one_right (by positivity) (chi4_harmonic_le _)
  · exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hYX)
      (fun _ _ _ => by positivity)

/-- Restricting the hyperbola i j ≤ X² to the box 1 ≤ i,j ≤ X gives a lower bound. -/
theorem harmonic_sq_le_conv (X : ℕ) :
    (∑ n ∈ Icc 1 X, b n / n) ^ 2 ≤ ∑ n ∈ Icc 1 (X ^ 2), (b * b) n / n := by
  rw [sum_conv_div, sq, sum_mul]
  have hnonneg (n : ℕ) : 0 ≤ b n / n := div_nonneg (b_nonneg n) (by positivity)
  refine le_trans (b := ∑ i ∈ Icc 1 X, b i / i *
    (∑ j ∈ Icc 1 (X ^ 2 / i), b j / j)) ?_ ?_
  · refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hnonneg i)
    obtain ⟨hi, hiX⟩ := mem_Icc.mp hi
    have hdiv : X ≤ X ^ 2 / i := (Nat.le_div_iff_mul_le hi).mpr (by
      rw [sq]
      exact Nat.mul_le_mul_left _ hiX)
    exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hdiv)
      (fun j _ _ => hnonneg j)
  · exact sum_le_sum_of_subset_of_nonneg
      (Icc_subset_Icc_right (Nat.le_self_pow (by decide : (2 : ℕ) ≠ 0) X))
      (fun i _ _ => mul_nonneg (hnonneg i) (sum_nonneg fun j _ => hnonneg j))

private theorem conv_harmonic_le (X : ℕ) :
    (∑ n ∈ Icc 1 X, (b * b) n / n) ≤ 4 * (harmonic X : ℝ) := by
  have hH : 0 ≤ (harmonic X : ℝ) := by
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    exact sum_nonneg fun _ _ => by positivity
  calc
    _ ≤ ∑ n ∈ Icc 1 X, (squareOrTwiceSquare * (ζ * chi4)) n / n :=
      sum_le_sum fun n _ => div_le_div_of_nonneg_right (conv_le n) (by positivity)
    _ ≤ (∑ n ∈ Icc 1 X, squareOrTwiceSquare n / n) * (harmonic X : ℝ) := by
      rw [sum_conv_div, sum_mul]
      refine sum_le_sum fun n _ => mul_le_mul_of_nonneg_left ?_
        (div_nonneg (squareOrTwiceSquare_nonneg n) (by positivity))
      exact zeta_chi4_harmonic_le (Nat.div_le_self X n)
    _ ≤ _ := mul_le_mul_of_nonneg_right (squareOrTwiceSquare_harmonic_le X) hH

/-- The two factors in the convolution give a square root of a logarithm. -/
theorem harmonic_le :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      (∑ n ∈ Icc 1 X, b n / n) ≤ C * Real.sqrt (Real.log X) := by
  -- For X ≥ 2, 4 H(X²) ≤ 4 (1 + 2 log X) ≤ 16 log X, giving the coefficient √16 = 4.
  refine ⟨4, by norm_num, fun X hX => ?_⟩
  have hlog : 1 ≤ 2 * Real.log X := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (show 2 ≤ (X : ℝ) by exact_mod_cast hX)
    linarith [Real.log_two_gt_d9]
  have hH := harmonic_le_one_add_log (X ^ 2)
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at hH
  have hsq := (harmonic_sq_le_conv X).trans (conv_harmonic_le (X ^ 2))
  refine le_trans (Real.le_sqrt_of_sq_le (hsq.trans (show
    4 * (harmonic (X ^ 2) : ℝ) ≤ 4 ^ 2 * Real.log X by linarith))) ?_
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4 ^ 2), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]

/-! ## Removing the reciprocal weight with the von Mangoldt function -/

/-- Each pair of consecutive powers contributes at least one square. -/
private theorem twice_sum_b_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (k : ℝ) ≤ 2 * ∑ j ∈ range k, b (p ^ j) := by
  have hsquare {j : ℕ} (heven : Even j) : b (p ^ j) = 1 := by
    rw [b_apply, ite_eq_left]
    refine ⟨pow_ne_zero _ hp.ne_zero, ?_⟩
    obtain ⟨i, rfl⟩ := heven
    exact ⟨p ^ i, 0, by simp [pow_add, pow_two]⟩
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => norm_num [b_multiplicative.map_one]
  | more k ih _ =>
    rw [sum_range_succ, sum_range_succ]
    push_cast
    by_cases h : Even k
    · rw [hsquare h]
      linarith [b_nonneg (p ^ (k + 1))]
    · rw [hsquare (Nat.even_add_one.mpr h)]
      linarith [b_nonneg (p ^ k)]

/-- For each proper divisor d of p^k, its complement p^k / d has Mangoldt weight log p. -/
theorem log_bound_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    b (p ^ k) * Real.log ↑(p ^ k) ≤ 2 * (Λ * b) (p ^ k) := by
  have hconv : (Λ * b) (p ^ k) = Real.log p * ∑ j ∈ range k, b (p ^ j) := by
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal' (fun i j => Λ i * b j),
      Nat.sum_divisors_prime_pow hp, sum_range_succ, Nat.div_self (pow_pos hp.pos _),
      vonMangoldt_apply_one, zero_mul, add_zero, mul_sum]
    apply sum_congr rfl
    intro j hj
    have hjk := mem_range.mp hj
    rw [Nat.pow_div hjk.le hp.pos, vonMangoldt_apply_pow (Nat.sub_ne_zero_of_lt hjk),
      vonMangoldt_apply_prime hp]
  have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.one_le)
  rw [Nat.cast_pow, Real.log_pow, hconv]
  calc
    b (p ^ k) * (k * Real.log p) ≤ k * Real.log p :=
      mul_le_of_le_one_left (by positivity) (b_le_one _)
    _ ≤ (2 * ∑ j ∈ range k, b (p ^ j)) * Real.log p :=
      mul_le_mul_of_nonneg_right (twice_sum_b_prime_pow hp k) hlog
    _ = 2 * (Real.log p * ∑ j ∈ range k, b (p ^ j)) := by ring

private theorem weighted_divisors (n : ℕ) :
    (Λ * b) n = ∑ d ∈ n.divisors with IsPrimePow d, Λ d * b (n / d) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun x y => Λ x * b y)]
  refine (sum_subset (filter_subset _ _) ?_).symm
  intro d hd hd'
  rw [vonMangoldt_eq_zero_iff.mpr (fun h => hd' (mem_filter.mpr ⟨hd, h⟩)), zero_mul]

/-- Prime powers dividing a product of coprime integers belong to exactly one side. -/
private theorem weighted_divisors_mul {m n : ℕ} (h : m.Coprime n) :
    (Λ * b) (m * n) = (Λ * b) m * b n + b m * (Λ * b) n := by
  rw [weighted_divisors, weighted_divisors, weighted_divisors,
    Nat.mul_divisors_filter_prime_pow h, filter_union,
    sum_union (Nat.disjoint_divisors_filter_isPrimePow h), sum_mul, mul_sum]
  congr 1
  · refine sum_congr rfl fun d hd => ?_
    have hdv := (Nat.mem_divisors.mp (mem_filter.mp hd).1).1
    rw [Nat.mul_div_right_comm hdv, b_multiplicative.map_mul_of_coprime
      (h.of_dvd_left (Nat.div_dvd_of_dvd hdv)), mul_assoc]
  · refine sum_congr rfl fun d hd => ?_
    have hdv := (Nat.mem_divisors.mp (mem_filter.mp hd).1).1
    rw [Nat.mul_div_assoc m hdv, b_multiplicative.map_mul_of_coprime
      (h.of_dvd_right (Nat.div_dvd_of_dvd hdv)), mul_left_comm]

/-- The prime power inequality propagates to products by a Leibniz rule. -/
theorem log_bound (x : ℕ) : b x * Real.log x ≤ 2 * (Λ * b) x := by
  refine Nat.recOnPrimeCoprime (by simp) (fun p k hp => log_bound_prime_pow hp k) ?_ x
  intro m n hm hn hmn ih₁ ih₂
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
    b_multiplicative.map_mul_of_coprime hmn, weighted_divisors_mul hmn]
  linarith only [mul_le_mul_of_nonneg_right ih₁ (b_nonneg n),
    mul_le_mul_of_nonneg_left ih₂ (b_nonneg m)]

/-- Sum first over prime powers, then apply Chebyshev's upper bound for ψ. -/
theorem sum_conv_le (X : ℕ) :
    (∑ n ∈ Icc 1 X, (Λ * b) n) ≤
      (Real.log 4 + 4) * X * (∑ i ∈ Icc 1 X, b i / i) := by
  rw [show Icc 1 X = Ioc 0 X from Icc_add_one_left_eq_Ioc 0 X,
    mul_comm Λ b, sum_Ioc_mul_eq_sum_sum, mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hψ := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg (α := ℝ) (X / i))
  rw [Chebyshev.psi, Nat.floor_natCast] at hψ
  calc
    _ ≤ b i * ((Real.log 4 + 4) * ((X : ℝ) / i)) :=
      mul_le_mul_of_nonneg_left (hψ.trans
        (mul_le_mul_of_nonneg_left Nat.cast_div_le (by positivity))) (b_nonneg i)
    _ = _ := by ring

/-- Use log(X/n) ≤ X/n before summing, so both terms involve the same harmonic sum. -/
private theorem count_mul_log_aux (X : ℕ) (hX : 2 ≤ X) :
    (∑ n ∈ Icc 1 X, b n) * Real.log X ≤
      2 * (∑ n ∈ Icc 1 X, (Λ * b) n) + X * (∑ n ∈ Icc 1 X, b n / n) := by
  rw [sum_mul, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun n hn => ?_
  have hn₀ : 0 < n := (mem_Icc.mp hn).1
  have h := Real.log_le_self (show 0 ≤ (X : ℝ) / n by positivity)
  rw [Real.log_div (by positivity) (by positivity)] at h
  calc
    _ ≤ b n * (Real.log n + X / n) :=
      mul_le_mul_of_nonneg_left (by linarith) (b_nonneg n)
    _ = b n * Real.log n + X * (b n / n) := by ring
    _ ≤ _ := add_le_add_left (log_bound n) _

theorem count_mul_log_le :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      (∑ n ∈ Icc 1 X, b n) * Real.log X ≤ C * (X : ℝ) * Real.sqrt (Real.log X) := by
  obtain ⟨C, hC, hH⟩ := harmonic_le
  have hlog : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  refine ⟨(2 * (Real.log 4 + 4) + 1) * C, by positivity, fun X hX => ?_⟩
  calc
    _ ≤ (2 * (Real.log 4 + 4) + 1) * X * (∑ i ∈ Icc 1 X, b i / i) := by
      linarith only [count_mul_log_aux X hX, sum_conv_le X]
    _ ≤ (2 * (Real.log 4 + 4) + 1) * X * (C * Real.sqrt (Real.log X)) :=
      mul_le_mul_of_nonneg_left (hH X hX) (by positivity)
    _ = _ := by ring

end Erdos661.TwoSq

namespace Erdos661

open Finset TwoSq
open scoped Classical

/-- The bound includes 0. The contribution from 1 absorbs this extra term. -/
theorem sumTwoSquares_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      (#((range (X + 1)).filter fun k => ∃ a b : ℕ, k = a ^ 2 + b ^ 2) : ℝ) ≤
        C * (X : ℝ) / Real.sqrt (Real.log X) := by
  obtain ⟨C, hC, hcount⟩ := TwoSq.count_mul_log_le
  refine ⟨2 * C, by positivity, fun X hX => ?_⟩
  let rep := fun k : ℕ => ∃ i j : ℕ, k = i ^ 2 + j ^ 2
  have count : (#((Icc 1 X).filter rep) : ℝ) = ∑ n ∈ Icc 1 X, b n := by
    rw [← Finset.sum_boole]
    refine sum_congr rfl fun n hn => ?_
    have hn' : n ≠ 0 := Nat.ne_of_gt (mem_Icc.mp hn).1
    simp [b_apply, hn']
  have one : (1 : ℝ) ≤ ∑ n ∈ Icc 1 X, b n := by
    rw [← count]
    have hmem : 1 ∈ (Icc 1 X).filter rep :=
      mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, by omega⟩, 1, 0, by decide⟩
    exact_mod_cast card_pos.mpr ⟨1, hmem⟩
  have hlog : 0 < Real.log X := Real.log_pos (by exact_mod_cast hX)
  have hs := Real.sqrt_pos.mpr hlog
  have bound : (∑ n ∈ Icc 1 X, b n) * Real.sqrt (Real.log X) ≤ C * X := by
    apply le_of_mul_le_mul_right _ hs
    rw [mul_assoc, ← sq, Real.sq_sqrt hlog.le]
    exact hcount X hX
  have interval : range (X + 1) = insert 0 (Icc 1 X) := by
    ext k
    simp only [mem_range, mem_insert, mem_Icc]
    omega
  have zero : rep 0 := ⟨0, 0, by decide⟩
  have absent : 0 ∉ (Icc 1 X).filter rep := by simp
  change (#((range (X + 1)).filter rep) : ℝ) ≤ _
  rw [interval, filter_insert, ite_eq_left zero, card_insert_of_notMem absent, Nat.cast_add,
    Nat.cast_one, count, le_div_iff₀ hs]
  calc
    _ ≤ (2 * ∑ n ∈ Icc 1 X, b n) * Real.sqrt (Real.log X) :=
      mul_le_mul_of_nonneg_right (by linarith) hs.le
    _ ≤ _ := by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left bound (by norm_num)

end Erdos661


open Filter Finset EuclideanGeometry

namespace Erdos661


variable {X : Type*} [MetricSpace X]

/-- The set of distances $d(x, y)$ with $x \in A$ and $y \in B$. -/
noncomputable def crossDistanceSet (A B : Finset X) : Finset ℝ :=
  (A ×ˢ B).image fun p : X × X => dist p.1 p.2

variable (X) in
/-- The minimal number of distinct distances $d(x_i, y_j)$ over all choices of $2n$ distinct
points $x_1, \ldots, x_n, y_1, \ldots, y_n$ in `X`.

The $x_i$ form a set `A` of $n$ points, the $y_j$ form a set `B` of $n$ points, and `A` and `B`
are disjoint, so all $2n$ points are distinct.
If `X` has fewer than $2n$ points, there are no candidates and Lean uses `sInf (∅ : Set ℕ) = 0`. -/
noncomputable def minimalCrossDistances (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ A B : Finset X, #A = n ∧ #B = n ∧ Disjoint A B ∧
    #(crossDistanceSet A B) = m}

/-- Count distances between distinct points so the diagonal does not contribute zero. -/
noncomputable def distinctDistances (points : Finset X) : ℕ :=
  #(points.offDiag.image fun p : X × X => dist p.1 p.2)

variable (X) in
/-- The minimum over one set of $n$ points, with no colouring.
If `X` has fewer than $n$ points, there are no candidates and Lean uses `sInf (∅ : Set ℕ) = 0`. -/
noncomputable def minimalDistinctDistances (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ points : Finset X, #points = n ∧ distinctDistances points = m}

/--
Every split of a set of $2n$ points into two halves of $n$ points gives a configuration for
$F(n)$, and the distances between the halves are among the distances of the whole set. Hence
$F(n) \leq f(2n)$, where $f(2n)$ is the minimal number of distinct distances determined by $2n$
points in $\mathbb{R}^2$.
-/
theorem erdos_661.variants.le_minimalDistinctDistances (n : ℕ) :
    minimalCrossDistances Cross661.Plane n ≤ minimalDistinctDistances Cross661.Plane (2 * n) := by
  obtain ⟨P, hP⟩ := Infinite.exists_subset_card_eq Cross661.Plane (2 * n)
  obtain ⟨Q, hQ, hQm⟩ := Nat.sInf_mem (s := {m | ∃ points : Finset Cross661.Plane, #points = 2 * n ∧
    distinctDistances points = m}) ⟨_, P, hP, rfl⟩
  obtain ⟨A, hAQ, hA⟩ := Finset.exists_subset_card_eq (show n ≤ #Q by omega)
  have hB : #(Q \ A) = n := by
    rw [Finset.card_sdiff_of_subset hAQ]
    omega
  have h1 : minimalCrossDistances Cross661.Plane n ≤ #(crossDistanceSet A (Q \ A)) :=
    Nat.sInf_le ⟨A, Q \ A, hA, hB, Finset.disjoint_sdiff, rfl⟩
  refine h1.trans (le_of_le_of_eq (Finset.card_le_card fun d hd => ?_) hQm)
  obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.1 hd
  obtain ⟨hx, hy⟩ := Finset.mem_product.1 hxy
  obtain ⟨hyQ, hyA⟩ := Finset.mem_sdiff.1 hy
  exact Finset.mem_image.2 ⟨(x, y), Finset.mem_offDiag.2 ⟨hAQ hx, hyQ, fun h => hyA (h ▸ hx)⟩,
    rfl⟩

section GridBounds

open scoped Classical

private noncomputable def gridPoint (p : ℕ × ℕ) : Cross661.Plane := !₂[(p.1 : ℝ), (p.2 : ℝ)]

private lemma gridPoint_injective : Function.Injective gridPoint := by
  intro p q h
  apply Prod.ext
  · exact Nat.cast_injective (R := ℝ) (congrArg (fun x : Cross661.Plane => x 0) h)
  · exact Nat.cast_injective (R := ℝ) (congrArg (fun x : Cross661.Plane => x 1) h)

private lemma gridPoint_dist (p q : ℕ × ℕ) :
    dist (gridPoint p) (gridPoint q) =
      Real.sqrt ((Nat.dist p.1 q.1 ^ 2 + Nat.dist p.2 q.2 ^ 2 : ℕ) : ℝ) := by
  have cast_dist (i j : ℕ) : (Nat.dist i j : ℝ) = dist (i : ℝ) j := by
    rw [Nat.dist_eq_max_sub_min, Nat.cast_sub min_le_max, Nat.cast_max, Nat.cast_min,
      max_sub_min_eq_abs, abs_sub_comm, Real.dist_eq]
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Nat.cast_add,
    Nat.cast_pow, Nat.cast_pow, cast_dist, cast_dist]
  rfl

/-- A grid with coordinates from 0 through ⌊√m⌋ has room for m points.
Each coordinate contributes at most m to any squared distance. -/
theorem minimalDistinctDistances_le_sumTwoSquares (m : ℕ) :
    minimalDistinctDistances Cross661.Plane m ≤
      #((range (2 * m + 1)).filter fun k => ∃ a b : ℕ, k = a ^ 2 + b ^ 2) := by
  let coords := range (m.sqrt + 1)
  let grid := (coords ×ˢ coords).image gridPoint
  have hgrid : m ≤ #grid := by
    rw [card_image_of_injective _ gridPoint_injective, card_product, card_range]
    exact (Nat.lt_succ_sqrt m).le
  obtain ⟨P, hP, hcard⟩ := Finset.exists_subset_card_eq hgrid
  have hmin : minimalDistinctDistances Cross661.Plane m ≤ distinctDistances P :=
    Nat.sInf_le ⟨P, hcard, rfl⟩
  have hcoord {i j : ℕ} (hi : i ∈ coords) (hj : j ∈ coords) : Nat.dist i j ^ 2 ≤ m := by
    have hmax : max i j ≤ m.sqrt :=
      max_le (Nat.le_of_lt_succ (mem_range.mp hi)) (Nat.le_of_lt_succ (mem_range.mp hj))
    rw [Nat.dist_eq_max_sub_min]
    exact (Nat.pow_le_pow_left ((Nat.sub_le _ _).trans hmax) 2).trans (Nat.sqrt_le' m)
  refine hmin.trans (le_trans ?_ (card_image_le (f := fun k : ℕ => Real.sqrt k)))
  apply card_le_card
  intro d hd
  obtain ⟨⟨x, y⟩, hxy, rfl⟩ := mem_image.mp hd
  obtain ⟨hx, hy, _⟩ := mem_offDiag.mp hxy
  obtain ⟨p, hp, rfl⟩ := mem_image.mp (hP hx)
  obtain ⟨q, hq, rfl⟩ := mem_image.mp (hP hy)
  obtain ⟨hp₁, hp₂⟩ := mem_product.mp hp
  obtain ⟨hq₁, hq₂⟩ := mem_product.mp hq
  refine mem_image.mpr ⟨_, mem_filter.mpr ⟨mem_range.mpr ?_, ⟨_, _, rfl⟩⟩,
    (gridPoint_dist p q).symm⟩
  rw [two_mul]
  exact Nat.lt_succ_of_le (Nat.add_le_add (hcoord hp₁ hq₁) (hcoord hp₂ hq₂))

/-- Choose $2n$ points from the grid above with $m = 2n$. Each squared distance is
a sum of two squares bounded by $4n$. Counting these sums bounds the one-set minimum. -/
theorem erdos_661.variants.grid_upper_bound_one_set :
    (fun n => (minimalDistinctDistances Cross661.Plane (2 * n) : ℝ)) =O[atTop]
      (fun (n : ℕ) => (n : ℝ) / (n : ℝ).log.sqrt) := by
  obtain ⟨C, hC, hcount⟩ := sumTwoSquares_upper
  refine Asymptotics.IsBigO.of_bound (4 * C) ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
  have hlog : 0 < Real.sqrt (Real.log n) := Real.sqrt_pos.mpr (Real.log_pos hn')
  have harg : (n : ℝ) ≤ 4 * n := by linarith
  have hroot := Real.sqrt_le_sqrt (Real.log_le_log (by positivity) harg)
  have hbound := (Nat.cast_le (α := ℝ)).mpr (minimalDistinctDistances_le_sumTwoSquares (2 * n))
  rw [show 2 * (2 * n) = 4 * n by omega] at hbound
  have hdist := hbound.trans (hcount (4 * n) (by omega))
  push_cast at hdist
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  refine hdist.trans ?_
  calc
    C * (4 * n) / Real.sqrt (Real.log (4 * n)) ≤ C * (4 * n) / Real.sqrt (Real.log n) :=
      div_le_div_of_nonneg_left (by positivity) hlog hroot
    _ = 4 * C * ((n : ℝ) / Real.sqrt (Real.log n)) := by ring

/--
The $2n$ points chosen from the grid above determine, by [Er46],
$O(n / \sqrt{\log n})$ distinct distances. Splitting them into two halves of $n$ points shows
that $F(n) = O(n / \sqrt{\log n})$. So the question is whether this trivial bound can be
improved by more than a constant factor.
-/
theorem erdos_661.variants.grid_upper_bound :
    (fun n => (minimalCrossDistances Cross661.Plane n : ℝ)) =O[atTop]
      (fun (n : ℕ) => (n : ℝ) / (n : ℝ).log.sqrt) := by
  refine Asymptotics.IsBigO.trans (Asymptotics.IsBigO.of_bound' ?_)
    erdos_661.variants.grid_upper_bound_one_set
  filter_upwards with n
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact_mod_cast erdos_661.variants.le_minimalDistinctDistances n

end GridBounds

end Erdos661

/- Specialise the grid estimate to the exact minimum of the problem. -/
namespace Cross661

theorem grid_upper :
    (fun n : ℕ => (minimum n : ℝ)) =O[atTop] bench :=
  Erdos661.erdos_661.variants.grid_upper_bound

open Erdos89 Erdos89.Progress.CrossHeight Erdos89.Rotation.Signal.Wide.Terminal.Rebox

theorem sharp_order :
    (fun n : ℕ => (minimum n : ℝ)) =Θ[atTop] bench := by
  refine grid_upper.antisymm ?_
  have hb := PairIteration.lower_bound (δ := exponent / 2) (by norm_num [exponent])
    pair_start (by
      rw [show 2 * (exponent / 2) = exponent by ring]
      exact cross_box_improvement) (by
      rw [show 2 * (exponent / 2) = exponent by ring]
      exact pair_finish)
  obtain ⟨c,hc,hm⟩ := hb
  refine Asymptotics.IsBigO.of_bound (1 / c) ?_
  have h₂ : Tendsto (fun n : ℕ => n+n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right n n) tendsto_id
  filter_upwards [h₂.eventually hm,eventually_ge_atTop 2] with n hh hn
  obtain ⟨U,V,hu,hv,hs,he⟩ := Cross661.attain_complex n
  have hu' : (U ∪ V).card = n+n := by rw [card_union_of_disjoint hs,hu,hv]
  have hlb := hh U V hu' hs (hu.trans hv.symm)
  unfold PairIteration.cost L at hlb
  rw [he,hu',Nat.cast_add] at hlb
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0 : ℝ) < n := by linarith
  have hl : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have ht : Real.sqrt (Real.log (2 * ((n : ℝ) + n))) ≤ 2 * Real.sqrt (Real.log n) := by
    have hlog := Real.log_le_log (show (0:ℝ) < 2 * ((n:ℝ) + n) by positivity)
      (show 2 * ((n:ℝ) + n) ≤ (n:ℝ)^4 by
        nlinarith [mul_le_mul_of_nonneg_right (show (4:ℝ) ≤ (n:ℝ)^2 by nlinarith)
          (show (0:ℝ) ≤ (n:ℝ)^2 by positivity)])
    rw [Real.log_pow] at hlog
    refine (Real.sqrt_le_sqrt hlog).trans_eq ?_
    rw [Real.sqrt_mul (by positivity)]
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
    norm_num [h4]
  have hlo : c * bench n < (minimum n : ℝ) := by
    unfold bench
    rw [← mul_div_assoc,div_lt_iff₀ (Real.sqrt_pos.mpr hl)]
    linarith only [hlb,mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) (minimum n))]
  have hn0 : 0 ≤ bench n := by unfold bench; positivity
  rw [Real.norm_of_nonneg hn0, Real.norm_of_nonneg (Nat.cast_nonneg _), one_div,
      le_inv_mul_iff₀ hc]
  exact hlo.le

end Cross661

#print axioms Cross661.grid_upper
#print axioms Cross661.sharp_order
