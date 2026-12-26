module

public import Mathlib

@[expose] public section

open Real Complex Set

namespace P256.TwoWave

lemma abs_le_one_of_sq {α β : ℝ} (h : α ^ 2 + β ^ 2 = 1) : |β| ≤ 1 := by
  rw [abs_le]; constructor <;> nlinarith [sq_nonneg α, sq_nonneg (β + 1), sq_nonneg (β - 1)]

/-- Distinct integer points are at distance at least one. -/
lemma int_sep {p q : ℤ × ℤ} (hpq : p ≠ q) :
    (1:ℝ) ≤ ((p.1 : ℝ) - q.1) ^ 2 + ((p.2 : ℝ) - q.2) ^ 2 := by
  have : (1:ℤ) ≤ (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 := by
    by_contra hc
    push_neg at hc
    have h1 : (p.1 - q.1) ^ 2 = 0 := by nlinarith [sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2)]
    have h2 : (p.2 - q.2) ^ 2 = 0 := by nlinarith [sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2)]
    have e1 : p.1 = q.1 := by have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h1; linarith
    have e2 : p.2 = q.2 := by have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2; linarith
    exact hpq (Prod.ext e1 e2)
  exact_mod_cast this

end P256.TwoWave
