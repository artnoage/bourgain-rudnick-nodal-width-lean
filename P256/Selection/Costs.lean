module

public import P256.Selection.Coefficients

@[expose] public section

/-!
# Absorbing the cost of moment inversion
The small factors required by (E) and (H) both follow from a single logarithmic bound.
-/

noncomputable section

open Real Filter

namespace P256.Selection

/-- The factor 1024 leaves room for both Gaussian errors. -/
theorem moment_budget_eventually {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ lam : ℝ in atTop, ∀ m : ℕ, (m : ℝ) ≤ lam ^ (ε / 192) →
      (m : ℝ) * log lam ≤ lam ^ (ε / 32) / 1024 := by
  have hp : (0 : ℝ) < ε / 32 - ε / 192 := by linarith
  filter_upwards [(isLittleO_log_rpow_atTop hp).bound (c := 1 / 1024) (by norm_num),
    eventually_ge_atTop (1 : ℝ)] with lam h hl
  intro m hm
  have hl' : 0 < lam := zero_lt_one.trans_le hl
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hl),
    abs_of_pos (Real.rpow_pos_of_pos hl' _)] at h
  calc
    _ ≤ lam ^ (ε / 192) * (1 / 1024 * lam ^ (ε / 32 - ε / 192)) :=
      mul_le_mul hm h (log_nonneg hl) (by positivity)
    _ = _ := by
      rw [mul_left_comm, ← rpow_add hl', add_sub_cancel, one_div, inv_mul_eq_div]

/-- A coarse power is enough even at the smallest allowed projected spacing. -/
theorem coeffCost_le_exp {m : ℕ} {D lam T : ℝ} (hl : 2 ≤ lam)
    (hm : 1 ≤ m) (hml : (m : ℝ) ≤ lam) (hD : 0 < D) (hDl : D ≤ lam ^ 5)
    (hb : (m : ℝ) * log lam ≤ T / 1024) :
    coeffCost m D ≤ exp (T / 64) := by
  have hl' : 1 ≤ lam := by linarith
  have hD' : 4 * D ≤ lam ^ 7 := by
    calc
      _ ≤ lam ^ 2 * lam ^ 5 := mul_le_mul (by nlinarith) hDl hD.le (by positivity)
      _ = _ := by ring
  calc
    _ ≤ lam * lam ^ 2 * (lam ^ 7) ^ (m - 1) := by
      unfold coeffCost
      gcongr
    _ ≤ lam ^ (7 * m) := by
      rw [← pow_mul, ← pow_succ', ← pow_add]
      exact pow_le_pow_right₀ hl' (by omega)
    _ ≤ exp (T / 64) := by
      rw [← Real.log_le_log_iff (by positivity) (exp_pos _), Real.log_pow, log_exp]
      push_cast
      have hnonneg := mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (log_nonneg hl')
      nlinarith

/-- The two smallness assumptions needed by the tail and group estimates. -/
theorem gaussian_cost_bounds {T K : ℝ} (hT : 512 ≤ T) (hk : 0 ≤ K)
    (hK : K ≤ exp (T / 64)) :
    (2 * π) ^ (1 / 4 : ℝ) * K * exp (-T / 16) ≤ exp (-T / 32) ∧
    Real.sqrt π * K ^ 2 * exp (-T ^ 2 / 4) ≤ 1 := by
  have h8 : 8 ≤ exp (T / 64) := by linarith [Real.add_one_le_exp (T / 64)]
  have hp : (2 * π) ^ (1 / 4 : ℝ) ≤ exp (T / 64) := by
    calc
      _ ≤ (2 * π) ^ (1 : ℝ) :=
        rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three]) (by norm_num)
      _ ≤ _ := by rw [Real.rpow_one]; linarith [Real.pi_lt_four]
  have hs : Real.sqrt π ≤ exp (T / 64) :=
    le_trans (Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Real.pi_lt_four]⟩) h8
  constructor
  · calc
      _ ≤ exp (T / 64) * exp (T / 64) * exp (-T / 16) := by gcongr
      _ = _ := by rw [← exp_add, ← exp_add]; congr 1; ring
  · calc
      _ ≤ exp (T / 64) * exp (T / 64) ^ 2 * exp (-T ^ 2 / 4) := by gcongr
      _ ≤ 1 := by
        rw [sq, ← exp_add, ← exp_add, ← exp_add, Real.exp_le_one_iff]
        nlinarith

end P256.Selection
