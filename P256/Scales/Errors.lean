module

public import P256.Scales.Geometry

@[expose] public section

/-!
# Numerical errors in the direct argument

Here `c = 1/T²` and `u = 4/T⁷`. The bound on the number of frequencies
allows the coefficient of the product error in (J) to be estimated by
`288000 / √T`. We keep the original expression in the conclusion.
-/

noncomputable section

open Real

namespace P256.Scales

structure Errors (T c u : ℝ) : Prop where
  hc : 0 < c
  hc2 : c ≤ 2 / 9
  hu : 0 < u
  hu2 : 3 * u ^ 2 ≤ 1 / 2
  hsmall : 6 * u ^ 2 + exp (-T / 32) ≤ 1 / 2
  hsmall3 : 3 * u ^ 2 + exp (-T / 32) ≤ 1 / 2
  hu4 : 4 * u ≤ 1
  hu96 : 96 * u ≤ c
  hmass : (4 * u * exp (-T / 32)) ^ 2 ≤ 1 / 2

variable {T c u σ : ℝ} {m : ℕ}

lemma errors (hT : 512 ≤ T) (hc : c = 1 / T ^ 2) (hu : u = 4 / T ^ 7) :
    Errors T c u := by
  have ht : 1 ≤ T := by linarith
  have ht' : 0 < T := by linarith
  have hu' : 0 < u := by rw [hu]; positivity
  have hc' : 0 < c := by rw [hc]; positivity
  have hc2 : c ≤ 2 / 9 := by
    rw [hc, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have h96 : 96 * u ≤ c := by
    rw [hc, hu, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ T * T ^ 2 := by gcongr; linarith
      _ = T ^ 3 := by ring
      _ ≤ 1 * T ^ 7 := by rw [one_mul]; exact pow_le_pow_right₀ ht (by decide)
  have he : exp (-T / 32) ≤ 1 / 4 := by
    rw [neg_div, Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (T / 32)])
  have hu1 : u ≤ 1 / 100 := by linarith
  have hu2 := pow_le_pow_left₀ hu'.le hu1 2
  refine ⟨hc', hc2, hu', by linarith, by linarith, by linarith [sq_nonneg u], by linarith,
    h96, ?_⟩
  have h : 4 * u * exp (-T / 32) ≤ 1 / 4 :=
    (mul_le_mul (by linarith : 4 * u ≤ 1) he (Real.exp_pos _).le (by norm_num)).trans
      (by norm_num)
  exact (pow_le_pow_left₀ (by positivity) h 2).trans (by norm_num)

lemma product_error (hT : 512 ≤ T) (hlarge : 30000000000 ≤ √T)
    (hm : (m : ℝ) ≤ T ^ (1 / 6 : ℝ)) (hc : c = 1 / T ^ 2)
    (hdiv : (m : ℝ) / σ ≤ c) (h : Errors T c u) :
    4 * √2 * (m : ℝ) * T ^ (1 / 4 : ℝ) *
      (20 * T * (33 * c) + 40 * (4 * u) + 320 * (33 * c)) *
        exp (((m : ℝ) / σ) * (10 * T)) ≤ 1 / 100000 := by
  have ht : 1 ≤ T := by linarith
  have ht' : 0 < T := by linarith
  have hc' := h.hc
  have hu := h.hu
  have h14 : (m : ℝ) ≤ T ^ (1 / 4 : ℝ) :=
    hm.trans (Real.rpow_le_rpow_of_exponent_le ht (by norm_num))
  have hmT : 4 * √2 * (m : ℝ) * T ^ (1 / 4 : ℝ) ≤ 8 * √T := by
    calc
      _ ≤ 4 * 2 * T ^ (1 / 4 : ℝ) * T ^ (1 / 4 : ℝ) := by
        gcongr
        exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      _ = _ := by
        rw [mul_assoc (4 * 2), ← Real.rpow_add ht', Real.sqrt_eq_rpow]
        norm_num
  have hE : exp (((m : ℝ) / σ) * (10 * T)) ≤ 3 := by
    apply le_trans _ Real.exp_one_lt_three.le
    rw [Real.exp_le_exp]
    apply le_trans (mul_le_mul_of_nonneg_right hdiv (by positivity))
    rw [hc]
    field_simp
    linarith
  have hcoef : 20 * T * (33 * c) + 40 * (4 * u) + 320 * (33 * c) ≤ 12000 * T * c := by
    have hh := le_mul_of_one_le_left hc'.le ht
    linarith [h.hu96]
  calc
    _ ≤ 8 * √T * (12000 * T * c) * 3 := by gcongr
    _ = 288000 / √T := by
      rw [hc]
      field_simp
      rw [Real.sq_sqrt ht'.le]
      ring
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith

end P256.Scales
