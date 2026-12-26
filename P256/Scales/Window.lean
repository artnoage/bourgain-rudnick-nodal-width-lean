module

public import P256.Scales.Geometry

@[expose] public section

/-!
# Frequency gaps and the real Gaussian window

The weaker bounds `m ≤ T` and `2T⁴ ≤ σ` suffice for all but the far gap,
where we also use the lower bound for `σδ` from (A).
-/

noncomputable section

open Real

namespace P256.Scales

structure Window (m : ℕ) (T κ δ c σ R : ℝ) : Prop where
  hmσ : (m : ℝ) ≤ σ
  hmdiv : (m : ℝ) / σ ≤ c
  hbern : 1 + (1 + √((m : ℝ) * (m - 1)) / σ) ^ 2 ≤ 3
  hgap : T ≤ σ * (c / ((m : ℝ) + 1))
  hfar : T ≤ σ * (δ * c)
  hwin : 10 * T < R / 2
  hgauss : 10 * T * (R + 10 * T) ≤ σ ^ 2
  hheight : 4 * κ * R ^ 2 ≤ 1 / 100
  hslope : 8 * κ * R ≤ 1 / 4

variable {m : ℕ} {lam T κ L δ D c σ R : ℝ}

lemma bernstein_three (hσ : 0 < σ) (hm : (m : ℝ) / σ ≤ c) (hc : c ≤ 2 / 9) :
    1 + (1 + √((m : ℝ) * (m - 1)) / σ) ^ 2 ≤ 3 := by
  have hs : √((m : ℝ) * (m - 1)) ≤ m := by
    exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [Nat.cast_nonneg (α := ℝ) m]⟩
  have hh := (div_le_div_of_nonneg_right hs hσ.le).trans (hm.trans hc)
  have hh' := pow_le_pow_left₀ (by positivity) (add_le_add_right hh 1) 2
  linarith

lemma far_gap (hT : 512 ≤ T) (hm : 1 ≤ m) (hmt : (m : ℝ) ≤ T) (hc : c = 1 / T ^ 2)
    (hσδ : T ^ 12 / (16 * (m : ℝ) ^ 2) ≤ σ * δ) : T ≤ σ * (δ * c) := by
  have ht : 1 ≤ T := by linarith
  have ht' : 0 < T := by linarith
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h : T ^ 3 ≤ σ * δ := by
    apply le_trans _ hσδ
    rw [le_div_iff₀ (by positivity)]
    calc
      _ ≤ T ^ 3 * (T * T ^ 2) := by gcongr; linarith
      _ = T ^ 6 := by ring
      _ ≤ _ := pow_le_pow_right₀ ht (by decide)
  rw [← mul_assoc, hc, ← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
  simpa only [pow_succ'] using h

lemma window (g : Geometry m lam T κ L δ D σ R) (hT : 512 ≤ T)
    (hm : 1 ≤ m) (hmt : (m : ℝ) ≤ T) (hc : c = 1 / T ^ 2) (hc2 : c ≤ 2 / 9) :
    Window m T κ δ c σ R := by
  have ht : 1 ≤ T := by linarith
  have ht' : 0 < T := by linarith
  have hσ := g.hσ
  have h4 : 2 * T ^ 4 ≤ σ :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by decide : 4 ≤ 12))
      (by norm_num)) g.hσlarge.le
  have h3 : 2 * T ^ 3 ≤ σ :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by decide : 3 ≤ 4))
      (by norm_num)) h4
  have h2 : 20 * T ^ 2 ≤ σ :=
    le_trans (by nlinarith [mul_nonneg (show 0 ≤ T - 10 by linarith) (sq_nonneg T)]) h3
  have h1 : 20 * T < σ := by nlinarith
  have hmdiv : (m : ℝ) / σ ≤ c := by
    rw [hc, div_le_div_iff₀ hσ (by positivity), one_mul]
    calc
      _ ≤ T * T ^ 2 := by gcongr
      _ ≤ σ := by nlinarith [pow_nonneg ht'.le 3]
  have hs : 1 ≤ √T := Real.le_sqrt_of_sq_le (by simpa using ht)
  have hr : σ ≤ R := by rw [g.hReq]; exact le_mul_of_one_le_left hσ.le hs
  refine ⟨by linarith, hmdiv, bernstein_three hσ hmdiv hc2, ?_,
    far_gap hT hm hmt hc g.hσδ, by linarith, ?_, ?_, ?_⟩
  · rw [hc, ← mul_div_assoc, le_div_iff₀ (by positivity), ← mul_div_assoc, mul_one,
      le_div_iff₀ (by positivity)]
    calc
      _ ≤ T * (2 * T) * T ^ 2 := by gcongr; linarith
      _ = 2 * T ^ 4 := by ring
      _ ≤ σ := h4
  · have hb : R ≤ T * σ := by
      rw [g.hReq]
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_self_iff.mpr (.inr ht)) hσ.le
    have h10 : 10 * T ≤ T * σ := by nlinarith
    calc
      _ ≤ 10 * T * (T * σ + T * σ) := by gcongr
      _ = 20 * T ^ 2 * σ := by ring
      _ ≤ σ ^ 2 := by rw [sq σ]; gcongr
  · rw [mul_assoc, g.hκR, ← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity)
      (by norm_num)]
    linarith [pow_le_pow_right₀ ht (by decide : 1 ≤ 7)]
  · have h' : κ * R ≤ 1 / T ^ 7 := by
      rw [← g.hκR]
      exact mul_le_mul_of_nonneg_left (by nlinarith) g.hκ.le
    have h'' : 1 / T ^ 7 ≤ 1 / 32 := by
      gcongr
      linarith [pow_le_pow_right₀ ht (by decide : 1 ≤ 7)]
    linarith

end P256.Scales
