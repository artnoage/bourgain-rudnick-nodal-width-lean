module

public import P256.Selection.Costs

@[expose] public section

/-!
# Direct Gaussian scales (A)

In the rescaled coordinates the width and turning bounds are
`T^32 ≤ κ L²` and `2κL < 1`. We use `T^16 ≤ √κ L` twice, once to
place the Gaussian window inside the arc and once for frequency separation.
-/

noncomputable section

open Real

namespace P256.Scales

structure Geometry (m : ℕ) (lam T κ L δ D σ R : ℝ) : Prop where
  hκ : 0 < κ
  hL : 0 < L
  hδ : 0 < δ
  hD : 0 < D
  hσ : 0 < σ
  hR : 0 < R
  hW : T ^ 32 ≤ κ * L ^ 2
  hturn : 2 * κ * L < 1
  hδeq : δ = κ * L / (16 * (m : ℝ) ^ 2)
  hDeq : D = lam / δ
  hDle : D ≤ lam ^ 5
  hσlarge : 2 * T ^ 12 < σ
  hReq : R = √T * σ
  hRT : R ≤ √T * σ
  hratio : R / L ≤ T ^ (-(39 / 2) : ℝ)
  hRL : R < L / 8
  hκR : κ * R ^ 2 = 1 / T ^ 7
  hσδ : T ^ 12 / (16 * (m : ℝ) ^ 2) ≤ σ * δ

variable {m : ℕ} {lam T κ L δ D σ R : ℝ}

lemma cost_scale (hlam : 128 ≤ lam) (hml : (m : ℝ) ≤ lam)
    (hL : 0 < L) (hLl : L ≤ 2 * π * lam) (hw : 1 ≤ κ * L ^ 2)
    (hδeq : δ = κ * L / (16 * (m : ℝ) ^ 2)) (hδ : 0 < δ)
    (hDeq : D = lam / δ) : D ≤ lam ^ 5 := by
  have hl : 0 < lam := by linarith
  have hL8 : L ≤ 8 * lam :=
    hLl.trans (mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) hl.le)
  have he : D * (κ * L ^ 2) = lam * (16 * (m : ℝ) ^ 2) * L := by
    have hh : δ * (16 * (m : ℝ) ^ 2) = κ * L := by
      by_cases hm : m = 0
      · simp [hm] at hδeq
        linarith
      exact (eq_div_iff (by positivity)).mp hδeq
    rw [sq L, ← mul_assoc κ, ← hh, hDeq]
    field_simp
  calc
    D ≤ D * (κ * L ^ 2) :=
      le_mul_of_one_le_right (by rw [hDeq]; positivity) hw
    _ = _ := he
    _ ≤ lam * (16 * lam ^ 2) * (8 * lam) := by gcongr
    _ = 128 * lam ^ 4 := by ring
    _ ≤ lam * lam ^ 4 := by gcongr
    _ = lam ^ 5 := by ring

/-- All four estimates in (A), together with the coarse cost used in (D). -/
theorem geometry (hlam : 128 ≤ lam) (hT : 512 ≤ T) (hm : 1 ≤ m) (hml : (m : ℝ) ≤ lam)
    (hκ : 0 < κ) (hL : 0 < L) (hLl : L ≤ 2 * π * lam)
    (hw : T ^ 32 ≤ κ * L ^ 2) (hturn : 2 * κ * L < 1)
    (hd : δ = κ * L / (16 * (m : ℝ) ^ 2)) (he : D = lam / δ)
    (hs : σ = 1 / (T ^ 4 * √κ)) (hr : R = √T * σ) :
    Geometry m lam T κ L δ D σ R := by
  have hl : 0 < lam := by linarith
  have ht : 1 ≤ T := by linarith
  have ht' : 0 < T := by linarith
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hδ : 0 < δ := by rw [hd]; positivity
  have hσ : 0 < σ := by rw [hs]; positivity
  have hw' : 1 ≤ κ * L ^ 2 := (one_le_pow₀ ht).trans hw
  have hroot : T ^ 16 ≤ √κ * L := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt hκ.le, ← pow_mul]
    exact hw
  have hσ' : 2 * T ^ 12 < σ := by
    rw [hs, lt_div_iff₀ (by positivity)]
    calc
      _ = 2 * √κ * T ^ 16 := by ring
      _ ≤ 2 * √κ * (√κ * L) := by gcongr
      _ = 2 * κ * L := by rw [← mul_assoc, mul_assoc 2, Real.mul_self_sqrt hκ.le]
      _ < 1 := hturn
  have hfrac : R / L ≤ √T / T ^ 20 := by
    rw [hr, hs, div_le_div_iff₀ hL (by positivity)]
    field_simp
    simpa [mul_comm] using hroot
  refine ⟨hκ, hL, hδ, by rw [he]; positivity, hσ, by rw [hr]; positivity, hw, hturn,
    hd, he, cost_scale hlam hml hL hLl hw' hd hδ he, hσ', hr, hr.le, ?_, ?_, ?_, ?_⟩
  · apply hfrac.trans
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast T 20, ← Real.rpow_sub ht']
    norm_num
  · have hh : R / L < 1 / 8 := by
      apply lt_of_le_of_lt hfrac
      rw [div_lt_div_iff₀ (by positivity) (by norm_num), one_mul]
      calc
        √T * 8 ≤ T * 8 := mul_le_mul_of_nonneg_right
          (Real.sqrt_le_self_iff.mpr (.inr ht)) (by norm_num)
        _ < T ^ 2 := by nlinarith
        _ ≤ T ^ 20 := pow_le_pow_right₀ ht (by decide)
    linarith [(div_lt_iff₀ hL).mp hh]
  · rw [hr, hs, mul_pow, Real.sq_sqrt ht'.le, div_pow, mul_pow, Real.sq_sqrt hκ.le]
    field_simp
  · rw [hs, hd]
    field_simp
    calc
      _ ≤ √κ * L * √κ := mul_le_mul_of_nonneg_right hroot (Real.sqrt_nonneg _)
      _ = κ * L := by rw [mul_right_comm, Real.mul_self_sqrt hκ.le]

end P256.Scales
