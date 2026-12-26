module

public import P256.Bernstein.Gaussian
public import P256.Moments

@[expose] public section

/-!
# Recovering the packet coefficients on a tangent line

Estimate (D) of the direct Gaussian argument. The separation is in the projected
frequencies, and the moment bound is obtained by differentiating before evaluation.
-/

noncomputable section

open Complex Finset P256.Bernstein

namespace P256.Selection

variable {m : ℕ} {σ : ℝ}

private theorem moment_l2 (hσ : 0 < σ) (hm : (m : ℝ) ≤ σ)
    (α : Fin m → ℝ) (a : Fin m → ℂ) (hα : ∀ j, |α j| ≤ 1) (k : ℕ) :
    l2 (fun x ↦ waves α (fun j ↦ a j * (I * α j) ^ k) x * gaussian σ x) ≤
      2 ^ k * l2 (fun x ↦ waves α a x * gaussian σ x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    let d (j : Fin m) := a j * (I * α j) ^ k
    have hs : Real.sqrt ((m : ℝ) * (m - 1)) ≤ σ := by
      apply (Real.sqrt_le_iff).2
      exact ⟨hσ.le, by nlinarith [Nat.cast_nonneg (α := ℝ) m]⟩
    have hb : 1 + Real.sqrt ((m : ℝ) * (m - 1)) / σ ≤ 2 := by
      linarith [(div_le_one hσ).2 hs]
    have hd : deriv (waves α d) = waves α (fun j ↦ a j * (I * α j) ^ (k + 1)) := by
      funext x
      rw [(hasDerivAt_waves α d x).deriv]
      simp only [d, pow_succ, mul_assoc]
    rw [← hd, pow_succ', mul_assoc]
    exact (f5 hσ zero_le_one α d hα).trans
      ((mul_le_mul_of_nonneg_right hb (Real.sqrt_nonneg _)).trans
        (mul_le_mul_of_nonneg_left ih (by norm_num)))

/-- The factor in (D) when the projected nodes are separated by at least 1 / D. -/
def coeffCost (m : ℕ) (D : ℝ) : ℝ := 2 * (m : ℝ) ^ 2 * (4 * D) ^ (m - 1)

/-- The value on the tangent line controls the sum of absolute coefficients. -/
theorem sum_norm_le (hσ : 0 < σ) (hm : (m : ℝ) ≤ σ)
    (α : Fin m → ℝ) (a : Fin m → ℂ) (hα : ∀ j, |α j| ≤ 1)
    {D : ℝ} (hD : 0 < D) (hsep : ∀ i j, i ≠ j → 1 / D ≤ |α i - α j|) :
    ∑ j, ‖a j‖ ≤ coeffCost m D * l2 (fun x ↦ waves α a x * gaussian σ x) /
      Real.sqrt σ := by
  let B := l2 (fun x ↦ waves α a x * gaussian σ x)
  let z (j : Fin m) := I * (α j : ℂ)
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hz : ∀ j ∈ univ, ‖z j‖ ≤ 1 := by
    intro j _
    simpa [z] using hα j
  have hdist : ∀ i ∈ univ, ∀ j ∈ univ, i ≠ j → 1 / D ≤ ‖z i - z j‖ := by
    intro i _ j _ hij
    simpa only [z, ← mul_sub, ← Complex.ofReal_sub, norm_mul, norm_I,
      one_mul, norm_real, Real.norm_eq_abs] using hsep i j hij
  let E := 2 * (m : ℝ) / Real.sqrt σ * (2 ^ (m - 1) * B)
  have hmom : ∀ k < (univ : Finset (Fin m)).card, ‖∑ j, a j * z j ^ k‖ ≤ E := by
    intro k hk
    simp only [card_univ, Fintype.card_fin] at hk
    have h := pointwise hσ α (fun j ↦ a j * z j ^ k) 0
    have hp : (2 : ℝ) ^ k ≤ 2 ^ (m - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hlim := (moment_l2 hσ hm α a hα k).trans (mul_le_mul_of_nonneg_right hp hB)
    have hv : waves α (fun j ↦ a j * z j ^ k) 0 * gaussian σ 0 = ∑ j, a j * z j ^ k := by
      simp [waves, gaussian]
    rw [hv] at h
    exact h.trans (mul_le_mul_of_nonneg_left hlim (by positivity))
  calc
    _ ≤ ∑ _j : Fin m, (2 * D) ^ (m - 1) * E := by
      apply Finset.sum_le_sum
      intro j hj
      simpa using Moments.coeff_bound_lattice univ a z D E hD hz hdist hmom hj
    _ = _ := by
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, E, B, coeffCost]
      rw [show 4 * D = (2 * D) * 2 by ring, mul_pow (2 * D) 2 (m - 1)]
      ring

/-- A nonzero packet with separated horizontal projections has positive weighted norm. -/
theorem l2_pos (hσ : 0 < σ) (hm : (m : ℝ) ≤ σ)
    (α : Fin m → ℝ) (a : Fin m → ℂ) (hα : ∀ j, |α j| ≤ 1)
    {D : ℝ} (hD : 0 < D) (hsep : ∀ i j, i ≠ j → 1 / D ≤ |α i - α j|)
    (ha : ∃ j, a j ≠ 0) : 0 < l2 (fun x ↦ waves α a x * gaussian σ x) := by
  obtain ⟨j, hj⟩ := ha
  have hs : 0 < ∑ i, ‖a i‖ :=
    (norm_pos_iff.mpr hj).trans_le (single_le_sum (fun i _ ↦ norm_nonneg (a i)) (mem_univ j))
  have hb := sum_norm_le hσ hm α a hα hD hsep
  by_contra! h
  have hz := le_antisymm h (Real.sqrt_nonneg _)
  rw [hz, mul_zero, zero_div] at hb
  exact hs.not_ge hb

end P256.Selection
