module

public import P256.Bernstein.Multiplier

/-!
# Gaussian almost orthogonality

This proves (H) of the direct Gaussian argument for an arbitrary partition into four
groups. We only impose separation on pairs belonging to different groups.
-/

open MeasureTheory Complex Finset
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace P256.Bernstein

variable {m : ℕ} {σ T K : ℝ}

/-- The exact Gaussian Gram kernel, including the scale of Lebesgue measure. -/
public theorem column_inner (hσ : 0 < σ) (a b : ℝ) :
    ⟪column hσ a, column hσ b⟫_ℂ =
      ↑(Real.sqrt Real.pi * σ * Real.exp (-(σ * |a - b|) ^ 2 / 4)) := by
  let r := (σ ^ 2)⁻¹
  have hr : 0 < r := by unfold r; positivity
  have hc : 0 < (r : ℂ).re := by simpa using hr
  rw [L2.inner_def]
  calc
    _ = ∫ x : ℝ, Complex.exp (I * ((b - a : ℝ) : ℂ) * x) *
        Complex.exp (-(r : ℂ) * x ^ 2) := by
      apply integral_congr_ae
      filter_upwards [column_ae hσ a, column_ae hσ b] with x hx hy
      rw [RCLike.inner_apply, hx, hy]
      simp only [atom, gaussian, map_mul, conj_ofReal, ← Complex.exp_conj, conj_I]
      simp only [Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      unfold r
      push_cast
      ring
    _ = _ := by
      rw [fourierIntegral_gaussian hc]
      have hroot : Real.sqrt Real.pi * σ = Real.sqrt (Real.pi / r) := by
        rw [show Real.pi / r = Real.pi * σ ^ 2 by simp [r],
          Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq hσ.le]
      rw [hroot, ofReal_mul, Complex.ofReal_exp, Real.sqrt_eq_rpow,
        Complex.ofReal_cpow (by positivity)]
      rw [mul_pow σ, sq_abs]
      push_cast
      congr 2
      unfold r
      push_cast
      field_simp
      ring

/-- Keep the original m indices, zeroing coefficients outside one group. -/
@[expose] public def mask (g : Fin m → Fin 4) (k : Fin 4) (a : Fin m → ℂ) (i : Fin m) :=
  if g i = k then a i else 0

public theorem sum_mask (g : Fin m → Fin 4) (a : Fin m → ℂ) :
    (∑ k, mask g k a) = a := by
  funext i
  simp [Finset.sum_apply, mask]

private theorem energy (hσ : 0 < σ) (α : Fin m → ℝ) (a : Fin m → ℂ) :
    ‖synth hσ α a‖ ^ 2 = ∑ i, ∑ j,
      (conj (a i) * (a j * ⟪column hσ (α i), column hσ (α j)⟫_ℂ)).re := by
  rw [synth_eq_sum, norm_sq_eq_re_inner (𝕜 := ℂ)]
  simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    RCLike.re_to_complex, Complex.re_sum, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by rw [mul_left_comm]

private def pairTerm (hσ : 0 < σ) (α : Fin m → ℝ) (a : Fin m → ℂ) (i j : Fin m) :=
  (conj (a i) * (a j * ⟪column hσ (α i), column hσ (α j)⟫_ℂ)).re

private theorem group_energy (hσ : 0 < σ) (α : Fin m → ℝ) (a : Fin m → ℂ)
    (g : Fin m → Fin 4) :
    (∑ k, ‖synth hσ α (mask g k a)‖ ^ 2) =
      ∑ i, ∑ j, if g i = g j then pairTerm hσ α a i j else 0 := by
  simp_rw [energy]
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [sum_eq_single (g i)]
  · by_cases h : g i = g j
    · simp [pairTerm, mask, h]
    · simp [mask, h, Ne.symm h]
  · intro k _ h
    simp [mask, Ne.symm h]
  · simp

private theorem pair_bound (hσ : 0 < σ) (hT : 0 ≤ T) (α : Fin m → ℝ) (a : Fin m → ℂ)
    (i j : Fin m) (hsep : T ≤ σ * |α i - α j|) :
    |pairTerm hσ α a i j| ≤
      Real.sqrt Real.pi * σ * Real.exp (-T ^ 2 / 4) * ‖a i‖ * ‖a j‖ := by
  apply (Complex.abs_re_le_norm _).trans
  rw [column_inner, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have he : Real.exp (-(σ * |α i - α j|) ^ 2 / 4) ≤ Real.exp (-T ^ 2 / 4) := by
    apply Real.exp_le_exp.mpr
    linarith [pow_le_pow_left₀ hT hsep 2]
  rw [mul_right_comm _ ‖a i‖, mul_comm _ ‖a i‖, mul_comm _ ‖a j‖]
  gcongr

/-- Equation (H). Summing over ordered pairs accounts for both cross terms.
There is no separation hypothesis inside a group. -/
public theorem gaussian_groups (hσ : 0 < σ) (hT : 0 ≤ T) (α : Fin m → ℝ)
    (a : Fin m → ℂ) (g : Fin m → Fin 4)
    (hsep : ∀ i j, g i ≠ g j → T ≤ σ * |α i - α j|) :
    |‖synth hσ α a‖ ^ 2 - ∑ k, ‖synth hσ α (mask g k a)‖ ^ 2| ≤
      Real.sqrt Real.pi * σ * Real.exp (-T ^ 2 / 4) * (∑ i, ‖a i‖) ^ 2 := by
  rw [group_energy, energy, ← sum_sub_distrib, sq (∑ i, ‖a i‖), ← mul_assoc, mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun i _ ↦ ?_
  rw [← sum_sub_distrib, mul_sum, sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun j _ ↦ ?_
  change |pairTerm hσ α a i j - _| ≤ _
  by_cases h : g i = g j
  · rw [ite_eq_left h, sub_self, abs_zero]
    positivity
  · rw [ite_eq_right h, sub_zero, mul_right_comm]
    exact pair_bound hσ hT α a i j (hsep i j h)

/-- Each masked packet has norm at most twice the full packet norm when its Gaussian
cross-term cost fits the budget. The reference B can be the norm of f₀ in both uses. -/
public theorem group_le_two (hσ : 0 < σ) (hT : 0 ≤ T) (α : Fin m → ℝ)
    (a : Fin m → ℂ) (g : Fin m → Fin 4)
    (hsep : ∀ i j, g i ≠ g j → T ≤ σ * |α i - α j|) {B : ℝ} (hb : 0 ≤ B)
    (hB : B ≤ ‖synth hσ α a‖) (hsum : ∑ i, ‖a i‖ ≤ K * B / Real.sqrt σ)
    (hcost : Real.sqrt Real.pi * K ^ 2 * Real.exp (-T ^ 2 / 4) ≤ 1) (k : Fin 4) :
    ‖synth hσ α (mask g k a)‖ ≤ 2 * ‖synth hσ α a‖ := by
  have he := gaussian_groups hσ hT α a g hsep
  have hcross : Real.sqrt Real.pi * σ * Real.exp (-T ^ 2 / 4) * (∑ i, ‖a i‖) ^ 2 ≤
      ‖synth hσ α a‖ ^ 2 := by
    calc
      _ ≤ Real.sqrt Real.pi * σ * Real.exp (-T ^ 2 / 4) * (K * B / Real.sqrt σ) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsum 2) (by positivity)
      _ = Real.sqrt Real.pi * K ^ 2 * Real.exp (-T ^ 2 / 4) * B ^ 2 := by
        rw [div_pow, Real.sq_sqrt hσ.le]
        field_simp
      _ ≤ B ^ 2 := mul_le_of_le_one_left (sq_nonneg _) hcost
      _ ≤ _ := pow_le_pow_left₀ hb hB _
  have hle : ‖synth hσ α (mask g k a)‖ ^ 2 ≤ ∑ j, ‖synth hσ α (mask g j a)‖ ^ 2 :=
    single_le_sum (f := fun j ↦ ‖synth hσ α (mask g j a)‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (mem_univ k)
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [hle, (abs_le.mp (he.trans hcross)).1, sq_nonneg ‖synth hσ α a‖]

end P256.Bernstein
