module

public import P256.ClaimI.Rouche

@[expose] public section

/-!
# Crossing Discs Holomorphic Continuation (Claim I §4.2, Node I4b)

Given a jointly continuous, separately holomorphic function `Φ : ℂ → ℂ → ℂ` on
`ball 0 (10 * T) ×ˢ ball 0 2` (`1 ≤ T`) that is real-valued on `ℝ × ℝ`, satisfies the
product approximation
`‖Φ z y - y * cos (z - θ)‖ ≤ ρ * exp |z.im|` (`0 ≤ ρ ≤ 1 / 100000`),
and vanishes on a shallow real `C¹` graph `y = h₀ x` on `[-10 * T, 10 * T]`
(`|h₀ x| ≤ 1 / 100`, `|h₀' x| ≤ 1 / 4`), this file constructs a holomorphic continuation
`H : ℂ → ℂ` on `ball 0 (4 * T)` with:

1. `DifferentiableOn ℂ H (ball 0 (4 * T))`,
2. `∀ z ∈ ball 0 (4 * T), ‖H z‖ < 1 / 2` (in particular `‖H z‖ ≤ 1`),
3. `∀ z ∈ ball 0 (4 * T), Φ z (H z) = 0`,
4. `∀ x : ℝ, |x| < 4 * T → H (x : ℂ) = (h₀ x : ℂ)`.

## Structure of the proof

1. **Cosine lower bound outside `r`-discs** (`norm_cos_ge_outside_discs`):
   for `r = 1 / 100` and `x_j = θ + π / 2 + j * π`, outside the discs `ball x_j r`
   we have `(1 / 1000) * exp |z.im| ≤ ‖cos (z - θ)‖`.
2. **Cauchy quadratic remainder & Osgood's lemma** (`norm_sub_sub_deriv_mul_le_of_circleIntegral`,
   `hasFDerivAt_uncurry_of_separately_holomorphic`):
   1-variable Cauchy integral remainder gives both joint Fréchet differentiability of separately
   holomorphic, jointly continuous functions and quadratic remainder bounds without computing
   third partial derivatives.
3. **Outer holomorphic branch** (`outer_branch`):
   linear Rouché (`Rouche.differentiableOn_unique_simple_root_of_rouche_linear`) on the open
   outer domain `U_out` gives the unique simple root `H_out` in `ball 0 (1 / 2)`.
4. **Local crossing zero & double-zero vanishing** (`exists_crossing_zero`):
   near each `x_j` with `|x_j| < 5 * T`, Cauchy's estimate on `∂_y Φ` and IVT produce a real
   crossing `s_j ∈ (x_j - 1 / 200, x_j + 1 / 200)` with `Φ = ∂_y Φ = ∂_z Φ = 0` at
   `p_j = (s_j, h₀ s_j)`.
5. **Local crossing branch** (`exists_local_crossing_branch`):
   quadratic Rouché on `ball (s_j : ℂ) (1 / 50)` followed by Riemann removable singularity
   (`Rouche.differentiableOn_removable_of_bound`) gives a local holomorphic branch `H_j`
   agreeing with `h₀` on the real diameter.
6. **Uniqueness gluing** (`crossing_discs_continuation_half`, `crossing_discs_continuation`):
   on every overlap with `U_out`, uniqueness inside `ball 0 (1 / 2)` forces `H_j = H_out`;
   since the crossing discs are pairwise disjoint and cover the excised discs, they glue to `H`.
-/

noncomputable section

open Real Complex Metric Set Filter MeasureTheory Topology Function
open scoped Interval

namespace P256.ClaimI.CrossingDiscs

open P256.ClaimI.Rouche

/-!
## 1. Elementary trigonometric, hyperbolic, and 1-variable Cauchy remainder estimates
-/

/-- The real zeros `x_j = θ + π / 2 + j * π` of `z ↦ cos (z - θ)`. -/
def cosZero (θ : ℝ) (j : ℤ) : ℝ := θ + π / 2 + (j : ℝ) * π

lemma norm_cos_sq_eq (u v : ℝ) :
    ‖Complex.cos ((u : ℂ) + (v : ℂ) * I)‖ ^ 2 = Real.cos u ^ 2 + Real.sinh v ^ 2 := by
  have hcos : Complex.cos ((u : ℂ) + (v : ℂ) * I) =
      ((Real.cos u * Real.cosh v : ℝ) : ℂ) +
        ((-(Real.sin u * Real.sinh v) : ℝ) : ℂ) * I := by
    rw [Complex.cos_add, Complex.cos_mul_I, Complex.sin_mul_I]
    push_cast
    ring
  rw [hcos, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
    Complex.mul_im, zero_add]
  have hch : Real.cosh v ^ 2 = 1 + Real.sinh v ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq v]
  have hcs : Real.cos u ^ 2 + Real.sin u ^ 2 = 1 := Real.cos_sq_add_sin_sq u
  nlinarith

lemma abs_cos_re_le_norm_cos (z : ℂ) : |Real.cos z.re| ≤ ‖Complex.cos z‖ := by
  have hsq : |Real.cos z.re| ^ 2 ≤ ‖Complex.cos z‖ ^ 2 := by
    have hz : z = (z.re : ℂ) + (z.im : ℂ) * I := (Complex.re_add_im z).symm
    rw [sq_abs]
    conv_rhs => rw [hz]
    rw [norm_cos_sq_eq]
    nlinarith [sq_nonneg (Real.sinh z.im)]
  nlinarith [abs_nonneg (Real.cos z.re), norm_nonneg (Complex.cos z)]

lemma abs_sinh_im_le_norm_cos (z : ℂ) : |Real.sinh z.im| ≤ ‖Complex.cos z‖ := by
  have hsq : |Real.sinh z.im| ^ 2 ≤ ‖Complex.cos z‖ ^ 2 := by
    have hz : z = (z.re : ℂ) + (z.im : ℂ) * I := (Complex.re_add_im z).symm
    rw [sq_abs]
    conv_rhs => rw [hz]
    rw [norm_cos_sq_eq]
    nlinarith [sq_nonneg (Real.cos z.re)]
  nlinarith [abs_nonneg (Real.sinh z.im), norm_nonneg (Complex.cos z)]

lemma norm_cos_le_exp_abs_im (z : ℂ) : ‖Complex.cos z‖ ≤ Real.exp |z.im| := by
  rw [Complex.cos]
  have h1 : ‖Complex.exp (z * I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    simp only [Complex.mul_re, Complex.I_re, mul_zero, Complex.I_im, mul_one, zero_sub]
    exact neg_le_abs z.im
  have h2 : ‖Complex.exp (-z * I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    simp only [Complex.mul_re, Complex.neg_re, Complex.I_re, mul_zero, Complex.neg_im,
      Complex.I_im, mul_one, zero_sub, neg_neg]
    exact le_abs_self z.im
  calc ‖(Complex.exp (z * I) + Complex.exp (-z * I)) / 2‖
      = ‖Complex.exp (z * I) + Complex.exp (-z * I)‖ / 2 := by
        rw [norm_div]; norm_num
    _ ≤ (‖Complex.exp (z * I)‖ + ‖Complex.exp (-z * I)‖) / 2 := by
        gcongr; exact norm_add_le _ _
    _ ≤ (Real.exp |z.im| + Real.exp |z.im|) / 2 := by linarith
    _ = Real.exp |z.im| := by ring

lemma abs_cos_add_int_mul_pi (x : ℝ) (k : ℤ) :
    |Real.cos (x + (k : ℝ) * π)| = |Real.cos x| := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    push_cast at ih ⊢
    have : x + ((n : ℝ) + 1) * π = (x + (n : ℝ) * π) + π := by ring
    rw [this, Real.cos_add_pi, abs_neg, ih]
  | pred n ih =>
    push_cast at ih ⊢
    have : x + (-(n : ℝ) - 1) * π = (x + (-(n : ℝ)) * π) - π := by ring
    rw [this, Real.cos_sub_pi, abs_neg, ih]

lemma abs_sin_add_int_mul_pi (x : ℝ) (k : ℤ) :
    |Real.sin (x + (k : ℝ) * π)| = |Real.sin x| := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    push_cast at ih ⊢
    have : x + ((n : ℝ) + 1) * π = (x + (n : ℝ) * π) + π := by ring
    rw [this, Real.sin_add_pi, abs_neg, ih]
  | pred n ih =>
    push_cast at ih ⊢
    have : x + (-(n : ℝ) - 1) * π = (x + (-(n : ℝ)) * π) - π := by ring
    rw [this, Real.sin_sub_pi, abs_neg, ih]

lemma cos_add_int_mul_pi_eq_pow (x : ℝ) (k : ℤ) :
    Real.cos (x + (k : ℝ) * π) = (-1 : ℝ) ^ k * Real.cos x := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    push_cast at ih ⊢
    have h1 : x + ((n : ℝ) + 1) * π = (x + (n : ℝ) * π) + π := by ring
    rw [h1, Real.cos_add_pi, ih, zpow_add_one₀ (by norm_num : (-1 : ℝ) ≠ 0)]
    ring
  | pred n ih =>
    push_cast at ih ⊢
    have h1 : x + (-(n : ℝ) - 1) * π = (x + (-(n : ℝ)) * π) - π := by ring
    rw [h1, Real.cos_sub_pi, ih, zpow_sub_one₀ (by norm_num : (-1 : ℝ) ≠ 0)]
    norm_num

lemma abs_sinh_eq_sinh_abs (v : ℝ) : |Real.sinh v| = Real.sinh |v| := by
  rcases le_or_gt 0 v with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (Real.sinh_nonneg_iff.mpr h)]
  · rw [abs_of_neg h, Real.sinh_neg, abs_of_neg (Real.sinh_neg_iff.mpr h)]

lemma id_le_sinh_of_nonneg {t : ℝ} (ht : 0 ≤ t) : t ≤ Real.sinh t := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · simp
  · have hcont : ContinuousOn (fun x : ℝ => Real.sinh x - x) (Icc 0 t) :=
      (Real.continuous_sinh.sub continuous_id).continuousOn
    have hderiv : ∀ x ∈ Ioo 0 t,
        HasDerivAt (fun y : ℝ => Real.sinh y - y) (Real.cosh x - 1) x := fun x _ =>
      (Real.hasDerivAt_sinh x).sub (hasDerivAt_id x)
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope _ _ hpos hcont hderiv
    have hch : 1 ≤ Real.cosh c := Real.one_le_cosh c
    have hdiv : 0 ≤ (Real.sinh t - t - (Real.sinh 0 - 0)) / (t - 0) := by
      rw [← hc]; linarith
    simp only [Real.sinh_zero, sub_zero] at hdiv
    have hmul : 0 ≤ Real.sinh t - t := (div_nonneg_iff.mp hdiv).elim (fun h => h.1)
      (fun h => by linarith)
    linarith

/-- **Step 1 — Cosine lower bound outside `1/100`-discs**:
if `z` stays at distance at least `1 / 100` from every zero `x_j = θ + π / 2 + j * π`
of `cos (· - θ)`, then `(1 / 1000) * exp |z.im| ≤ ‖cos (z - θ)‖`. -/
theorem norm_cos_ge_outside_discs {θ : ℝ} {z : ℂ}
    (hdist : ∀ j : ℤ, (1 / 100 : ℝ) ≤ ‖z - (cosZero θ j : ℂ)‖) :
    (1 / 1000 : ℝ) * Real.exp |z.im| ≤ ‖Complex.cos (z - (θ : ℂ))‖ := by
  set w : ℂ := z - (θ : ℂ)
  have hw_im : w.im = z.im := by simp [w]
  have hw_re : w.re = z.re - θ := by simp [w]
  have hsinh_le : |Real.sinh z.im| ≤ ‖Complex.cos w‖ := by
    rw [← hw_im]; exact abs_sinh_im_le_norm_cos w
  have hcos_le : |Real.cos w.re| ≤ ‖Complex.cos w‖ := abs_cos_re_le_norm_cos w
  by_cases hv : (1 : ℝ) ≤ |z.im|
  · -- Large imaginary part: `|sinh z.im| ≥ (1 / 3) * exp |z.im|`
    have hsinh_abs : |Real.sinh z.im| = Real.sinh |z.im| := abs_sinh_eq_sinh_abs z.im
    have hexp2 : (3 : ℝ) ≤ Real.exp |z.im| * Real.exp |z.im| := by
      have h1 : 1 + 2 * |z.im| ≤ Real.exp (2 * |z.im|) := by
        linarith [Real.add_one_le_exp (2 * |z.im|)]
      have h2 : Real.exp (2 * |z.im|) = Real.exp |z.im| * Real.exp |z.im| := by
        rw [← Real.exp_add]; congr 1; ring
      linarith
    have hexp_neg : 3 * Real.exp (-|z.im|) ≤ Real.exp |z.im| := by
      have hpos : 0 < Real.exp (-|z.im|) := Real.exp_pos _
      calc 3 * Real.exp (-|z.im|)
          ≤ (Real.exp |z.im| * Real.exp |z.im|) * Real.exp (-|z.im|) :=
            mul_le_mul_of_nonneg_right hexp2 hpos.le
        _ = Real.exp |z.im| * (Real.exp |z.im| * Real.exp (-|z.im|)) := by ring
        _ = Real.exp |z.im| := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    have hsinh_ge : (1 / 3 : ℝ) * Real.exp |z.im| ≤ Real.sinh |z.im| := by
      rw [Real.sinh_eq]
      linarith
    have hexp_pos : 0 < Real.exp |z.im| := Real.exp_pos _
    linarith [hsinh_abs ▸ hsinh_le]
  · -- Small imaginary part `|z.im| < 1`, so `exp |z.im| < 3`
    push Not at hv
    have hexp_lt3 : Real.exp |z.im| < 3 := by
      calc Real.exp |z.im| ≤ Real.exp 1 := Real.exp_le_exp.mpr hv.le
        _ < 3 := by linarith [Real.exp_one_lt_d9]
    by_cases hv2 : (1 / 200 : ℝ) ≤ |z.im|
    · have hge : (1 / 200 : ℝ) ≤ |Real.sinh z.im| := by
        rw [abs_sinh_eq_sinh_abs]
        exact hv2.trans (id_le_sinh_of_nonneg (abs_nonneg _))
      linarith
    · push Not at hv2
      -- Real part stays at distance ≥ 1/200 from every `π/2 + j*π`
      have hre_dist : ∀ j : ℤ, (1 / 200 : ℝ) ≤ |w.re - (π / 2 + (j : ℝ) * π)| := by
        intro j
        have hd := hdist j
        have hdecomp : z - (cosZero θ j : ℂ) =
            ((w.re - (π / 2 + (j : ℝ) * π) : ℝ) : ℂ) + (z.im : ℂ) * I := by
          apply Complex.ext
          · simp [w, cosZero]; ring
          · simp [cosZero]
        have htri : ‖z - (cosZero θ j : ℂ)‖ ≤ |w.re - (π / 2 + (j : ℝ) * π)| + |z.im| := by
          rw [hdecomp]
          calc ‖((w.re - (π / 2 + (j : ℝ) * π) : ℝ) : ℂ) + (z.im : ℂ) * I‖
              ≤ ‖((w.re - (π / 2 + (j : ℝ) * π) : ℝ) : ℂ)‖ + ‖(z.im : ℂ) * I‖ :=
                norm_add_le _ _
            _ = |w.re - (π / 2 + (j : ℝ) * π)| + |z.im| := by
                rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real,
                  Real.norm_eq_abs, Complex.norm_I, mul_one]
        linarith
      -- Reduce `w.re` modulo `π` into `[-π/2, π/2)`
      set k : ℤ := ⌊(w.re + π / 2) / π⌋
      set t : ℝ := w.re - (k : ℝ) * π
      have hpi_pos : 0 < π := Real.pi_pos
      have hk_le : (k : ℝ) ≤ (w.re + π / 2) / π := Int.floor_le _
      have hk_lt : (w.re + π / 2) / π < (k : ℝ) + 1 := Int.lt_floor_add_one _
      have ht_lo : -(π / 2) ≤ t := by
        have := (le_div_iff₀ hpi_pos).mp hk_le
        dsimp [t]; linarith
      have ht_hi : t < π / 2 := by
        have := (div_lt_iff₀ hpi_pos).mp hk_lt
        dsimp [t]; linarith
      have hgap_lo : (1 / 200 : ℝ) ≤ t + π / 2 := by
        have h1 := hre_dist (k - 1)
        have heq : w.re - (π / 2 + ((k - 1 : ℤ) : ℝ) * π) = t + π / 2 := by
          push_cast; dsimp [t]; ring
        rw [heq, abs_of_nonneg (by linarith)] at h1
        exact h1
      have hgap_hi : (1 / 200 : ℝ) ≤ π / 2 - t := by
        have h1 := hre_dist k
        have heq : w.re - (π / 2 + (k : ℝ) * π) = -(π / 2 - t) := by
          dsimp [t]; ring
        rw [heq, abs_neg, abs_of_nonneg (by linarith)] at h1
        exact h1
      have ht_abs : |t| ≤ π / 2 - 1 / 200 := abs_le.mpr ⟨by linarith, by linarith⟩
      set s : ℝ := π / 2 - |t|
      have hs_lo : (1 / 200 : ℝ) ≤ s := by dsimp [s]; linarith
      have hs_hi : s ≤ π / 2 := by dsimp [s]; linarith [abs_nonneg t]
      have hsin_ge : (3 / 1000 : ℝ) ≤ Real.sin s := by
        have hj : 2 / π * s ≤ Real.sin s := Real.mul_le_sin (by linarith) hs_hi
        have hpi_lt : π < 3.15 := Real.pi_lt_d2
        have h1 : (3 / 1000 : ℝ) * π ≤ 2 * s := by nlinarith
        have h2 : (3 / 1000 : ℝ) ≤ 2 / π * s := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hpi_pos]
          linarith
        linarith
      have hcos_eq : |Real.cos w.re| = Real.sin s := by
        have hw_eq : w.re = t + (k : ℝ) * π := by dsimp [t]; ring
        rw [hw_eq, abs_cos_add_int_mul_pi, ← Real.cos_abs t,
          ← Real.sin_pi_div_two_sub |t|, abs_of_nonneg (by linarith : 0 ≤ Real.sin s)]
      linarith [hcos_eq ▸ hcos_le]

/-- **1-variable Cauchy quadratic remainder**:
if `f` is holomorphic on an open set `U ⊇ closedBall c R` (`0 < R`), bounded by `M` on
`sphere c R`, and `‖w - c‖ ≤ R / 2`, then
`‖f w - f c - deriv f c * (w - c)‖ ≤ (2 * M / R ^ 2) * ‖w - c‖ ^ 2`. -/
theorem norm_sub_sub_deriv_mul_le_of_circleIntegral {f : ℂ → ℂ} {U : Set ℂ} {c w : ℂ} {R M : ℝ}
    (hU : IsOpen U) (hsub : closedBall c R ⊆ U) (hR : 0 < R)
    (hf : DifferentiableOn ℂ f U) (hM : ∀ ζ ∈ sphere c R, ‖f ζ‖ ≤ M)
    (hw : ‖w - c‖ ≤ R / 2) :
    ‖f w - f c - deriv f c * (w - c)‖ ≤ (2 * M / R ^ 2) * ‖w - c‖ ^ 2 := by
  have hwB : w ∈ ball c R := by
    rw [mem_ball, dist_eq_norm]; linarith
  have hcB : c ∈ ball c R := mem_ball_self hR
  have hfw : f w = (2 * π * I : ℂ)⁻¹ • ∮ ζ in C(c, R), (ζ - w)⁻¹ • f ζ := by
    have h := (hf.mono hsub).circleIntegral_sub_inv_smul hwB
    rw [h, inv_smul_smul₀ two_pi_I_ne_zero]
  have hfc : f c = (2 * π * I : ℂ)⁻¹ • ∮ ζ in C(c, R), (ζ - c)⁻¹ • f ζ := by
    have h := (hf.mono hsub).circleIntegral_sub_inv_smul hcB
    rw [h, inv_smul_smul₀ two_pi_I_ne_zero]
  have hdf : deriv f c = (2 * π * I : ℂ)⁻¹ • ∮ ζ in C(c, R), ((ζ - c) ^ 2)⁻¹ • f ζ :=
    (Complex.two_pi_I_inv_smul_circleIntegral_sub_sq_inv_smul_of_differentiable
      hU hsub hf hcB).symm
  have hf_sph : ContinuousOn f (sphere c R) :=
    hf.continuousOn.mono (sphere_subset_closedBall.trans hsub)
  have hne_w : ∀ ζ ∈ sphere c R, ζ - w ≠ 0 := fun ζ hζ =>
    sub_ne_zero.mpr (Metric.sphere_disjoint_ball.ne_of_mem hζ hwB)
  have hne_c : ∀ ζ ∈ sphere c R, ζ - c ≠ 0 := fun ζ hζ =>
    sub_ne_zero.mpr (Metric.sphere_disjoint_ball.ne_of_mem hζ hcB)
  have hint_w : CircleIntegrable (fun ζ => (ζ - w)⁻¹ • f ζ) c R :=
    (((continuousOn_id.sub continuousOn_const).inv₀ hne_w).smul hf_sph).circleIntegrable hR.le
  have hint_c : CircleIntegrable (fun ζ => (ζ - c)⁻¹ • f ζ) c R :=
    (((continuousOn_id.sub continuousOn_const).inv₀ hne_c).smul hf_sph).circleIntegrable hR.le
  have hint_d : CircleIntegrable (fun ζ => (w - c) • (((ζ - c) ^ 2)⁻¹ • f ζ)) c R := by
    have hinv : ContinuousOn (fun ζ : ℂ => ((ζ - c) ^ 2)⁻¹) (sphere c R) :=
      ((continuousOn_id.sub continuousOn_const).pow 2).inv₀ fun ζ hζ => pow_ne_zero 2 (hne_c ζ hζ)
    exact ((hinv.smul hf_sph).const_smul (w - c)).circleIntegrable hR.le
  have hint_wc : CircleIntegrable (fun ζ => (ζ - w)⁻¹ • f ζ - (ζ - c)⁻¹ • f ζ) c R :=
    hint_w.sub hint_c
  have hrepr : f w - f c - deriv f c * (w - c) =
      (w - c) ^ 2 * ((2 * π * I : ℂ)⁻¹ • ∮ ζ in C(c, R), (((ζ - c) ^ 2 * (ζ - w))⁻¹ • f ζ)) := by
    rw [hfw, hfc, hdf]
    have hmul : ((2 * π * I : ℂ)⁻¹ • ∮ ζ in C(c, R), ((ζ - c) ^ 2)⁻¹ • f ζ) * (w - c) =
        (2 * π * I : ℂ)⁻¹ • ∮ ζ in C(c, R), (w - c) • (((ζ - c) ^ 2)⁻¹ • f ζ) := by
      rw [circleIntegral.integral_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      ring
    rw [hmul, ← smul_sub, ← circleIntegral.integral_sub hint_w hint_c, ← smul_sub,
      ← circleIntegral.integral_sub hint_wc hint_d]
    have hpull : (w - c) ^ 2 * ((2 * π * I : ℂ)⁻¹ •
        ∮ ζ in C(c, R), (((ζ - c) ^ 2 * (ζ - w))⁻¹ • f ζ)) =
        (2 * π * I : ℂ)⁻¹ • ∮ ζ in C(c, R), ((w - c) ^ 2 • (((ζ - c) ^ 2 * (ζ - w))⁻¹ • f ζ)) := by
      rw [circleIntegral.integral_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      ring
    rw [hpull]
    congr 1
    refine circleIntegral.integral_congr hR.le fun ζ hζ => ?_
    have h1 : ζ - w ≠ 0 := hne_w ζ hζ
    have h2 : ζ - c ≠ 0 := hne_c ζ hζ
    simp only [smul_eq_mul]
    field_simp [h1, h2]
    ring
  have hM_nonneg : 0 ≤ M := by
    have hp : c + (R : ℂ) ∈ sphere c R := by simp [abs_of_pos hR]
    exact (norm_nonneg _).trans (hM _ hp)
  have h_est := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const
    (f := fun ζ => ((ζ - c) ^ 2 * (ζ - w))⁻¹ • f ζ) (c := c) (R := R)
    (C := 2 * M / R ^ 3) hR.le fun ζ hζ => by
      have hζc : ‖ζ - c‖ = R := by rwa [mem_sphere, dist_eq_norm] at hζ
      have hζw : R / 2 ≤ ‖ζ - w‖ := by
        have htri := norm_sub_le (ζ - w) (c - w)
        have heq : (ζ - w) - (c - w) = ζ - c := by ring
        rw [heq, hζc, norm_sub_rev c w] at htri
        linarith
      rw [norm_smul, norm_inv, norm_mul, norm_pow, hζc]
      have hden : R ^ 2 * (R / 2) ≤ R ^ 2 * ‖ζ - w‖ :=
        mul_le_mul_of_nonneg_left hζw (sq_nonneg R)
      have hinv : (R ^ 2 * ‖ζ - w‖)⁻¹ ≤ (R ^ 2 * (R / 2))⁻¹ :=
        inv_anti₀ (by positivity) hden
      calc (R ^ 2 * ‖ζ - w‖)⁻¹ * ‖f ζ‖
          ≤ (R ^ 2 * (R / 2))⁻¹ * M :=
            mul_le_mul hinv (hM ζ hζ) (norm_nonneg _) (by positivity)
        _ = 2 * M / R ^ 3 := by field_simp
  rw [hrepr, norm_mul, norm_pow]
  have hR_est : R * (2 * M / R ^ 3) = 2 * M / R ^ 2 := by field_simp
  calc ‖w - c‖ ^ 2 * ‖(2 * π * I : ℂ)⁻¹ • ∮ ζ in C(c, R), (((ζ - c) ^ 2 * (ζ - w))⁻¹ • f ζ)‖
      ≤ ‖w - c‖ ^ 2 * (R * (2 * M / R ^ 3)) :=
        mul_le_mul_of_nonneg_left h_est (sq_nonneg _)
    _ = (2 * M / R ^ 2) * ‖w - c‖ ^ 2 := by rw [hR_est]; ring

/-- Quadratic Taylor remainder bound for `u ↦ cos (α + u)` on `‖u‖ ≤ 1 / 2`. -/
lemma norm_cos_add_sub_sub_le {α : ℝ} {u : ℂ} (hu : ‖u‖ ≤ 1 / 2) :
    ‖Complex.cos ((α : ℂ) + u) - Complex.cos (α : ℂ) + u * Complex.sin (α : ℂ)‖ ≤
      6 * ‖u‖ ^ 2 := by
  let f : ℂ → ℂ := fun ζ => Complex.cos ((α : ℂ) + ζ)
  have hf_diff : DifferentiableOn ℂ f univ :=
    (Complex.differentiable_cos.comp (differentiable_const _ |>.add differentiable_id)).differentiableOn
  have hdf0 : deriv f 0 = -Complex.sin (α : ℂ) := by
    have h1 : HasDerivAt (fun ζ : ℂ => (α : ℂ) + ζ) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_add (α : ℂ)
    have h2 : HasDerivAt f (-Complex.sin ((α : ℂ) + 0) * 1) 0 :=
      (Complex.hasDerivAt_cos ((α : ℂ) + 0)).comp 0 h1
    simpa using h2.deriv
  have hM : ∀ ζ ∈ sphere (0 : ℂ) 1, ‖f ζ‖ ≤ 3 := by
    intro ζ hζ
    have him : |((α : ℂ) + ζ).im| ≤ 1 := by
      simp only [Complex.add_im, Complex.ofReal_im, zero_add]
      calc |ζ.im| ≤ ‖ζ‖ := Complex.abs_im_le_norm ζ
        _ = 1 := by simpa [mem_sphere, dist_eq_norm] using hζ
    calc ‖f ζ‖ ≤ Real.exp |((α : ℂ) + ζ).im| := norm_cos_le_exp_abs_im _
      _ ≤ Real.exp 1 := Real.exp_le_exp.mpr him
      _ ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have hq := norm_sub_sub_deriv_mul_le_of_circleIntegral (f := f) (U := univ) (c := 0) (w := u)
    (R := 1) (M := 3) isOpen_univ (subset_univ _) zero_lt_one hf_diff hM (by simpa using hu)
  have hrew : f u - f 0 - deriv f 0 * (u - 0) =
      Complex.cos ((α : ℂ) + u) - Complex.cos (α : ℂ) + u * Complex.sin (α : ℂ) := by
    simp only [f, hdf0, add_zero, sub_zero]
    ring
  rw [hrew] at hq
  simp only [sub_zero] at hq
  linarith

/-!
## 2. Osgood's Lemma, partial derivative continuity, and real-valuedness of `∂_y Φ`
-/

/-- Continuity of `y ↦ ∂_z F(z₀, y)` on `U` for a jointly continuous, separately holomorphic
function `F` on `V ×ˢ U`. -/
lemma continuousOn_deriv_fst_of_separately_holomorphic
    {F : ℂ → ℂ → ℂ} {V U : Set ℂ} {z₀ : ℂ}
    (hV : IsOpen V) (hU : IsOpen U) (hz₀ : z₀ ∈ V)
    (hF_cont : ContinuousOn (Function.uncurry F) (V ×ˢ U))
    (hF_w : ∀ z ∈ V, DifferentiableOn ℂ (F z) U)
    (hF_z : ∀ w ∈ U, DifferentiableOn ℂ (fun z => F z w) V) :
    ContinuousOn (fun y => deriv (fun z => F z y) z₀) U := by
  intro y₀ hy₀
  suffices ContinuousAt (fun y => deriv (fun z => F z y) z₀) y₀ from this.continuousWithinAt
  obtain ⟨r, hr, hballV⟩ := Metric.isOpen_iff.mp hV z₀ hz₀
  obtain ⟨ρ, hρ, hballU⟩ := Metric.isOpen_iff.mp hU y₀ hy₀
  set r₁ : ℝ := r / 2
  set ρ₁ : ℝ := ρ / 2
  have hr₁ : 0 < r₁ := by positivity
  have hρ₁ : 0 < ρ₁ := by positivity
  have hcbV : closedBall z₀ r₁ ⊆ V := (closedBall_subset_ball (by dsimp [r₁]; linarith)).trans hballV
  have hcbU : closedBall y₀ ρ₁ ⊆ U := (closedBall_subset_ball (by dsimp [ρ₁]; linarith)).trans hballU
  have hK_compact : IsCompact (closedBall z₀ r₁ ×ˢ closedBall y₀ ρ₁) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨M₀, hM₀⟩ := hK_compact.exists_bound_of_continuousOn
    (hF_cont.mono (Set.prod_mono hcbV hcbU))
  set M : ℝ := max M₀ 0
  have hM : ∀ z ∈ closedBall z₀ r₁, ∀ y ∈ closedBall y₀ ρ₁, ‖F z y‖ ≤ M := fun z hz y hy =>
    (hM₀ (z, y) ⟨hz, hy⟩).trans (le_max_left _ _)
  have heq : EqOn (fun y => deriv (fun z => F z y) z₀)
      (fun y => (2 * π * I : ℂ)⁻¹ * ∫ θ in Ioc (0 : ℝ) (2 * π),
        deriv (circleMap z₀ r₁) θ *
          (((circleMap z₀ r₁ θ - z₀) ^ 2)⁻¹ * F (circleMap z₀ r₁ θ) y))
      (closedBall y₀ ρ₁) := by
    intro y hy
    dsimp only
    have hcif := Complex.two_pi_I_inv_smul_circleIntegral_sub_sq_inv_smul_of_differentiable
      hV hcbV (hF_z y (hcbU hy)) (mem_ball_self hr₁)
    rw [← hcif, circleIntegral, intervalIntegral.integral_of_le Real.two_pi_pos.le]
    simp only [smul_eq_mul]
  have hdcm_c : Continuous (fun θ : ℝ => deriv (circleMap z₀ r₁) θ) := by
    simp only [deriv_circleMap]; fun_prop
  have hne : ∀ θ : ℝ, circleMap z₀ r₁ θ - z₀ ≠ 0 := fun θ =>
    sub_ne_zero.mpr (circleMap_ne_center hr₁.ne')
  have hker_c : Continuous (fun θ : ℝ =>
      deriv (circleMap z₀ r₁) θ * ((circleMap z₀ r₁ θ - z₀) ^ 2)⁻¹) :=
    hdcm_c.mul ((((continuous_circleMap z₀ r₁).sub continuous_const).pow 2).inv₀
      fun θ => pow_ne_zero 2 (hne θ))
  have hcont_cb : ContinuousOn (fun y => deriv (fun z => F z y) z₀) (closedBall y₀ ρ₁) := by
    refine ContinuousOn.congr ?_ heq
    refine continuousOn_const.mul ?_
    refine MeasureTheory.continuousOn_of_dominated (bound := fun _ => r₁ * (M / r₁ ^ 2)) ?_ ?_ ?_ ?_
    · intro y hy
      have hF_θ : Continuous (fun θ : ℝ => F (circleMap z₀ r₁ θ) y) :=
        (hF_z y (hcbU hy)).continuousOn.comp_continuous (continuous_circleMap z₀ r₁)
          fun θ => hcbV (sphere_subset_closedBall (circleMap_mem_sphere z₀ hr₁.le θ))
      have hmul : Continuous (fun θ : ℝ =>
          deriv (circleMap z₀ r₁) θ *
            (((circleMap z₀ r₁ θ - z₀) ^ 2)⁻¹ * F (circleMap z₀ r₁ θ) y)) := by
        refine (hker_c.mul hF_θ).congr fun θ => ?_
        dsimp only [Pi.mul_apply]; ring
      exact hmul.aestronglyMeasurable
    · intro y hy
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ _
      have hξ : circleMap z₀ r₁ θ ∈ sphere z₀ r₁ := circleMap_mem_sphere z₀ hr₁.le θ
      have hnorm : ‖circleMap z₀ r₁ θ - z₀‖ = r₁ := by rwa [mem_sphere, dist_eq_norm] at hξ
      rw [norm_mul, norm_mul, norm_inv, norm_pow, hnorm, deriv_circleMap, norm_mul, norm_I,
        mul_one, norm_circleMap_zero, abs_of_pos hr₁]
      have hM_nonneg : 0 ≤ M := le_max_right _ _
      gcongr
      calc (r₁ ^ 2)⁻¹ * ‖F (circleMap z₀ r₁ θ) y‖
          ≤ (r₁ ^ 2)⁻¹ * M := mul_le_mul_of_nonneg_left
            (hM _ (sphere_subset_closedBall hξ) y hy) (by positivity)
        _ = M / r₁ ^ 2 := by ring
    · exact integrableOn_const measure_Ioc_lt_top.ne
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ _
      have hξV : circleMap z₀ r₁ θ ∈ V :=
        hcbV (sphere_subset_closedBall (circleMap_mem_sphere z₀ hr₁.le θ))
      have hFy : ContinuousOn (fun y => F (circleMap z₀ r₁ θ) y) (closedBall y₀ ρ₁) :=
        (hF_w _ hξV).continuousOn.mono hcbU
      exact continuousOn_const.mul (continuousOn_const.mul hFy)
  exact hcont_cb.continuousAt (closedBall_mem_nhds y₀ hρ₁)

/-- Joint continuity of `(z, y) ↦ ∂_y F(z, y)` on `V ×ˢ U` for a jointly continuous, separately
holomorphic function `F` on `V ×ˢ U`. -/
lemma continuousOn_deriv_snd_of_separately_holomorphic
    {F : ℂ → ℂ → ℂ} {V U : Set ℂ}
    (hV : IsOpen V) (hU : IsOpen U)
    (hF_cont : ContinuousOn (Function.uncurry F) (V ×ˢ U))
    (hF_w : ∀ z ∈ V, DifferentiableOn ℂ (F z) U) :
    ContinuousOn (fun p : ℂ × ℂ => deriv (F p.1) p.2) (V ×ˢ U) := by
  rintro ⟨z₀, y₀⟩ ⟨hz₀, hy₀⟩
  suffices ContinuousAt (fun p : ℂ × ℂ => deriv (F p.1) p.2) (z₀, y₀) from
    this.continuousWithinAt
  obtain ⟨r, hr, hballV⟩ := Metric.isOpen_iff.mp hV z₀ hz₀
  obtain ⟨ρ, hρ, hballU⟩ := Metric.isOpen_iff.mp hU y₀ hy₀
  set r₁ : ℝ := r / 2
  set ρ₁ : ℝ := ρ / 4
  have hr₁ : 0 < r₁ := by positivity
  have hρ₁ : 0 < ρ₁ := by positivity
  have hcbV : closedBall z₀ r₁ ⊆ V := (closedBall_subset_ball (by dsimp [r₁]; linarith)).trans hballV
  have hcbU2 : closedBall y₀ (2 * ρ₁) ⊆ U :=
    (closedBall_subset_ball (by dsimp [ρ₁]; linarith)).trans hballU
  have hcb_shift : ∀ y ∈ closedBall y₀ ρ₁, closedBall y ρ₁ ⊆ closedBall y₀ (2 * ρ₁) := by
    intro y hy ζ hζ
    rw [mem_closedBall] at hy hζ ⊢
    linarith [dist_triangle ζ y y₀]
  have hK_compact : IsCompact (closedBall z₀ r₁ ×ˢ closedBall y₀ (2 * ρ₁)) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨M₀, hM₀⟩ := hK_compact.exists_bound_of_continuousOn
    (hF_cont.mono (Set.prod_mono hcbV hcbU2))
  set M : ℝ := max M₀ 0
  have hM : ∀ z ∈ closedBall z₀ r₁, ∀ ζ ∈ closedBall y₀ (2 * ρ₁), ‖F z ζ‖ ≤ M := fun z hz ζ hζ =>
    (hM₀ (z, ζ) ⟨hz, hζ⟩).trans (le_max_left _ _)
  let S : Set (ℂ × ℂ) := closedBall z₀ r₁ ×ˢ closedBall y₀ ρ₁
  have heq : EqOn (fun p : ℂ × ℂ => deriv (F p.1) p.2)
      (fun p : ℂ × ℂ => (2 * π * I : ℂ)⁻¹ * ∫ θ in Ioc (0 : ℝ) (2 * π),
        deriv (circleMap 0 ρ₁) θ *
          ((1 / (circleMap 0 ρ₁ θ) ^ 2) * F p.1 (p.2 + circleMap 0 ρ₁ θ))) S := by
    rintro ⟨z, y⟩ ⟨hz, hy⟩
    dsimp only
    have hcif := ((hF_w z (hcbV hz)).mono ((hcb_shift y hy).trans hcbU2)).deriv_eq_smul_circleIntegral
      hρ₁
    have hderiv_eq : deriv (F z) y =
        (2 * π * I : ℂ)⁻¹ • ∮ ζ in C(y, ρ₁), (1 / (ζ - y) ^ 2) • F z ζ := by
      rw [hcif, inv_smul_smul₀ two_pi_I_ne_zero]
    rw [hderiv_eq, smul_eq_mul]
    congr 1
    rw [circleIntegral, intervalIntegral.integral_of_le Real.two_pi_pos.le]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
    simp only [deriv_circleMap, circleMap, zero_add, add_sub_cancel_left, smul_eq_mul]
  have hcm0_ne : ∀ θ : ℝ, circleMap 0 ρ₁ θ ≠ 0 := fun θ => by
    simpa using circleMap_ne_center (c := (0 : ℂ)) hρ₁.ne' (θ := θ)
  have hker_c : Continuous (fun θ : ℝ =>
      deriv (circleMap 0 ρ₁) θ * (1 / (circleMap 0 ρ₁ θ) ^ 2)) := by
    have h1 : Continuous (fun θ : ℝ => deriv (circleMap 0 ρ₁) θ) := by
      simp only [deriv_circleMap]; fun_prop
    have h2 : Continuous (fun θ : ℝ => (1 : ℂ) / (circleMap 0 ρ₁ θ) ^ 2) :=
      continuous_const.div ((continuous_circleMap 0 ρ₁).pow 2) fun θ => pow_ne_zero 2 (hcm0_ne θ)
    exact h1.mul h2
  have hadd_mem : ∀ p ∈ S, ∀ θ : ℝ, p.2 + circleMap 0 ρ₁ θ ∈ closedBall y₀ (2 * ρ₁) := by
    intro p hp θ
    have h1 : p.2 + circleMap 0 ρ₁ θ ∈ sphere p.2 ρ₁ := by
      simpa [circleMap] using circleMap_mem_sphere p.2 hρ₁.le θ
    exact hcb_shift p.2 hp.2 (sphere_subset_closedBall h1)
  have hcontS : ContinuousOn (fun p : ℂ × ℂ => deriv (F p.1) p.2) S := by
    refine ContinuousOn.congr ?_ heq
    refine continuousOn_const.mul ?_
    refine MeasureTheory.continuousOn_of_dominated
      (bound := fun _ => ρ₁ * (M / ρ₁ ^ 2)) ?_ ?_ ?_ ?_
    · intro p hp
      have hF_θ : Continuous (fun θ : ℝ => F p.1 (p.2 + circleMap 0 ρ₁ θ)) :=
        (hF_w p.1 (hcbV hp.1)).continuousOn.comp_continuous
          (continuous_const.add (continuous_circleMap 0 ρ₁))
          fun θ => hcbU2 (hadd_mem p hp θ)
      have hmul : Continuous (fun θ : ℝ =>
          deriv (circleMap 0 ρ₁) θ *
            ((1 / (circleMap 0 ρ₁ θ) ^ 2) * F p.1 (p.2 + circleMap 0 ρ₁ θ))) := by
        refine (hker_c.mul hF_θ).congr fun θ => ?_
        dsimp only [Pi.mul_apply]; ring
      exact hmul.aestronglyMeasurable
    · intro p hp
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ _
      rw [norm_mul, norm_mul, one_div, norm_inv, norm_pow, deriv_circleMap, norm_mul, norm_I,
        mul_one, norm_circleMap_zero, abs_of_pos hρ₁]
      gcongr
      calc (ρ₁ ^ 2)⁻¹ * ‖F p.1 (p.2 + circleMap 0 ρ₁ θ)‖
          ≤ (ρ₁ ^ 2)⁻¹ * M := mul_le_mul_of_nonneg_left
            (hM p.1 hp.1 _ (hadd_mem p hp θ)) (by positivity)
        _ = M / ρ₁ ^ 2 := by ring
    · exact integrableOn_const measure_Ioc_lt_top.ne
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ _
      have hF_p : ContinuousOn (fun p : ℂ × ℂ => F p.1 (p.2 + circleMap 0 ρ₁ θ)) S :=
        hF_cont.comp (continuousOn_fst.prodMk (continuousOn_snd.add continuousOn_const))
          fun p hp => ⟨hcbV hp.1, hcbU2 (hadd_mem p hp θ)⟩
      exact continuousOn_const.mul (continuousOn_const.mul hF_p)
  exact hcontS.continuousAt (prod_mem_nhds (closedBall_mem_nhds z₀ hr₁) (closedBall_mem_nhds y₀ hρ₁))

/-- **Osgood's Lemma**: if `F : ℂ → ℂ → ℂ` is jointly continuous on `V ×ˢ U` (`V, U` open) and
separately holomorphic in each variable, then `Function.uncurry F` is complex Fréchet
differentiable at every `(z₀, y₀) ∈ V ×ˢ U` with derivative
`(dz, dy) ↦ ∂_z F(z₀, y₀) * dz + ∂_y F(z₀, y₀) * dy`. -/
theorem hasFDerivAt_uncurry_of_separately_holomorphic
    {F : ℂ → ℂ → ℂ} {V U : Set ℂ} {z₀ y₀ : ℂ}
    (hV : IsOpen V) (hU : IsOpen U) (hz₀ : z₀ ∈ V) (hy₀ : y₀ ∈ U)
    (hF_cont : ContinuousOn (Function.uncurry F) (V ×ˢ U))
    (hF_w : ∀ z ∈ V, DifferentiableOn ℂ (F z) U)
    (hF_z : ∀ w ∈ U, DifferentiableOn ℂ (fun z => F z w) V) :
    HasFDerivAt (Function.uncurry F)
      ((ContinuousLinearMap.fst ℂ ℂ ℂ).smulRight (deriv (fun z => F z y₀) z₀) +
        (ContinuousLinearMap.snd ℂ ℂ ℂ).smulRight (deriv (F z₀) y₀)) (z₀, y₀) := by
  let L : ℂ × ℂ →L[ℂ] ℂ :=
    (ContinuousLinearMap.fst ℂ ℂ ℂ).smulRight (deriv (fun z => F z y₀) z₀) +
      (ContinuousLinearMap.snd ℂ ℂ ℂ).smulRight (deriv (F z₀) y₀)
  change HasFDerivAt (Function.uncurry F) L (z₀, y₀)
  rw [hasFDerivAt_iff_isLittleO]
  obtain ⟨r, hr, hballV⟩ := Metric.isOpen_iff.mp hV z₀ hz₀
  obtain ⟨ρ, hρ, hballU⟩ := Metric.isOpen_iff.mp hU y₀ hy₀
  set δ : ℝ := min r ρ / 4
  have hδ : 0 < δ := by positivity
  have hcbV : closedBall z₀ (2 * δ) ⊆ V :=
    (closedBall_subset_ball (by dsimp [δ]; linarith [min_le_left r ρ])).trans hballV
  have hcbU : closedBall y₀ (2 * δ) ⊆ U :=
    (closedBall_subset_ball (by dsimp [δ]; linarith [min_le_right r ρ])).trans hballU
  obtain ⟨M₀, hM₀⟩ :=
    ((isCompact_closedBall z₀ (2 * δ)).prod (isCompact_closedBall y₀ (2 * δ))).exists_bound_of_continuousOn
      (hF_cont.mono (Set.prod_mono hcbV hcbU))
  set M : ℝ := max M₀ 0
  have hM_nonneg : 0 ≤ M := le_max_right _ _
  have hM : ∀ z ∈ closedBall z₀ (2 * δ), ∀ y ∈ closedBall y₀ (2 * δ), ‖F z y‖ ≤ M := fun z hz y hy =>
    (hM₀ (z, y) ⟨hz, hy⟩).trans (le_max_left _ _)
  -- Three-term decomposition `T₁ + T₂ + T₃`
  let F_z : ℂ → ℂ := fun y => deriv (fun z => F z y) z₀
  let T₁ : ℂ × ℂ → ℂ := fun p => F p.1 p.2 - F z₀ p.2 - F_z p.2 * (p.1 - z₀)
  let T₂ : ℂ × ℂ → ℂ := fun p => (F_z p.2 - F_z y₀) * (p.1 - z₀)
  let T₃ : ℂ × ℂ → ℂ := fun p => F z₀ p.2 - F z₀ y₀ - deriv (F z₀) y₀ * (p.2 - y₀)
  have hsplit : (fun p : ℂ × ℂ => Function.uncurry F p - Function.uncurry F (z₀, y₀) -
      L (p - (z₀, y₀))) = fun p => T₁ p + T₂ p + T₃ p := by
    ext ⟨z, y⟩
    simp only [Function.uncurry, L, T₁, T₂, T₃, F_z, add_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
    ring
  rw [hsplit]
  have hT₁ : T₁ =o[𝓝 (z₀, y₀)] fun p : ℂ × ℂ => p - (z₀, y₀) := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    set C : ℝ := 2 * M / (2 * δ) ^ 2
    have hC_nonneg : 0 ≤ C := by positivity
    set η : ℝ := min δ (c / (C + 1))
    have hη : 0 < η := lt_min hδ (div_pos hc (by positivity))
    filter_upwards [prod_mem_nhds (ball_mem_nhds z₀ hη) (ball_mem_nhds y₀ hη)] with p hp
    have hp1 : ‖p.1 - z₀‖ < η := by simpa [mem_ball, dist_eq_norm] using hp.1
    have hp2 : ‖p.2 - y₀‖ < η := by simpa [mem_ball, dist_eq_norm] using hp.2
    have hp1_le : ‖p.1 - z₀‖ ≤ (2 * δ) / 2 := by
      linarith [min_le_left δ (c / (C + 1))]
    have hp2_cb : p.2 ∈ closedBall y₀ (2 * δ) := by
      rw [mem_closedBall, dist_eq_norm]
      linarith [min_le_left δ (c / (C + 1))]
    have hq := norm_sub_sub_deriv_mul_le_of_circleIntegral
      (f := fun z => F z p.2) (U := V) (c := z₀) (w := p.1) (R := 2 * δ) (M := M)
      hV hcbV (by positivity) (hF_z p.2 (hcbU hp2_cb))
      (fun ζ hζ => hM ζ (sphere_subset_closedBall hζ) p.2 hp2_cb) hp1_le
    have hnorm1 : ‖p.1 - z₀‖ ≤ ‖p - (z₀, y₀)‖ := le_max_left _ _
    have hCη : C * ‖p.1 - z₀‖ ≤ c := by
      have h1 : ‖p.1 - z₀‖ ≤ c / (C + 1) := hp1.le.trans (min_le_right _ _)
      calc C * ‖p.1 - z₀‖ ≤ C * (c / (C + 1)) := mul_le_mul_of_nonneg_left h1 hC_nonneg
        _ ≤ (C + 1) * (c / (C + 1)) := by
            gcongr; linarith
        _ = c := mul_div_cancel₀ c (by positivity)
    calc ‖T₁ p‖ ≤ C * ‖p.1 - z₀‖ ^ 2 := hq
      _ = (C * ‖p.1 - z₀‖) * ‖p.1 - z₀‖ := by ring
      _ ≤ c * ‖p - (z₀, y₀)‖ :=
        mul_le_mul hCη hnorm1 (norm_nonneg _) hc.le
  have hT₂ : T₂ =o[𝓝 (z₀, y₀)] fun p : ℂ × ℂ => p - (z₀, y₀) := by
    have hFz_cont : ContinuousAt F_z y₀ :=
      (continuousOn_deriv_fst_of_separately_holomorphic hV hU hz₀ hF_cont hF_w hF_z).continuousAt
        (hU.mem_nhds hy₀)
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hev : ∀ᶠ y in 𝓝 y₀, ‖F_z y - F_z y₀‖ ≤ c := by
      have hmem : Metric.ball (F_z y₀) c ∈ 𝓝 (F_z y₀) := ball_mem_nhds _ hc
      filter_upwards [hFz_cont.preimage_mem_nhds hmem] with y hy
      change F_z y ∈ ball (F_z y₀) c at hy
      rw [mem_ball, dist_eq_norm] at hy
      exact hy.le
    filter_upwards [prod_mem_nhds Filter.univ_mem hev] with p hp
    have hnorm1 : ‖p.1 - z₀‖ ≤ ‖p - (z₀, y₀)‖ := le_max_left _ _
    dsimp only [T₂]
    rw [norm_mul]
    exact mul_le_mul hp.2 hnorm1 (norm_nonneg _) hc.le
  have hT₃ : T₃ =o[𝓝 (z₀, y₀)] fun p : ℂ × ℂ => p - (z₀, y₀) := by
    have hd : HasDerivAt (F z₀) (deriv (F z₀) y₀) y₀ :=
      ((hF_w z₀ hz₀).differentiableAt (hU.mem_nhds hy₀)).hasDerivAt
    have ho : (fun y : ℂ => F z₀ y - F z₀ y₀ - deriv (F z₀) y₀ * (y - y₀)) =o[𝓝 y₀]
        fun y : ℂ => y - y₀ := by
      simpa [mul_comm] using hd.hasFDerivAt.isLittleO
    rw [Asymptotics.isLittleO_iff] at ho ⊢
    intro c hc
    filter_upwards [prod_mem_nhds Filter.univ_mem (ho hc)] with p hp
    have hnorm2 : ‖p.2 - y₀‖ ≤ ‖p - (z₀, y₀)‖ := le_max_right _ _
    exact hp.2.trans (mul_le_mul_of_nonneg_left hnorm2 hc.le)
  exact (hT₁.add hT₂).add hT₃

/-- If a complex-differentiable function at a real point `y` is real-valued on a real neighborhood
of `y`, then its complex derivative at `y` has zero imaginary part. -/
lemma deriv_im_eq_zero_of_real {f : ℂ → ℂ} {y δ : ℝ} (hδ : 0 < δ)
    (hf : DifferentiableAt ℂ f (y : ℂ))
    (hreal : ∀ t ∈ Ioo (y - δ) (y + δ), (f (t : ℂ)).im = 0) :
    (deriv f (y : ℂ)).im = 0 := by
  have h1 : HasDerivAt (fun t : ℝ => f (t : ℂ)) (deriv f (y : ℂ)) y := by
    have hof : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) y := Complex.ofRealCLM.hasDerivAt
    have hfc := hf.hasFDerivAt.restrictScalars ℝ
    simpa [Function.comp_def] using hfc.comp_hasDerivAt y hof
  have h2 : HasDerivAt (fun t : ℝ => (f (t : ℂ)).im) (deriv f (y : ℂ)).im y :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt y h1
  have hev : (fun t : ℝ => (f (t : ℂ)).im) =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
    filter_upwards [Ioo_mem_nhds (by linarith : y - δ < y) (by linarith : y < y + δ)] with t ht
    exact hreal t ht
  have h3 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) (deriv f (y : ℂ)).im y :=
    h2.congr_of_eventuallyEq hev.symm
  exact h3.unique (hasDerivAt_const y (0 : ℝ))

/-!
## 3. Outer holomorphic branch (Step 2)
-/

/-- The outer domain `U_out` inside `ball 0 (4 * T)` obtained by excising the closed `1/100`-discs
around every cosine zero `x_j = θ + π / 2 + j * π`. -/
def outerDomain (T θ : ℝ) : Set ℂ :=
  {z ∈ ball (0 : ℂ) (4 * T) | ∀ j : ℤ, (1 / 100 : ℝ) < ‖z - (cosZero θ j : ℂ)‖}

lemma isOpen_outerDomain (T θ : ℝ) : IsOpen (outerDomain T θ) := by
  rw [Metric.isOpen_iff]
  intro z₀ hz₀
  obtain ⟨ε₀, hε₀, hball₀⟩ := Metric.isOpen_iff.mp isOpen_ball z₀ hz₀.1
  set k₀ : ℤ := ⌊(z₀.re - θ - π / 2) / π⌋
  let S : Finset ℤ := Finset.Icc (k₀ - 2) (k₀ + 2)
  have hS_open : IsOpen (⋂ j ∈ S, {z : ℂ | (1 / 100 : ℝ) < ‖z - (cosZero θ j : ℂ)‖}) := by
    refine isOpen_biInter_finset fun j _ => ?_
    exact isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
  have hz₀_S : z₀ ∈ ⋂ j ∈ S, {z : ℂ | (1 / 100 : ℝ) < ‖z - (cosZero θ j : ℂ)‖} := by
    simp only [mem_iInter, mem_ofPred_eq]
    intro j _
    exact hz₀.2 j
  obtain ⟨ε₁, hε₁, hball₁⟩ := Metric.isOpen_iff.mp hS_open z₀ hz₀_S
  refine ⟨min (min ε₀ ε₁) 1, by positivity, fun z hz => ?_⟩
  have hz_b0 : z ∈ ball z₀ ε₀ := ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hz
  have hz_b1 : z ∈ ball z₀ ε₁ := ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hz
  have hz_1 : ‖z - z₀‖ < 1 := by
    have := ball_subset_ball (min_le_right _ _) hz
    rwa [mem_ball, dist_eq_norm] at this
  refine ⟨hball₀ hz_b0, fun j => ?_⟩
  by_cases hj : j ∈ S
  · have := hball₁ hz_b1
    simp only [mem_iInter, mem_ofPred_eq] at this
    exact this j hj
  · have hpi_pos : 0 < π := Real.pi_pos
    have hpi_gt : (3 : ℝ) < π := Real.pi_gt_three
    have hk_le : (k₀ : ℝ) ≤ (z₀.re - θ - π / 2) / π := Int.floor_le _
    have hk_lt : (z₀.re - θ - π / 2) / π < (k₀ : ℝ) + 1 := Int.lt_floor_add_one _
    have hj_far : (1 : ℝ) ≤ |(j : ℝ) - (z₀.re - θ - π / 2) / π| := by
      simp only [S, Finset.mem_Icc, not_and_or, not_le] at hj
      rcases hj with hlt | hgt
      · have : (j : ℝ) ≤ (k₀ : ℝ) - 3 := by exact_mod_cast (show j ≤ k₀ - 3 by omega)
        rw [abs_of_neg (by linarith)]
        linarith
      · have : (k₀ : ℝ) + 3 ≤ (j : ℝ) := by exact_mod_cast (show k₀ + 3 ≤ j by omega)
        rw [abs_of_pos (by linarith)]
        linarith
    have hre_ge : 3 ≤ |z₀.re - cosZero θ j| := by
      have heq : z₀.re - cosZero θ j = -(((j : ℝ) - (z₀.re - θ - π / 2) / π) * π) := by
        dsimp [cosZero]
        field_simp [hpi_pos.ne']
        ring
      rw [heq, abs_neg, abs_mul, abs_of_pos hpi_pos]
      nlinarith
    have hnorm0 : 3 ≤ ‖z₀ - (cosZero θ j : ℂ)‖ := by
      calc (3 : ℝ) ≤ |z₀.re - cosZero θ j| := hre_ge
        _ = |(z₀ - (cosZero θ j : ℂ)).re| := by simp
        _ ≤ ‖z₀ - (cosZero θ j : ℂ)‖ := Complex.abs_re_le_norm _
    have htri := norm_sub_le (z - (cosZero θ j : ℂ)) (z - z₀)
    have hsub_eq : (z - (cosZero θ j : ℂ)) - (z - z₀) = z₀ - (cosZero θ j : ℂ) := by ring
    rw [hsub_eq] at htri
    linarith

/-- **Step 2 — Outer holomorphic branch**:
on `outerDomain T θ`, there is a holomorphic branch `H_out` taking values in `ball 0 (1 / 2)`
that uniquely solves `Φ z y = 0` inside `ball 0 (1 / 2)` and agrees with `h₀` on real points. -/
theorem outer_branch {T θ ρ : ℝ} {Φ : ℂ → ℂ → ℂ} {h₀ : ℝ → ℝ}
    (hT : 1 ≤ T) (hρ : ρ ≤ 1 / 100000)
    (hΦ_cont : ContinuousOn (Function.uncurry Φ) (ball (0 : ℂ) (10 * T) ×ˢ ball (0 : ℂ) 2))
    (hΦ_y : ∀ z ∈ ball (0 : ℂ) (10 * T), DifferentiableOn ℂ (Φ z) (ball (0 : ℂ) 2))
    (hΦ_z : ∀ y ∈ ball (0 : ℂ) 2, DifferentiableOn ℂ (fun z => Φ z y) (ball (0 : ℂ) (10 * T)))
    (hΦ_approx : ∀ z ∈ ball (0 : ℂ) (10 * T), ∀ y ∈ ball (0 : ℂ) 2,
      ‖Φ z y - y * Complex.cos (z - (θ : ℂ))‖ ≤ ρ * Real.exp |z.im|)
    (hh₀_bound : ∀ x ∈ Icc (-10 * T) (10 * T), |h₀ x| ≤ 1 / 100)
    (hh₀_zero : ∀ x ∈ Icc (-10 * T) (10 * T), Φ (x : ℂ) (h₀ x : ℂ) = 0) :
    ∃ H_out : ℂ → ℂ,
      DifferentiableOn ℂ H_out (outerDomain T θ) ∧
      (∀ z ∈ outerDomain T θ, H_out z ∈ ball (0 : ℂ) (1 / 2) ∧ Φ z (H_out z) = 0) ∧
      (∀ z ∈ outerDomain T θ, ∀ y ∈ ball (0 : ℂ) (1 / 2), Φ z y = 0 → y = H_out z) ∧
      (∀ x : ℝ, (x : ℂ) ∈ outerDomain T θ → H_out (x : ℂ) = (h₀ x : ℂ)) := by
  let V : Set ℂ := outerDomain T θ
  let U : Set ℂ := ball (0 : ℂ) 2
  have hV_open : IsOpen V := isOpen_outerDomain T θ
  have hU_open : IsOpen U := isOpen_ball
  have hV_sub : V ⊆ ball (0 : ℂ) (10 * T) := fun z hz =>
    ball_subset_ball (by linarith) hz.1
  have hcb_sub : closedBall (0 : ℂ) (1 / 2) ⊆ U := closedBall_subset_ball (by norm_num)
  let a : ℂ → ℂ := fun z => Complex.cos (z - (θ : ℂ))
  let c₀ : ℂ → ℂ := fun _ => 0
  let g : ℂ → ℂ → ℂ := fun z y => Φ z y - a z * y
  have ha_diff : DifferentiableOn ℂ a V :=
    (Complex.differentiable_cos.comp (differentiable_id.sub (differentiable_const _))).differentiableOn
  have hc₀_diff : DifferentiableOn ℂ c₀ V := differentiableOn_const 0
  have ha_low : ∀ z ∈ V, (1 / 1000 : ℝ) * Real.exp |z.im| ≤ ‖a z‖ := fun z hz =>
    norm_cos_ge_outside_discs fun j => (hz.2 j).le
  have ha_ne : ∀ z ∈ V, a z ≠ 0 := by
    intro z hz h0
    have hlow := ha_low z hz
    rw [h0, norm_zero] at hlow
    have : 0 < (1 / 1000 : ℝ) * Real.exp |z.im| := by positivity
    linarith
  have hc₀_mem : ∀ z ∈ V, c₀ z ∈ ball (0 : ℂ) (1 / 2) := fun _ _ =>
    mem_ball_self (by norm_num)
  have hg_cont : ContinuousOn (Function.uncurry g) (V ×ˢ U) := by
    have h1 : ContinuousOn (Function.uncurry Φ) (V ×ˢ U) :=
      hΦ_cont.mono (Set.prod_mono hV_sub Subset.rfl)
    have h2 : ContinuousOn (fun p : ℂ × ℂ => a p.1 * p.2) (V ×ˢ U) :=
      (ha_diff.continuousOn.comp continuousOn_fst fun _ hp => hp.1).mul continuousOn_snd
    exact h1.sub h2
  have hg_w : ∀ z ∈ V, DifferentiableOn ℂ (g z) U := fun z hz =>
    (hΦ_y z (hV_sub hz)).sub (differentiableOn_id.const_mul (a z))
  have hg_z : ∀ y ∈ U, DifferentiableOn ℂ (fun z => g z y) V := fun y hy =>
    ((hΦ_z y hy).mono hV_sub).sub (ha_diff.mul_const y)
  have hlt : ∀ z ∈ V, ∀ y ∈ sphere (0 : ℂ) (1 / 2), ‖g z y‖ < ‖a z * (y - c₀ z)‖ := by
    intro z hz y hy
    have hy_norm : ‖y‖ = 1 / 2 := by simpa [mem_sphere, dist_eq_norm] using hy
    have hyU : y ∈ U := hcb_sub (sphere_subset_closedBall hy)
    have h1 : ‖g z y‖ ≤ ρ * Real.exp |z.im| := by
      have hcomm : g z y = Φ z y - y * Complex.cos (z - (θ : ℂ)) := by
        dsimp [g, a]; ring
      rw [hcomm]
      exact hΦ_approx z (hV_sub hz) y hyU
    have h2 : (1 / 2000 : ℝ) * Real.exp |z.im| ≤ ‖a z * (y - c₀ z)‖ := by
      simp only [c₀, sub_zero, norm_mul, hy_norm]
      linarith [ha_low z hz]
    have hexp_pos : 0 < Real.exp |z.im| := Real.exp_pos _
    nlinarith
  obtain ⟨hmem_zero, huniq, hdiff⟩ :=
    Rouche.differentiableOn_unique_simple_root_of_rouche_linear
      hV_open hU_open hcb_sub (by norm_num : (0 : ℝ) < 1 / 2)
      ha_diff hc₀_diff ha_ne hc₀_mem hg_cont hg_w hg_z hlt
  have hF_eq : ∀ z y, a z * (y - c₀ z) + g z y = Φ z y := fun z y => by
    dsimp [g, c₀]; ring
  let H_out : ℂ → ℂ := fun z =>
    (2 * π * I : ℂ)⁻¹ • ∮ w in C(0, 1 / 2),
      w * (deriv (fun y => a z * (y - c₀ z) + g z y) w / (a z * (w - c₀ z) + g z w))
  refine ⟨H_out, hdiff, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨hB, hZ, _⟩ := hmem_zero z hz
    dsimp only at hB hZ
    exact ⟨hB, by rwa [hF_eq] at hZ⟩
  · intro z hz y hyB hΦz
    exact huniq z hz y hyB (by dsimp only; rwa [hF_eq])
  · intro x hx
    have hx_abs : |x| < 4 * T := by
      have := hx.1
      simpa [mem_ball, dist_eq_norm] using this
    have hx_Icc : x ∈ Icc (-10 * T) (10 * T) := by
      have hle := abs_le.mp hx_abs.le
      exact ⟨by linarith, by linarith⟩
    have hyB : (h₀ x : ℂ) ∈ ball (0 : ℂ) (1 / 2) := by
      rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
      linarith [hh₀_bound x hx_Icc]
    exact (huniq (x : ℂ) hx (h₀ x : ℂ) hyB (by dsimp only; rw [hF_eq]; exact hh₀_zero x hx_Icc)).symm

/-!
## 4. Local crossing zero `s_j` and exact double-zero vanishing (Step 3)
-/

/-- **Step 3 — Crossing zero and double-zero vanishing**:
for every cosine zero `x_j = cosZero θ j` with `|x_j| < 5 * T`, there exists a real crossing
point `s ∈ (x_j - 1 / 200, x_j + 1 / 200)` at which `Φ`, `∂_y Φ`, and `∂_z Φ` all vanish at
`(s, h₀ s)`, while `|sin (s - θ)| ≥ 9 / 10`. -/
theorem exists_crossing_zero {T θ ρ : ℝ} {Φ : ℂ → ℂ → ℂ} {h₀ : ℝ → ℝ} {j : ℤ}
    (hT : 1 ≤ T) (hρ : ρ ≤ 1 / 100000) (hj : |cosZero θ j| < 5 * T)
    (hΦ_cont : ContinuousOn (Function.uncurry Φ) (ball (0 : ℂ) (10 * T) ×ˢ ball (0 : ℂ) 2))
    (hΦ_y : ∀ z ∈ ball (0 : ℂ) (10 * T), DifferentiableOn ℂ (Φ z) (ball (0 : ℂ) 2))
    (hΦ_z : ∀ y ∈ ball (0 : ℂ) 2, DifferentiableOn ℂ (fun z => Φ z y) (ball (0 : ℂ) (10 * T)))
    (hΦ_real : ∀ x y : ℝ, |x| < 10 * T → |y| < 2 → (Φ (x : ℂ) (y : ℂ)).im = 0)
    (hΦ_approx : ∀ z ∈ ball (0 : ℂ) (10 * T), ∀ y ∈ ball (0 : ℂ) 2,
      ‖Φ z y - y * Complex.cos (z - (θ : ℂ))‖ ≤ ρ * Real.exp |z.im|)
    (hh₀_diff : DifferentiableOn ℝ h₀ (Icc (-10 * T) (10 * T)))
    (hh₀_bound : ∀ x ∈ Icc (-10 * T) (10 * T), |h₀ x| ≤ 1 / 100)
    (hh₀_zero : ∀ x ∈ Icc (-10 * T) (10 * T), Φ (x : ℂ) (h₀ x : ℂ) = 0) :
    ∃ s : ℝ,
      |s - cosZero θ j| < 1 / 200 ∧
      Φ (s : ℂ) (h₀ s : ℂ) = 0 ∧
      deriv (Φ (s : ℂ)) (h₀ s : ℂ) = 0 ∧
      deriv (fun z => Φ z (h₀ s : ℂ)) (s : ℂ) = 0 ∧
      (9 / 10 : ℝ) ≤ |Real.sin (s - θ)| := by
  set xj : ℝ := cosZero θ j
  set a : ℝ := xj - 1 / 200
  set b : ℝ := xj + 1 / 200
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hIcc_abs : ∀ x ∈ Icc a b, |x| < 6 * T := by
    intro x hx
    have h1 : |x - xj| ≤ 1 / 200 :=
      abs_le.mpr ⟨by dsimp [a] at hx; linarith [hx.1], by dsimp [b] at hx; linarith [hx.2]⟩
    have h2 : |x| ≤ |x - xj| + |xj| := by
      have := abs_add_le (x - xj) xj
      simpa [sub_add_cancel] using this
    linarith
  have hIcc_sub_Ioo : Icc a b ⊆ Ioo (-10 * T) (10 * T) := by
    intro x hx
    have h := abs_lt.mp (hIcc_abs x hx)
    exact ⟨by linarith, by linarith⟩
  have hIcc_sub_Icc : Icc a b ⊆ Icc (-10 * T) (10 * T) :=
    hIcc_sub_Ioo.trans Ioo_subset_Icc_self
  have hIcc_ball : ∀ x ∈ Icc a b, (x : ℂ) ∈ ball (0 : ℂ) (10 * T) := by
    intro x hx
    rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    linarith [hIcc_abs x hx]
  have hh₀_ball : ∀ x ∈ Icc a b, (h₀ x : ℂ) ∈ ball (0 : ℂ) 2 := by
    intro x hx
    rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    linarith [hh₀_bound x (hIcc_sub_Icc hx)]
  -- 1. Cauchy estimate on `∂_y Φ (x, h₀ x) - cos (x - θ)` for `x ∈ [a, b]`
  have hdy_est : ∀ x ∈ Icc a b,
      ‖deriv (Φ (x : ℂ)) (h₀ x : ℂ) - Complex.cos ((x : ℂ) - (θ : ℂ))‖ ≤ 2 * ρ := by
    intro x hx
    let E : ℂ → ℂ := fun y => Φ (x : ℂ) y - y * Complex.cos ((x : ℂ) - (θ : ℂ))
    have hE_diff : DifferentiableOn ℂ E (ball (0 : ℂ) 2) :=
      (hΦ_y (x : ℂ) (hIcc_ball x hx)).sub (differentiableOn_id.mul_const _)
    have hcb : closedBall (h₀ x : ℂ) (1 / 2) ⊆ ball (0 : ℂ) 2 := by
      intro ζ hζ
      rw [mem_closedBall, dist_eq_norm] at hζ
      rw [mem_ball, dist_zero_right]
      have htri := norm_add_le (ζ - (h₀ x : ℂ)) (h₀ x : ℂ)
      rw [sub_add_cancel] at htri
      have hy : ‖(h₀ x : ℂ)‖ ≤ 1 / 100 := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact hh₀_bound x (hIcc_sub_Icc hx)
      linarith
    have hderiv_rel : deriv (Φ (x : ℂ)) (h₀ x : ℂ) - Complex.cos ((x : ℂ) - (θ : ℂ)) =
        deriv E (h₀ x : ℂ) := by
      have hdΦ : HasDerivAt (Φ (x : ℂ)) (deriv (Φ (x : ℂ)) (h₀ x : ℂ)) (h₀ x : ℂ) :=
        ((hΦ_y (x : ℂ) (hIcc_ball x hx)).differentiableAt (isOpen_ball.mem_nhds (hh₀_ball x hx))).hasDerivAt
      have hdlin : HasDerivAt (fun y : ℂ => y * Complex.cos ((x : ℂ) - (θ : ℂ)))
          (1 * Complex.cos ((x : ℂ) - (θ : ℂ))) (h₀ x : ℂ) :=
        (hasDerivAt_id (h₀ x : ℂ)).mul_const _
      have hsub : HasDerivAt E (deriv (Φ (x : ℂ)) (h₀ x : ℂ) - 1 * Complex.cos ((x : ℂ) - (θ : ℂ)))
          (h₀ x : ℂ) := hdΦ.sub hdlin
      simpa using hsub.deriv.symm
    rw [hderiv_rel]
    have hcif := Complex.two_pi_I_inv_smul_circleIntegral_sub_sq_inv_smul_of_differentiable
      isOpen_ball hcb hE_diff (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2))
    rw [← hcif]
    have h_est := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const
      (f := fun ζ => ((ζ - (h₀ x : ℂ)) ^ 2)⁻¹ • E ζ) (c := (h₀ x : ℂ)) (R := 1 / 2)
      (C := 4 * ρ) (by norm_num) fun ζ hζ => by
        have hζ_norm : ‖ζ - (h₀ x : ℂ)‖ = 1 / 2 := by rwa [mem_sphere, dist_eq_norm] at hζ
        have hζU : ζ ∈ ball (0 : ℂ) 2 := hcb (sphere_subset_closedBall hζ)
        have hE_le : ‖E ζ‖ ≤ ρ := by
          have := hΦ_approx (x : ℂ) (hIcc_ball x hx) ζ hζU
          simpa [E] using this
        rw [norm_smul, norm_inv, norm_pow, hζ_norm]
        norm_num
        linarith
    linarith
  -- 2. Imaginary part of `∂_y Φ (x, h₀ x)` vanishes for `x ∈ [a, b]`
  have hdy_im : ∀ x ∈ Icc a b, (deriv (Φ (x : ℂ)) (h₀ x : ℂ)).im = 0 := by
    intro x hx
    refine deriv_im_eq_zero_of_real (δ := 1) zero_lt_one ?_ ?_
    · exact (hΦ_y (x : ℂ) (hIcc_ball x hx)).differentiableAt (isOpen_ball.mem_nhds (hh₀_ball x hx))
    · intro t ht
      have htx : |x| < 10 * T := by linarith [hIcc_abs x hx]
      have hy : |h₀ x| ≤ 1 / 100 := hh₀_bound x (hIcc_sub_Icc hx)
      have htt : |t| < 2 := abs_lt.mpr ⟨by linarith [ht.1, (abs_le.mp hy).1],
        by linarith [ht.2, (abs_le.mp hy).2]⟩
      exact hΦ_real x t htx htt
  -- 3. Continuity and sign change of `ψ x := (∂_y Φ (x, h₀ x)).re` on `[a, b]`
  let ψ : ℝ → ℝ := fun x => (deriv (Φ (x : ℂ)) (h₀ x : ℂ)).re
  have hψ_cont : ContinuousOn ψ (Icc a b) := by
    have hdy_cont : ContinuousOn (fun p : ℂ × ℂ => deriv (Φ p.1) p.2)
        (ball (0 : ℂ) (10 * T) ×ˢ ball (0 : ℂ) 2) :=
      continuousOn_deriv_snd_of_separately_holomorphic isOpen_ball isOpen_ball hΦ_cont hΦ_y
    have hmap : ContinuousOn (fun x : ℝ => ((x : ℂ), (h₀ x : ℂ))) (Icc a b) :=
      (Complex.continuous_ofReal.continuousOn).prodMk
        (Complex.continuous_ofReal.comp_continuousOn (hh₀_diff.continuousOn.mono hIcc_sub_Icc))
    have hcomp : ContinuousOn (fun x : ℝ => deriv (Φ (x : ℂ)) (h₀ x : ℂ)) (Icc a b) :=
      hdy_cont.comp hmap fun x hx => ⟨hIcc_ball x hx, hh₀_ball x hx⟩
    exact Complex.continuous_re.comp_continuousOn hcomp
  have hψ_approx : ∀ x ∈ Icc a b, |ψ x - Real.cos (x - θ)| ≤ 2 * ρ := by
    intro x hx
    have hre : (deriv (Φ (x : ℂ)) (h₀ x : ℂ) - Complex.cos ((x : ℂ) - (θ : ℂ))).re =
        ψ x - Real.cos (x - θ) := by
      have hc : Complex.cos ((x : ℂ) - (θ : ℂ)) = ((Real.cos (x - θ) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_sub, Complex.ofReal_cos]
      rw [hc, Complex.sub_re, Complex.ofReal_re]
    calc |ψ x - Real.cos (x - θ)|
        = |(deriv (Φ (x : ℂ)) (h₀ x : ℂ) - Complex.cos ((x : ℂ) - (θ : ℂ))).re| := by rw [hre]
      _ ≤ ‖deriv (Φ (x : ℂ)) (h₀ x : ℂ) - Complex.cos ((x : ℂ) - (θ : ℂ))‖ :=
          Complex.abs_re_le_norm _
      _ ≤ 2 * ρ := hdy_est x hx
  have hsin_low : (1 / 400 : ℝ) < Real.sin (1 / 200) := by
    have hj : 2 / π * (1 / 200) ≤ Real.sin (1 / 200) :=
      Real.mul_le_sin (by norm_num) (by linarith [Real.pi_gt_three])
    have hpi_lt : π < 3.15 := Real.pi_lt_d2
    have hpi_pos : 0 < π := Real.pi_pos
    have h1 : (1 / 400 : ℝ) * π < 2 * (1 / 200) := by nlinarith
    have h2 : (1 / 400 : ℝ) < 2 / π * (1 / 200) := by
      rw [div_mul_eq_mul_div, lt_div_iff₀ hpi_pos]
      exact h1
    linarith
  have hcos_a : Real.cos (a - θ) = (-1 : ℝ) ^ j * Real.sin (1 / 200) := by
    have h1 : a - θ = (π / 2 - 1 / 200) + (j : ℝ) * π := by
      dsimp [a, xj, cosZero]; ring
    rw [h1, cos_add_int_mul_pi_eq_pow, Real.cos_pi_div_two_sub]
  have hcos_b : Real.cos (b - θ) = -((-1 : ℝ) ^ j * Real.sin (1 / 200)) := by
    have h1 : b - θ = (1 / 200 + π / 2) + (j : ℝ) * π := by
      dsimp [b, xj, cosZero]; ring
    rw [h1, cos_add_int_mul_pi_eq_pow, Real.cos_add_pi_div_two]
    ring
  have hpow_cases : (-1 : ℝ) ^ j = 1 ∨ (-1 : ℝ) ^ j = -1 := by
    have habs : |(-1 : ℝ) ^ j| = 1 := by simp
    exact eq_or_eq_neg_of_abs_eq habs
  have hψa_est := abs_sub_le_iff.mp (hψ_approx a (left_mem_Icc.mpr hab))
  have hψb_est := abs_sub_le_iff.mp (hψ_approx b (right_mem_Icc.mpr hab))
  have hs_exists : ∃ s ∈ Ioo a b, ψ s = 0 := by
    rcases hpow_cases with hpos | hneg
    · have hψa_pos : 0 < ψ a := by rw [hcos_a, hpos, one_mul] at hψa_est; linarith
      have hψb_neg : ψ b < 0 := by rw [hcos_b, hpos, one_mul] at hψb_est; linarith
      obtain ⟨s, hsIcc, hψs⟩ := intermediate_value_Icc' hab hψ_cont ⟨hψb_neg.le, hψa_pos.le⟩
      have hsa : a < s := lt_of_le_of_ne hsIcc.1 (fun h => by rw [← h] at hψs; linarith)
      have hsb : s < b := lt_of_le_of_ne hsIcc.2 (fun h => by rw [h] at hψs; linarith)
      exact ⟨s, ⟨hsa, hsb⟩, hψs⟩
    · have hψa_neg : ψ a < 0 := by rw [hcos_a, hneg] at hψa_est; linarith
      have hψb_pos : 0 < ψ b := by rw [hcos_b, hneg] at hψb_est; linarith
      obtain ⟨s, hsIcc, hψs⟩ := intermediate_value_Icc hab hψ_cont ⟨hψa_neg.le, hψb_pos.le⟩
      have hsa : a < s := lt_of_le_of_ne hsIcc.1 (fun h => by rw [← h] at hψs; linarith)
      have hsb : s < b := lt_of_le_of_ne hsIcc.2 (fun h => by rw [h] at hψs; linarith)
      exact ⟨s, ⟨hsa, hsb⟩, hψs⟩
  obtain ⟨s, hsIoo, hψs⟩ := hs_exists
  have hsIcc : s ∈ Icc a b := Ioo_subset_Icc_self hsIoo
  have hs_dist : |s - xj| < 1 / 200 :=
    abs_lt.mpr ⟨by dsimp [a] at hsIoo; linarith [hsIoo.1], by dsimp [b] at hsIoo; linarith [hsIoo.2]⟩
  have hΦ_s : Φ (s : ℂ) (h₀ s : ℂ) = 0 := hh₀_zero s (hIcc_sub_Icc hsIcc)
  have hdy_s : deriv (Φ (s : ℂ)) (h₀ s : ℂ) = 0 := by
    apply Complex.ext
    · simpa [ψ] using hψs
    · simpa using hdy_im s hsIcc
  -- 4. Differentiate `x ↦ Φ (x, h₀ x) = 0` at `s` via Osgood's lemma to get `∂_z Φ (s, h₀ s) = 0`
  have hdz_s : deriv (fun z => Φ z (h₀ s : ℂ)) (s : ℂ) = 0 := by
    have hFderiv := (hasFDerivAt_uncurry_of_separately_holomorphic isOpen_ball isOpen_ball
      (hIcc_ball s hsIcc) (hh₀_ball s hsIcc) hΦ_cont hΦ_y hΦ_z).restrictScalars ℝ
    have hs_Ioo10 : s ∈ Ioo (-10 * T) (10 * T) := hIcc_sub_Ioo hsIcc
    have hh₀_at : HasDerivAt h₀ (deriv h₀ s) s :=
      (hh₀_diff.differentiableAt (Icc_mem_nhds hs_Ioo10.1 hs_Ioo10.2)).hasDerivAt
    have hγ : HasDerivAt (fun x : ℝ => ((x : ℂ), (h₀ x : ℂ)))
        ((1 : ℂ), ((deriv h₀ s : ℝ) : ℂ)) s := by
      have h1 : HasDerivAt (fun x : ℝ => (x : ℂ)) (1 : ℂ) s := Complex.ofRealCLM.hasDerivAt
      have h2 : HasDerivAt (fun x : ℝ => (h₀ x : ℂ)) ((deriv h₀ s : ℝ) : ℂ) s := by
        simpa [Function.comp_def] using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hh₀_at
      exact h1.prodMk h2
    have hcomp := hFderiv.comp_hasDerivAt s hγ
    have hev : (Function.uncurry Φ ∘ fun x : ℝ => ((x : ℂ), (h₀ x : ℂ))) =ᶠ[𝓝 s] fun _ => (0 : ℂ) := by
      filter_upwards [Ioo_mem_nhds hs_Ioo10.1 hs_Ioo10.2] with x hx
      exact hh₀_zero x (Ioo_subset_Icc_self hx)
    have h0 : HasDerivAt (fun _ : ℝ => (0 : ℂ)) _ s := hcomp.congr_of_eventuallyEq hev.symm
    have heq0 := h0.unique (hasDerivAt_const s (0 : ℂ))
    change ((ContinuousLinearMap.fst ℂ ℂ ℂ).smulRight (deriv (fun z => Φ z (h₀ s : ℂ)) (s : ℂ)) +
      (ContinuousLinearMap.snd ℂ ℂ ℂ).smulRight (deriv (Φ (s : ℂ)) (h₀ s : ℂ)))
      ((1 : ℂ), ((deriv h₀ s : ℝ) : ℂ)) = 0 at heq0
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul, one_mul, hdy_s, mul_zero, add_zero] at heq0
    exact heq0
  -- 5. Lower bound `|sin (s - θ)| ≥ 9 / 10`
  have hsin_s : (9 / 10 : ℝ) ≤ |Real.sin (s - θ)| := by
    have h1 : s - θ = ((s - xj) + π / 2) + (j : ℝ) * π := by
      dsimp [xj, cosZero]; ring
    rw [h1, abs_sin_add_int_mul_pi, Real.sin_add_pi_div_two]
    have h2 : |Real.cos (s - xj) - 1| ≤ |s - xj| := by
      simpa using Real.abs_cos_sub_cos_le (s - xj) 0
    have h3 : (9 / 10 : ℝ) ≤ Real.cos (s - xj) := by
      linarith [(abs_sub_le_iff.mp h2).2, hs_dist]
    exact h3.trans (le_abs_self _)
  exact ⟨s, hs_dist, hΦ_s, hdy_s, hdz_s, hsin_s⟩

/-!
## 5. Quadratic Rouché bound and local crossing branch `H_j` (Step 4)
-/

/-- **Quadratic Rouché bound near a crossing point**:
at a crossing point `(s, y₀)` where `Φ = ∂_y Φ = ∂_z Φ = 0`, `|s| < 6 * T`, `|y₀| ≤ 1 / 100`,
and `|sin (s - θ)| ≥ 9 / 10`, for every complex `u, v` with `0 < ‖u‖ < 1 / 50` and
`‖u‖ / 3 ≤ ‖v‖ ≤ ‖u‖`, the remainder after subtracting the linear-in-`v` leading term
`(-sin (s - θ) * u) * v` has strictly smaller modulus than that leading term. -/
lemma local_crossing_rouche_bound {T θ ρ s y₀ : ℝ} {Φ : ℂ → ℂ → ℂ}
    (hT : 1 ≤ T) (hρ₀ : 0 ≤ ρ) (hρ : ρ ≤ 1 / 100000)
    (hs : |s| < 6 * T) (hy₀ : |y₀| ≤ 1 / 100)
    (hΦ_cont : ContinuousOn (Function.uncurry Φ) (ball (0 : ℂ) (10 * T) ×ˢ ball (0 : ℂ) 2))
    (hΦ_y : ∀ z ∈ ball (0 : ℂ) (10 * T), DifferentiableOn ℂ (Φ z) (ball (0 : ℂ) 2))
    (hΦ_z : ∀ y ∈ ball (0 : ℂ) 2, DifferentiableOn ℂ (fun z => Φ z y) (ball (0 : ℂ) (10 * T)))
    (hΦ_approx : ∀ z ∈ ball (0 : ℂ) (10 * T), ∀ y ∈ ball (0 : ℂ) 2,
      ‖Φ z y - y * Complex.cos (z - (θ : ℂ))‖ ≤ ρ * Real.exp |z.im|)
    (hΦ_zero : Φ (s : ℂ) (y₀ : ℂ) = 0)
    (hdy_zero : deriv (Φ (s : ℂ)) (y₀ : ℂ) = 0)
    (hdz_zero : deriv (fun z => Φ z (y₀ : ℂ)) (s : ℂ) = 0)
    (hsin : (9 / 10 : ℝ) ≤ |Real.sin (s - θ)|)
    {u v : ℂ} (hu_pos : 0 < ‖u‖) (hu_lt : ‖u‖ < 1 / 50)
    (hv_lo : ‖u‖ / 3 ≤ ‖v‖) (hv_hi : ‖v‖ ≤ ‖u‖) :
    ‖Φ ((s : ℂ) + u) ((y₀ : ℂ) + v) - (-(Real.sin (s - θ) : ℂ) * u) * v‖ <
      ‖(-(Real.sin (s - θ) : ℂ) * u) * v‖ := by
  set α : ℝ := s - θ
  let q : ℂ → ℂ := fun t => Φ ((s : ℂ) + t * u) ((y₀ : ℂ) + t * v)
  let q_main : ℂ → ℂ := fun t => ((y₀ : ℂ) + t * v) * Complex.cos ((α : ℂ) + t * u)
  let q_E : ℂ → ℂ := fun t => q t - q_main t
  set R_open : ℝ := 1 / (3 * ‖u‖)
  set R_circ : ℝ := 1 / (4 * ‖u‖)
  have hR_open_pos : 0 < R_open := by positivity
  have hR_circ_pos : 0 < R_circ := by positivity
  have hcb_sub : closedBall (0 : ℂ) R_circ ⊆ ball (0 : ℂ) R_open := by
    apply closedBall_subset_ball
    dsimp [R_circ, R_open]
    have h1 : 3 * ‖u‖ < 4 * ‖u‖ := by linarith
    exact one_div_lt_one_div_of_lt (by positivity) h1
  have hmap_in : ∀ t ∈ ball (0 : ℂ) R_open,
      ((s : ℂ) + t * u) ∈ ball (0 : ℂ) (10 * T) ∧ ((y₀ : ℂ) + t * v) ∈ ball (0 : ℂ) 2 := by
    intro t ht
    have ht_lt : ‖t‖ < 1 / (3 * ‖u‖) := by simpa [mem_ball, dist_zero_right, R_open] using ht
    have htu : ‖t * u‖ < 1 / 3 := by
      rw [norm_mul]
      calc ‖t‖ * ‖u‖ < (1 / (3 * ‖u‖)) * ‖u‖ := mul_lt_mul_of_pos_right ht_lt hu_pos
        _ = 1 / 3 := by field_simp [hu_pos.ne']
    have htv : ‖t * v‖ < 1 / 3 := by
      rw [norm_mul]
      calc ‖t‖ * ‖v‖ ≤ ‖t‖ * ‖u‖ := mul_le_mul_of_nonneg_left hv_hi (norm_nonneg _)
        _ < 1 / 3 := by simpa [norm_mul] using htu
    constructor
    · rw [mem_ball, dist_zero_right]
      have htri := norm_add_le (s : ℂ) (t * u)
      rw [Complex.norm_real, Real.norm_eq_abs] at htri
      linarith
    · rw [mem_ball, dist_zero_right]
      have htri := norm_add_le (y₀ : ℂ) (t * v)
      rw [Complex.norm_real, Real.norm_eq_abs] at htri
      linarith
  have hq_diff : DifferentiableOn ℂ q (ball (0 : ℂ) R_open) := by
    intro t ht
    obtain ⟨hz, hy⟩ := hmap_in t ht
    have hF := hasFDerivAt_uncurry_of_separately_holomorphic isOpen_ball isOpen_ball hz hy
      hΦ_cont hΦ_y hΦ_z
    have hline : HasDerivAt (fun τ : ℂ => ((s : ℂ) + τ * u, (y₀ : ℂ) + τ * v)) (u, v) t := by
      have h1 : HasDerivAt (fun τ : ℂ => (s : ℂ) + τ * u) u t := by
        simpa using ((hasDerivAt_id t).mul_const u).const_add (s : ℂ)
      have h2 : HasDerivAt (fun τ : ℂ => (y₀ : ℂ) + τ * v) v t := by
        simpa using ((hasDerivAt_id t).mul_const v).const_add (y₀ : ℂ)
      exact h1.prodMk h2
    exact (hF.comp_hasDerivAt t hline).differentiableAt.differentiableWithinAt
  have hq0 : q 0 = 0 := by simpa [q] using hΦ_zero
  have hdq0 : deriv q 0 = 0 := by
    obtain ⟨hz, hy⟩ := hmap_in 0 (mem_ball_self hR_open_pos)
    have hz0 : (s : ℂ) ∈ ball (0 : ℂ) (10 * T) := by simpa using hz
    have hy0 : (y₀ : ℂ) ∈ ball (0 : ℂ) 2 := by simpa using hy
    have hF := hasFDerivAt_uncurry_of_separately_holomorphic isOpen_ball isOpen_ball hz0 hy0
      hΦ_cont hΦ_y hΦ_z
    have hline : HasDerivAt (fun τ : ℂ => ((s : ℂ) + τ * u, (y₀ : ℂ) + τ * v)) (u, v) 0 := by
      have h1 : HasDerivAt (fun τ : ℂ => (s : ℂ) + τ * u) u 0 := by
        simpa using ((hasDerivAt_id (0 : ℂ)).mul_const u).const_add (s : ℂ)
      have h2 : HasDerivAt (fun τ : ℂ => (y₀ : ℂ) + τ * v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℂ)).mul_const v).const_add (y₀ : ℂ)
      exact h1.prodMk h2
    have hF0 : HasFDerivAt (Function.uncurry Φ)
        ((ContinuousLinearMap.fst ℂ ℂ ℂ).smulRight (deriv (fun z => Φ z (y₀ : ℂ)) (s : ℂ)) +
          (ContinuousLinearMap.snd ℂ ℂ ℂ).smulRight (deriv (Φ (s : ℂ)) (y₀ : ℂ)))
        ((s : ℂ) + (0 : ℂ) * u, (y₀ : ℂ) + (0 : ℂ) * v) := by
      simpa using hF
    have hcomp := hF0.comp_hasDerivAt (0 : ℂ) hline
    have hd := hcomp.deriv
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul, hdz_zero, hdy_zero, mul_zero, add_zero] at hd
    exact hd
  have hqm_hasDeriv : HasDerivAt q_main
      (v * Complex.cos (α : ℂ) - (y₀ : ℂ) * Complex.sin (α : ℂ) * u) 0 := by
    have h1 : HasDerivAt (fun t : ℂ => (y₀ : ℂ) + t * v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).mul_const v).const_add (y₀ : ℂ)
    have h2 : HasDerivAt (fun t : ℂ => (α : ℂ) + t * u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).mul_const u).const_add (α : ℂ)
    have h3 : HasDerivAt (fun t : ℂ => Complex.cos ((α : ℂ) + t * u))
        (-Complex.sin (α : ℂ) * u) 0 := by
      simpa [Function.comp_def] using (Complex.hasDerivAt_cos ((α : ℂ) + 0 * u)).comp (0 : ℂ) h2
    have hmul := h1.mul h3
    convert hmul using 1
    simp only [zero_mul, add_zero]
    ring
  have hqm_diff : DifferentiableOn ℂ q_main (ball (0 : ℂ) R_open) :=
    ((differentiable_const _ |>.add (differentiable_id.mul_const v)).mul
      (Complex.differentiable_cos.comp
        (differentiable_const _ |>.add (differentiable_id.mul_const u)))).differentiableOn
  have hqE_diff : DifferentiableOn ℂ q_E (ball (0 : ℂ) R_open) := hq_diff.sub hqm_diff
  have hqE_deriv0 : deriv q_E 0 = -deriv q_main 0 := by
    have hdq : HasDerivAt q 0 0 := by
      have h := (hq_diff.differentiableAt (ball_mem_nhds 0 hR_open_pos)).hasDerivAt
      rwa [hdq0] at h
    have hdm : HasDerivAt q_main (deriv q_main 0) 0 := hqm_hasDeriv.differentiableAt.hasDerivAt
    have hsub : HasDerivAt q_E (0 - deriv q_main 0) 0 := hdq.sub hdm
    simpa using hsub.deriv
  -- Exact splitting of `Φ(s + u, y₀ + v) - (-sin α * u) * v`
  have hsplit : Φ ((s : ℂ) + u) ((y₀ : ℂ) + v) - (-(Real.sin α : ℂ) * u) * v =
      ((y₀ : ℂ) + v) * (Complex.cos ((α : ℂ) + u) - Complex.cos (α : ℂ) + u * Complex.sin (α : ℂ)) +
        (q_E 1 - q_E 0 - deriv q_E 0 * ((1 : ℂ) - 0)) := by
    have hq1 : q 1 = Φ ((s : ℂ) + u) ((y₀ : ℂ) + v) := by simp [q]
    have hqE1 : q_E 1 = q 1 - q_main 1 := rfl
    have hqE0 : q_E 0 = -q_main 0 := by simp [q_E, hq0]
    have hdm0 : deriv q_main 0 = v * Complex.cos (α : ℂ) - (y₀ : ℂ) * Complex.sin (α : ℂ) * u :=
      hqm_hasDeriv.deriv
    have hsin_cast : (Real.sin α : ℂ) = Complex.sin (α : ℂ) := Complex.ofReal_sin α
    rw [← hq1, hqE1, hqE0, hqE_deriv0, hdm0, hsin_cast]
    simp only [q_main, one_mul, zero_mul, add_zero, sub_zero]
    ring
  -- Bound the main remainder term
  have hterm1 : ‖((y₀ : ℂ) + v) *
      (Complex.cos ((α : ℂ) + u) - Complex.cos (α : ℂ) + u * Complex.sin (α : ℂ))‖ ≤
      (18 / 100 : ℝ) * ‖u‖ ^ 2 := by
    have hcoeff : ‖(y₀ : ℂ) + v‖ ≤ 3 / 100 := by
      have htri := norm_add_le (y₀ : ℂ) v
      rw [Complex.norm_real, Real.norm_eq_abs] at htri
      linarith
    have hcos_rem : ‖Complex.cos ((α : ℂ) + u) - Complex.cos (α : ℂ) + u * Complex.sin (α : ℂ)‖ ≤
        6 * ‖u‖ ^ 2 := norm_cos_add_sub_sub_le (by linarith)
    rw [norm_mul]
    calc ‖(y₀ : ℂ) + v‖ *
          ‖Complex.cos ((α : ℂ) + u) - Complex.cos (α : ℂ) + u * Complex.sin (α : ℂ)‖
        ≤ (3 / 100 : ℝ) * (6 * ‖u‖ ^ 2) :=
          mul_le_mul hcoeff hcos_rem (norm_nonneg _) (by norm_num)
      _ = (18 / 100 : ℝ) * ‖u‖ ^ 2 := by ring
  -- Bound the `E` remainder term via 1-variable Cauchy quadratic remainder on `C(0, 1 / (4‖u‖))`
  have hterm2 : ‖q_E 1 - q_E 0 - deriv q_E 0 * ((1 : ℂ) - 0)‖ ≤ (1 / 100 : ℝ) * ‖u‖ ^ 2 := by
    have hw_le : ‖(1 : ℂ) - 0‖ ≤ R_circ / 2 := by
      rw [sub_zero, norm_one]
      dsimp [R_circ]
      have : 8 * ‖u‖ ≤ 1 := by linarith
      rw [div_div, le_div_iff₀ (by positivity)]
      linarith
    have hM_E : ∀ ζ ∈ sphere (0 : ℂ) R_circ, ‖q_E ζ‖ ≤ 3 * ρ := by
      intro ζ hζ
      have hζ_in := hmap_in ζ (hcb_sub (sphere_subset_closedBall hζ))
      have hζ_norm : ‖ζ‖ = 1 / (4 * ‖u‖) := by simpa [mem_sphere, dist_zero_right, R_circ] using hζ
      have hqE_eq : q_E ζ =
          Φ ((s : ℂ) + ζ * u) ((y₀ : ℂ) + ζ * v) -
            ((y₀ : ℂ) + ζ * v) * Complex.cos (((s : ℂ) + ζ * u) - (θ : ℂ)) := by
        have harg : (α : ℂ) + ζ * u = ((s : ℂ) + ζ * u) - (θ : ℂ) := by
          dsimp [α]; push_cast; ring
        simp only [q_E, q, q_main, harg]
      rw [hqE_eq]
      have him_le : |((s : ℂ) + ζ * u).im| ≤ 1 := by
        simp only [Complex.add_im, Complex.ofReal_im, zero_add]
        calc |(ζ * u).im| ≤ ‖ζ * u‖ := Complex.abs_im_le_norm _
          _ = ‖ζ‖ * ‖u‖ := norm_mul _ _
          _ = (1 / (4 * ‖u‖)) * ‖u‖ := by rw [hζ_norm]
          _ = 1 / 4 := by field_simp [hu_pos.ne']
          _ ≤ 1 := by norm_num
      have hexp_le : Real.exp |((s : ℂ) + ζ * u).im| ≤ 3 := by
        calc Real.exp |((s : ℂ) + ζ * u).im| ≤ Real.exp 1 := Real.exp_le_exp.mpr him_le
          _ ≤ 3 := by linarith [Real.exp_one_lt_d9]
      calc ‖Φ ((s : ℂ) + ζ * u) ((y₀ : ℂ) + ζ * v) -
              ((y₀ : ℂ) + ζ * v) * Complex.cos (((s : ℂ) + ζ * u) - (θ : ℂ))‖
          ≤ ρ * Real.exp |((s : ℂ) + ζ * u).im| := hΦ_approx _ hζ_in.1 _ hζ_in.2
        _ ≤ ρ * 3 := mul_le_mul_of_nonneg_left hexp_le hρ₀
        _ = 3 * ρ := by ring
    have hqE_est := norm_sub_sub_deriv_mul_le_of_circleIntegral
      isOpen_ball hcb_sub hR_circ_pos hqE_diff hM_E hw_le
    have hrhs : (2 * (3 * ρ) / R_circ ^ 2) * ‖(1 : ℂ) - 0‖ ^ 2 = 96 * ρ * ‖u‖ ^ 2 := by
      simp only [sub_zero, norm_one, one_pow, mul_one, R_circ]
      field_simp [hu_pos.ne']
      ring
    rw [hrhs] at hqE_est
    have h96 : 96 * ρ ≤ 1 / 100 := by linarith
    calc ‖q_E 1 - q_E 0 - deriv q_E 0 * ((1 : ℂ) - 0)‖
        ≤ 96 * ρ * ‖u‖ ^ 2 := hqE_est
      _ ≤ (1 / 100 : ℝ) * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_right h96 (sq_nonneg _)
  -- Lower bound on leading term `‖(-sin α * u) * v‖ ≥ (30 / 100) * ‖u‖ ^ 2`
  have hlead : (30 / 100 : ℝ) * ‖u‖ ^ 2 ≤ ‖(-(Real.sin α : ℂ) * u) * v‖ := by
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    have h1 : (9 / 10 : ℝ) * ‖u‖ ≤ |Real.sin α| * ‖u‖ :=
      mul_le_mul_of_nonneg_right hsin hu_pos.le
    calc (30 / 100 : ℝ) * ‖u‖ ^ 2
        = ((9 / 10 : ℝ) * ‖u‖) * (‖u‖ / 3) := by ring
      _ ≤ (|Real.sin α| * ‖u‖) * ‖v‖ :=
          mul_le_mul h1 hv_lo (by positivity) (by positivity)
  have hu2_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos hu_pos
  change ‖Φ ((s : ℂ) + u) ((y₀ : ℂ) + v) - (-(Real.sin α : ℂ) * u) * v‖ <
    ‖(-(Real.sin α : ℂ) * u) * v‖
  rw [hsplit]
  have hsum : ‖((y₀ : ℂ) + v) *
        (Complex.cos ((α : ℂ) + u) - Complex.cos (α : ℂ) + u * Complex.sin (α : ℂ)) +
        (q_E 1 - q_E 0 - deriv q_E 0 * ((1 : ℂ) - 0))‖ ≤ (19 / 100 : ℝ) * ‖u‖ ^ 2 := by
    calc _ ≤ ‖((y₀ : ℂ) + v) *
              (Complex.cos ((α : ℂ) + u) - Complex.cos (α : ℂ) + u * Complex.sin (α : ℂ))‖ +
            ‖q_E 1 - q_E 0 - deriv q_E 0 * ((1 : ℂ) - 0)‖ := norm_add_le _ _
      _ ≤ (18 / 100 : ℝ) * ‖u‖ ^ 2 + (1 / 100 : ℝ) * ‖u‖ ^ 2 := add_le_add hterm1 hterm2
      _ = (19 / 100 : ℝ) * ‖u‖ ^ 2 := by ring
  calc ‖((y₀ : ℂ) + v) *
        (Complex.cos ((α : ℂ) + u) - Complex.cos (α : ℂ) + u * Complex.sin (α : ℂ)) +
        (q_E 1 - q_E 0 - deriv q_E 0 * ((1 : ℂ) - 0))‖
      ≤ (19 / 100 : ℝ) * ‖u‖ ^ 2 := hsum
    _ < (30 / 100 : ℝ) * ‖u‖ ^ 2 := by nlinarith
    _ ≤ ‖(-(Real.sin α : ℂ) * u) * v‖ := hlead

/-- **Step 4 — Local crossing branch `H_j`**:
near every cosine zero `x_j = cosZero θ j` with `|x_j| < 5 * T`, there exist a real crossing
point `s` (`|s - x_j| < 1 / 200`) and a holomorphic function `H_j` on `ball (s : ℂ) (1 / 50)`
taking values in `ball 0 (1 / 2)`, solving `Φ z (H_j z) = 0`, and agreeing with `h₀` on the
real interval `|x - s| < 1 / 50`. -/
theorem exists_local_crossing_branch {T θ ρ : ℝ} {Φ : ℂ → ℂ → ℂ} {h₀ : ℝ → ℝ} {j : ℤ}
    (hT : 1 ≤ T) (hρ₀ : 0 ≤ ρ) (hρ : ρ ≤ 1 / 100000) (hj : |cosZero θ j| < 5 * T)
    (hΦ_cont : ContinuousOn (Function.uncurry Φ) (ball (0 : ℂ) (10 * T) ×ˢ ball (0 : ℂ) 2))
    (hΦ_y : ∀ z ∈ ball (0 : ℂ) (10 * T), DifferentiableOn ℂ (Φ z) (ball (0 : ℂ) 2))
    (hΦ_z : ∀ y ∈ ball (0 : ℂ) 2, DifferentiableOn ℂ (fun z => Φ z y) (ball (0 : ℂ) (10 * T)))
    (hΦ_real : ∀ x y : ℝ, |x| < 10 * T → |y| < 2 → (Φ (x : ℂ) (y : ℂ)).im = 0)
    (hΦ_approx : ∀ z ∈ ball (0 : ℂ) (10 * T), ∀ y ∈ ball (0 : ℂ) 2,
      ‖Φ z y - y * Complex.cos (z - (θ : ℂ))‖ ≤ ρ * Real.exp |z.im|)
    (hh₀_diff : DifferentiableOn ℝ h₀ (Icc (-10 * T) (10 * T)))
    (hh₀_bound : ∀ x ∈ Icc (-10 * T) (10 * T), |h₀ x| ≤ 1 / 100)
    (hh₀_deriv : ∀ x ∈ Icc (-10 * T) (10 * T), |deriv h₀ x| ≤ 1 / 4)
    (hh₀_zero : ∀ x ∈ Icc (-10 * T) (10 * T), Φ (x : ℂ) (h₀ x : ℂ) = 0) :
    ∃ (s : ℝ) (H_j : ℂ → ℂ),
      |s - cosZero θ j| < 1 / 200 ∧
      DifferentiableOn ℂ H_j (ball (s : ℂ) (1 / 50)) ∧
      (∀ z ∈ ball (s : ℂ) (1 / 50), H_j z ∈ ball (0 : ℂ) (1 / 2) ∧ Φ z (H_j z) = 0) ∧
      (∀ x : ℝ, |x - s| < 1 / 50 → H_j (x : ℂ) = (h₀ x : ℂ)) := by
  obtain ⟨s, hs_dist, hΦ_s, hdy_s, hdz_s, hsin_s⟩ :=
    exists_crossing_zero hT hρ hj hΦ_cont hΦ_y hΦ_z hΦ_real hΦ_approx
      hh₀_diff hh₀_bound hh₀_zero
  set y₀ : ℝ := h₀ s
  have hs_abs : |s| < 6 * T := by
    have htri := abs_add_le (s - cosZero θ j) (cosZero θ j)
    rw [sub_add_cancel] at htri
    linarith
  have hs_Icc : s ∈ Icc (-10 * T) (10 * T) := by
    have h := abs_lt.mp hs_abs
    exact ⟨by linarith, by linarith⟩
  have hy₀_bound : |y₀| ≤ 1 / 100 := hh₀_bound s hs_Icc
  let F_loc : ℂ → ℂ → ℂ := fun u v => Φ ((s : ℂ) + u) ((y₀ : ℂ) + v)
  let a_loc : ℂ → ℂ := fun u => (-(Real.sin (s - θ) : ℂ)) * u
  let g_loc : ℂ → ℂ → ℂ := fun u v => F_loc u v - a_loc u * v
  have ha_ne : ∀ u : ℂ, u ≠ 0 → a_loc u ≠ 0 := by
    intro u hu
    refine mul_ne_zero ?_ hu
    rw [neg_ne_zero, Complex.ofReal_ne_zero]
    intro h0
    rw [h0, abs_zero] at hsin_s
    norm_num at hsin_s
  have hshift_z : ∀ u ∈ ball (0 : ℂ) (1 / 50), (s : ℂ) + u ∈ ball (0 : ℂ) (10 * T) := by
    intro u hu
    rw [mem_ball, dist_zero_right] at hu ⊢
    have htri := norm_add_le (s : ℂ) u
    rw [Complex.norm_real, Real.norm_eq_abs] at htri
    linarith
  have hshift_y : ∀ v ∈ ball (0 : ℂ) (1 / 2), (y₀ : ℂ) + v ∈ ball (0 : ℂ) 2 := by
    intro v hv
    rw [mem_ball, dist_zero_right] at hv ⊢
    have htri := norm_add_le (y₀ : ℂ) v
    rw [Complex.norm_real, Real.norm_eq_abs] at htri
    linarith
  have hF_eq : ∀ u v, a_loc u * (v - 0) + g_loc u v = F_loc u v := fun u v => by
    dsimp [g_loc]; ring
  have hg_y : ∀ u ∈ ball (0 : ℂ) (1 / 50), DifferentiableOn ℂ (g_loc u) (ball (0 : ℂ) (1 / 2)) := by
    intro u hu
    have h1 : DifferentiableOn ℂ (F_loc u) (ball (0 : ℂ) (1 / 2)) :=
      (hΦ_y ((s : ℂ) + u) (hshift_z u hu)).comp
        (differentiableOn_const (y₀ : ℂ) |>.add differentiableOn_id)
        fun v hv => hshift_y v hv
    exact h1.sub (differentiableOn_id.const_mul (a_loc u))
  -- Pointwise unique root `v_raw u ∈ ball 0 (‖u‖ / 2)` for `u ∈ ball 0 (1 / 50) \ {0}`
  let v_raw : ℂ → ℂ := fun u =>
    (2 * π * I : ℂ)⁻¹ • ∮ w in C(0, ‖u‖ / 2), w * (deriv (F_loc u) w / F_loc u w)
  have hv_raw_spec : ∀ u ∈ ball (0 : ℂ) (1 / 50) \ {(0 : ℂ)},
      v_raw u ∈ ball (0 : ℂ) (‖u‖ / 2) ∧ F_loc u (v_raw u) = 0 ∧
        (∀ w ∈ ball (0 : ℂ) (‖u‖ / 2), F_loc u w = 0 → w = v_raw u) := by
    intro u ⟨huB, hu0⟩
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    have hu_lt : ‖u‖ < 1 / 50 := by simpa [mem_ball, dist_zero_right] using huB
    have hcb : closedBall (0 : ℂ) (‖u‖ / 2) ⊆ ball (0 : ℂ) (1 / 2) :=
      closedBall_subset_ball (by linarith)
    have hlt : ∀ w ∈ sphere (0 : ℂ) (‖u‖ / 2), ‖g_loc u w‖ < ‖a_loc u * (w - 0)‖ := by
      intro w hw
      have hw_norm : ‖w‖ = ‖u‖ / 2 := by simpa [mem_sphere, dist_zero_right] using hw
      rw [sub_zero]
      exact local_crossing_rouche_bound hT hρ₀ hρ hs_abs hy₀_bound hΦ_cont hΦ_y hΦ_z hΦ_approx
        hΦ_s hdy_s hdz_s hsin_s hu_pos hu_lt (by linarith) (by linarith)
    obtain ⟨hmem, hzero, huniq, _, _⟩ := Rouche.existsUnique_simple_root_of_rouche_linear
      (ha_ne u hu0) (mem_ball_self (by positivity : 0 < ‖u‖ / 2))
      isOpen_ball hcb (hg_y u huB) hlt
    have hfun : (fun w => a_loc u * (w - 0) + g_loc u w) = F_loc u := funext (hF_eq u)
    rw [hfun] at hmem hzero huniq
    exact ⟨hmem, hzero, huniq⟩
  -- Holomorphicity of `v_raw` on the punctured disc `ball 0 (1 / 50) \ {0}`
  have hv_raw_diff : DifferentiableOn ℂ v_raw (ball (0 : ℂ) (1 / 50) \ {(0 : ℂ)}) := by
    intro u₀ ⟨hu₀B, hu₀0⟩
    suffices DifferentiableAt ℂ v_raw u₀ from this.differentiableWithinAt
    have hu₀_pos : 0 < ‖u₀‖ := norm_pos_iff.mpr hu₀0
    have hu₀_lt : ‖u₀‖ < 1 / 50 := by simpa [mem_ball, dist_zero_right] using hu₀B
    set R₀ : ℝ := ‖u₀‖ / 2
    set δ : ℝ := min (‖u₀‖ / 4) (1 / 50 - ‖u₀‖)
    have hR₀ : 0 < R₀ := by positivity
    have hδ : 0 < δ := lt_min (by positivity) (by linarith)
    have hV_sub : ball u₀ δ ⊆ ball (0 : ℂ) (1 / 50) \ {(0 : ℂ)} := by
      intro u hu
      have hd : ‖u - u₀‖ < δ := by rwa [mem_ball, dist_eq_norm] at hu
      have hd1 : ‖u - u₀‖ < ‖u₀‖ / 4 := lt_of_lt_of_le hd (min_le_left _ _)
      have hd2 : ‖u - u₀‖ < 1 / 50 - ‖u₀‖ := lt_of_lt_of_le hd (min_le_right _ _)
      have hu_lt : ‖u‖ < 1 / 50 := by
        have htri := norm_add_le (u - u₀) u₀
        rw [sub_add_cancel] at htri
        linarith
      have hu_pos : 0 < ‖u‖ := by
        have htri := norm_sub_le u (u - u₀)
        have heq : u - (u - u₀) = u₀ := by ring
        rw [heq] at htri
        linarith
      exact ⟨by simpa [mem_ball, dist_zero_right] using hu_lt,
        fun h0 => by rw [h0, norm_zero] at hu_pos; linarith⟩
    have hcb₀ : closedBall (0 : ℂ) R₀ ⊆ ball (0 : ℂ) (1 / 2) :=
      closedBall_subset_ball (by dsimp [R₀]; linarith)
    have ha_diff : DifferentiableOn ℂ a_loc (ball u₀ δ) :=
      (differentiable_id.const_mul _).differentiableOn
    have hc₀_diff : DifferentiableOn ℂ (fun _ : ℂ => (0 : ℂ)) (ball u₀ δ) :=
      differentiableOn_const 0
    have hg_cont_loc : ContinuousOn (Function.uncurry g_loc) (ball u₀ δ ×ˢ ball (0 : ℂ) (1 / 2)) := by
      have hF_c : ContinuousOn (Function.uncurry F_loc) (ball u₀ δ ×ˢ ball (0 : ℂ) (1 / 2)) :=
        hΦ_cont.comp
          ((continuousOn_const.add continuousOn_fst).prodMk
            (continuousOn_const.add continuousOn_snd))
          fun p hp => ⟨hshift_z p.1 (hV_sub hp.1).1, hshift_y p.2 hp.2⟩
      have hlin_c : ContinuousOn (fun p : ℂ × ℂ => a_loc p.1 * p.2)
          (ball u₀ δ ×ˢ ball (0 : ℂ) (1 / 2)) :=
        (ha_diff.continuousOn.comp continuousOn_fst fun _ hp => hp.1).mul continuousOn_snd
      exact hF_c.sub hlin_c
    have hg_z_loc : ∀ v ∈ ball (0 : ℂ) (1 / 2), DifferentiableOn ℂ (fun u => g_loc u v) (ball u₀ δ) := by
      intro v hv
      have h1 : DifferentiableOn ℂ (fun u => F_loc u v) (ball u₀ δ) :=
        (hΦ_z ((y₀ : ℂ) + v) (hshift_y v hv)).comp
          (differentiableOn_const (s : ℂ) |>.add differentiableOn_id)
          fun u hu => hshift_z u (hV_sub hu).1
      exact h1.sub (ha_diff.mul_const v)
    have hlt_loc : ∀ u ∈ ball u₀ δ, ∀ w ∈ sphere (0 : ℂ) R₀, ‖g_loc u w‖ < ‖a_loc u * (w - 0)‖ := by
      intro u hu w hw
      have hd : ‖u - u₀‖ < ‖u₀‖ / 4 := lt_of_lt_of_le (by rwa [mem_ball, dist_eq_norm] at hu)
        (min_le_left _ _)
      have hu_lo : (3 / 4 : ℝ) * ‖u₀‖ < ‖u‖ := by
        have htri := norm_sub_le u (u - u₀)
        have heq : u - (u - u₀) = u₀ := by ring
        rw [heq] at htri
        linarith
      have hu_hi : ‖u‖ < (5 / 4 : ℝ) * ‖u₀‖ := by
        have htri := norm_add_le (u - u₀) u₀
        rw [sub_add_cancel] at htri
        linarith
      have hu_lt : ‖u‖ < 1 / 50 := by simpa [mem_ball, dist_zero_right] using (hV_sub hu).1
      have hw_norm : ‖w‖ = R₀ := by simpa [mem_sphere, dist_zero_right] using hw
      rw [sub_zero]
      exact local_crossing_rouche_bound hT hρ₀ hρ hs_abs hy₀_bound hΦ_cont hΦ_y hΦ_z hΦ_approx
        hΦ_s hdy_s hdz_s hsin_s (by linarith) hu_lt
        (by dsimp [R₀] at hw_norm; linarith) (by dsimp [R₀] at hw_norm; linarith)
    obtain ⟨hloc_mem, hloc_uniq, hloc_diff⟩ :=
      Rouche.differentiableOn_unique_simple_root_of_rouche_linear
        isOpen_ball isOpen_ball hcb₀ hR₀ ha_diff hc₀_diff
        (fun u hu => ha_ne u (hV_sub hu).2) (fun _ _ => mem_ball_self hR₀)
        hg_cont_loc (fun u hu => hg_y u (hV_sub hu).1) hg_z_loc hlt_loc
    let H_loc : ℂ → ℂ := fun u =>
      (2 * π * I : ℂ)⁻¹ • ∮ w in C(0, R₀),
        w * (deriv (fun v => a_loc u * (v - 0) + g_loc u v) w / (a_loc u * (w - 0) + g_loc u w))
    have hev : v_raw =ᶠ[𝓝 u₀] H_loc := by
      filter_upwards [ball_mem_nhds u₀ hδ] with u hu
      obtain ⟨hvr_mem, hvr_zero, hvr_uniq⟩ := hv_raw_spec u (hV_sub hu)
      obtain ⟨hl_mem, hl_zero, _⟩ := hloc_mem u hu
      dsimp only at hl_mem hl_zero
      rw [hF_eq] at hl_zero
      rcases le_total (‖u‖ / 2) R₀ with hle | hle
      · exact hloc_uniq u hu (v_raw u) (ball_subset_ball hle hvr_mem) (by dsimp only; rwa [hF_eq])
      · exact (hvr_uniq (H_loc u) (ball_subset_ball hle hl_mem) hl_zero).symm
    exact (hloc_diff.differentiableAt (ball_mem_nhds u₀ hδ)).congr_of_eventuallyEq hev
  -- Removable singularity at `u = 0`
  let v_j : ℂ → ℂ := Function.update v_raw 0 0
  have hv_j_diff : DifferentiableOn ℂ v_j (ball (0 : ℂ) (1 / 50)) := by
    refine Rouche.differentiableOn_removable_of_bound (C := 1 / 2) (by norm_num) hv_raw_diff ?_
    intro u hu
    have hmem := (hv_raw_spec u hu).1
    rw [mem_ball, dist_zero_right] at hmem
    rw [sub_zero]
    linarith
  have hv_j_bound : ∀ u ∈ ball (0 : ℂ) (1 / 50), ‖v_j u‖ ≤ ‖u‖ / 2 := by
    intro u hu
    by_cases hu0 : u = 0
    · simp [v_j, hu0]
    · simp only [v_j, Function.update_of_ne hu0]
      have hmem := (hv_raw_spec u ⟨hu, hu0⟩).1
      rw [mem_ball, dist_zero_right] at hmem
      exact hmem.le
  have hv_j_zero : ∀ u ∈ ball (0 : ℂ) (1 / 50), F_loc u (v_j u) = 0 := by
    intro u hu
    by_cases hu0 : u = 0
    · simp [v_j, hu0, F_loc, hΦ_s, y₀]
    · simp only [v_j, Function.update_of_ne hu0]
      exact (hv_raw_spec u ⟨hu, hu0⟩).2.1
  -- Shift back to `s`
  let H_j : ℂ → ℂ := fun z => (y₀ : ℂ) + v_j (z - (s : ℂ))
  refine ⟨s, H_j, hs_dist, ?_, ?_, ?_⟩
  · have hsub_diff : DifferentiableOn ℂ (fun z : ℂ => z - (s : ℂ)) (ball (s : ℂ) (1 / 50)) :=
      differentiableOn_id.sub_const (s : ℂ)
    have hmaps : MapsTo (fun z : ℂ => z - (s : ℂ)) (ball (s : ℂ) (1 / 50)) (ball (0 : ℂ) (1 / 50)) := by
      intro z hz
      simpa [mem_ball, dist_eq_norm] using hz
    exact (differentiableOn_const (y₀ : ℂ)).add (hv_j_diff.comp hsub_diff hmaps)
  · intro z hz
    have hu : z - (s : ℂ) ∈ ball (0 : ℂ) (1 / 50) := by simpa [mem_ball, dist_eq_norm] using hz
    have hu_lt : ‖z - (s : ℂ)‖ < 1 / 50 := by simpa [mem_ball, dist_zero_right] using hu
    constructor
    · rw [mem_ball, dist_zero_right]
      have htri := norm_add_le (y₀ : ℂ) (v_j (z - (s : ℂ)))
      rw [Complex.norm_real, Real.norm_eq_abs] at htri
      linarith [hv_j_bound (z - (s : ℂ)) hu]
    · have hz0 := hv_j_zero (z - (s : ℂ)) hu
      simpa [F_loc, H_j, add_sub_cancel] using hz0
  · intro x hx
    by_cases hxs : x = s
    · simp [H_j, hxs, v_j, y₀]
    · set u_r : ℝ := x - s
      have hu_ne : (u_r : ℂ) ≠ 0 := by
        rw [Complex.ofReal_ne_zero]
        exact sub_ne_zero.mpr hxs
      have hu_B : (u_r : ℂ) ∈ ball (0 : ℂ) (1 / 50) := by
        rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
        exact hx
      have hx_Icc : x ∈ Icc (-10 * T) (10 * T) := by
        have htri := abs_add_le (x - s) s
        rw [sub_add_cancel] at htri
        have h := abs_le.mp (show |x| ≤ 7 * T by linarith)
        exact ⟨by linarith, by linarith⟩
      -- Mean Value Theorem on the segment between `s` and `x` gives `|h₀ x - h₀ s| ≤ (1 / 4) * |x - s|`
      have hmvt : |h₀ x - y₀| ≤ (1 / 4 : ℝ) * |x - s| := by
        have hseg : ∀ a₁ b₁ : ℝ, a₁ < b₁ → Icc a₁ b₁ ⊆ Ioo (-10 * T) (10 * T) →
            |h₀ b₁ - h₀ a₁| ≤ (1 / 4 : ℝ) * (b₁ - a₁) := by
          intro a₁ b₁ hab₁ hsub₁
          have hsub_Icc : Icc a₁ b₁ ⊆ Icc (-10 * T) (10 * T) := hsub₁.trans Ioo_subset_Icc_self
          have hderiv₁ : ∀ t ∈ Ioo a₁ b₁, HasDerivAt h₀ (deriv h₀ t) t := by
            intro t ht
            have ht_in := hsub₁ (Ioo_subset_Icc_self ht)
            exact (hh₀_diff.differentiableAt (Icc_mem_nhds ht_in.1 ht_in.2)).hasDerivAt
          obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope h₀ (deriv h₀) hab₁
            (hh₀_diff.continuousOn.mono hsub_Icc) hderiv₁
          have hcd := hh₀_deriv c (hsub_Icc (Ioo_subset_Icc_self hc))
          have hba : 0 < b₁ - a₁ := sub_pos.mpr hab₁
          have hdiv : |h₀ b₁ - h₀ a₁| / (b₁ - a₁) ≤ 1 / 4 := by
            rw [← abs_of_pos hba, ← abs_div, ← hslope]
            exact hcd
          exact (div_le_iff₀ hba).mp hdiv
        rcases lt_or_gt_of_ne hxs with hlt | hgt
        · have hsub₁ : Icc x s ⊆ Ioo (-10 * T) (10 * T) := by
            intro t ht
            have h1 := abs_lt.mp hs_abs
            exact ⟨by linarith [ht.1, (abs_lt.mp hx).1], by linarith [ht.2]⟩
          have h := hseg x s hlt hsub₁
          rw [abs_sub_comm (h₀ x) y₀, abs_sub_comm x s, abs_of_pos (sub_pos.mpr hlt)]
          exact h
        · have hsub₁ : Icc s x ⊆ Ioo (-10 * T) (10 * T) := by
            intro t ht
            have h1 := abs_lt.mp hs_abs
            exact ⟨by linarith [ht.1], by linarith [ht.2, (abs_lt.mp hx).2]⟩
          have h := hseg s x hgt hsub₁
          rw [abs_of_pos (sub_pos.mpr hgt)]
          exact h
      have hw_mem : ((h₀ x - y₀ : ℝ) : ℂ) ∈ ball (0 : ℂ) (‖(u_r : ℂ)‖ / 2) := by
        rw [mem_ball, dist_zero_right, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]
        have hu_pos : 0 < |x - s| := abs_pos.mpr (sub_ne_zero.mpr hxs)
        linarith
      have hw_zero : F_loc (u_r : ℂ) ((h₀ x - y₀ : ℝ) : ℂ) = 0 := by
        have h1 : (s : ℂ) + (u_r : ℂ) = (x : ℂ) := by push_cast [u_r]; ring
        have h2 : (y₀ : ℂ) + ((h₀ x - y₀ : ℝ) : ℂ) = (h₀ x : ℂ) := by push_cast; ring
        dsimp [F_loc]
        rw [h1, h2]
        exact hh₀_zero x hx_Icc
      have huniq := (hv_raw_spec (u_r : ℂ) ⟨hu_B, hu_ne⟩).2.2 ((h₀ x - y₀ : ℝ) : ℂ) hw_mem hw_zero
      have hsub_cast : (x : ℂ) - (s : ℂ) = (u_r : ℂ) := by push_cast [u_r]; ring
      dsimp [H_j, v_j]
      rw [hsub_cast, Function.update_of_ne hu_ne, ← huniq]
      push_cast
      ring

/-!
## 6. Global uniqueness gluing and main theorem (Step 5)
-/

/-- **Main Theorem (Claim I §4.2, strict `‖H z‖ < 1 / 2` form)**:
gluing `outer_branch` with the pairwise disjoint crossing-disc branches `exists_local_crossing_branch`
yields a holomorphic continuation `H` of `h₀` to `ball 0 (4 * T)` with `‖H z‖ < 1 / 2`,
`Φ z (H z) = 0`, and `H (x : ℂ) = (h₀ x : ℂ)` on `(-4 * T, 4 * T)`. -/
theorem crossing_discs_continuation_half {T θ ρ : ℝ} {Φ : ℂ → ℂ → ℂ} {h₀ : ℝ → ℝ}
    (hT : 1 ≤ T) (hρ₀ : 0 ≤ ρ) (hρ : ρ ≤ 1 / 100000)
    (hΦ_cont : ContinuousOn (Function.uncurry Φ) (ball (0 : ℂ) (10 * T) ×ˢ ball (0 : ℂ) 2))
    (hΦ_y : ∀ z ∈ ball (0 : ℂ) (10 * T), DifferentiableOn ℂ (Φ z) (ball (0 : ℂ) 2))
    (hΦ_z : ∀ y ∈ ball (0 : ℂ) 2, DifferentiableOn ℂ (fun z => Φ z y) (ball (0 : ℂ) (10 * T)))
    (hΦ_real : ∀ x y : ℝ, |x| < 10 * T → |y| < 2 → (Φ (x : ℂ) (y : ℂ)).im = 0)
    (hΦ_approx : ∀ z ∈ ball (0 : ℂ) (10 * T), ∀ y ∈ ball (0 : ℂ) 2,
      ‖Φ z y - y * Complex.cos (z - (θ : ℂ))‖ ≤ ρ * Real.exp |z.im|)
    (hh₀_diff : DifferentiableOn ℝ h₀ (Icc (-10 * T) (10 * T)))
    (hh₀_bound : ∀ x ∈ Icc (-10 * T) (10 * T), |h₀ x| ≤ 1 / 100)
    (hh₀_deriv : ∀ x ∈ Icc (-10 * T) (10 * T), |deriv h₀ x| ≤ 1 / 4)
    (hh₀_zero : ∀ x ∈ Icc (-10 * T) (10 * T), Φ (x : ℂ) (h₀ x : ℂ) = 0) :
    ∃ H : ℂ → ℂ,
      DifferentiableOn ℂ H (ball (0 : ℂ) (4 * T)) ∧
      (∀ z ∈ ball (0 : ℂ) (4 * T), ‖H z‖ < 1 / 2) ∧
      (∀ z ∈ ball (0 : ℂ) (4 * T), Φ z (H z) = 0) ∧
      (∀ x : ℝ, |x| < 4 * T → H (x : ℂ) = (h₀ x : ℂ)) := by
  classical
  -- Step 2: Outer branch
  obtain ⟨H_out, hHout_diff, hHout_mem_zero, hHout_uniq, hHout_real⟩ :=
    outer_branch hT hρ hΦ_cont hΦ_y hΦ_z hΦ_approx hh₀_bound hh₀_zero
  -- Step 4: Choice of local crossing point `s j` and local branch `H_loc j` for each `j`
  let P_loc : ℤ → ℝ → (ℂ → ℂ) → Prop := fun j s H_j =>
    |s - cosZero θ j| < 1 / 200 ∧
    DifferentiableOn ℂ H_j (ball (s : ℂ) (1 / 50)) ∧
    (∀ z ∈ ball (s : ℂ) (1 / 50), H_j z ∈ ball (0 : ℂ) (1 / 2) ∧ Φ z (H_j z) = 0) ∧
    (∀ x : ℝ, |x - s| < 1 / 50 → H_j (x : ℂ) = (h₀ x : ℂ))
  have hloc_ex : ∀ j : ℤ, |cosZero θ j| < 5 * T → ∃ s H_j, P_loc j s H_j := fun j hj =>
    exists_local_crossing_branch hT hρ₀ hρ hj hΦ_cont hΦ_y hΦ_z hΦ_real hΦ_approx
      hh₀_diff hh₀_bound hh₀_deriv hh₀_zero
  let s : ℤ → ℝ := fun j =>
    if h : |cosZero θ j| < 5 * T then (hloc_ex j h).choose else cosZero θ j
  let H_loc : ℤ → ℂ → ℂ := fun j =>
    if h : |cosZero θ j| < 5 * T then (hloc_ex j h).choose_spec.choose else fun _ => 0
  have hP_loc : ∀ j : ℤ, |cosZero θ j| < 5 * T → P_loc j (s j) (H_loc j) := by
    intro j hj
    simp only [s, H_loc, hj, ↓reduceDIte]
    exact (hloc_ex j hj).choose_spec.choose_spec
  -- Pairwise disjointness of the crossing balls `ball (s j) (1 / 50)`
  have hdisj : ∀ j k : ℤ, |cosZero θ j| < 5 * T → |cosZero θ k| < 5 * T →
      ∀ z : ℂ, z ∈ ball (s j : ℂ) (1 / 50) → z ∈ ball (s k : ℂ) (1 / 50) → j = k := by
    intro j k hj hk z hzj hzk
    by_contra hne
    have hdiff_int : (1 : ℝ) ≤ |(j : ℝ) - (k : ℝ)| := by
      have h1 : (1 : ℤ) ≤ |j - k| := Int.one_le_abs (sub_ne_zero.mpr hne)
      have h2 : ((1 : ℤ) : ℝ) ≤ ((|j - k| : ℤ) : ℝ) := by exact_mod_cast h1
      simpa [Int.cast_abs, Int.cast_sub] using h2
    have hxj_xk : (3 : ℝ) < |cosZero θ j - cosZero θ k| := by
      have heq : cosZero θ j - cosZero θ k = ((j : ℝ) - (k : ℝ)) * π := by
        dsimp [cosZero]; ring
      rw [heq, abs_mul, abs_of_pos Real.pi_pos]
      nlinarith [Real.pi_gt_three]
    have hsj_dist := (hP_loc j hj).1
    have hsk_dist := (hP_loc k hk).1
    have hs_sep : (2 : ℝ) < |s j - s k| := by
      have htri1 := abs_add_le (cosZero θ j - s j) (s j - cosZero θ k)
      rw [sub_add_sub_cancel] at htri1
      have htri2 := abs_add_le (s j - s k) (s k - cosZero θ k)
      rw [sub_add_sub_cancel] at htri2
      rw [abs_sub_comm (cosZero θ j) (s j)] at htri1
      linarith
    have hzs_j : ‖z - (s j : ℂ)‖ < 1 / 50 := by simpa [mem_ball, dist_eq_norm] using hzj
    have hzs_k : ‖z - (s k : ℂ)‖ < 1 / 50 := by simpa [mem_ball, dist_eq_norm] using hzk
    have hnorm_sep : ‖(s j : ℂ) - (s k : ℂ)‖ < 1 / 25 := by
      have htri := norm_sub_le (z - (s k : ℂ)) (z - (s j : ℂ))
      have heq : (z - (s k : ℂ)) - (z - (s j : ℂ)) = (s j : ℂ) - (s k : ℂ) := by ring
      rw [heq] at htri
      linarith
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hnorm_sep
    linarith
  -- Overlap agreement: on `outerDomain T θ ∩ ball (s j) (1 / 50)`, `H_loc j = H_out`
  have hoverlap : ∀ j : ℤ, |cosZero θ j| < 5 * T →
      ∀ z ∈ outerDomain T θ, z ∈ ball (s j : ℂ) (1 / 50) → H_loc j z = H_out z := by
    intro j hj z hz_out hz_loc
    obtain ⟨hmem, hzero⟩ := (hP_loc j hj).2.2.1 z hz_loc
    exact hHout_uniq z hz_out (H_loc j z) hmem hzero
  -- Covering of `ball 0 (4 * T)` by `outerDomain T θ` and the crossing balls
  have hcover : ∀ z ∈ ball (0 : ℂ) (4 * T),
      z ∈ outerDomain T θ ∨ ∃ j : ℤ, |cosZero θ j| < 5 * T ∧ z ∈ ball (s j : ℂ) (1 / 50) := by
    intro z hz
    by_cases hout : z ∈ outerDomain T θ
    · exact Or.inl hout
    · right
      have hnot_all : ¬ ∀ j : ℤ, (1 / 100 : ℝ) < ‖z - (cosZero θ j : ℂ)‖ := fun hall =>
        hout ⟨hz, hall⟩
      push Not at hnot_all
      obtain ⟨j, hj_le⟩ := hnot_all
      have hz_lt : ‖z‖ < 4 * T := by simpa [mem_ball, dist_zero_right] using hz
      have hj_bound : |cosZero θ j| < 5 * T := by
        have htri := norm_sub_le z (z - (cosZero θ j : ℂ))
        have heq : z - (z - (cosZero θ j : ℂ)) = (cosZero θ j : ℂ) := by ring
        rw [heq, Complex.norm_real, Real.norm_eq_abs] at htri
        linarith
      refine ⟨j, hj_bound, ?_⟩
      rw [mem_ball, dist_eq_norm]
      have htri := norm_add_le (z - (cosZero θ j : ℂ)) ((cosZero θ j : ℂ) - (s j : ℂ))
      rw [sub_add_sub_cancel] at htri
      have hsj_dist : ‖(cosZero θ j : ℂ) - (s j : ℂ)‖ < 1 / 200 := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
        exact (hP_loc j hj_bound).1
      linarith
  -- Global glued function `H`
  let H : ℂ → ℂ := fun z =>
    if h : ∃ j : ℤ, |cosZero θ j| < 5 * T ∧ z ∈ ball (s j : ℂ) (1 / 50)
    then H_loc h.choose z
    else H_out z
  have hH_eq_loc : ∀ j : ℤ, |cosZero θ j| < 5 * T →
      ∀ z ∈ ball (s j : ℂ) (1 / 50), H z = H_loc j z := by
    intro j hj z hz
    have hex : ∃ k : ℤ, |cosZero θ k| < 5 * T ∧ z ∈ ball (s k : ℂ) (1 / 50) := ⟨j, hj, hz⟩
    simp only [H, hex, ↓reduceDIte]
    have hkeq : hex.choose = j :=
      hdisj hex.choose j hex.choose_spec.1 hj z hex.choose_spec.2 hz
    rw [hkeq]
  have hH_eq_out : ∀ z ∈ outerDomain T θ, H z = H_out z := by
    intro z hz
    dsimp only [H]
    split_ifs with hex
    · exact hoverlap hex.choose hex.choose_spec.1 z hz hex.choose_spec.2
    · rfl
  refine ⟨H, ?_, ?_, ?_, ?_⟩
  · -- 1. `DifferentiableOn ℂ H (ball 0 (4 * T))`
    intro z hz
    suffices DifferentiableAt ℂ H z from this.differentiableWithinAt
    rcases hcover z hz with hout | ⟨j, hj, hzj⟩
    · have hev : H =ᶠ[𝓝 z] H_out := by
        filter_upwards [(isOpen_outerDomain T θ).mem_nhds hout] with w hw
        exact hH_eq_out w hw
      exact (hHout_diff.differentiableAt ((isOpen_outerDomain T θ).mem_nhds hout)).congr_of_eventuallyEq
        hev
    · have hev : H =ᶠ[𝓝 z] H_loc j := by
        filter_upwards [isOpen_ball.mem_nhds hzj] with w hw
        exact hH_eq_loc j hj w hw
      exact ((hP_loc j hj).2.1.differentiableAt (isOpen_ball.mem_nhds hzj)).congr_of_eventuallyEq hev
  · -- 2. `∀ z ∈ ball 0 (4 * T), ‖H z‖ < 1 / 2`
    intro z hz
    rcases hcover z hz with hout | ⟨j, hj, hzj⟩
    · rw [hH_eq_out z hout]
      simpa [mem_ball, dist_zero_right] using (hHout_mem_zero z hout).1
    · rw [hH_eq_loc j hj z hzj]
      simpa [mem_ball, dist_zero_right] using ((hP_loc j hj).2.2.1 z hzj).1
  · -- 3. `∀ z ∈ ball 0 (4 * T), Φ z (H z) = 0`
    intro z hz
    rcases hcover z hz with hout | ⟨j, hj, hzj⟩
    · rw [hH_eq_out z hout]
      exact (hHout_mem_zero z hout).2
    · rw [hH_eq_loc j hj z hzj]
      exact ((hP_loc j hj).2.2.1 z hzj).2
  · -- 4. `∀ x : ℝ, |x| < 4 * T → H (x : ℂ) = (h₀ x : ℂ)`
    intro x hx
    have hxB : (x : ℂ) ∈ ball (0 : ℂ) (4 * T) := by
      rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
      exact hx
    rcases hcover (x : ℂ) hxB with hout | ⟨j, hj, hxj⟩
    · rw [hH_eq_out (x : ℂ) hout]
      exact hHout_real x hout
    · rw [hH_eq_loc j hj (x : ℂ) hxj]
      have hdist : |x - s j| < 1 / 50 := by
        rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hxj
        exact hxj
      exact (hP_loc j hj).2.2.2 x hdist

/-- **Main Theorem (Claim I §4.2, `‖H z‖ ≤ 1` form)**:
under the §4.1 product approximation and shallow real `C¹` nodal graph hypotheses, there exists
a holomorphic continuation `H` of `h₀` to `ball 0 (4 * T)` with `‖H z‖ ≤ 1`, `Φ z (H z) = 0`,
and `H (x : ℂ) = (h₀ x : ℂ)` for all real `|x| < 4 * T`. -/
theorem crossing_discs_continuation {T θ ρ : ℝ} {Φ : ℂ → ℂ → ℂ} {h₀ : ℝ → ℝ}
    (hT : 1 ≤ T) (hρ₀ : 0 ≤ ρ) (hρ : ρ ≤ 1 / 100000)
    (hΦ_cont : ContinuousOn (Function.uncurry Φ) (ball (0 : ℂ) (10 * T) ×ˢ ball (0 : ℂ) 2))
    (hΦ_y : ∀ z ∈ ball (0 : ℂ) (10 * T), DifferentiableOn ℂ (Φ z) (ball (0 : ℂ) 2))
    (hΦ_z : ∀ y ∈ ball (0 : ℂ) 2, DifferentiableOn ℂ (fun z => Φ z y) (ball (0 : ℂ) (10 * T)))
    (hΦ_real : ∀ x y : ℝ, |x| < 10 * T → |y| < 2 → (Φ (x : ℂ) (y : ℂ)).im = 0)
    (hΦ_approx : ∀ z ∈ ball (0 : ℂ) (10 * T), ∀ y ∈ ball (0 : ℂ) 2,
      ‖Φ z y - y * Complex.cos (z - (θ : ℂ))‖ ≤ ρ * Real.exp |z.im|)
    (hh₀_diff : DifferentiableOn ℝ h₀ (Icc (-10 * T) (10 * T)))
    (hh₀_bound : ∀ x ∈ Icc (-10 * T) (10 * T), |h₀ x| ≤ 1 / 100)
    (hh₀_deriv : ∀ x ∈ Icc (-10 * T) (10 * T), |deriv h₀ x| ≤ 1 / 4)
    (hh₀_zero : ∀ x ∈ Icc (-10 * T) (10 * T), Φ (x : ℂ) (h₀ x : ℂ) = 0) :
    ∃ H : ℂ → ℂ,
      DifferentiableOn ℂ H (ball (0 : ℂ) (4 * T)) ∧
      (∀ z ∈ ball (0 : ℂ) (4 * T), ‖H z‖ ≤ 1) ∧
      (∀ z ∈ ball (0 : ℂ) (4 * T), Φ z (H z) = 0) ∧
      (∀ x : ℝ, |x| < 4 * T → H (x : ℂ) = (h₀ x : ℂ)) := by
  obtain ⟨H, hdiff, hlt, hzero, hreal⟩ :=
    crossing_discs_continuation_half hT hρ₀ hρ hΦ_cont hΦ_y hΦ_z hΦ_real hΦ_approx
      hh₀_diff hh₀_bound hh₀_deriv hh₀_zero
  exact ⟨H, hdiff, fun z hz => by linarith [hlt z hz], hzero, hreal⟩

/-- Convenience corollary of `crossing_discs_continuation` when joint differentiability
`DifferentiableOn ℂ (Function.uncurry Φ) (ball 0 (10 * T) ×ˢ ball 0 2)` is supplied directly. -/
theorem crossing_discs_continuation_of_uncurry {T θ ρ : ℝ} {Φ : ℂ → ℂ → ℂ} {h₀ : ℝ → ℝ}
    (hT : 1 ≤ T) (hρ₀ : 0 ≤ ρ) (hρ : ρ ≤ 1 / 100000)
    (hΦ : DifferentiableOn ℂ (Function.uncurry Φ) (ball (0 : ℂ) (10 * T) ×ˢ ball (0 : ℂ) 2))
    (hΦ_real : ∀ x y : ℝ, |x| < 10 * T → |y| < 2 → (Φ (x : ℂ) (y : ℂ)).im = 0)
    (hΦ_approx : ∀ z ∈ ball (0 : ℂ) (10 * T), ∀ y ∈ ball (0 : ℂ) 2,
      ‖Φ z y - y * Complex.cos (z - (θ : ℂ))‖ ≤ ρ * Real.exp |z.im|)
    (hh₀_diff : DifferentiableOn ℝ h₀ (Icc (-10 * T) (10 * T)))
    (hh₀_bound : ∀ x ∈ Icc (-10 * T) (10 * T), |h₀ x| ≤ 1 / 100)
    (hh₀_deriv : ∀ x ∈ Icc (-10 * T) (10 * T), |deriv h₀ x| ≤ 1 / 4)
    (hh₀_zero : ∀ x ∈ Icc (-10 * T) (10 * T), Φ (x : ℂ) (h₀ x : ℂ) = 0) :
    ∃ H : ℂ → ℂ,
      DifferentiableOn ℂ H (ball (0 : ℂ) (4 * T)) ∧
      (∀ z ∈ ball (0 : ℂ) (4 * T), ‖H z‖ ≤ 1) ∧
      (∀ z ∈ ball (0 : ℂ) (4 * T), Φ z (H z) = 0) ∧
      (∀ x : ℝ, |x| < 4 * T → H (x : ℂ) = (h₀ x : ℂ)) := by
  have hΦ_y : ∀ z ∈ ball (0 : ℂ) (10 * T), DifferentiableOn ℂ (Φ z) (ball (0 : ℂ) 2) := fun z hz =>
    hΦ.comp ((differentiableOn_const z).prodMk differentiableOn_id) fun y hy => ⟨hz, hy⟩
  have hΦ_z : ∀ y ∈ ball (0 : ℂ) 2, DifferentiableOn ℂ (fun z => Φ z y) (ball (0 : ℂ) (10 * T)) :=
    fun y hy => hΦ.comp (differentiableOn_id.prodMk (differentiableOn_const y)) fun z hz => ⟨hz, hy⟩
  exact crossing_discs_continuation hT hρ₀ hρ hΦ.continuousOn hΦ_y hΦ_z hΦ_real hΦ_approx
    hh₀_diff hh₀_bound hh₀_deriv hh₀_zero

end P256.ClaimI.CrossingDiscs
