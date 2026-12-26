module

public import P256.Assembly
public import P256.Bernstein.Gaussian
public import P256.ClaimI.CrossingDiscs
public import P256.ClaimI.SpectralCut

@[expose] public section

noncomputable section

open Real Complex Metric Set Filter MeasureTheory Finset Topology
open P256.Assembly

namespace P256.ClaimI.ProductComparison

/-! ### Part 1: Basepoint selection & Gaussian ratio bounds -/

/-- **Direct `[-R/2, R/2]` basepoint selection (the direct Gaussian argument §5)**:
if `ContinuousOn F (Icc (-R / 2) (R / 2))`, `0 < R`, and
`σ / 2 ≤ ∫ x in Icc (-R / 2) (R / 2), ‖F x‖ ^ 2`, then there exists
`X_* ∈ Icc (-R / 2) (R / 2)` with `σ / (2 * R) ≤ ‖F X_*‖ ^ 2`. -/
theorem exists_basepoint_half {F : ℝ → ℂ} {R σ : ℝ}
    (hF : ContinuousOn F (Icc (-R / 2) (R / 2)))
    (hR : 0 < R)
    (hmass : σ / 2 ≤ ∫ x in Icc (-R / 2) (R / 2), ‖F x‖ ^ 2) :
    ∃ X_star ∈ Icc (-R / 2) (R / 2), σ / (2 * R) ≤ ‖F X_star‖ ^ 2 := by
  have hle : -R / 2 ≤ R / 2 := by linarith
  let g : ℝ → ℝ := fun x => ‖F x‖ ^ 2
  have hg_cont : ContinuousOn g (Icc (-R / 2) (R / 2)) := (hF.norm).pow 2
  have hne : (Icc (-R / 2) (R / 2)).Nonempty := Set.nonempty_Icc.mpr hle
  obtain ⟨X_star, hX_mem, hX_max⟩ := isCompact_Icc.exists_isMaxOn hne hg_cont
  refine ⟨X_star, hX_mem, ?_⟩
  have hint_eq : ∫ x in Icc (-R / 2) (R / 2), g x = ∫ x in (-R / 2)..(R / 2), g x := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hle]
  have hint_int : IntervalIntegrable g volume (-R / 2) (R / 2) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hle]
    exact hg_cont
  have hupper : ∫ x in (-R / 2)..(R / 2), g x ≤ R * g X_star := by
    calc ∫ x in (-R / 2)..(R / 2), g x
        ≤ ∫ _x in (-R / 2)..(R / 2), g X_star :=
          intervalIntegral.integral_mono_on hle hint_int intervalIntegrable_const
            (fun x hx => hX_max hx)
      _ = (R / 2 - (-R / 2)) * g X_star := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
      _ = R * g X_star := by ring
  have hmass' : σ / 2 ≤ R * ‖F X_star‖ ^ 2 := by
    change σ / 2 ≤ ∫ x in Icc (-R / 2) (R / 2), g x at hmass
    rw [hint_eq] at hmass
    exact hmass.trans hupper
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- **Direct `[-R/2, R/2]` `T^{-1/4}` basepoint bound (the direct Gaussian argument §5)**:
when `0 < R ≤ √T * σ` (`T > 0`), `σ / 2 ≤ ∫ x in Icc (-R / 2) (R / 2), ‖F x‖ ^ 2` yields
`X_* ∈ Icc (-R / 2) (R / 2)` with `1 / (Real.sqrt 2 * T ^ (1 / 4 : ℝ)) ≤ ‖F X_*‖`. -/
theorem exists_basepoint_half_rpow {F : ℝ → ℂ} {R T σ : ℝ}
    (hF : ContinuousOn F (Icc (-R / 2) (R / 2)))
    (hR : 0 < R) (hT : 0 < T) (hRT : R ≤ Real.sqrt T * σ)
    (hmass : σ / 2 ≤ ∫ x in Icc (-R / 2) (R / 2), ‖F x‖ ^ 2) :
    ∃ X_star ∈ Icc (-R / 2) (R / 2),
      1 / (Real.sqrt 2 * T ^ (1 / 4 : ℝ)) ≤ ‖F X_star‖ := by
  obtain ⟨X_star, hX_mem, hX_sq⟩ := exists_basepoint_half hF hR hmass
  refine ⟨X_star, hX_mem, ?_⟩
  have hsqrtT_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT
  have hsq1 : 1 / (2 * Real.sqrt T) ≤ σ / (2 * R) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hsq_eq : (1 / (Real.sqrt 2 * T ^ (1 / 4 : ℝ))) ^ 2 = 1 / (2 * Real.sqrt T) := by
    rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_natCast, ← Real.rpow_mul hT.le, Real.sqrt_eq_rpow]
    congr 2; norm_num
  have hsq_le : (1 / (Real.sqrt 2 * T ^ (1 / 4 : ℝ))) ^ 2 ≤ ‖F X_star‖ ^ 2 := by
    rw [hsq_eq]
    exact hsq1.trans hX_sq
  have hlhs_nonneg : 0 ≤ 1 / (Real.sqrt 2 * T ^ (1 / 4 : ℝ)) := by positivity
  nlinarith [norm_nonneg (F X_star)]

/-- General Gaussian ratio bound: for `|X_*| ≤ R`, `|u - X_*| ≤ 10 * T`, and
`10 * T * (2 * R + 10 * T) ≤ 2 * δ * σ ^ 2`, we have
`exp (-δ) ≤ G(X_*) / G(u) ≤ exp δ`. -/
theorem gaussian_ratio_bound_of_mul_le {X_star u R T σ δ : ℝ}
    (hσ : 0 < σ) (hX : |X_star| ≤ R) (hu : |u - X_star| ≤ 10 * T)
    (hsmall : 10 * T * (2 * R + 10 * T) ≤ 2 * δ * σ ^ 2) :
    Real.exp (-δ) ≤
        Real.exp (-(X_star ^ 2) / (2 * σ ^ 2)) / Real.exp (-(u ^ 2) / (2 * σ ^ 2)) ∧
      Real.exp (-(X_star ^ 2) / (2 * σ ^ 2)) / Real.exp (-(u ^ 2) / (2 * σ ^ 2)) ≤
        Real.exp δ := by
  have hratio : Real.exp (-(X_star ^ 2) / (2 * σ ^ 2)) / Real.exp (-(u ^ 2) / (2 * σ ^ 2)) =
      Real.exp ((u - X_star) * (u + X_star) / (2 * σ ^ 2)) := by
    rw [← Real.exp_sub]
    congr 1
    ring
  rw [hratio]
  have hsum_le : |u + X_star| ≤ 2 * R + 10 * T := by
    have heq : u + X_star = (u - X_star) + 2 * X_star := by ring
    rw [heq]
    calc |(u - X_star) + 2 * X_star|
        ≤ |u - X_star| + |2 * X_star| := abs_add_le _ _
      _ = |u - X_star| + 2 * |X_star| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ 10 * T + 2 * R := by linarith
      _ = 2 * R + 10 * T := by ring
  have hprod_le : |(u - X_star) * (u + X_star)| ≤ 10 * T * (2 * R + 10 * T) := by
    rw [abs_mul]
    exact mul_le_mul hu hsum_le (abs_nonneg _) ((abs_nonneg _).trans hu)
  have habs_exp : |(u - X_star) * (u + X_star) / (2 * σ ^ 2)| ≤ δ := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * σ ^ 2), div_le_iff₀ (by positivity)]
    linarith
  have hbounds := abs_le.mp habs_exp
  exact ⟨Real.exp_le_exp.mpr hbounds.1, Real.exp_le_exp.mpr hbounds.2⟩

/-- Stronger numeric form: under `10 * T * (2 * R + 10 * T) ≤ σ ^ 2`, the Gaussian ratio
satisfies `1 / 2 ≤ G(X_*) / G(u) ≤ 2`. -/
theorem gaussian_ratio_le_two {X_star u R T σ : ℝ}
    (hσ : 0 < σ) (hX : |X_star| ≤ R) (hu : |u - X_star| ≤ 10 * T)
    (hsmall : 10 * T * (2 * R + 10 * T) ≤ σ ^ 2) :
    (1 / 2 : ℝ) ≤
        Real.exp (-(X_star ^ 2) / (2 * σ ^ 2)) / Real.exp (-(u ^ 2) / (2 * σ ^ 2)) ∧
      Real.exp (-(X_star ^ 2) / (2 * σ ^ 2)) / Real.exp (-(u ^ 2) / (2 * σ ^ 2)) ≤ 2 := by
  have hhalf := gaussian_ratio_bound_of_mul_le (δ := 1 / 2) hσ hX hu (by linarith)
  have hexp_half_le : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ 2 := by
      rw [sq, ← Real.exp_add]
      norm_num
      linarith [Real.exp_one_lt_d9]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hexp_neg_ge : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    have hinv : (2 : ℝ)⁻¹ ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := inv_anti₀ (Real.exp_pos _) hexp_half_le
    rw [Real.exp_neg]
    linarith
  exact ⟨hexp_neg_ge.trans hhalf.1, hhalf.2.trans hexp_half_le⟩

/-- Norm of `P256.Bernstein.gaussian` equals the real Gaussian exponential. -/
lemma norm_bernstein_gaussian (σ x : ℝ) :
    ‖P256.Bernstein.gaussian σ x‖ = Real.exp (-(x ^ 2) / (2 * σ ^ 2)) := by
  rw [P256.Bernstein.gaussian, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]

/-- Gaussian ratio bound stated directly for `P256.Bernstein.gaussian`. -/
theorem norm_bernstein_gaussian_ratio_bound {X_star u R T σ : ℝ}
    (hσ : 0 < σ) (hX : |X_star| ≤ R) (hu : |u - X_star| ≤ 10 * T)
    (hsmall : 10 * T * (2 * R + 10 * T) ≤ σ ^ 2) :
    (1 / 2 : ℝ) ≤ ‖P256.Bernstein.gaussian σ X_star‖ / ‖P256.Bernstein.gaussian σ u‖ ∧
      ‖P256.Bernstein.gaussian σ X_star‖ / ‖P256.Bernstein.gaussian σ u‖ ≤ 2 := by
  simpa only [norm_bernstein_gaussian] using gaussian_ratio_le_two hσ hX hu hsmall

/-! ### Part 2: Phase matching & exact Volterra variation-of-constants approximation -/

/-- **Real initial phase matching (`exists_phase_eq_cos_sin`)**:
for any real `(r₀, r₁)` with `a = √(r₀² + r₁²) > 0`, there exists `θ : ℝ` such that
`r₀ / a = cos θ = cos (-θ)` and `r₁ / a = sin θ = -sin (-θ)`. -/
theorem exists_phase_eq_cos_sin {r₀ r₁ : ℝ} (ha : 0 < Real.sqrt (r₀ ^ 2 + r₁ ^ 2)) :
    ∃ θ : ℝ,
      r₀ / Real.sqrt (r₀ ^ 2 + r₁ ^ 2) = Real.cos θ ∧
      r₁ / Real.sqrt (r₀ ^ 2 + r₁ ^ 2) = Real.sin θ := by
  set a : ℝ := Real.sqrt (r₀ ^ 2 + r₁ ^ 2) with ha_def
  let w : ℂ := ⟨r₀ / a, r₁ / a⟩
  have hsum_nonneg : 0 ≤ r₀ ^ 2 + r₁ ^ 2 := by positivity
  have ha_sq : a ^ 2 = r₀ ^ 2 + r₁ ^ 2 := Real.sq_sqrt hsum_nonneg
  have hnorm_sq : ‖w‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    change (r₀ / a) * (r₀ / a) + (r₁ / a) * (r₁ / a) = 1
    have hne : a ≠ 0 := ha.ne'
    field_simp [hne]
    linarith
  have hnorm : ‖w‖ = 1 := by nlinarith [norm_nonneg w]
  have hw_ne : w ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm
    norm_num at hnorm
  refine ⟨Complex.arg w, ?_, ?_⟩
  · rw [Complex.cos_arg hw_ne, hnorm, div_one]
  · rw [Complex.sin_arg, hnorm, div_one]

/-- Elementary complex sine bound `‖sin w‖ ≤ exp |w.im|`. -/
lemma norm_sin_le_exp_abs_im (w : ℂ) : ‖Complex.sin w‖ ≤ Real.exp |w.im| := by
  rw [Complex.sin]
  have h1 : ‖cexp (-w * I)‖ ≤ Real.exp |w.im| := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    simp only [mul_re, neg_re, neg_im, I_re, I_im, mul_zero, mul_one, zero_sub, neg_neg]
    exact le_abs_self w.im
  have h2 : ‖cexp (w * I)‖ ≤ Real.exp |w.im| := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    simp only [mul_re, I_re, I_im, mul_zero, mul_one, zero_sub]
    exact neg_le_abs w.im
  calc ‖(cexp (-w * I) - cexp (w * I)) * I / 2‖
      = ‖cexp (-w * I) - cexp (w * I)‖ * ‖I‖ / 2 := by
        rw [norm_div, norm_mul, Complex.norm_ofNat]
    _ = ‖cexp (-w * I) - cexp (w * I)‖ / 2 := by rw [Complex.norm_I, mul_one]
    _ ≤ (‖cexp (-w * I)‖ + ‖cexp (w * I)‖) / 2 :=
        div_le_div_of_nonneg_right (norm_sub_le _ _) (by norm_num)
    _ ≤ (Real.exp |w.im| + Real.exp |w.im|) / 2 := by linarith
    _ = Real.exp |w.im| := by ring

private lemma differentiable_deriv_entire {u : ℂ → ℂ} (hu : Differentiable ℂ u) :
    Differentiable ℂ (deriv u) := fun z =>
  (hu.differentiableOn.deriv isOpen_univ).differentiableAt (isOpen_univ.mem_nhds (mem_univ z))

private lemma hasDerivAt_comp_real {f : ℂ → ℂ} {g : ℝ → ℂ} {t : ℝ} {f' g' : ℂ}
    (hf : HasDerivAt f f' (g t)) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s : ℝ => f (g s)) (g' * f') t := by
  have h := (hf.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hg
  simpa [Function.comp_def, smul_eq_mul] using h

/-- **Exact 1-line FTC Volterra identity (`volterra_identity`)**:
for any entire `u : ℂ → ℂ` and any `z : ℂ` (including `z = 0`),
`u z = u 0 * cos z + u' 0 * sin z + ∫ t in 0..1, z * sin (z * (1 - t)) * (u'' (t z) + u (t z))`.

Proved by applying the fundamental theorem of calculus on `[0, 1]` to
`ψ(t) = sin (z (1 - t)) * u'(t z) + cos (z (1 - t)) * u(t z)`. -/
theorem volterra_identity {u : ℂ → ℂ} (hu : Differentiable ℂ u) (z : ℂ) :
    u z = u 0 * Complex.cos z + deriv u 0 * Complex.sin z +
      ∫ t in (0 : ℝ)..1,
        z * Complex.sin (z * (1 - (t : ℂ))) *
          (deriv (deriv u) ((t : ℂ) * z) + u ((t : ℂ) * z)) := by
  have hu' : Differentiable ℂ (deriv u) := differentiable_deriv_entire hu
  have hu'' : Differentiable ℂ (deriv (deriv u)) := differentiable_deriv_entire hu'
  let ψ : ℝ → ℂ := fun t =>
    Complex.sin (z * (1 - (t : ℂ))) * deriv u ((t : ℂ) * z) +
      Complex.cos (z * (1 - (t : ℂ))) * u ((t : ℂ) * z)
  let integrand : ℝ → ℂ := fun t =>
    z * Complex.sin (z * (1 - (t : ℂ))) *
      (deriv (deriv u) ((t : ℂ) * z) + u ((t : ℂ) * z))
  have hderiv : ∀ t : ℝ, HasDerivAt ψ (integrand t) t := by
    intro t
    have hof : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t := Complex.ofRealCLM.hasDerivAt
    have harg1 : HasDerivAt (fun s : ℝ => z * (1 - (s : ℂ))) (-z) t := by
      have h1 : HasDerivAt (fun s : ℝ => (1 : ℂ) - (s : ℂ)) (-1 : ℂ) t := by
        simpa using (hasDerivAt_const t (1 : ℂ)).fun_sub hof
      simpa using h1.const_mul z
    have harg2 : HasDerivAt (fun s : ℝ => (s : ℂ) * z) z t := by
      simpa using hof.mul_const z
    have hsin : HasDerivAt (fun s : ℝ => Complex.sin (z * (1 - (s : ℂ))))
        (-z * Complex.cos (z * (1 - (t : ℂ)))) t :=
      hasDerivAt_comp_real (Complex.hasDerivAt_sin _) harg1
    have hcos : HasDerivAt (fun s : ℝ => Complex.cos (z * (1 - (s : ℂ))))
        (z * Complex.sin (z * (1 - (t : ℂ)))) t := by
      have h := hasDerivAt_comp_real (Complex.hasDerivAt_cos _) harg1
      convert h using 1
      ring
    have hu_t : HasDerivAt (fun s : ℝ => u ((s : ℂ) * z))
        (z * deriv u ((t : ℂ) * z)) t :=
      hasDerivAt_comp_real (hu ((t : ℂ) * z)).hasDerivAt harg2
    have hu'_t : HasDerivAt (fun s : ℝ => deriv u ((s : ℂ) * z))
        (z * deriv (deriv u) ((t : ℂ) * z)) t :=
      hasDerivAt_comp_real (hu' ((t : ℂ) * z)).hasDerivAt harg2
    have hsum := (hsin.mul hu'_t).add (hcos.mul hu_t)
    convert hsum using 1
    dsimp only [integrand]
    ring
  have hint_cont : Continuous integrand := by
    have hc1 : Continuous (fun t : ℝ => z * Complex.sin (z * (1 - (t : ℂ)))) := by fun_prop
    have hc2 : Continuous (fun t : ℝ => deriv (deriv u) ((t : ℂ) * z)) :=
      hu''.continuous.comp (Complex.continuous_ofReal.mul continuous_const)
    have hc3 : Continuous (fun t : ℝ => u ((t : ℂ) * z)) :=
      hu.continuous.comp (Complex.continuous_ofReal.mul continuous_const)
    exact hc1.mul (hc2.add hc3)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hderiv t) (hint_cont.intervalIntegrable 0 1)
  have hψ1 : ψ 1 = u z := by
    simp [ψ]
  have hψ0 : ψ 0 = u 0 * Complex.cos z + deriv u 0 * Complex.sin z := by
    simp only [ψ, Complex.ofReal_zero, sub_zero, mul_one, zero_mul]
    ring
  rw [hψ1, hψ0] at hftc
  change u z = u 0 * Complex.cos z + deriv u 0 * Complex.sin z + ∫ t in (0 : ℝ)..1, integrand t
  linear_combination -hftc

/-- **Volterra remainder bound (general initial data)**:
if `‖u''(w) + u(w)‖ ≤ E_1 * exp (b * |w.im|)` on `‖w‖ ≤ R_z` (`b ≥ 1`), then
`‖u z - (u 0 * cos z + u' 0 * sin z)‖ ≤ R_z * E_1 * exp ((b - 1) * R_z) * exp |z.im|`. -/
theorem volterra_approx {u : ℂ → ℂ} (hu : Differentiable ℂ u)
    {R_z E_1 b : ℝ} (hb : 1 ≤ b)
    (hforce : ∀ w : ℂ, ‖w‖ ≤ R_z → ‖deriv (deriv u) w + u w‖ ≤ E_1 * Real.exp (b * |w.im|))
    {z : ℂ} (hz : ‖z‖ ≤ R_z) :
    ‖u z - (u 0 * Complex.cos z + deriv u 0 * Complex.sin z)‖ ≤
      R_z * E_1 * Real.exp ((b - 1) * R_z) * Real.exp |z.im| := by
  have hR_nonneg : 0 ≤ R_z := (norm_nonneg z).trans hz
  have hE1_nonneg : 0 ≤ E_1 := by
    have h0 := hforce 0 (by simpa using hR_nonneg)
    simp only [Complex.zero_im, abs_zero, mul_zero, Real.exp_zero, mul_one] at h0
    exact (norm_nonneg _).trans h0
  have hid := volterra_identity hu z
  have hdiff : u z - (u 0 * Complex.cos z + deriv u 0 * Complex.sin z) =
      ∫ t in (0 : ℝ)..1,
        z * Complex.sin (z * (1 - (t : ℂ))) *
          (deriv (deriv u) ((t : ℂ) * z) + u ((t : ℂ) * z)) := by
    linear_combination hid
  rw [hdiff]
  have hbound : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
      ‖z * Complex.sin (z * (1 - (t : ℂ))) *
          (deriv (deriv u) ((t : ℂ) * z) + u ((t : ℂ) * z))‖ ≤
        R_z * E_1 * Real.exp ((b - 1) * R_z) * Real.exp |z.im| := by
    intro t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    have ht0 : 0 ≤ t := ht.1.le
    have ht1 : t ≤ 1 := ht.2
    have htz_norm : ‖(t : ℂ) * z‖ ≤ R_z := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0]
      calc t * ‖z‖ ≤ 1 * R_z := mul_le_mul ht1 hz (norm_nonneg _) zero_le_one
        _ = R_z := one_mul _
    have him1 : |(z * (1 - (t : ℂ))).im| = (1 - t) * |z.im| := by
      have h : (z * (1 - (t : ℂ))).im = z.im * (1 - t) := by
        simp [Complex.mul_im]
      rw [h, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - t), mul_comm]
    have him2 : |((t : ℂ) * z).im| = t * |z.im| := by
      have h : ((t : ℂ) * z).im = t * z.im := by simp [Complex.mul_im]
      rw [h, abs_mul, abs_of_nonneg ht0]
    have hexp_sum : (1 - t) * |z.im| + b * (t * |z.im|) ≤ (b - 1) * R_z + |z.im| := by
      have him_le : |z.im| ≤ R_z := (Complex.abs_im_le_norm z).trans hz
      have h1 : t * |z.im| ≤ R_z := by
        calc t * |z.im| ≤ 1 * R_z := mul_le_mul ht1 him_le (abs_nonneg _) zero_le_one
          _ = R_z := one_mul _
      have hb1 : 0 ≤ b - 1 := by linarith
      have h2 : (b - 1) * (t * |z.im|) ≤ (b - 1) * R_z :=
        mul_le_mul_of_nonneg_left h1 hb1
      linarith
    have hsin_le : ‖Complex.sin (z * (1 - (t : ℂ)))‖ ≤ Real.exp ((1 - t) * |z.im|) := by
      rw [← him1]; exact norm_sin_le_exp_abs_im _
    have hforce_le : ‖deriv (deriv u) ((t : ℂ) * z) + u ((t : ℂ) * z)‖ ≤
        E_1 * Real.exp (b * (t * |z.im|)) := by
      rw [← him2]; exact hforce _ htz_norm
    rw [norm_mul, norm_mul]
    calc ‖z‖ * ‖Complex.sin (z * (1 - (t : ℂ)))‖ *
            ‖deriv (deriv u) ((t : ℂ) * z) + u ((t : ℂ) * z)‖
        ≤ R_z * Real.exp ((1 - t) * |z.im|) * (E_1 * Real.exp (b * (t * |z.im|))) := by
          refine mul_le_mul (mul_le_mul hz hsin_le (norm_nonneg _) hR_nonneg) hforce_le
            (norm_nonneg _) (by positivity)
      _ = R_z * E_1 * (Real.exp ((1 - t) * |z.im|) * Real.exp (b * (t * |z.im|))) := by ring
      _ = R_z * E_1 * Real.exp ((1 - t) * |z.im| + b * (t * |z.im|)) := by
          rw [← Real.exp_add]
      _ ≤ R_z * E_1 * Real.exp ((b - 1) * R_z + |z.im|) := by
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_sum) (by positivity)
      _ = R_z * E_1 * Real.exp ((b - 1) * R_z) * Real.exp |z.im| := by
          rw [Real.exp_add]; ring
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  simpa using hle

/-- **Volterra cosine approximation (`volterra_cos_approx`)**:
when `u 0 = cos θ` and `u' 0 = sin θ`, `u z` approximates `cos (z - θ)` with error
`R_z * E_1 * exp ((b - 1) * R_z) * exp |z.im|` on `‖z‖ ≤ R_z`. -/
theorem volterra_cos_approx {u : ℂ → ℂ} (hu : Differentiable ℂ u)
    {θ R_z E_1 b : ℝ} (hb : 1 ≤ b)
    (hu0 : u 0 = (Real.cos θ : ℂ)) (hu'0 : deriv u 0 = (Real.sin θ : ℂ))
    (hforce : ∀ w : ℂ, ‖w‖ ≤ R_z → ‖deriv (deriv u) w + u w‖ ≤ E_1 * Real.exp (b * |w.im|))
    {z : ℂ} (hz : ‖z‖ ≤ R_z) :
    ‖u z - Complex.cos (z - (θ : ℂ))‖ ≤
      R_z * E_1 * Real.exp ((b - 1) * R_z) * Real.exp |z.im| := by
  have hcos : u 0 * Complex.cos z + deriv u 0 * Complex.sin z = Complex.cos (z - (θ : ℂ)) := by
    rw [hu0, hu'0, Complex.cos_sub, Complex.ofReal_cos, Complex.ofReal_sin]
    ring
  rw [← hcos]
  exact volterra_approx hu hb hforce hz

/-- Combined phase-matching and Volterra approximation for real unit-normalized initial data. -/
theorem volterra_cos_approx_of_real_init {u : ℂ → ℂ} (hu : Differentiable ℂ u)
    {r₀ r₁ R_z E_1 b : ℝ} (hb : 1 ≤ b) (hnorm : r₀ ^ 2 + r₁ ^ 2 = 1)
    (hu0 : u 0 = (r₀ : ℂ)) (hu'0 : deriv u 0 = (r₁ : ℂ))
    (hforce : ∀ w : ℂ, ‖w‖ ≤ R_z → ‖deriv (deriv u) w + u w‖ ≤ E_1 * Real.exp (b * |w.im|)) :
    ∃ θ : ℝ, ∀ z : ℂ, ‖z‖ ≤ R_z →
      ‖u z - Complex.cos (z - (θ : ℂ))‖ ≤
        R_z * E_1 * Real.exp ((b - 1) * R_z) * Real.exp |z.im| := by
  have ha : 0 < Real.sqrt (r₀ ^ 2 + r₁ ^ 2) := by rw [hnorm, Real.sqrt_one]; norm_num
  obtain ⟨θ, hθ0, hθ1⟩ := exists_phase_eq_cos_sin ha
  rw [hnorm, Real.sqrt_one, div_one] at hθ0 hθ1
  refine ⟨θ, fun z hz => volterra_cos_approx hu hb ?_ ?_ hforce hz⟩
  · rw [hu0, hθ0]
  · rw [hu'0, hθ1]

/-! ### Part 3: Exact Helmholtz identities & Taylor summation in `y` (eq. (6)) -/

/-- The `k`-th `y`-derivative of `packet lam φ sg S b z y` evaluated at `y = 0`:
`f_k(z) = ∑_{p ∈ S} (i ω_Y(p))^k b_p exp (i ω_X(p) z)`. -/
def packetYDerivAtZero (lam φ sg : ℝ) (S : Finset (ℤ × ℤ)) (b : ℤ × ℤ → ℂ) (k : ℕ) (z : ℂ) : ℂ :=
  ∑ p ∈ S, (I * (omY lam φ sg p : ℂ)) ^ k * b p * cexp (I * (omX lam φ p : ℂ) * z)

/-- The negated 1D Helmholtz operator `-A`, advancing `f_k` to `f_{k + 2}`. -/
def negHelmholtzOp (q : ℂ → ℂ) (z : ℂ) : ℂ := -(deriv (deriv q) z + q z)

lemma packetYDerivAtZero_one (lam φ sg : ℝ) (S : Finset (ℤ × ℤ)) (b : ℤ × ℤ → ℂ) (z : ℂ) :
    packetYDerivAtZero lam φ sg S b 1 z = SpectralCut.packetDerivY lam φ sg S b z 0 := by
  unfold packetYDerivAtZero SpectralCut.packetDerivY
  refine Finset.sum_congr rfl fun p _ => ?_
  simp [mul_assoc]

lemma hasDerivAt_expSum_omX (lam φ : ℝ) (S : Finset (ℤ × ℤ)) (c : ℤ × ℤ → ℂ) (z : ℂ) :
    HasDerivAt
      (fun w : ℂ => ∑ p ∈ S, c p * cexp (I * (omX lam φ p : ℂ) * w))
      (∑ p ∈ S, (I * (omX lam φ p : ℂ)) * c p * cexp (I * (omX lam φ p : ℂ) * z)) z := by
  have hterm : ∀ p ∈ S,
      HasDerivAt (fun w : ℂ => c p * cexp (I * (omX lam φ p : ℂ) * w))
        ((I * (omX lam φ p : ℂ)) * c p * cexp (I * (omX lam φ p : ℂ) * z)) z := by
    intro p _
    have h1 : HasDerivAt (fun w : ℂ => I * (omX lam φ p : ℂ) * w) (I * (omX lam φ p : ℂ)) z := by
      simpa using (hasDerivAt_id z).const_mul (I * (omX lam φ p : ℂ))
    have h2 := (h1.cexp).const_mul (c p)
    convert h2 using 1
    ring
  simpa using HasDerivAt.fun_sum hterm

lemma differentiable_packetYDerivAtZero (lam φ sg : ℝ) (S : Finset (ℤ × ℤ))
    (b : ℤ × ℤ → ℂ) (k : ℕ) :
    Differentiable ℂ (packetYDerivAtZero lam φ sg S b k) := fun z =>
  (hasDerivAt_expSum_omX lam φ S (fun p => (I * (omY lam φ sg p : ℂ)) ^ k * b p) z).differentiableAt

/-- Exact one-step Helmholtz identity `-A f_k = f_{k + 2}` on `S ⊆ freqs lam`. -/
theorem neg_helmholtzOp_packetYDerivAtZero {lam φ sg : ℝ}
    (hlam : 0 < lam) (hsg : sg = 1 ∨ sg = -1)
    {S : Finset (ℤ × ℤ)} (hS : ∀ p ∈ S, p ∈ freqs lam)
    (b : ℤ × ℤ → ℂ) (k : ℕ) :
    negHelmholtzOp (packetYDerivAtZero lam φ sg S b k) =
      packetYDerivAtZero lam φ sg S b (k + 2) := by
  let c : ℤ × ℤ → ℂ := fun p => (I * (omY lam φ sg p : ℂ)) ^ k * b p
  have hd1 : deriv (packetYDerivAtZero lam φ sg S b k) =
      fun w => ∑ p ∈ S, ((I * (omX lam φ p : ℂ)) * c p) * cexp (I * (omX lam φ p : ℂ) * w) := by
    ext w
    exact (hasDerivAt_expSum_omX lam φ S c w).deriv
  have hd2 : deriv (deriv (packetYDerivAtZero lam φ sg S b k)) =
      fun w => ∑ p ∈ S,
        ((I * (omX lam φ p : ℂ)) ^ 2 * c p) * cexp (I * (omX lam φ p : ℂ) * w) := by
    rw [hd1]
    ext w
    have h := (hasDerivAt_expSum_omX lam φ S (fun p => (I * (omX lam φ p : ℂ)) * c p) w).deriv
    rw [h]
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  ext z
  unfold negHelmholtzOp
  rw [hd2]
  change -(∑ p ∈ S, (I * (omX lam φ p : ℂ)) ^ 2 * c p * cexp (I * (omX lam φ p : ℂ) * z) +
      ∑ p ∈ S, c p * cexp (I * (omX lam φ p : ℂ) * z)) =
    ∑ p ∈ S, (I * (omY lam φ sg p : ℂ)) ^ (k + 2) * b p * cexp (I * (omX lam φ p : ℂ) * z)
  rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hunit_real : (omX lam φ p) ^ 2 + (omY lam φ sg p) ^ 2 = 1 :=
    SpectralCut.omX_sq_add_omY_sq hlam hsg (hS p hp)
  have hunit : ((omX lam φ p : ℂ) ^ 2 + (omY lam φ sg p : ℂ) ^ 2) = 1 := by
    exact_mod_cast hunit_real
  have hcoeff : -((I * (omX lam φ p : ℂ)) ^ 2 + 1) = (I * (omY lam φ sg p : ℂ)) ^ 2 := by
    have hI2 : (I : ℂ) ^ 2 = -1 := Complex.I_sq
    calc -((I * (omX lam φ p : ℂ)) ^ 2 + 1)
        = -((I : ℂ) ^ 2 * (omX lam φ p : ℂ) ^ 2 + 1) := by ring
      _ = (omX lam φ p : ℂ) ^ 2 - 1 := by rw [hI2]; ring
      _ = -(omY lam φ sg p : ℂ) ^ 2 := by linear_combination hunit
      _ = (I : ℂ) ^ 2 * (omY lam φ sg p : ℂ) ^ 2 := by rw [hI2]; ring
      _ = (I * (omY lam φ sg p : ℂ)) ^ 2 := by ring
  dsimp only [c]
  rw [pow_add]
  linear_combination
    (I * (omY lam φ sg p : ℂ)) ^ k * b p * cexp (I * (omX lam φ p : ℂ) * z) * hcoeff

/-- **Helmholtz identity for even `y`-derivatives**: `f_{2r} = (-A)^[r] f_0`. -/
theorem helmholtz_cauchy_even {lam φ sg : ℝ}
    (hlam : 0 < lam) (hsg : sg = 1 ∨ sg = -1)
    {S : Finset (ℤ × ℤ)} (hS : ∀ p ∈ S, p ∈ freqs lam)
    (b : ℤ × ℤ → ℂ) (r : ℕ) :
    packetYDerivAtZero lam φ sg S b (2 * r) =
      negHelmholtzOp^[r] (packetYDerivAtZero lam φ sg S b 0) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', ← ih, neg_helmholtzOp_packetYDerivAtZero hlam hsg hS b]
    rfl

/-- **Helmholtz identity for odd `y`-derivatives**: `f_{2r+1} = (-A)^[r] f_1`. -/
theorem helmholtz_cauchy_odd {lam φ sg : ℝ}
    (hlam : 0 < lam) (hsg : sg = 1 ∨ sg = -1)
    {S : Finset (ℤ × ℤ)} (hS : ∀ p ∈ S, p ∈ freqs lam)
    (b : ℤ × ℤ → ℂ) (r : ℕ) :
    packetYDerivAtZero lam φ sg S b (2 * r + 1) =
      negHelmholtzOp^[r] (packetYDerivAtZero lam φ sg S b 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', ← ih, neg_helmholtzOp_packetYDerivAtZero hlam hsg hS b]
    rfl

/-- Helper: splitting a `Finset.range (2 * n)` sum into even and odd indices. -/
private lemma sum_range_two_mul_eq_even_add_odd {α : Type*} [AddCommMonoid α]
    (f : ℕ → α) (n : ℕ) :
    ∑ k ∈ Finset.range (2 * n), f k =
      (∑ r ∈ Finset.range n, f (2 * r)) + (∑ r ∈ Finset.range n, f (2 * r + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ, Finset.sum_range_succ]
    abel

/-- Helper: splitting an absolutely/unconditionally summable series into even and odd subseries. -/
private lemma tsum_eq_even_add_odd {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {f : ℕ → E} (hf : Summable (fun k => ‖f k‖)) :
    ∑' k : ℕ, f k = (∑' r : ℕ, f (2 * r)) + (∑' r : ℕ, f (2 * r + 1)) := by
  have hf_sum : Summable f := hf.of_norm
  have h2_inj : Function.Injective (fun r : ℕ => 2 * r) := fun _ _ h => by
    dsimp only at h; omega
  have h21_inj : Function.Injective (fun r : ℕ => 2 * r + 1) := fun _ _ h => by
    dsimp only at h; omega
  have heven : Summable (fun r : ℕ => f (2 * r)) := (hf.comp_injective h2_inj).of_norm
  have hodd : Summable (fun r : ℕ => f (2 * r + 1)) := (hf.comp_injective h21_inj).of_norm
  have ht_all : Tendsto (fun n : ℕ => ∑ k ∈ Finset.range (2 * n), f k) atTop (𝓝 (∑' k : ℕ, f k)) :=
    hf_sum.hasSum.tendsto_sum_nat.comp (tendsto_atTop_atTop_of_monotone
      (fun _ _ h => Nat.mul_le_mul_left 2 h) (fun b => ⟨b, by omega⟩))
  have ht_split : Tendsto
      (fun n : ℕ => (∑ r ∈ Finset.range n, f (2 * r)) + (∑ r ∈ Finset.range n, f (2 * r + 1)))
      atTop (𝓝 ((∑' r : ℕ, f (2 * r)) + (∑' r : ℕ, f (2 * r + 1)))) :=
    heven.hasSum.tendsto_sum_nat.add hodd.hasSum.tendsto_sum_nat
  have heq : (fun n : ℕ => ∑ k ∈ Finset.range (2 * n), f k) =
      (fun n : ℕ => (∑ r ∈ Finset.range n, f (2 * r)) + (∑ r ∈ Finset.range n, f (2 * r + 1))) :=
    funext (sum_range_two_mul_eq_even_add_odd f)
  rw [heq] at ht_all
  exact tendsto_nhds_unique ht_all ht_split

/-- Exact `HasSum` Taylor expansion of `packet lam φ sg S b z y` in `y`. -/
theorem hasSum_packet_y (lam φ sg : ℝ) (S : Finset (ℤ × ℤ)) (b : ℤ × ℤ → ℂ) (z y : ℂ) :
    HasSum
      (fun k : ℕ => (y ^ k / (k.factorial : ℂ)) * packetYDerivAtZero lam φ sg S b k z)
      (packet lam φ sg S b z y) := by
  have hterm : ∀ p ∈ S,
      HasSum
        (fun k : ℕ =>
          (y ^ k / (k.factorial : ℂ)) *
            ((I * (omY lam φ sg p : ℂ)) ^ k * b p * cexp (I * (omX lam φ p : ℂ) * z)))
        (b p * cexp (I * ((omX lam φ p : ℂ) * z + (omY lam φ sg p : ℂ) * y))) := by
    intro p _
    have hexp : HasSum (fun k : ℕ => ((I * (omY lam φ sg p : ℂ)) * y) ^ k / (k.factorial : ℂ))
        (cexp ((I * (omY lam φ sg p : ℂ)) * y)) := by
      have h := NormedSpace.expSeries_div_hasSum_exp ((I * (omY lam φ sg p : ℂ)) * y)
      rw [← Complex.exp_eq_exp_ℂ] at h
      simpa only [div_eq_inv_mul, smul_eq_mul] using h
    have hmul := hexp.mul_left (b p * cexp (I * (omX lam φ p : ℂ) * z))
    have hval : b p * cexp (I * (omX lam φ p : ℂ) * z) * cexp (I * (omY lam φ sg p : ℂ) * y) =
        b p * cexp (I * ((omX lam φ p : ℂ) * z + (omY lam φ sg p : ℂ) * y)) := by
      rw [mul_assoc, ← Complex.exp_add]
      congr 2; ring
    rw [hval] at hmul
    refine hmul.congr_fun fun k => ?_
    rw [mul_pow]
    ring
  have hsum := hasSum_sum hterm
  refine hsum.congr_fun fun k => ?_
  unfold packetYDerivAtZero
  rw [Finset.mul_sum]

/-- **Exact exponential Taylor series in `y` (`packet_eq_tsum_y`)**:
`packet lam φ sg S b z y = ∑' k, (y ^ k / k!) * f_k(z)`. -/
theorem packet_eq_tsum_y (lam φ sg : ℝ) (S : Finset (ℤ × ℤ)) (b : ℤ × ℤ → ℂ) (z y : ℂ) :
    packet lam φ sg S b z y =
      ∑' k : ℕ, (y ^ k / (k.factorial : ℂ)) * packetYDerivAtZero lam φ sg S b k z :=
  (hasSum_packet_y lam φ sg S b z y).tsum_eq.symm

lemma summable_norm_packet_y_term (lam φ sg : ℝ) (S : Finset (ℤ × ℤ)) (b : ℤ × ℤ → ℂ) (z y : ℂ) :
    Summable (fun k : ℕ =>
      ‖(y ^ k / (k.factorial : ℂ)) * packetYDerivAtZero lam φ sg S b k z‖) := by
  have hdom : Summable (fun k : ℕ =>
      ∑ p ∈ S, ‖b p * cexp (I * (omX lam φ p : ℂ) * z)‖ *
        (‖I * (omY lam φ sg p : ℂ) * y‖ ^ k / (k.factorial : ℝ))) :=
    summable_sum fun p _ => (Real.summable_pow_div_factorial _).mul_left _
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hdom
  unfold packetYDerivAtZero
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  have hrew : (y ^ k / (k.factorial : ℂ)) *
      ((I * (omY lam φ sg p : ℂ)) ^ k * b p * cexp (I * (omX lam φ p : ℂ) * z)) =
      (b p * cexp (I * (omX lam φ p : ℂ) * z)) *
        ((I * (omY lam φ sg p : ℂ) * y) ^ k / (k.factorial : ℂ)) := by
    rw [mul_pow]; ring
  rw [hrew, norm_mul, norm_div, norm_pow, Complex.norm_natCast]

/-- Exact remainder decomposition of `Φ(z, y) - y * cos (z - θ)` into the `f_1` error,
the even `y`-series, and the odd tail `y`-series (`r ≥ 0`, i.e., `2r + 3`). -/
theorem packet_sub_y_cos_eq (lam φ sg θ : ℝ) (S : Finset (ℤ × ℤ)) (b : ℤ × ℤ → ℂ) (z y : ℂ) :
    packet lam φ sg S b z y - y * Complex.cos (z - (θ : ℂ)) =
      y * (packetYDerivAtZero lam φ sg S b 1 z - Complex.cos (z - (θ : ℂ))) +
      (∑' r : ℕ, (y ^ (2 * r) / ((2 * r).factorial : ℂ)) *
        packetYDerivAtZero lam φ sg S b (2 * r) z) +
      (∑' r : ℕ, (y ^ (2 * r + 3) / ((2 * r + 3).factorial : ℂ)) *
        packetYDerivAtZero lam φ sg S b (2 * r + 3) z) := by
  let term : ℕ → ℂ := fun k =>
    (y ^ k / (k.factorial : ℂ)) * packetYDerivAtZero lam φ sg S b k z
  have hnorm : Summable (fun k => ‖term k‖) := summable_norm_packet_y_term lam φ sg S b z y
  have hsplit := tsum_eq_even_add_odd hnorm
  have h21_inj : Function.Injective (fun r : ℕ => 2 * r + 1) := fun _ _ h => by
    dsimp only at h; omega
  have hodd_sum : Summable (fun r : ℕ => term (2 * r + 1)) :=
    (hnorm.comp_injective h21_inj).of_norm
  have hodd_split := hodd_sum.tsum_eq_zero_add
  have hterm1 : term 1 = y * packetYDerivAtZero lam φ sg S b 1 z := by
    simp [term]
  have hshift : (fun r : ℕ => term (2 * (r + 1) + 1)) = (fun r : ℕ => term (2 * r + 3)) := by
    ext r; rfl
  rw [packet_eq_tsum_y]
  change (∑' k : ℕ, term k) - y * Complex.cos (z - (θ : ℂ)) =
    y * (packetYDerivAtZero lam φ sg S b 1 z - Complex.cos (z - (θ : ℂ))) +
    (∑' r : ℕ, term (2 * r)) + (∑' r : ℕ, term (2 * r + 3))
  rw [hsplit, hodd_split, hshift]
  simp only [mul_zero, zero_add, hterm1]
  ring

/-- Numeric bound `Real.exp (2 * Real.sqrt 3) ≤ 40`. -/
lemma exp_two_sqrt_three_le : Real.exp (2 * Real.sqrt 3) ≤ 40 := by
  have h4s3 : 4 * Real.sqrt 3 ≤ 7 := by
    have hsq : (4 * Real.sqrt 3) ^ 2 ≤ (7 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    nlinarith [Real.sqrt_nonneg 3]
  have hexp1 : Real.exp 1 ≤ 272 / 100 := by
    linarith [Real.exp_one_lt_d9]
  have hexp7 : Real.exp 7 ≤ 1600 := by
    rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    calc Real.exp 1 ^ 7 ≤ (272 / 100 : ℝ) ^ 7 :=
          pow_le_pow_left₀ (Real.exp_nonneg _) hexp1 7
      _ ≤ 1600 := by norm_num
  have hsq : Real.exp (2 * Real.sqrt 3) ^ 2 ≤ (40 : ℝ) ^ 2 := by
    rw [sq, ← Real.exp_add, show 2 * Real.sqrt 3 + 2 * Real.sqrt 3 = 4 * Real.sqrt 3 by ring]
    exact (Real.exp_le_exp.mpr h4s3).trans (by linarith)
  nlinarith [Real.exp_pos (2 * Real.sqrt 3)]

/-- Elementary convergent even-series bound `∑' r, (2 ^ (2 * r) / (2 * r)!) * 3 ^ r ≤ 40`. -/
lemma tsum_even_two_sqrt_three_le :
    (∑' r : ℕ, (2 ^ (2 * r) / ((2 * r).factorial : ℝ)) * 3 ^ r) ≤ 40 := by
  set x : ℝ := 2 * Real.sqrt 3
  have hx0 : 0 ≤ x := by positivity
  have hterm_eq : ∀ r : ℕ,
      (2 ^ (2 * r) / ((2 * r).factorial : ℝ)) * 3 ^ r =
        x ^ (2 * r) / ((2 * r).factorial : ℝ) := by
    intro r
    have hx2 : x ^ 2 = 12 := by
      dsimp only [x]
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    have hpow : x ^ (2 * r) = 2 ^ (2 * r) * 3 ^ r := by
      rw [pow_mul, hx2, pow_mul]
      norm_num [← mul_pow]
    rw [hpow, div_mul_eq_mul_div]
  simp_rw [hterm_eq]
  have hsum_all : Summable (fun k : ℕ => x ^ k / (k.factorial : ℝ)) :=
    Real.summable_pow_div_factorial x
  have hsum_norm : Summable (fun k : ℕ => ‖x ^ k / (k.factorial : ℝ)‖) := by
    refine hsum_all.congr fun k => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hsplit := tsum_eq_even_add_odd hsum_norm
  have hodd_nonneg : 0 ≤ ∑' r : ℕ, x ^ (2 * r + 1) / ((2 * r + 1).factorial : ℝ) :=
    tsum_nonneg fun r => by positivity
  have hexp_eq : ∑' k : ℕ, x ^ k / (k.factorial : ℝ) = Real.exp x := by
    have h := NormedSpace.expSeries_div_hasSum_exp x
    rw [← Real.exp_eq_exp_ℝ] at h
    simpa only [div_eq_inv_mul, smul_eq_mul] using h.tsum_eq
  calc ∑' r : ℕ, x ^ (2 * r) / ((2 * r).factorial : ℝ)
      ≤ ∑' k : ℕ, x ^ k / (k.factorial : ℝ) := by linarith
    _ = Real.exp x := hexp_eq
    _ ≤ 40 := exp_two_sqrt_three_le

/-- Elementary convergent odd-tail series bound
`∑' r, (2 ^ (2 * r + 3) / (2 * r + 3)!) * 3 ^ r ≤ 320`. -/
lemma tsum_odd_tail_two_sqrt_three_le :
    (∑' r : ℕ, (2 ^ (2 * r + 3) / ((2 * r + 3).factorial : ℝ)) * 3 ^ r) ≤ 320 := by
  have h2_inj : Function.Injective (fun r : ℕ => 2 * r) := fun _ _ h => by
    dsimp only at h; omega
  have heven_sum : Summable (fun r : ℕ => (2 ^ (2 * r) / ((2 * r).factorial : ℝ)) * 3 ^ r) := by
    have h := (Real.summable_pow_div_factorial (2 * Real.sqrt 3)).comp_injective h2_inj
    refine h.congr fun r => ?_
    dsimp only [Function.comp_def]
    have hx2 : (2 * Real.sqrt 3) ^ 2 = 12 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
    have hpow : (2 * Real.sqrt 3) ^ (2 * r) = 2 ^ (2 * r) * 3 ^ r := by
      rw [pow_mul, hx2, pow_mul]; norm_num [← mul_pow]
    rw [hpow, div_mul_eq_mul_div]
  have hpt : ∀ r : ℕ,
      (2 ^ (2 * r + 3) / ((2 * r + 3).factorial : ℝ)) * 3 ^ r ≤
        8 * ((2 ^ (2 * r) / ((2 * r).factorial : ℝ)) * 3 ^ r) := by
    intro r
    have hfac : ((2 * r).factorial : ℝ) ≤ ((2 * r + 3).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega : 2 * r ≤ 2 * r + 3)
    have hdiv : (2 ^ (2 * r + 3) : ℝ) / ((2 * r + 3).factorial : ℝ) ≤
        (2 ^ (2 * r + 3) : ℝ) / ((2 * r).factorial : ℝ) :=
      div_le_div_of_nonneg_left (by positivity)
        (by exact_mod_cast Nat.factorial_pos (2 * r)) hfac
    calc (2 ^ (2 * r + 3) / ((2 * r + 3).factorial : ℝ)) * 3 ^ r
        ≤ (2 ^ (2 * r + 3) / ((2 * r).factorial : ℝ)) * 3 ^ r :=
          mul_le_mul_of_nonneg_right hdiv (by positivity)
      _ = 8 * ((2 ^ (2 * r) / ((2 * r).factorial : ℝ)) * 3 ^ r) := by
          rw [pow_add]; norm_num; ring
  have hodd_sum : Summable (fun r : ℕ => (2 ^ (2 * r + 3) / ((2 * r + 3).factorial : ℝ)) * 3 ^ r) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hpt (heven_sum.mul_left 8)
  calc ∑' r : ℕ, (2 ^ (2 * r + 3) / ((2 * r + 3).factorial : ℝ)) * 3 ^ r
      ≤ ∑' r : ℕ, 8 * ((2 ^ (2 * r) / ((2 * r).factorial : ℝ)) * 3 ^ r) :=
        hodd_sum.tsum_le_tsum hpt (heven_sum.mul_left 8)
    _ = 8 * ∑' r : ℕ, (2 ^ (2 * r) / ((2 * r).factorial : ℝ)) * 3 ^ r := tsum_mul_left
    _ ≤ 8 * 40 := mul_le_mul_of_nonneg_left tsum_even_two_sqrt_three_le (by norm_num)
    _ = 320 := by norm_num

/-- **Product approximation from Cauchy-data bounds (`product_approx_of_cauchy_bounds`, eq. (6))**:
if on `‖z‖ ≤ 10 * T` we have
- `‖f_1(z) - cos (z - θ)‖ ≤ ρ_1 * exp |z.im|`,
- `‖f_{2r}(z)‖ ≤ E_0 * 3 ^ r * exp |z.im|` for all `r ≥ 0`, and
- `‖f_{2r+3}(z)‖ ≤ E_A * 3 ^ r * exp |z.im|` for all `r ≥ 0`,
then for all `‖z‖ ≤ 10 * T` and `‖y‖ ≤ 2`:
`‖Φ(z, y) - y * cos (z - θ)‖ ≤ (2 * ρ_1 + 40 * E_0 + 320 * E_A) * exp |z.im|`. -/
theorem product_approx_of_cauchy_bounds
    {lam φ sg θ T ρ_1 E_0 E_A : ℝ} {S : Finset (ℤ × ℤ)} {b : ℤ × ℤ → ℂ}
    (hf1 : ∀ z : ℂ, ‖z‖ ≤ 10 * T →
      ‖packetYDerivAtZero lam φ sg S b 1 z - Complex.cos (z - (θ : ℂ))‖ ≤
        ρ_1 * Real.exp |z.im|)
    (heven : ∀ z : ℂ, ‖z‖ ≤ 10 * T → ∀ r : ℕ,
      ‖packetYDerivAtZero lam φ sg S b (2 * r) z‖ ≤ E_0 * 3 ^ r * Real.exp |z.im|)
    (hodd : ∀ z : ℂ, ‖z‖ ≤ 10 * T → ∀ r : ℕ,
      ‖packetYDerivAtZero lam φ sg S b (2 * r + 3) z‖ ≤ E_A * 3 ^ r * Real.exp |z.im|) :
    ∀ z : ℂ, ‖z‖ ≤ 10 * T → ∀ y : ℂ, ‖y‖ ≤ 2 →
      ‖packet lam φ sg S b z y - y * Complex.cos (z - (θ : ℂ))‖ ≤
        (2 * ρ_1 + 40 * E_0 + 320 * E_A) * Real.exp |z.im| := by
  intro z hz y hy
  have hE0 : 0 ≤ E_0 := by
    have h0 := heven z hz 0
    simp only [mul_zero, pow_zero, mul_one] at h0
    have hexp_pos : 0 < Real.exp |z.im| := Real.exp_pos _
    nlinarith [norm_nonneg (packetYDerivAtZero lam φ sg S b 0 z)]
  have hEA : 0 ≤ E_A := by
    have h0 := hodd z hz 0
    simp only [mul_zero, zero_add, pow_zero, mul_one] at h0
    have hexp_pos : 0 < Real.exp |z.im| := Real.exp_pos _
    nlinarith [norm_nonneg (packetYDerivAtZero lam φ sg S b 3 z)]
  have hρ1 : 0 ≤ ρ_1 := by
    have h0 := hf1 z hz
    have hexp_pos : 0 < Real.exp |z.im| := Real.exp_pos _
    nlinarith [norm_nonneg (packetYDerivAtZero lam φ sg S b 1 z - Complex.cos (z - (θ : ℂ)))]
  have h2_inj : Function.Injective (fun r : ℕ => 2 * r) := fun _ _ h => by
    dsimp only at h; omega
  have h23_inj : Function.Injective (fun r : ℕ => 2 * r + 3) := fun _ _ h => by
    dsimp only at h; omega
  have hsum_norm_all := summable_norm_packet_y_term lam φ sg S b z y
  have hsum_even_norm : Summable (fun r : ℕ =>
      ‖(y ^ (2 * r) / ((2 * r).factorial : ℂ)) * packetYDerivAtZero lam φ sg S b (2 * r) z‖) :=
    hsum_norm_all.comp_injective h2_inj
  have hsum_odd_norm : Summable (fun r : ℕ =>
      ‖(y ^ (2 * r + 3) / ((2 * r + 3).factorial : ℂ)) *
        packetYDerivAtZero lam φ sg S b (2 * r + 3) z‖) :=
    hsum_norm_all.comp_injective h23_inj
  have hdom_even : Summable (fun r : ℕ => (2 ^ (2 * r) / ((2 * r).factorial : ℝ)) * 3 ^ r) := by
    have h := (Real.summable_pow_div_factorial (2 * Real.sqrt 3)).comp_injective h2_inj
    refine h.congr fun r => ?_
    dsimp only [Function.comp_def]
    have hx2 : (2 * Real.sqrt 3) ^ 2 = 12 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
    have hpow : (2 * Real.sqrt 3) ^ (2 * r) = 2 ^ (2 * r) * 3 ^ r := by
      rw [pow_mul, hx2, pow_mul]; norm_num [← mul_pow]
    rw [hpow, div_mul_eq_mul_div]
  have hdom_odd : Summable (fun r : ℕ => (2 ^ (2 * r + 3) / ((2 * r + 3).factorial : ℝ)) * 3 ^ r) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun r => ?_) (hdom_even.mul_left 8)
    have hfac : ((2 * r).factorial : ℝ) ≤ ((2 * r + 3).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega : 2 * r ≤ 2 * r + 3)
    have hdiv : (2 ^ (2 * r + 3) : ℝ) / ((2 * r + 3).factorial : ℝ) ≤
        (2 ^ (2 * r + 3) : ℝ) / ((2 * r).factorial : ℝ) :=
      div_le_div_of_nonneg_left (by positivity)
        (by exact_mod_cast Nat.factorial_pos (2 * r)) hfac
    calc (2 ^ (2 * r + 3) / ((2 * r + 3).factorial : ℝ)) * 3 ^ r
        ≤ (2 ^ (2 * r + 3) / ((2 * r).factorial : ℝ)) * 3 ^ r :=
          mul_le_mul_of_nonneg_right hdiv (by positivity)
      _ = 8 * ((2 ^ (2 * r) / ((2 * r).factorial : ℝ)) * 3 ^ r) := by
          rw [pow_add]; norm_num; ring
  -- Bound the three pieces in `packet_sub_y_cos_eq`.
  have hb1 : ‖y * (packetYDerivAtZero lam φ sg S b 1 z - Complex.cos (z - (θ : ℂ)))‖ ≤
      (2 * ρ_1) * Real.exp |z.im| := by
    rw [norm_mul]
    calc ‖y‖ * ‖packetYDerivAtZero lam φ sg S b 1 z - Complex.cos (z - (θ : ℂ))‖
        ≤ 2 * (ρ_1 * Real.exp |z.im|) :=
          mul_le_mul hy (hf1 z hz) (norm_nonneg _) (by norm_num)
      _ = (2 * ρ_1) * Real.exp |z.im| := by ring
  have hb2 : ‖∑' r : ℕ, (y ^ (2 * r) / ((2 * r).factorial : ℂ)) *
        packetYDerivAtZero lam φ sg S b (2 * r) z‖ ≤
      (40 * E_0) * Real.exp |z.im| := by
    calc ‖∑' r : ℕ, (y ^ (2 * r) / ((2 * r).factorial : ℂ)) *
            packetYDerivAtZero lam φ sg S b (2 * r) z‖
        ≤ ∑' r : ℕ, ‖(y ^ (2 * r) / ((2 * r).factorial : ℂ)) *
            packetYDerivAtZero lam φ sg S b (2 * r) z‖ :=
          norm_tsum_le_tsum_norm hsum_even_norm
      _ ≤ ∑' r : ℕ, (E_0 * Real.exp |z.im|) *
            ((2 ^ (2 * r) / ((2 * r).factorial : ℝ)) * 3 ^ r) := by
          refine hsum_even_norm.tsum_le_tsum (fun r => ?_) (hdom_even.mul_left _)
          rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast]
          have hypow : ‖y‖ ^ (2 * r) / ((2 * r).factorial : ℝ) ≤
              2 ^ (2 * r) / ((2 * r).factorial : ℝ) :=
            div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hy _)
              (by positivity)
          calc ‖y‖ ^ (2 * r) / ((2 * r).factorial : ℝ) *
                ‖packetYDerivAtZero lam φ sg S b (2 * r) z‖
              ≤ (2 ^ (2 * r) / ((2 * r).factorial : ℝ)) * (E_0 * 3 ^ r * Real.exp |z.im|) :=
                mul_le_mul hypow (heven z hz r) (norm_nonneg _) (by positivity)
            _ = (E_0 * Real.exp |z.im|) * ((2 ^ (2 * r) / ((2 * r).factorial : ℝ)) * 3 ^ r) := by
                ring
      _ = (E_0 * Real.exp |z.im|) *
            ∑' r : ℕ, (2 ^ (2 * r) / ((2 * r).factorial : ℝ)) * 3 ^ r := tsum_mul_left
      _ ≤ (E_0 * Real.exp |z.im|) * 40 :=
          mul_le_mul_of_nonneg_left tsum_even_two_sqrt_three_le (by positivity)
      _ = (40 * E_0) * Real.exp |z.im| := by ring
  have hb3 : ‖∑' r : ℕ, (y ^ (2 * r + 3) / ((2 * r + 3).factorial : ℂ)) *
        packetYDerivAtZero lam φ sg S b (2 * r + 3) z‖ ≤
      (320 * E_A) * Real.exp |z.im| := by
    calc ‖∑' r : ℕ, (y ^ (2 * r + 3) / ((2 * r + 3).factorial : ℂ)) *
            packetYDerivAtZero lam φ sg S b (2 * r + 3) z‖
        ≤ ∑' r : ℕ, ‖(y ^ (2 * r + 3) / ((2 * r + 3).factorial : ℂ)) *
            packetYDerivAtZero lam φ sg S b (2 * r + 3) z‖ :=
          norm_tsum_le_tsum_norm hsum_odd_norm
      _ ≤ ∑' r : ℕ, (E_A * Real.exp |z.im|) *
            ((2 ^ (2 * r + 3) / ((2 * r + 3).factorial : ℝ)) * 3 ^ r) := by
          refine hsum_odd_norm.tsum_le_tsum (fun r => ?_) (hdom_odd.mul_left _)
          rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast]
          have hypow : ‖y‖ ^ (2 * r + 3) / ((2 * r + 3).factorial : ℝ) ≤
              2 ^ (2 * r + 3) / ((2 * r + 3).factorial : ℝ) :=
            div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hy _)
              (by positivity)
          calc ‖y‖ ^ (2 * r + 3) / ((2 * r + 3).factorial : ℝ) *
                ‖packetYDerivAtZero lam φ sg S b (2 * r + 3) z‖
              ≤ (2 ^ (2 * r + 3) / ((2 * r + 3).factorial : ℝ)) *
                  (E_A * 3 ^ r * Real.exp |z.im|) :=
                mul_le_mul hypow (hodd z hz r) (norm_nonneg _) (by positivity)
            _ = (E_A * Real.exp |z.im|) *
                  ((2 ^ (2 * r + 3) / ((2 * r + 3).factorial : ℝ)) * 3 ^ r) := by ring
      _ = (E_A * Real.exp |z.im|) *
            ∑' r : ℕ, (2 ^ (2 * r + 3) / ((2 * r + 3).factorial : ℝ)) * 3 ^ r := tsum_mul_left
      _ ≤ (E_A * Real.exp |z.im|) * 320 :=
          mul_le_mul_of_nonneg_left tsum_odd_tail_two_sqrt_three_le (by positivity)
      _ = (320 * E_A) * Real.exp |z.im| := by ring
  rw [packet_sub_y_cos_eq lam φ sg θ S b z y]
  calc ‖y * (packetYDerivAtZero lam φ sg S b 1 z - Complex.cos (z - (θ : ℂ))) +
          (∑' r : ℕ, (y ^ (2 * r) / ((2 * r).factorial : ℂ)) *
            packetYDerivAtZero lam φ sg S b (2 * r) z) +
          (∑' r : ℕ, (y ^ (2 * r + 3) / ((2 * r + 3).factorial : ℂ)) *
            packetYDerivAtZero lam φ sg S b (2 * r + 3) z)‖
      ≤ ‖y * (packetYDerivAtZero lam φ sg S b 1 z - Complex.cos (z - (θ : ℂ))) +
          (∑' r : ℕ, (y ^ (2 * r) / ((2 * r).factorial : ℂ)) *
            packetYDerivAtZero lam φ sg S b (2 * r) z)‖ +
        ‖∑' r : ℕ, (y ^ (2 * r + 3) / ((2 * r + 3).factorial : ℂ)) *
            packetYDerivAtZero lam φ sg S b (2 * r + 3) z‖ := norm_add_le _ _
    _ ≤ ‖y * (packetYDerivAtZero lam φ sg S b 1 z - Complex.cos (z - (θ : ℂ)))‖ +
        ‖∑' r : ℕ, (y ^ (2 * r) / ((2 * r).factorial : ℂ)) *
            packetYDerivAtZero lam φ sg S b (2 * r) z‖ +
        ‖∑' r : ℕ, (y ^ (2 * r + 3) / ((2 * r + 3).factorial : ℂ)) *
            packetYDerivAtZero lam φ sg S b (2 * r + 3) z‖ :=
        add_le_add (norm_add_le _ _) le_rfl
    _ ≤ (2 * ρ_1) * Real.exp |z.im| + (40 * E_0) * Real.exp |z.im| +
        (320 * E_A) * Real.exp |z.im| := by linarith
    _ = (2 * ρ_1 + 40 * E_0 + 320 * E_A) * Real.exp |z.im| := by ring

/-- **Unified §4.1 product approximation from Helmholtz operator bounds**:
combines `volterra_cos_approx_of_real_init`, `helmholtz_cauchy_even`, `helmholtz_cauchy_odd`,
and `product_approx_of_cauchy_bounds` directly from `b_exp`-exponential bounds on
`(-A)^[r] f_0` and `(-A)^[r+1] f_1`. -/
theorem product_approx_of_helmholtz_bounds
    {lam φ sg T E_0 E_A b_exp r₀ r₁ : ℝ}
    (hlam : 0 < lam) (hsg : sg = 1 ∨ sg = -1) (hT : 0 ≤ T) (hb_exp : 1 ≤ b_exp)
    {S : Finset (ℤ × ℤ)} (hS : ∀ p ∈ S, p ∈ freqs lam)
    {b : ℤ × ℤ → ℂ}
    (hunit : r₀ ^ 2 + r₁ ^ 2 = 1)
    (hf1_0 : packetYDerivAtZero lam φ sg S b 1 0 = (r₀ : ℂ))
    (hf1_0' : deriv (packetYDerivAtZero lam φ sg S b 1) 0 = (r₁ : ℂ))
    (heven : ∀ z : ℂ, ‖z‖ ≤ 10 * T → ∀ r : ℕ,
      ‖(negHelmholtzOp^[r] (packetYDerivAtZero lam φ sg S b 0)) z‖ ≤
        E_0 * 3 ^ r * Real.exp (b_exp * |z.im|))
    (hodd : ∀ z : ℂ, ‖z‖ ≤ 10 * T → ∀ r : ℕ,
      ‖(negHelmholtzOp^[r + 1] (packetYDerivAtZero lam φ sg S b 1)) z‖ ≤
        E_A * 3 ^ r * Real.exp (b_exp * |z.im|)) :
    ∃ θ : ℝ, ∀ z : ℂ, ‖z‖ ≤ 10 * T → ∀ y : ℂ, ‖y‖ ≤ 2 →
      ‖packet lam φ sg S b z y - y * Complex.cos (z - (θ : ℂ))‖ ≤
        ((20 * T * E_A + 40 * E_0 + 320 * E_A) * Real.exp ((b_exp - 1) * (10 * T))) *
          Real.exp |z.im| := by
  have hf1_diff : Differentiable ℂ (packetYDerivAtZero lam φ sg S b 1) :=
    differentiable_packetYDerivAtZero lam φ sg S b 1
  have hforce : ∀ w : ℂ, ‖w‖ ≤ 10 * T →
      ‖deriv (deriv (packetYDerivAtZero lam φ sg S b 1)) w +
          packetYDerivAtZero lam φ sg S b 1 w‖ ≤
        E_A * Real.exp (b_exp * |w.im|) := by
    intro w hw
    have h0 := hodd w hw 0
    simp only [zero_add, Function.iterate_one, pow_zero, mul_one] at h0
    have hneg : ‖deriv (deriv (packetYDerivAtZero lam φ sg S b 1)) w +
          packetYDerivAtZero lam φ sg S b 1 w‖ =
        ‖negHelmholtzOp (packetYDerivAtZero lam φ sg S b 1) w‖ := by
      unfold negHelmholtzOp
      rw [norm_neg]
    rwa [hneg]
  obtain ⟨θ, hf1_approx⟩ := volterra_cos_approx_of_real_init hf1_diff hb_exp hunit hf1_0 hf1_0' hforce
  have hexp_abs : ∀ z : ℂ, ‖z‖ ≤ 10 * T →
      Real.exp (b_exp * |z.im|) ≤ Real.exp ((b_exp - 1) * (10 * T)) * Real.exp |z.im| := by
    intro z hz
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have him : |z.im| ≤ 10 * T := (Complex.abs_im_le_norm z).trans hz
    have hb1 : 0 ≤ b_exp - 1 := by linarith
    nlinarith
  have hE0_nonneg : 0 ≤ E_0 := by
    have h0 := heven 0 (by simp; linarith) 0
    simp only [Function.iterate_zero_apply, pow_zero, mul_one, Complex.zero_im, abs_zero,
      mul_zero, Real.exp_zero] at h0
    exact (norm_nonneg _).trans h0
  have hEA_nonneg : 0 ≤ E_A := by
    have h0 := hodd 0 (by simp; linarith) 0
    simp only [zero_add, Function.iterate_one, pow_zero, mul_one, Complex.zero_im, abs_zero,
      mul_zero, Real.exp_zero] at h0
    exact (norm_nonneg _).trans h0
  refine ⟨θ, ?_⟩
  have hmain := product_approx_of_cauchy_bounds
    (lam := lam) (φ := φ) (sg := sg) (θ := θ) (T := T)
    (ρ_1 := 10 * T * E_A * Real.exp ((b_exp - 1) * (10 * T)))
    (E_0 := E_0 * Real.exp ((b_exp - 1) * (10 * T)))
    (E_A := E_A * Real.exp ((b_exp - 1) * (10 * T)))
    (S := S) (b := b)
    hf1_approx
    (fun z hz r => by
      rw [helmholtz_cauchy_even hlam hsg hS b r]
      calc ‖(negHelmholtzOp^[r] (packetYDerivAtZero lam φ sg S b 0)) z‖
          ≤ E_0 * 3 ^ r * Real.exp (b_exp * |z.im|) := heven z hz r
        _ ≤ E_0 * 3 ^ r * (Real.exp ((b_exp - 1) * (10 * T)) * Real.exp |z.im|) :=
            mul_le_mul_of_nonneg_left (hexp_abs z hz) (by positivity)
        _ = E_0 * Real.exp ((b_exp - 1) * (10 * T)) * 3 ^ r * Real.exp |z.im| := by ring)
    (fun z hz r => by
      have hidx : 2 * r + 3 = 2 * (r + 1) + 1 := by omega
      rw [hidx, helmholtz_cauchy_odd hlam hsg hS b (r + 1)]
      calc ‖(negHelmholtzOp^[r + 1] (packetYDerivAtZero lam φ sg S b 1)) z‖
          ≤ E_A * 3 ^ r * Real.exp (b_exp * |z.im|) := hodd z hz r
        _ ≤ E_A * 3 ^ r * (Real.exp ((b_exp - 1) * (10 * T)) * Real.exp |z.im|) :=
            mul_le_mul_of_nonneg_left (hexp_abs z hz) (by positivity)
        _ = E_A * Real.exp ((b_exp - 1) * (10 * T)) * 3 ^ r * Real.exp |z.im| := by ring)
  intro z hz y hy
  have h := hmain z hz y hy
  convert h using 1
  ring

/-- Algebraic bridge for shifted and scaled packets `c * Φ(X_* + z, y)`. -/
lemma packet_shift_scale (lam φ sg X_star : ℝ) (c : ℂ) (S : Finset (ℤ × ℤ))
    (a : ℤ × ℤ → ℂ) (z y : ℂ) :
    c * packet lam φ sg S a ((X_star : ℂ) + z) y =
      packet lam φ sg S
        (fun p => c * a p * cexp (I * (omX lam φ p : ℂ) * (X_star : ℂ))) z y := by
  unfold packet
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hexp : cexp (I * (omX lam φ p : ℂ) * (X_star : ℂ)) *
      cexp (I * ((omX lam φ p : ℂ) * z + (omY lam φ sg p : ℂ) * y)) =
      cexp (I * ((omX lam φ p : ℂ) * ((X_star : ℂ) + z) + (omY lam φ sg p : ℂ) * y)) := by
    rw [← Complex.exp_add]
    congr 1; ring
  calc c * (a p * cexp (I * ((omX lam φ p : ℂ) * ((X_star : ℂ) + z) + (omY lam φ sg p : ℂ) * y)))
      = (c * a p) * (cexp (I * (omX lam φ p : ℂ) * (X_star : ℂ)) *
          cexp (I * ((omX lam φ p : ℂ) * z + (omY lam φ sg p : ℂ) * y))) := by
        rw [hexp]; ring
    _ = c * a p * cexp (I * (omX lam φ p : ℂ) * (X_star : ℂ)) *
          cexp (I * ((omX lam φ p : ℂ) * z + (omY lam φ sg p : ℂ) * y)) := by ring

/-! ### Part 4: Direct `P256.Bernstein.Gaussian` (I2) → §4.1 (I3) bridge -/

lemma differentiable_packet_y (lam φ sg : ℝ) (S : Finset (ℤ × ℤ)) (b : ℤ × ℤ → ℂ) (z : ℂ) :
    Differentiable ℂ (packet lam φ sg S b z) := fun y =>
  (SpectralCut.hasDerivAt_packet_y lam φ sg S b z y).differentiableAt

lemma finset_expSum_eq_wavesC (S : Finset (ℤ × ℤ)) (α : ℤ × ℤ → ℝ) (c : ℤ × ℤ → ℂ) (z : ℂ) :
    (∑ p ∈ S, c p * cexp (I * (α p : ℂ) * z)) =
      P256.Bernstein.wavesC (fun i : Fin S.card => α (S.equivFin.symm i).1)
        (fun i : Fin S.card => c (S.equivFin.symm i).1) z := by
  unfold P256.Bernstein.wavesC
  rw [← Finset.sum_coe_sort S]
  exact (Fintype.sum_equiv S.equivFin.symm
    (fun i : Fin S.card => c (S.equivFin.symm i).1 * cexp (I * (α (S.equivFin.symm i).1 : ℂ) * z))
    (fun p : S => c p.1 * cexp (I * (α p.1 : ℂ) * z))
    (fun _ => rfl)).symm

/-- Finset form of eq. (5) (`P256.Bernstein.pointwise_complex`). -/
theorem finset_expSum_pointwise_complex {σ L : ℝ} (hσ : 0 < σ) (hL : 0 ≤ L)
    (S : Finset (ℤ × ℤ)) (α : ℤ × ℤ → ℝ) (c : ℤ × ℤ → ℂ)
    (hα : ∀ p ∈ S, |α p| ≤ L) (z : ℂ) :
    ‖(∑ p ∈ S, c p * cexp (I * (α p : ℂ) * z)) * P256.Bernstein.gaussian σ z.re‖ ≤
      (2 * (S.card : ℝ) / Real.sqrt σ) *
        P256.Bernstein.l2
          (fun r => (∑ p ∈ S, c p * cexp (I * (α p : ℂ) * (r : ℂ))) *
            P256.Bernstein.gaussian σ r) *
        Real.exp ((L + (S.card : ℝ) / σ) * |z.im|) := by
  have hreal : ∀ r : ℝ,
      (∑ p ∈ S, c p * cexp (I * (α p : ℂ) * (r : ℂ))) =
        P256.Bernstein.waves (fun i : Fin S.card => α (S.equivFin.symm i).1)
          (fun i : Fin S.card => c (S.equivFin.symm i).1) r := fun r => by
    rw [finset_expSum_eq_wavesC, P256.Bernstein.wavesC_real]
  rw [finset_expSum_eq_wavesC]
  simp_rw [hreal]
  exact P256.Bernstein.pointwise_complex hσ hL _ _ (fun i => hα _ (S.equivFin.symm i).2) z

/-- Eq. (5) at `L = 1` applied to `packetYDerivAtZero lam φ sg S a k` on `S ⊆ freqs lam`. -/
theorem packetYDerivAtZero_pointwise_complex (lam φ sg : ℝ) {σ : ℝ}
    (hlam : 0 < lam) (hsg : sg = 1 ∨ sg = -1) (hσ : 0 < σ)
    {S : Finset (ℤ × ℤ)} (hS : ∀ p ∈ S, p ∈ freqs lam)
    (a : ℤ × ℤ → ℂ) (k : ℕ) (z : ℂ) :
    ‖packetYDerivAtZero lam φ sg S a k z * P256.Bernstein.gaussian σ z.re‖ ≤
      (2 * (S.card : ℝ) / Real.sqrt σ) *
        P256.Bernstein.l2
          (fun r => packetYDerivAtZero lam φ sg S a k (r : ℂ) *
            P256.Bernstein.gaussian σ r) *
        Real.exp ((1 + (S.card : ℝ) / σ) * |z.im|) :=
  finset_expSum_pointwise_complex hσ zero_le_one S (omX lam φ)
    (fun p => (I * (omY lam φ sg p : ℂ)) ^ k * a p)
    (fun p hp => SpectralCut.abs_omX_le_one hlam hsg (hS p hp)) z

/-- Shift-and-scale identity for `packetYDerivAtZero`. -/
lemma packetYDerivAtZero_shift_scale (lam φ sg X_star : ℝ) (c : ℂ)
    (S : Finset (ℤ × ℤ)) (a : ℤ × ℤ → ℂ) (k : ℕ) (z : ℂ) :
    packetYDerivAtZero lam φ sg S
        (fun p => c * a p * cexp (I * (omX lam φ p : ℂ) * (X_star : ℂ))) k z =
      c * packetYDerivAtZero lam φ sg S a k ((X_star : ℂ) + z) := by
  unfold packetYDerivAtZero
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hexp : cexp (I * (omX lam φ p : ℂ) * (X_star : ℂ)) * cexp (I * (omX lam φ p : ℂ) * z) =
      cexp (I * (omX lam φ p : ℂ) * ((X_star : ℂ) + z)) := by
    rw [← Complex.exp_add]
    congr 1; ring
  calc (I * (omY lam φ sg p : ℂ)) ^ k *
          (c * a p * cexp (I * (omX lam φ p : ℂ) * (X_star : ℂ))) *
          cexp (I * (omX lam φ p : ℂ) * z)
      = c * ((I * (omY lam φ sg p : ℂ)) ^ k * a p *
          (cexp (I * (omX lam φ p : ℂ) * (X_star : ℂ)) * cexp (I * (omX lam φ p : ℂ) * z))) := by
        ring
    _ = c * ((I * (omY lam φ sg p : ℂ)) ^ k * a p *
          cexp (I * (omX lam φ p : ℂ) * ((X_star : ℂ) + z))) := by rw [hexp]

/-- Shifted complex evaluation bound combining `P256.Bernstein.pointwise_complex` (eq. (5))
with `norm_bernstein_gaussian_ratio_bound`. -/
theorem packetYDerivAtZero_shifted_norm_le (lam φ sg : ℝ) {X_star R T σ a_scale : ℝ}
    (hlam : 0 < lam) (hsg : sg = 1 ∨ sg = -1) (hσ : 0 < σ) (ha : 0 < a_scale)
    (hX : |X_star| ≤ R) (hgauss : 10 * T * (2 * R + 10 * T) ≤ σ ^ 2)
    {S : Finset (ℤ × ℤ)} (hS : ∀ p ∈ S, p ∈ freqs lam)
    (a : ℤ × ℤ → ℂ) (k : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 10 * T) :
    let G_star : ℝ := Real.exp (-(X_star ^ 2) / (2 * σ ^ 2))
    let b : ℤ × ℤ → ℂ := fun p =>
      ((G_star / a_scale : ℝ) : ℂ) * a p * cexp (I * (omX lam φ p : ℂ) * (X_star : ℂ))
    ‖packetYDerivAtZero lam φ sg S b k z‖ ≤
      (4 * (S.card : ℝ) / (a_scale * Real.sqrt σ)) *
        P256.Bernstein.l2
          (fun r => packetYDerivAtZero lam φ sg S a k (r : ℂ) *
            P256.Bernstein.gaussian σ r) *
        Real.exp ((1 + (S.card : ℝ) / σ) * |z.im|) := by
  intro G_star b
  rw [packetYDerivAtZero_shift_scale]
  set u : ℝ := X_star + z.re
  have hu : |u - X_star| ≤ 10 * T := by
    have : u - X_star = z.re := by dsimp only [u]; ring
    rw [this]
    exact (Complex.abs_re_le_norm z).trans hz
  have hratio : ‖P256.Bernstein.gaussian σ X_star‖ / ‖P256.Bernstein.gaussian σ u‖ ≤ 2 :=
    (norm_bernstein_gaussian_ratio_bound hσ hX hu hgauss).2
  have hGu_pos : 0 < ‖P256.Bernstein.gaussian σ u‖ := by
    rw [norm_bernstein_gaussian]; exact Real.exp_pos _
  have hGstar_eq : G_star = ‖P256.Bernstein.gaussian σ X_star‖ :=
    (norm_bernstein_gaussian σ X_star).symm
  have hGstar_pos : 0 < G_star := Real.exp_pos _
  have hpt := packetYDerivAtZero_pointwise_complex lam φ sg hlam hsg hσ hS a k ((X_star : ℂ) + z)
  have hre : ((X_star : ℂ) + z).re = u := by simp [u]
  have him : ((X_star : ℂ) + z).im = z.im := by simp
  rw [hre, him] at hpt
  have hrew : ‖((G_star / a_scale : ℝ) : ℂ) * packetYDerivAtZero lam φ sg S a k ((X_star : ℂ) + z)‖ =
      (‖P256.Bernstein.gaussian σ X_star‖ / ‖P256.Bernstein.gaussian σ u‖) * a_scale⁻¹ *
        ‖packetYDerivAtZero lam φ sg S a k ((X_star : ℂ) + z) * P256.Bernstein.gaussian σ u‖ := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (div_pos hGstar_pos ha), hGstar_eq]
    field_simp [ha.ne', hGu_pos.ne']
  rw [hrew]
  have hl2_nonneg : 0 ≤ P256.Bernstein.l2
      (fun r => packetYDerivAtZero lam φ sg S a k (r : ℂ) * P256.Bernstein.gaussian σ r) :=
    Real.sqrt_nonneg _
  calc (‖P256.Bernstein.gaussian σ X_star‖ / ‖P256.Bernstein.gaussian σ u‖) * a_scale⁻¹ *
        ‖packetYDerivAtZero lam φ sg S a k ((X_star : ℂ) + z) * P256.Bernstein.gaussian σ u‖
      ≤ 2 * a_scale⁻¹ *
          ((2 * (S.card : ℝ) / Real.sqrt σ) *
            P256.Bernstein.l2
              (fun r => packetYDerivAtZero lam φ sg S a k (r : ℂ) *
                P256.Bernstein.gaussian σ r) *
            Real.exp ((1 + (S.card : ℝ) / σ) * |z.im|)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right hratio (inv_nonneg.mpr ha.le)) hpt
          (norm_nonneg _) (by positivity)
    _ = (4 * (S.card : ℝ) / (a_scale * Real.sqrt σ)) *
          P256.Bernstein.l2
            (fun r => packetYDerivAtZero lam φ sg S a k (r : ℂ) *
              P256.Bernstein.gaussian σ r) *
          Real.exp ((1 + (S.card : ℝ) / σ) * |z.im|) := by
        field_simp [ha.ne', (Real.sqrt_pos.mpr hσ).ne']
        ring

/-- **Direct Gaussian §5 theorem (`product_approx_of_direct_gaussian`, eq. (J))**:
matches the direct Gaussian argument §5: using the direct `[-R/2, R/2]`
basepoint selection (`exists_basepoint_half_rpow`, with `0 < R ≤ √T * σ`, no `20T` strip
subtraction needed), `P256.Bernstein.pointwise_complex` (eq. (5)), Gaussian ratio control,
and Volterra + Helmholtz Taylor summation, produces `(X_*, a_*, θ)` with the closed-bidisc
product bound `(J)` on `‖z‖ ≤ 10 * T, ‖y‖ ≤ 2`. -/
theorem product_approx_of_direct_gaussian
    {lam φ sg R T σ L_0 L_A : ℝ}
    (hlam : 0 < lam) (hsg : sg = 1 ∨ sg = -1)
    (hT : 0 < T) (hσ : 0 < σ) (hR : 0 < R) (hRT : R ≤ Real.sqrt T * σ)
    (hgauss : 10 * T * (R + 10 * T) ≤ σ ^ 2)
    {S : Finset (ℤ × ℤ)} (hS : ∀ p ∈ S, p ∈ freqs lam)
    {a_orig : ℤ × ℤ → ℂ}
    (hreal : ∀ x y : ℝ, (packet lam φ sg S a_orig (x : ℂ) (y : ℂ)).im = 0)
    (hF_mass : σ / 2 ≤ ∫ x in Icc (-R / 2) (R / 2),
        ‖packetYDerivAtZero lam φ sg S a_orig 1 (x : ℂ) * P256.Bernstein.gaussian σ x‖ ^ 2)
    (hL0 : ∀ r : ℕ, P256.Bernstein.l2
        (fun x => packetYDerivAtZero lam φ sg S a_orig (2 * r) (x : ℂ) *
          P256.Bernstein.gaussian σ x) ≤ L_0 * 3 ^ r * Real.sqrt σ)
    (hLA : ∀ r : ℕ, P256.Bernstein.l2
        (fun x => packetYDerivAtZero lam φ sg S a_orig (2 * r + 3) (x : ℂ) *
          P256.Bernstein.gaussian σ x) ≤ L_A * 3 ^ r * Real.sqrt σ) :
    ∃ X_star ∈ Icc (-R / 2) (R / 2), ∃ a_scale > 0, ∃ θ : ℝ,
      let G_star : ℝ := Real.exp (-(X_star ^ 2) / (2 * σ ^ 2))
      let b : ℤ × ℤ → ℂ := fun p =>
        ((G_star / a_scale : ℝ) : ℂ) * a_orig p * cexp (I * (omX lam φ p : ℂ) * (X_star : ℂ))
      1 / (Real.sqrt 2 * T ^ (1 / 4 : ℝ)) ≤ a_scale ∧
      (∀ x y : ℝ, (packet lam φ sg S b (x : ℂ) (y : ℂ)).im = 0) ∧
      (∀ z y : ℂ, packet lam φ sg S b z y =
        ((G_star / a_scale : ℝ) : ℂ) * packet lam φ sg S a_orig ((X_star : ℂ) + z) y) ∧
      (∀ z : ℂ, ‖z‖ ≤ 10 * T → ∀ y : ℂ, ‖y‖ ≤ 2 →
        ‖packet lam φ sg S b z y - y * Complex.cos (z - (θ : ℂ))‖ ≤
          ((4 * Real.sqrt 2 * (S.card : ℝ) * T ^ (1 / 4 : ℝ)) *
            (20 * T * L_A + 40 * L_0 + 320 * L_A) *
            Real.exp (((S.card : ℝ) / σ) * (10 * T))) * Real.exp |z.im|) := by
  let F : ℝ → ℂ := fun x =>
    packetYDerivAtZero lam φ sg S a_orig 1 (x : ℂ) * P256.Bernstein.gaussian σ x
  have hF_cont : Continuous F := by
    have hc1 : Continuous (fun x : ℝ => packetYDerivAtZero lam φ sg S a_orig 1 (x : ℂ)) :=
      (differentiable_packetYDerivAtZero lam φ sg S a_orig 1).continuous.comp
        Complex.continuous_ofReal
    have hc2 : Continuous (P256.Bernstein.gaussian σ) := by
      unfold P256.Bernstein.gaussian; fun_prop
    exact hc1.mul hc2
  have hsqrtσ_pos : 0 < Real.sqrt σ := Real.sqrt_pos.mpr hσ
  obtain ⟨X_star, hX_mem, hX_norm⟩ :=
    exists_basepoint_half_rpow hF_cont.continuousOn hR hT hRT hF_mass
  have hX_abs : |X_star| ≤ R / 2 := abs_le.mpr ⟨by linarith [hX_mem.1], hX_mem.2⟩
  have hgauss_half : 10 * T * (2 * (R / 2) + 10 * T) ≤ σ ^ 2 := by linarith
  have hf1_real : ∀ x : ℝ, (packetYDerivAtZero lam φ sg S a_orig 1 (x : ℂ)).im = 0 := by
    intro x
    have hd : deriv (packet lam φ sg S a_orig (x : ℂ)) 0 =
        packetYDerivAtZero lam φ sg S a_orig 1 (x : ℂ) := by
      rw [packetYDerivAtZero_one]
      exact (SpectralCut.hasDerivAt_packet_y lam φ sg S a_orig (x : ℂ) 0).deriv
    rw [← hd]
    exact CrossingDiscs.deriv_im_eq_zero_of_real zero_lt_one
      (differentiable_packet_y lam φ sg S a_orig (x : ℂ) 0)
      (fun t _ => hreal x t)
  have hf1'_real : (deriv (packetYDerivAtZero lam φ sg S a_orig 1) (X_star : ℂ)).im = 0 :=
    CrossingDiscs.deriv_im_eq_zero_of_real zero_lt_one
      (differentiable_packetYDerivAtZero lam φ sg S a_orig 1 (X_star : ℂ))
      (fun t _ => hf1_real t)
  set G_star : ℝ := Real.exp (-(X_star ^ 2) / (2 * σ ^ 2))
  have hGstar_pos : 0 < G_star := Real.exp_pos _
  set v₀ : ℝ := (packetYDerivAtZero lam φ sg S a_orig 1 (X_star : ℂ)).re
  set v₁ : ℝ := (deriv (packetYDerivAtZero lam φ sg S a_orig 1) (X_star : ℂ)).re
  set a_scale : ℝ := G_star * Real.sqrt (v₀ ^ 2 + v₁ ^ 2)
  have hv₀_eq : packetYDerivAtZero lam φ sg S a_orig 1 (X_star : ℂ) = (v₀ : ℂ) :=
    Complex.ext rfl (hf1_real X_star)
  have hv₁_eq : deriv (packetYDerivAtZero lam φ sg S a_orig 1) (X_star : ℂ) = (v₁ : ℂ) :=
    Complex.ext rfl hf1'_real
  have ha_ge : 1 / (Real.sqrt 2 * T ^ (1 / 4 : ℝ)) ≤ a_scale := by
    have hFX : ‖F X_star‖ = G_star * |v₀| := by
      dsimp only [F]
      rw [norm_mul, hv₀_eq, Complex.norm_real, Real.norm_eq_abs, norm_bernstein_gaussian]
      ring
    have habs_le : |v₀| ≤ Real.sqrt (v₀ ^ 2 + v₁ ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg v₁])
    have hle : ‖F X_star‖ ≤ a_scale := by
      rw [hFX]
      exact mul_le_mul_of_nonneg_left habs_le hGstar_pos.le
    exact hX_norm.trans hle
  have hden_pos : 0 < Real.sqrt 2 * T ^ (1 / 4 : ℝ) :=
    mul_pos (Real.sqrt_pos.mpr (by norm_num)) (Real.rpow_pos_of_pos hT _)
  have ha_pos : 0 < a_scale := lt_of_lt_of_le (div_pos one_pos hden_pos) ha_ge
  have ha_inv_le : a_scale⁻¹ ≤ Real.sqrt 2 * T ^ (1 / 4 : ℝ) := by
    have h1 : (1 / (Real.sqrt 2 * T ^ (1 / 4 : ℝ)))⁻¹ = Real.sqrt 2 * T ^ (1 / 4 : ℝ) := by
      rw [one_div, inv_inv]
    rw [← h1]
    exact inv_anti₀ (div_pos one_pos hden_pos) ha_ge
  let b : ℤ × ℤ → ℂ := fun p =>
    ((G_star / a_scale : ℝ) : ℂ) * a_orig p * cexp (I * (omX lam φ p : ℂ) * (X_star : ℂ))
  have hshift_eq : ∀ z y : ℂ, packet lam φ sg S b z y =
      ((G_star / a_scale : ℝ) : ℂ) * packet lam φ sg S a_orig ((X_star : ℂ) + z) y := fun z y =>
    (packet_shift_scale lam φ sg X_star ((G_star / a_scale : ℝ) : ℂ) S a_orig z y).symm
  have hb_real : ∀ x y : ℝ, (packet lam φ sg S b (x : ℂ) (y : ℂ)).im = 0 := by
    intro x y
    rw [hshift_eq (x : ℂ) (y : ℂ), ← Complex.ofReal_add, Complex.mul_im,
      Complex.ofReal_im, zero_mul, add_zero, hreal (X_star + x) y, mul_zero]
  set r₀ : ℝ := (G_star / a_scale) * v₀
  set r₁ : ℝ := (G_star / a_scale) * v₁
  have hunit : r₀ ^ 2 + r₁ ^ 2 = 1 := by
    have hsqrt_pos : 0 < Real.sqrt (v₀ ^ 2 + v₁ ^ 2) := by
      have : 0 < G_star * Real.sqrt (v₀ ^ 2 + v₁ ^ 2) := ha_pos
      nlinarith
    have hsq : Real.sqrt (v₀ ^ 2 + v₁ ^ 2) ^ 2 = v₀ ^ 2 + v₁ ^ 2 :=
      Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
    dsimp only [r₀, r₁, a_scale]
    field_simp [hGstar_pos.ne', hsqrt_pos.ne']
    rw [hsq]
  have hf1_0 : packetYDerivAtZero lam φ sg S b 1 0 = (r₀ : ℂ) := by
    rw [packetYDerivAtZero_shift_scale, add_zero, hv₀_eq]
    push_cast [r₀]
    rfl
  have hf1_0' : deriv (packetYDerivAtZero lam φ sg S b 1) 0 = (r₁ : ℂ) := by
    have hfun : packetYDerivAtZero lam φ sg S b 1 =
        fun z => ((G_star / a_scale : ℝ) : ℂ) *
          packetYDerivAtZero lam φ sg S a_orig 1 ((X_star : ℂ) + z) := by
      ext z
      exact packetYDerivAtZero_shift_scale lam φ sg X_star ((G_star / a_scale : ℝ) : ℂ) S a_orig 1 z
    have hhd : HasDerivAt (packetYDerivAtZero lam φ sg S b 1)
        (((G_star / a_scale : ℝ) : ℂ) *
          deriv (packetYDerivAtZero lam φ sg S a_orig 1) (X_star : ℂ)) 0 := by
      rw [hfun]
      have h1 : HasDerivAt (fun z : ℂ => (X_star : ℂ) + z) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).const_add (X_star : ℂ)
      have h2 := ((differentiable_packetYDerivAtZero lam φ sg S a_orig 1
        ((X_star : ℂ) + 0)).hasDerivAt).comp 0 h1
      simpa using h2.const_mul ((G_star / a_scale : ℝ) : ℂ)
    rw [hhd.deriv, hv₁_eq]
    push_cast [r₁]
    rfl
  have hL0_nonneg : 0 ≤ L_0 := by
    have h0 : 0 ≤ L_0 * 3 ^ 0 * Real.sqrt σ := (Real.sqrt_nonneg _).trans (hL0 0)
    rw [pow_zero, mul_one] at h0
    nlinarith
  have hLA_nonneg : 0 ≤ L_A := by
    have h0 : 0 ≤ L_A * 3 ^ 0 * Real.sqrt σ := (Real.sqrt_nonneg _).trans (hLA 0)
    rw [pow_zero, mul_one] at h0
    nlinarith
  have hcoef_le : ∀ L : ℝ, 0 ≤ L → ∀ r : ℕ,
      (4 * (S.card : ℝ) / (a_scale * Real.sqrt σ)) * (L * 3 ^ r * Real.sqrt σ) ≤
        (4 * Real.sqrt 2 * (S.card : ℝ) * T ^ (1 / 4 : ℝ) * L) * 3 ^ r := by
    intro L hL r
    have hrew : (4 * (S.card : ℝ) / (a_scale * Real.sqrt σ)) * (L * 3 ^ r * Real.sqrt σ) =
        a_scale⁻¹ * (4 * (S.card : ℝ) * L * 3 ^ r) := by
      have h1 : (4 * (S.card : ℝ) / (a_scale * Real.sqrt σ)) * (L * 3 ^ r * Real.sqrt σ) =
          ((4 * (S.card : ℝ) * L * 3 ^ r) * Real.sqrt σ) / (a_scale * Real.sqrt σ) := by ring
      rw [h1, mul_div_mul_right _ _ hsqrtσ_pos.ne', div_eq_inv_mul]
    rw [hrew]
    have hfac_nonneg : 0 ≤ 4 * (S.card : ℝ) * L * 3 ^ r :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hL)
        (pow_nonneg (by norm_num) _)
    calc a_scale⁻¹ * (4 * (S.card : ℝ) * L * 3 ^ r)
        ≤ (Real.sqrt 2 * T ^ (1 / 4 : ℝ)) * (4 * (S.card : ℝ) * L * 3 ^ r) :=
          mul_le_mul_of_nonneg_right ha_inv_le hfac_nonneg
      _ = (4 * Real.sqrt 2 * (S.card : ℝ) * T ^ (1 / 4 : ℝ) * L) * 3 ^ r := by ring
  have hpre_nonneg : 0 ≤ 4 * (S.card : ℝ) / (a_scale * Real.sqrt σ) :=
    div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
      (mul_nonneg ha_pos.le hsqrtσ_pos.le)
  obtain ⟨θ, happrox⟩ := product_approx_of_helmholtz_bounds
    (lam := lam) (φ := φ) (sg := sg) (T := T)
    (E_0 := 4 * Real.sqrt 2 * (S.card : ℝ) * T ^ (1 / 4 : ℝ) * L_0)
    (E_A := 4 * Real.sqrt 2 * (S.card : ℝ) * T ^ (1 / 4 : ℝ) * L_A)
    (b_exp := 1 + (S.card : ℝ) / σ)
    (r₀ := r₀) (r₁ := r₁)
    hlam hsg hT.le (le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) hσ.le))
    hS hunit hf1_0 hf1_0'
    (fun z hz r => by
      rw [← helmholtz_cauchy_even hlam hsg hS b r]
      have hsh := packetYDerivAtZero_shifted_norm_le lam φ sg hlam hsg hσ ha_pos hX_abs
        hgauss_half hS a_orig (2 * r) hz
      calc ‖packetYDerivAtZero lam φ sg S b (2 * r) z‖
          ≤ (4 * (S.card : ℝ) / (a_scale * Real.sqrt σ)) *
              P256.Bernstein.l2 (fun x => packetYDerivAtZero lam φ sg S a_orig (2 * r) (x : ℂ) *
                P256.Bernstein.gaussian σ x) *
              Real.exp ((1 + (S.card : ℝ) / σ) * |z.im|) := hsh
        _ ≤ (4 * (S.card : ℝ) / (a_scale * Real.sqrt σ)) * (L_0 * 3 ^ r * Real.sqrt σ) *
              Real.exp ((1 + (S.card : ℝ) / σ) * |z.im|) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hL0 r) hpre_nonneg) (Real.exp_nonneg _)
        _ ≤ (4 * Real.sqrt 2 * (S.card : ℝ) * T ^ (1 / 4 : ℝ) * L_0) * 3 ^ r *
              Real.exp ((1 + (S.card : ℝ) / σ) * |z.im|) :=
            mul_le_mul_of_nonneg_right (hcoef_le L_0 hL0_nonneg r) (Real.exp_nonneg _))
    (fun z hz r => by
      rw [← helmholtz_cauchy_odd hlam hsg hS b (r + 1)]
      have hidx : 2 * (r + 1) + 1 = 2 * r + 3 := by omega
      rw [hidx]
      have hsh := packetYDerivAtZero_shifted_norm_le lam φ sg hlam hsg hσ ha_pos hX_abs
        hgauss_half hS a_orig (2 * r + 3) hz
      calc ‖packetYDerivAtZero lam φ sg S b (2 * r + 3) z‖
          ≤ (4 * (S.card : ℝ) / (a_scale * Real.sqrt σ)) *
              P256.Bernstein.l2 (fun x => packetYDerivAtZero lam φ sg S a_orig (2 * r + 3) (x : ℂ) *
                P256.Bernstein.gaussian σ x) *
              Real.exp ((1 + (S.card : ℝ) / σ) * |z.im|) := hsh
        _ ≤ (4 * (S.card : ℝ) / (a_scale * Real.sqrt σ)) * (L_A * 3 ^ r * Real.sqrt σ) *
              Real.exp ((1 + (S.card : ℝ) / σ) * |z.im|) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hLA r) hpre_nonneg) (Real.exp_nonneg _)
        _ ≤ (4 * Real.sqrt 2 * (S.card : ℝ) * T ^ (1 / 4 : ℝ) * L_A) * 3 ^ r *
              Real.exp ((1 + (S.card : ℝ) / σ) * |z.im|) :=
            mul_le_mul_of_nonneg_right (hcoef_le L_A hLA_nonneg r) (Real.exp_nonneg _))
  refine ⟨X_star, hX_mem, a_scale, ha_pos, θ, ha_ge, hb_real, hshift_eq, fun z hz y hy => ?_⟩
  have h := happrox z hz y hy
  convert h using 1
  ring_nf

/-! ### Part 5: End-to-end interface with `CrossingDiscs` and `SpectralCut` -/

/-- Joint complex differentiability of `Function.uncurry (packet lam φ sg S b)` on `ℂ × ℂ`,
supplying the regularity hypothesis of `CrossingDiscs.crossing_discs_continuation_of_uncurry`. -/
lemma differentiable_uncurry_packet (lam φ sg : ℝ) (S : Finset (ℤ × ℤ)) (b : ℤ × ℤ → ℂ) :
    Differentiable ℂ (Function.uncurry (packet lam φ sg S b)) := by
  have heq : Function.uncurry (packet lam φ sg S b) =
      fun w : ℂ × ℂ => ∑ p ∈ S,
        b p * cexp (I * ((omX lam φ p : ℂ) * w.1 + (omY lam φ sg p : ℂ) * w.2)) := by
    ext ⟨z, y⟩; rfl
  rw [heq]
  intro w
  refine DifferentiableAt.fun_sum fun p _ => ?_
  have hlin : DifferentiableAt ℂ
      (fun u : ℂ × ℂ => I * ((omX lam φ p : ℂ) * u.1 + (omY lam φ sg p : ℂ) * u.2)) w :=
    (((differentiableAt_fst.const_mul _).add (differentiableAt_snd.const_mul _)).const_mul _)
  exact (hlin.cexp).const_mul _

/-- Direct projection of the closed-bidisc product bound `(J)` (`‖z‖ ≤ 10 * T, ‖y‖ ≤ 2`) to the
three input forms needed by `CrossingDiscs.crossing_discs_continuation_of_uncurry`,
`SpectralCut.spectralCut_of_product_approx`, and `SpectralCut.spectralCut_eventually`. -/
theorem product_approx_to_downstream_inputs
    {lam φ sg θ T ρ : ℝ} (hT : 1 ≤ T) {S : Finset (ℤ × ℤ)} {b : ℤ × ℤ → ℂ}
    (hJ : ∀ z : ℂ, ‖z‖ ≤ 10 * T → ∀ y : ℂ, ‖y‖ ≤ 2 →
      ‖packet lam φ sg S b z y - y * Complex.cos (z - (θ : ℂ))‖ ≤ ρ * Real.exp |z.im|) :
    (∀ z ∈ ball (0 : ℂ) (10 * T), ∀ y ∈ ball (0 : ℂ) 2,
      ‖packet lam φ sg S b z y - y * Complex.cos (z - (θ : ℂ))‖ ≤ ρ * Real.exp |z.im|) ∧
    (∀ z y : ℂ, ‖z‖ ≤ 1 → ‖y‖ ≤ 1 →
      ‖packet lam φ sg S b z y - y * Complex.cos (z - (θ : ℂ))‖ ≤ ρ * Real.exp |z.im|) ∧
    (∀ x ∈ Icc (-T) T, ∀ y : ℂ, ‖y‖ ≤ 2 →
      ‖packet lam φ sg S b (x : ℂ) y - y * Complex.cos ((x : ℂ) - (θ : ℂ))‖ ≤ ρ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro z hz y hy
    rw [mem_ball, dist_zero_right] at hz hy
    exact hJ z hz.le y hy.le
  · intro z y hz hy
    exact hJ z (by linarith) y (by linarith)
  · intro x hx y hy
    have hx_norm : ‖(x : ℂ)‖ ≤ 10 * T := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h := hJ (x : ℂ) hx_norm y hy
    simpa only [Complex.ofReal_im, abs_zero, Real.exp_zero, mul_one] using h

/-- Direct wrapper feeding any closed-bidisc product bound `(J)` (`‖z‖ ≤ 10 * T, ‖y‖ ≤ 2`) into
`CrossingDiscs.crossing_discs_continuation_of_uncurry`. -/
theorem crossing_discs_of_product_approx
    {lam φ sg θ T ρ : ℝ} (hT : 1 ≤ T) (hρ : ρ ≤ 1 / 100000)
    {S : Finset (ℤ × ℤ)} {b : ℤ × ℤ → ℂ}
    (hΦ_real : ∀ x y : ℝ, |x| < 10 * T → |y| < 2 →
      (packet lam φ sg S b (x : ℂ) (y : ℂ)).im = 0)
    (hJ : ∀ z : ℂ, ‖z‖ ≤ 10 * T → ∀ y : ℂ, ‖y‖ ≤ 2 →
      ‖packet lam φ sg S b z y - y * Complex.cos (z - (θ : ℂ))‖ ≤ ρ * Real.exp |z.im|)
    {h₀ : ℝ → ℝ}
    (hh₀_diff : DifferentiableOn ℝ h₀ (Icc (-10 * T) (10 * T)))
    (hh₀_bound : ∀ x ∈ Icc (-10 * T) (10 * T), |h₀ x| ≤ 1 / 100)
    (hh₀_deriv : ∀ x ∈ Icc (-10 * T) (10 * T), |deriv h₀ x| ≤ 1 / 4)
    (hh₀_zero : ∀ x ∈ Icc (-10 * T) (10 * T), packet lam φ sg S b (x : ℂ) (h₀ x : ℂ) = 0) :
    ∃ H : ℂ → ℂ,
      DifferentiableOn ℂ H (ball (0 : ℂ) (4 * T)) ∧
      (∀ z ∈ ball (0 : ℂ) (4 * T), ‖H z‖ ≤ 1) ∧
      (∀ z ∈ ball (0 : ℂ) (4 * T), packet lam φ sg S b z (H z) = 0) ∧
      (∀ x : ℝ, |x| < 4 * T → H (x : ℂ) = (h₀ x : ℂ)) := by
  have hρ₀ : 0 ≤ ρ := by
    have h0 := hJ 0 (by simp; linarith) 0 (by simp)
    simpa only [Complex.zero_im, abs_zero, Real.exp_zero, mul_one] using
      (norm_nonneg _).trans h0
  exact CrossingDiscs.crossing_discs_continuation_of_uncurry hT hρ₀ hρ
    (differentiable_uncurry_packet lam φ sg S b).differentiableOn
    hΦ_real (product_approx_to_downstream_inputs hT hJ).1
    hh₀_diff hh₀_bound hh₀_deriv hh₀_zero

end P256.ClaimI.ProductComparison
