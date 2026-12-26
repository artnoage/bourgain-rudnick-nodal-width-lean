module

public import Mathlib

@[expose] public section

/-!
# The circular submean step of Claim I §5 (sorry-free)

For `|z₀| ≤ 2` take the circular submean of `log|V|` at radius `R_*`, so the entire
closed disc lies inside `|z| < 4T`. The average of `|Im(z₀ + R_* e^{it})|` is at least
`2R_*/π − 2`. Thus `log|V(z₀)| ≤ D_λ + 1 − d(2R_*/π − 2)`.

* `log_norm_le_circleAverage`: the submean inequality `log‖g c‖ ≤ ⨍ log‖g‖` on a circle,
  derived from Mathlib's Jensen formula (Mathlib has no subharmonic functions).
* `circleAverage_abs_im_ge`: the average of `|Im|` over the circle of radius `R` about `z₀`
  is at least `2R/π − |Im z₀|`.
* `submean_decay`: (9) ⇒ (10) in the form used by Claim I.
-/

noncomputable section

open Real Complex Metric MeasureTheory intervalIntegral

namespace P256.Submean

/-- **Submean inequality** for `log‖g‖`, `g` analytic on a closed disc, from Jensen's formula. -/
theorem log_norm_le_circleAverage {g : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hg : AnalyticOnNhd ℂ g (closedBall c R)) (hc : g c ≠ 0) :
    Real.log ‖g c‖ ≤ circleAverage (fun z => Real.log ‖g z‖) c R := by
  have hR' : |R| = R := abs_of_pos hR
  have hgm : MeromorphicOn g (closedBall c |R|) := by rw [hR']; exact hg.meromorphicOn
  have hga : AnalyticOnNhd ℂ g (closedBall c |R|) := by rw [hR']; exact hg
  rw [MeromorphicOn.circleAverage_log_norm hR.ne' hgm]
  have hcmem : c ∈ closedBall c |R| := mem_closedBall_self (abs_nonneg R)
  have hDc : MeromorphicOn.divisor g (closedBall c |R|) c = 0 := by
    rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hga hcmem, ((hga c hcmem).analyticOrderAt_eq_zero).mpr hc]
    rfl
  rw [hDc, (hga c hcmem).meromorphicTrailingCoeffAt_of_ne_zero hc]
  have hsum : 0 ≤ ∑ᶠ u, (MeromorphicOn.divisor g (closedBall c |R|) u : ℝ) *
      Real.log (R * ‖c - u‖⁻¹) := by
    apply finsum_nonneg
    intro u
    by_cases hu : MeromorphicOn.divisor g (closedBall c |R|) u = 0
    · simp [hu]
    · have humem : u ∈ closedBall c |R| :=
        (MeromorphicOn.divisor g (closedBall c |R|)).supportWithinDomain hu
      have hD : (0 : ℝ) ≤ MeromorphicOn.divisor g (closedBall c |R|) u := by
        exact_mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg hga u
      apply mul_nonneg hD
      rcases eq_or_ne u c with h | h
      · simp [h]
      · have hpos : 0 < ‖c - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h.symm)
        have hle : ‖c - u‖ ≤ R := by
          rw [mem_closedBall, dist_eq_norm, hR', ← norm_neg, neg_sub] at humem; exact humem
        apply Real.log_nonneg
        rw [← div_eq_mul_inv, le_div_iff₀ hpos, one_mul]
        exact hle
  simp only [Int.cast_zero, zero_mul, add_zero]
  linarith

/-- `∫₀^{2π} |sin| = 4`, as an inequality. -/
lemma integral_abs_sin : (4 : ℝ) ≤ ∫ θ in (0:ℝ)..2 * π, |Real.sin θ| := by
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun θ => |Real.sin θ|) volume a b :=
    fun a b => (continuous_abs.comp Real.continuous_sin).intervalIntegrable a b
  rw [← integral_add_adjacent_intervals (hint 0 π) (hint π (2 * π))]
  have h1 : ∫ θ in (0:ℝ)..π, |Real.sin θ| = ∫ θ in (0:ℝ)..π, Real.sin θ := by
    apply integral_congr
    intro θ hθ
    rw [Set.uIcc_of_le pi_pos.le] at hθ
    exact abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)
  have h2 : ∫ θ in π..2 * π, |Real.sin θ| = ∫ θ in π..2 * π, -Real.sin θ := by
    apply integral_congr
    intro θ hθ
    rw [Set.uIcc_of_le (by linarith [pi_pos])] at hθ
    apply abs_of_nonpos
    have := sin_nonneg_of_nonneg_of_le_pi (x := θ - π) (by linarith [hθ.1]) (by linarith [hθ.2])
    rw [Real.sin_sub_pi] at this
    linarith
  rw [h1, h2, integral_sin, intervalIntegral.integral_neg, integral_sin]
  simp only [Real.cos_zero, Real.cos_pi, Real.cos_two_pi]
  norm_num

/-- The average of `|Im|` over the circle of radius `R ≥ 0` about `z₀` is at least
`2R/π − |Im z₀|`. -/
theorem circleAverage_abs_im_ge (z₀ : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    2 * R / π - |z₀.im| ≤ circleAverage (fun z => |z.im|) z₀ R := by
  rw [circleAverage_def, smul_eq_mul]
  have hpi := pi_pos
  have hcont : Continuous fun θ : ℝ => |(circleMap z₀ R θ).im| :=
    continuous_abs.comp (continuous_im.comp (continuous_circleMap z₀ R))
  have him : ∀ θ, (circleMap z₀ R θ).im = z₀.im + R * Real.sin θ := by
    intro θ; simp [circleMap, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hlow : ∀ θ, R * |Real.sin θ| - |z₀.im| ≤ |(circleMap z₀ R θ).im| := by
    intro θ
    rw [him]
    have := abs_sub_abs_le_abs_sub (R * Real.sin θ) (-z₀.im)
    rw [abs_mul, abs_of_nonneg hR, abs_neg, sub_neg_eq_add, add_comm] at this
    exact this
  have hmono : ∫ θ in (0:ℝ)..2 * π, (R * |Real.sin θ| - |z₀.im|) ≤
      ∫ θ in (0:ℝ)..2 * π, |(circleMap z₀ R θ).im| :=
    integral_mono_on (by positivity)
      (by apply Continuous.intervalIntegrable; fun_prop)
      (hcont.intervalIntegrable _ _) (fun θ _ => hlow θ)
  rw [intervalIntegral.integral_sub
      (by apply Continuous.intervalIntegrable; fun_prop) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
    sub_zero] at hmono
  have h4 := integral_abs_sin
  have hge : R * 4 - 2 * π * |z₀.im| ≤ ∫ θ in (0:ℝ)..2 * π, |(circleMap z₀ R θ).im| := by
    nlinarith
  have hinv : 0 < (2 * π)⁻¹ := by positivity
  calc 2 * R / π - |z₀.im| = (2 * π)⁻¹ * (R * 4 - 2 * π * |z₀.im|) := by
        field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hge hinv.le

/-- **(9) ⇒ (10).** If `V` is analytic on the closed disc of radius `R` about `z₀`,
`V z₀ ≠ 0`, and `log‖V z‖ ≤ A − d|Im z|` on the circle (`d ≥ 0`), then
`log‖V z₀‖ ≤ A − d(2R/π − |Im z₀|)`. -/
theorem submean_decay {V : ℂ → ℂ} {z₀ : ℂ} {R A d : ℝ} (hR : 0 < R) (hd : 0 ≤ d)
    (hV : AnalyticOnNhd ℂ V (closedBall z₀ R)) (hV0 : V z₀ ≠ 0)
    (hbound : ∀ z ∈ sphere z₀ R, Real.log ‖V z‖ ≤ A - d * |z.im|) :
    Real.log ‖V z₀‖ ≤ A - d * (2 * R / π - |z₀.im|) := by
  have hR' : |R| = R := abs_of_pos hR
  have h1 := log_norm_le_circleAverage hR hV hV0
  have hint1 : CircleIntegrable (fun z => Real.log ‖V z‖) z₀ R := by
    apply MeromorphicOn.circleIntegrable_log_norm
    rw [hR']
    exact (hV.mono sphere_subset_closedBall).meromorphicOn
  have hcont : Continuous fun z : ℂ => A - d * |z.im| :=
    continuous_const.sub (continuous_const.mul (continuous_abs.comp continuous_im))
  have hint2 : CircleIntegrable (fun z : ℂ => A - d * |z.im|) z₀ R :=
    hcont.continuousOn.circleIntegrable'
  have h2 := circleAverage_mono hint1 hint2 (fun z hz => hbound z (by rw [hR'] at hz; exact hz))
  have hint3 : CircleIntegrable (fun z : ℂ => d * |z.im|) z₀ R :=
    (continuous_const.mul (continuous_abs.comp continuous_im)).continuousOn.circleIntegrable'
  have h3 : circleAverage (fun z : ℂ => A - d * |z.im|) z₀ R =
      A - d * circleAverage (fun z : ℂ => |z.im|) z₀ R := by
    rw [circleAverage_fun_sub (circleIntegrable_const A z₀ R) hint3, circleAverage_const]
    congr 1
    exact circleAverage_fun_smul (a := d) (f := fun z : ℂ => |z.im|)
  have h4 := circleAverage_abs_im_ge z₀ hR.le
  have h5 : d * (2 * R / π - |z₀.im|) ≤ d * circleAverage (fun z : ℂ => |z.im|) z₀ R :=
    mul_le_mul_of_nonneg_left h4 hd
  linarith

end P256.Submean

namespace P256.Submean

/-- **The spectral cut of §5.** Among `m` reals, some point `q` of `[u, u + a]` is at
distance `≥ a/(2(m+1))` from all of them ("choose the midpoint q of the largest gap"). -/
theorem exists_gap (S : Finset ℝ) {u a : ℝ} (ha : 0 < a) :
    ∃ q ∈ Set.Icc u (u + a), ∀ s ∈ S, a / (2 * (S.card + 1)) ≤ |s - q| := by
  set m := S.card
  set δ := a / (2 * (m + 1)) with hδ
  have hm : (0 : ℝ) < m + 1 := by positivity
  have hδpos : 0 < δ := by positivity
  let q : ℕ → ℝ := fun k => u + (2 * k + 1) * δ
  -- blocked indices
  let blocked : Finset ℕ := S.biUnion fun s => (Finset.range (m + 1)).filter fun k => |s - q k| < δ
  have hcard1 : ∀ s ∈ S, ((Finset.range (m + 1)).filter fun k => |s - q k| < δ).card ≤ 1 := by
    intro s _
    rw [Finset.card_le_one]
    intro k hk l hl
    simp only [Finset.mem_filter] at hk hl
    by_contra hne
    have hkl : |q k - q l| < 2 * δ := by
      calc |q k - q l| = |(s - q l) - (s - q k)| := by ring_nf
        _ ≤ |s - q l| + |s - q k| := abs_sub _ _
        _ < δ + δ := add_lt_add hl.2 hk.2
        _ = 2 * δ := by ring
    have hdiff : q k - q l = 2 * ((k : ℝ) - l) * δ := by simp only [q]; ring
    rw [hdiff, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos hδpos] at hkl
    have h1 : (1 : ℝ) ≤ |(k : ℝ) - l| := by
      have : (k : ℤ) ≠ l := by exact_mod_cast hne
      have h' : (1 : ℤ) ≤ |(k : ℤ) - l| := Int.one_le_abs (sub_ne_zero.mpr this)
      exact_mod_cast h'
    nlinarith
  have hblocked : blocked.card ≤ m := by
    calc blocked.card ≤ ∑ s ∈ S, ((Finset.range (m + 1)).filter fun k => |s - q k| < δ).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ s ∈ S, 1 := Finset.sum_le_sum hcard1
      _ = m := by simp [m]
  obtain ⟨k, hk, hkb⟩ : ∃ k ∈ Finset.range (m + 1), k ∉ blocked := by
    by_contra h
    push Not at h
    have : Finset.range (m + 1) ⊆ blocked := h
    have := Finset.card_le_card this
    simp at this
    omega
  refine ⟨q k, ⟨?_, ?_⟩, ?_⟩
  · simp only [q]; nlinarith [hδpos]
  · have hk' : (k : ℝ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have : (2 * (k : ℝ) + 1) * δ ≤ a := by
      rw [hδ, ← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith
    simp only [q]; linarith
  · intro s hs
    by_contra hlt
    push Not at hlt
    apply hkb
    exact Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_filter.mpr ⟨hk, hlt⟩⟩

end P256.Submean
