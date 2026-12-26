module

public import Mathlib

@[expose] public section

noncomputable section

open Real Complex Metric Set Filter MeasureTheory Topology Function
open scoped Interval

namespace P256.ClaimI.Rouche

/-!
## 1. Disc geometry and zero factorization
-/

/-- If a closed ball lies inside an open set `U`, then a strictly larger open ball lies inside `U`. -/
lemma exists_ball_subset_of_closedBall_subset_open {U : Set ℂ} {c : ℂ} {R : ℝ}
    (hU : IsOpen U) (hsub : closedBall c R ⊆ U) :
    ∃ R' : ℝ, R < R' ∧ ball c R' ⊆ U := by
  let K : Set ℂ := closedBall c (R + 1) ∩ Uᶜ
  have hK_compact : IsCompact K := (isCompact_closedBall c (R + 1)).inter_right hU.isClosed_compl
  by_cases hK : K.Nonempty
  · obtain ⟨w₀, hw₀K, hmin⟩ :=
      hK_compact.exists_isMinOn hK (continuous_id.dist continuous_const).continuousOn
    have hRlt : R < dist w₀ c := by
      by_contra hle
      push Not at hle
      exact hw₀K.2 (hsub (mem_closedBall.mpr hle))
    refine ⟨dist w₀ c, hRlt, fun w hw => ?_⟩
    by_contra hwU
    have hwK : w ∈ K := by
      refine ⟨mem_closedBall.mpr ?_, hwU⟩
      exact (mem_ball.mp hw).le.trans (mem_closedBall.mp hw₀K.1)
    exact (mem_ball.mp hw).not_ge (hmin hwK)
  · rw [Set.not_nonempty_iff_eq_empty] at hK
    refine ⟨R + 1, by linarith, fun w hw => ?_⟩
    by_contra hwU
    have : w ∈ K := ⟨ball_subset_closedBall hw, hwU⟩
    rw [hK] at this
    exact this

/-- Under the boundary nonvanishing assumption, there is a strictly larger open ball inside `U`
containing no zeros of `f` outside `ball c R`. -/
lemma exists_ball_no_extra_zeros {f : ℂ → ℂ} {U : Set ℂ} {c : ℂ} {R : ℝ}
    (hU : IsOpen U) (hsub : closedBall c R ⊆ U)
    (hf : DifferentiableOn ℂ f U) (hsph : ∀ w ∈ sphere c R, f w ≠ 0) :
    ∃ R' : ℝ, R < R' ∧ ball c R' ⊆ U ∧ ∀ w ∈ ball c R', f w = 0 → w ∈ ball c R := by
  let V₀ : Set ℂ := ball c R ∪ (U ∩ f ⁻¹' {0}ᶜ)
  have hV₀_open : IsOpen V₀ :=
    isOpen_ball.union (hf.continuousOn.isOpen_inter_preimage hU isOpen_ne)
  have hV₀_sub : V₀ ⊆ U := by
    rintro w (hw | ⟨hwU, _⟩)
    · exact hsub (ball_subset_closedBall hw)
    · exact hwU
  have hcb_sub : closedBall c R ⊆ V₀ := by
    intro w hw
    rcases lt_or_eq_of_le (mem_closedBall.mp hw) with hlt | heq
    · exact Or.inl (mem_ball.mpr hlt)
    · exact Or.inr ⟨hsub hw, hsph w (mem_sphere.mpr heq)⟩
  obtain ⟨R', hR', hball⟩ := exists_ball_subset_of_closedBall_subset_open hV₀_open hcb_sub
  refine ⟨R', hR', hball.trans hV₀_sub, fun w hw hfw => ?_⟩
  rcases hball hw with hwB | ⟨_, hne⟩
  · exact hwB
  · exact (hne hfw).elim

/-- A canonical point on `sphere c R` when `0 < R`. -/
private lemma add_ofReal_mem_sphere {c : ℂ} {R : ℝ} (hR : 0 < R) :
    c + (R : ℂ) ∈ sphere c R := by
  simp [abs_of_pos hR]

/-- If `f` is holomorphic on an open set `U ⊇ closedBall c R` (`R > 0`) and nonzero on
`sphere c R`, then `f` has finite analytic order at every point of `closedBall c R`. -/
lemma analyticOrderAt_ne_top_of_sphere_ne_zero {f : ℂ → ℂ} {U : Set ℂ} {c : ℂ} {R : ℝ}
    (hU : IsOpen U) (hsub : closedBall c R ⊆ U) (hR : 0 < R)
    (hf : DifferentiableOn ℂ f U) (hsph : ∀ w ∈ sphere c R, f w ≠ 0) :
    ∀ w ∈ closedBall c R, analyticOrderAt f w ≠ ⊤ := by
  have hfan : AnalyticOnNhd ℂ f (closedBall c R) := (hf.analyticOnNhd hU).mono hsub
  have hp_sph : c + (R : ℂ) ∈ sphere c R := add_ofReal_mem_sphere hR
  have hp_cb : c + (R : ℂ) ∈ closedBall c R := sphere_subset_closedBall hp_sph
  have hp_ord : analyticOrderAt f (c + (R : ℂ)) ≠ ⊤ := by
    rw [(hfan _ hp_cb).analyticOrderAt_eq_zero.mpr (hsph _ hp_sph)]
    exact ENat.zero_ne_top
  intro w hw
  exact hfan.analyticOrderAt_ne_top_of_isPreconnected (convex_closedBall c R).isPreconnected
    hp_cb hw hp_ord

/-- Helper: on a point where `f` is analytic with finite order, `MeromorphicOn.divisor` equals
`(analyticOrderNatAt f z : ℤ)`. -/
private lemma divisor_eq_analyticOrderNatAt {f : ℂ → ℂ} {V : Set ℂ} {z : ℂ}
    (hf : AnalyticOnNhd ℂ f V) (hz : z ∈ V) (hne : analyticOrderAt f z ≠ ⊤) :
    MeromorphicOn.divisor f V z = (analyticOrderNatAt f z : ℤ) := by
  rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hf hz]
  rw [← Nat.cast_analyticOrderNatAt hne]
  rfl

/-- If `f` is holomorphic on an open set `U ⊇ closedBall c R` (`R > 0`) and nonzero on
`sphere c R`, then the zero set `{w ∈ ball c R | f w = 0}` is finite. -/
theorem zeroSet_finite {f : ℂ → ℂ} {U : Set ℂ} {c : ℂ} {R : ℝ}
    (hU : IsOpen U) (hsub : closedBall c R ⊆ U) (hR : 0 < R)
    (hf : DifferentiableOn ℂ f U) (hsph : ∀ w ∈ sphere c R, f w ≠ 0) :
    ({w ∈ ball c R | f w = 0}).Finite := by
  have hfan : AnalyticOnNhd ℂ f (closedBall c R) := (hf.analyticOnNhd hU).mono hsub
  have hfin := hfan.meromorphicOn.divisor_ball_support_finite
  refine hfin.subset ?_
  intro z ⟨hzB, hfz⟩
  rw [Function.mem_support]
  have hne : analyticOrderAt f z ≠ ⊤ :=
    analyticOrderAt_ne_top_of_sphere_ne_zero hU hsub hR hf hsph z (ball_subset_closedBall hzB)
  rw [divisor_eq_analyticOrderNatAt (hfan.mono ball_subset_closedBall) hzB hne]
  have hord_ne : analyticOrderAt f z ≠ 0 :=
    (hfan z (ball_subset_closedBall hzB)).analyticOrderAt_ne_zero.mpr hfz
  have hnat_ne : analyticOrderNatAt f z ≠ 0 := by
    intro h0
    apply hord_ne
    rw [← Nat.cast_analyticOrderNatAt hne, h0, Nat.cast_zero]
  exact_mod_cast hnat_ne

/-- **Zero factorization on a closed disc**: if `f` is holomorphic on an open set
`U ⊇ closedBall c R` (`R > 0`) and nonzero on `sphere c R`, then on an open neighborhood `U'`
of `closedBall c R` contained in `U`, `f` factors as the polynomial product over its zeros in
`ball c R` (with multiplicities `analyticOrderNatAt f z`) times a nowhere-vanishing holomorphic
function `h` on `U'`. -/
theorem zero_factorization_ball {f : ℂ → ℂ} {U : Set ℂ} {c : ℂ} {R : ℝ}
    (hU : IsOpen U) (hsub : closedBall c R ⊆ U) (hR : 0 < R)
    (hf : DifferentiableOn ℂ f U) (hsph : ∀ w ∈ sphere c R, f w ≠ 0) :
    ∃ U' : Set ℂ, IsOpen U' ∧ closedBall c R ⊆ U' ∧ U' ⊆ U ∧
      ∃ h : ℂ → ℂ, DifferentiableOn ℂ h U' ∧ (∀ w ∈ U', h w ≠ 0) ∧
        (∀ w ∈ U', f w = (∏ z ∈ (zeroSet_finite hU hsub hR hf hsph).toFinset,
          (w - z) ^ analyticOrderNatAt f z) * h w) := by
  classical
  obtain ⟨R', hR', hball_sub, hno_extra⟩ := exists_ball_no_extra_zeros hU hsub hf hsph
  let U' : Set ℂ := ball c R'
  have hU'_open : IsOpen U' := isOpen_ball
  have hcb_U' : closedBall c R ⊆ U' := closedBall_subset_ball hR'
  have hfanU' : AnalyticOnNhd ℂ f U' := (hf.analyticOnNhd hU).mono hball_sub
  have hp_sph : c + (R : ℂ) ∈ sphere c R := add_ofReal_mem_sphere hR
  have hp_U' : c + (R : ℂ) ∈ U' := hcb_U' (sphere_subset_closedBall hp_sph)
  have hp_ord : analyticOrderAt f (c + (R : ℂ)) ≠ ⊤ := by
    rw [(hfanU' _ hp_U').analyticOrderAt_eq_zero.mpr (hsph _ hp_sph)]
    exact ENat.zero_ne_top
  have hord_ne_top : ∀ w ∈ U', analyticOrderAt f w ≠ ⊤ := fun w hw =>
    hfanU'.analyticOrderAt_ne_top_of_isPreconnected (convex_ball c R').isPreconnected
      hp_U' hw hp_ord
  have hZ := zeroSet_finite hU hsub hR hf hsph
  -- Identify the support of `divisor f U'` with `Z := {w ∈ ball c R | f w = 0}`
  have hsupp_eq : (MeromorphicOn.divisor f U').support = {w ∈ ball c R | f w = 0} := by
    ext z
    simp only [Function.mem_support, Set.mem_ofPred_eq]
    constructor
    · intro hdz
      have hzU' : z ∈ U' := (MeromorphicOn.divisor f U').supportWithinDomain hdz
      rw [divisor_eq_analyticOrderNatAt hfanU' hzU' (hord_ne_top z hzU')] at hdz
      have hnat_ne : analyticOrderNatAt f z ≠ 0 := by exact_mod_cast hdz
      have hfz : f z = 0 := apply_eq_zero_of_analyticOrderNatAt_ne_zero hnat_ne
      exact ⟨hno_extra z hzU' hfz, hfz⟩
    · rintro ⟨hzB, hfz⟩
      have hzU' : z ∈ U' := hcb_U' (ball_subset_closedBall hzB)
      rw [divisor_eq_analyticOrderNatAt hfanU' hzU' (hord_ne_top z hzU')]
      have hord_ne : analyticOrderAt f z ≠ 0 := (hfanU' z hzU').analyticOrderAt_ne_zero.mpr hfz
      have hnat_ne : analyticOrderNatAt f z ≠ 0 := by
        intro h0
        apply hord_ne
        rw [← Nat.cast_analyticOrderNatAt (hord_ne_top z hzU'), h0, Nat.cast_zero]
      exact_mod_cast hnat_ne
  have hD_fin : (MeromorphicOn.divisor f U').support.Finite := by
    rw [hsupp_eq]; exact hZ
  have hmord_ne_top : ∀ u : U', meromorphicOrderAt f u ≠ ⊤ := by
    intro ⟨u, hu⟩
    rw [(hfanU' u hu).meromorphicOrderAt_eq]
    simp [hord_ne_top u hu]
  obtain ⟨h, hh_an, hh_ne, hfac_codisc⟩ :=
    hfanU'.meromorphicOn.extract_zeros_poles hmord_ne_top hD_fin
  -- Show the factorized rational function equals the finite polynomial product everywhere
  have hP_eq : ∀ w : ℂ,
      (∏ᶠ u : ℂ, (· - u) ^ MeromorphicOn.divisor f U' u) w =
        ∏ z ∈ hZ.toFinset, (w - z) ^ analyticOrderNatAt f z := by
    intro w
    have hms : (fun u : ℂ => (· - u) ^ MeromorphicOn.divisor f U' u).mulSupport ⊆
        hZ.toFinset := by
      rw [Function.FactorizedRational.mulSupport]
      change (MeromorphicOn.divisor f U').support ⊆ ↑hZ.toFinset
      rw [hsupp_eq]
      intro u hu
      exact hZ.mem_toFinset.mpr hu
    rw [finprod_eq_prod_of_mulSupport_subset _ hms, Finset.prod_apply]
    refine Finset.prod_congr rfl fun z hz => ?_
    have hzB : z ∈ ball c R := (hZ.mem_toFinset.mp hz).1
    have hzU' : z ∈ U' := hcb_U' (ball_subset_closedBall hzB)
    simp only [Pi.pow_apply]
    rw [divisor_eq_analyticOrderNatAt hfanU' hzU' (hord_ne_top z hzU'), zpow_natCast]
  refine ⟨U', hU'_open, hcb_U', hball_sub, h, hh_an.differentiableOn, fun w hw => hh_ne ⟨w, hw⟩, ?_⟩
  -- Upgrade equality on `codiscreteWithin U'` to equality everywhere on `U'` by continuity
  let P : ℂ → ℂ := fun w => ∏ z ∈ hZ.toFinset, (w - z) ^ analyticOrderNatAt f z
  have hP_cont : Continuous P := by
    refine continuous_finsetProd _ fun z _ => ?_
    fun_prop
  intro w hw
  have hev_nhdsNE : f =ᶠ[𝓝[≠] w] fun x => P x * h x := by
    have hcod := mem_codiscreteWithin.mp hfac_codisc w hw
    rw [Filter.disjoint_principal_right] at hcod
    have hU'nhds : U' ∈ 𝓝[≠] w := nhdsWithin_le_nhds (hU'_open.mem_nhds hw)
    filter_upwards [hcod, hU'nhds] with x hx hxU'
    have hxeq : f x = ((∏ᶠ u : ℂ, (· - u) ^ MeromorphicOn.divisor f U' u) • h) x := by
      by_contra hne
      exact hx ⟨hxU', hne⟩
    rw [hxeq, Pi.smul_apply', smul_eq_mul, hP_eq x]
  have hf_cont : ContinuousAt f w := (hfanU' w hw).continuousAt
  have hPh_cont : ContinuousAt (fun x => P x * h x) w :=
    hP_cont.continuousAt.mul (hh_an w hw).continuousAt
  exact tendsto_nhds_unique_of_eventuallyEq hf_cont.continuousWithinAt
    hPh_cont.continuousWithinAt hev_nhdsNE

/-!
## 2. Weighted Argument Principle and Argument Principle on discs
-/

/-- **Weighted Argument Principle for a disc**: if `f` and `φ` are holomorphic on an open set
`U ⊇ closedBall c R` (`R > 0`) and `f` has no zeros on `sphere c R`, then
`(2πi)⁻¹ ∮_{C(c, R)} φ(w) (f'(w) / f(w)) dw = ∑_{z ∈ Z} ord_z(f) · φ(z)`. -/
theorem weighted_argument_principle_ball {f φ : ℂ → ℂ} {U : Set ℂ} {c : ℂ} {R : ℝ}
    (hU : IsOpen U) (hsub : closedBall c R ⊆ U) (hR : 0 < R)
    (hf : DifferentiableOn ℂ f U) (hφ : DifferentiableOn ℂ φ U)
    (hsph : ∀ w ∈ sphere c R, f w ≠ 0) :
    (2 * π * I : ℂ)⁻¹ • ∮ w in C(c, R), φ w * (deriv f w / f w) =
      ∑ z ∈ (zeroSet_finite hU hsub hR hf hsph).toFinset,
        (analyticOrderNatAt f z : ℂ) * φ z := by
  classical
  set S := (zeroSet_finite hU hsub hR hf hsph).toFinset
  obtain ⟨U', hU'_open, hcb_U', hU'_sub, h, hh_diff, hh_ne, hfac⟩ :=
    zero_factorization_ball hU hsub hR hf hsph
  -- Pointwise identity on `sphere c R`
  have hcongr : EqOn (fun w => φ w * (deriv f w / f w))
      (fun w => (∑ z ∈ S, (analyticOrderNatAt f z : ℂ) * ((w - z)⁻¹ * φ w)) +
        φ w * (deriv h w / h w)) (sphere c R) := by
    intro w hw
    have hwU' : w ∈ U' := hcb_U' (sphere_subset_closedBall hw)
    have hfeq : f =ᶠ[𝓝 w] fun x => (∏ z ∈ S, (x - z) ^ analyticOrderNatAt f z) * h x := by
      filter_upwards [hU'_open.mem_nhds hwU'] with x hx using hfac x hx
    have hlog_eq : deriv f w / f w =
        logDeriv (fun x => (∏ z ∈ S, (x - z) ^ analyticOrderNatAt f z) * h x) w := by
      change logDeriv f w = _
      exact (logDeriv_congr_nhds hfeq).self_of_nhds
    have hzne : ∀ z ∈ S, w - z ≠ 0 := fun z hz =>
      sub_ne_zero.mpr (Metric.sphere_disjoint_ball.ne_of_mem hw
        ((zeroSet_finite hU hsub hR hf hsph).mem_toFinset.mp hz).1)
    have hprod_ne : (∏ z ∈ S, (w - z) ^ analyticOrderNatAt f z) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun z hz => pow_ne_zero _ (hzne z hz)
    have hprod_diff : DifferentiableAt ℂ (fun x : ℂ => ∏ z ∈ S, (x - z) ^ analyticOrderNatAt f z) w :=
      DifferentiableAt.fun_finsetProd fun z _ =>
        ((differentiableAt_id.sub_const z).pow (analyticOrderNatAt f z))
    have hh_diff_w : DifferentiableAt ℂ h w := hh_diff.differentiableAt (hU'_open.mem_nhds hwU')
    have hlog_split : logDeriv (fun x => (∏ z ∈ S, (x - z) ^ analyticOrderNatAt f z) * h x) w =
        (∑ z ∈ S, (analyticOrderNatAt f z : ℂ) * (w - z)⁻¹) + deriv h w / h w := by
      have h1 := logDeriv_mul w hprod_ne (hh_ne w hwU') hprod_diff hh_diff_w
      have h2 := logDeriv_prod (s := S)
        (f := fun z x => (x - z) ^ analyticOrderNatAt f z) (x := w)
        (fun z hz => pow_ne_zero _ (hzne z hz))
        (fun z _ => (differentiableAt_id.sub_const z).pow (analyticOrderNatAt f z))
      have hprod_fun : (fun x : ℂ => ∏ z ∈ S, (x - z) ^ analyticOrderNatAt f z) =
          ∏ z ∈ S, fun x : ℂ => (x - z) ^ analyticOrderNatAt f z := by
        ext x; simp [Finset.prod_apply]
      change logDeriv ((fun x : ℂ => ∏ z ∈ S, (x - z) ^ analyticOrderNatAt f z) * h) w = _
      rw [h1, hprod_fun, h2]
      congr 1
      refine Finset.sum_congr rfl fun z hz => ?_
      have hsub_diff : DifferentiableAt ℂ (fun x : ℂ => x - z) w :=
        differentiableAt_id.sub_const z
      rw [logDeriv_fun_pow hsub_diff (analyticOrderNatAt f z)]
      have hd_sub : deriv (fun x : ℂ => x - z) w = 1 := by
        simp
      simp [logDeriv_apply, hd_sub, div_eq_mul_inv]
    dsimp only
    rw [hlog_eq, hlog_split, mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun z _ => ?_
    ring
  -- Integrability of each piece on `sphere c R`
  have hφ_cont : ContinuousOn φ (sphere c R) :=
    hφ.continuousOn.mono (sphere_subset_closedBall.trans hsub)
  have hint_term : ∀ z ∈ S,
      CircleIntegrable (fun w => (analyticOrderNatAt f z : ℂ) * ((w - z)⁻¹ * φ w)) c R := by
    intro z hz
    have hzne : ∀ w ∈ sphere c R, w - z ≠ 0 := fun w hw =>
      sub_ne_zero.mpr (Metric.sphere_disjoint_ball.ne_of_mem hw
        ((zeroSet_finite hU hsub hR hf hsph).mem_toFinset.mp hz).1)
    have hc_inv : ContinuousOn (fun w : ℂ => (w - z)⁻¹) (sphere c R) :=
      (continuousOn_id.sub continuousOn_const).inv₀ hzne
    exact (continuousOn_const.mul (hc_inv.mul hφ_cont)).circleIntegrable hR.le
  have hint_sum : CircleIntegrable
      (fun w => ∑ z ∈ S, (analyticOrderNatAt f z : ℂ) * ((w - z)⁻¹ * φ w)) c R := by
    convert CircleIntegrable.sum S hint_term using 1
    ext w
    simp [Finset.sum_apply]
  have hrem_diff : DifferentiableOn ℂ (fun w => φ w * (deriv h w / h w)) U' :=
    (hφ.mono hU'_sub).mul ((hh_diff.deriv hU'_open).div hh_diff hh_ne)
  have hint_rem : CircleIntegrable (fun w => φ w * (deriv h w / h w)) c R :=
    (hrem_diff.continuousOn.mono (sphere_subset_closedBall.trans hcb_U')).circleIntegrable hR.le
  -- Compute the circle integral
  rw [circleIntegral.integral_congr hR.le hcongr,
    circleIntegral.integral_add hint_sum hint_rem]
  have hrem_zero : (∮ w in C(c, R), φ w * (deriv h w / h w)) = 0 :=
    ((hrem_diff.mono hcb_U').mono closure_ball_subset_closedBall).diffContOnCl.circleIntegral_eq_zero
      hR.le
  rw [hrem_zero, add_zero, circleIntegral.integral_fun_sum hint_term]
  have hterm_val : ∀ z ∈ S,
      (∮ w in C(c, R), (analyticOrderNatAt f z : ℂ) * ((w - z)⁻¹ * φ w)) =
        (2 * π * I : ℂ) * ((analyticOrderNatAt f z : ℂ) * φ z) := by
    intro z hz
    have hzB : z ∈ ball c R := ((zeroSet_finite hU hsub hR hf hsph).mem_toFinset.mp hz).1
    rw [circleIntegral.integral_const_mul]
    have hcif := (hφ.mono hsub).circleIntegral_sub_inv_smul hzB
    simp only [smul_eq_mul] at hcif
    rw [hcif]
    ring
  rw [Finset.sum_congr rfl hterm_val, ← Finset.mul_sum, smul_eq_mul,
    inv_mul_cancel_left₀ two_pi_I_ne_zero]

/-- **Argument Principle for a disc**: if `f` is holomorphic on an open set
`U ⊇ closedBall c R` (`R > 0`) and nonzero on `sphere c R`, then
`(2πi)⁻¹ ∮_{C(c, R)} (f'(w) / f(w)) dw = ∑_{z ∈ Z} ord_z(f)`. -/
theorem argument_principle_ball {f : ℂ → ℂ} {U : Set ℂ} {c : ℂ} {R : ℝ}
    (hU : IsOpen U) (hsub : closedBall c R ⊆ U) (hR : 0 < R)
    (hf : DifferentiableOn ℂ f U) (hsph : ∀ w ∈ sphere c R, f w ≠ 0) :
    (2 * π * I : ℂ)⁻¹ • ∮ w in C(c, R), deriv f w / f w =
      ∑ z ∈ (zeroSet_finite hU hsub hR hf hsph).toFinset,
        (analyticOrderNatAt f z : ℂ) := by
  simpa using weighted_argument_principle_ball hU hsub hR hf (differentiableOn_const (1 : ℂ)) hsph

/-- The total multiplicity of zeros of `f` inside `ball c R`. -/
def zeroCount (f : ℂ → ℂ) (c : ℂ) (R : ℝ) : ℕ :=
  ∑ᶠ z : ℂ, Set.indicator (ball c R) (analyticOrderNatAt f) z

/-- Under the standard disc hypotheses, `zeroCount f c R` equals the finite sum of
`analyticOrderNatAt f z` over the zero set `Z = {w ∈ ball c R | f w = 0}`. -/
lemma zeroCount_eq_sum {f : ℂ → ℂ} {U : Set ℂ} {c : ℂ} {R : ℝ}
    (hU : IsOpen U) (hsub : closedBall c R ⊆ U) (hR : 0 < R)
    (hf : DifferentiableOn ℂ f U) (hsph : ∀ w ∈ sphere c R, f w ≠ 0) :
    zeroCount f c R =
      ∑ z ∈ (zeroSet_finite hU hsub hR hf hsph).toFinset, analyticOrderNatAt f z := by
  have hZ := zeroSet_finite hU hsub hR hf hsph
  have hsupp : Function.support (Set.indicator (ball c R) (analyticOrderNatAt f)) ⊆
      hZ.toFinset := by
    intro z hz
    rw [Function.mem_support] at hz
    by_cases hzB : z ∈ ball c R
    · rw [Set.indicator_of_mem hzB] at hz
      exact hZ.mem_toFinset.mpr ⟨hzB, apply_eq_zero_of_analyticOrderNatAt_ne_zero hz⟩
    · rw [Set.indicator_of_notMem hzB] at hz
      exact (hz rfl).elim
  rw [zeroCount, finsum_eq_sum_of_support_subset _ hsupp]
  refine Finset.sum_congr rfl fun z hz => ?_
  have hzB : z ∈ ball c R := (hZ.mem_toFinset.mp hz).1
  exact Set.indicator_of_mem hzB _

/-!
## 3. Rouché's Theorem for discs
-/

lemma sphere_ne_zero_left_of_rouche {f g : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hlt : ∀ w ∈ sphere c R, ‖g w‖ < ‖f w‖) :
    ∀ w ∈ sphere c R, f w ≠ 0 := by
  intro w hw h0
  have := hlt w hw
  rw [h0, norm_zero] at this
  exact (norm_nonneg (g w)).not_gt this

lemma sphere_ne_zero_homotopy_of_rouche {f g : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hlt : ∀ w ∈ sphere c R, ‖g w‖ < ‖f w‖) :
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ w ∈ sphere c R, f w + (t : ℂ) * g w ≠ 0 := by
  intro t ht w hw h0
  have h1 : ‖(t : ℂ) * g w‖ ≤ ‖g w‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  have h2 : ‖f w‖ = ‖(t : ℂ) * g w‖ := by
    have : f w = -((t : ℂ) * g w) := eq_neg_of_add_eq_zero_left h0
    rw [this, norm_neg]
  linarith [hlt w hw]

lemma sphere_ne_zero_add_of_rouche {f g : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hlt : ∀ w ∈ sphere c R, ‖g w‖ < ‖f w‖) :
    ∀ w ∈ sphere c R, (f + g) w ≠ 0 := by
  intro w hw
  simpa using sphere_ne_zero_homotopy_of_rouche hlt 1 (right_mem_Icc.mpr zero_le_one) w hw

/-- A continuous real-valued function on `[0, 1]` that takes natural-number values is constant
at the endpoints `0` and `1`. -/
private lemma nat_valued_continuousOn_Icc_eq {ψ : ℝ → ℝ}
    (hcont : ContinuousOn ψ (Icc 0 1))
    (hnat : ∀ t ∈ Icc (0 : ℝ) 1, ∃ n : ℕ, ψ t = (n : ℝ)) :
    ψ 0 = ψ 1 := by
  obtain ⟨n₀, hn₀⟩ := hnat 0 (left_mem_Icc.mpr zero_le_one)
  obtain ⟨n₁, hn₁⟩ := hnat 1 (right_mem_Icc.mpr zero_le_one)
  suffices n₀ = n₁ by rw [hn₀, hn₁, this]
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmem : (n₀ : ℝ) + (1 / 2 : ℝ) ∈ Icc (ψ 0) (ψ 1) := by
      rw [hn₀, hn₁]
      have : (n₀ : ℝ) + 1 ≤ (n₁ : ℝ) := by exact_mod_cast hlt
      constructor <;> linarith
    obtain ⟨t, ht, hψt⟩ := intermediate_value_Icc zero_le_one hcont hmem
    obtain ⟨k, hk⟩ := hnat t ht
    rw [hk] at hψt
    have h2 : (2 * k : ℝ) = (2 * n₀ + 1 : ℝ) := by linarith
    have h2' : 2 * k = 2 * n₀ + 1 := by exact_mod_cast h2
    omega
  · have hmem : (n₁ : ℝ) + (1 / 2 : ℝ) ∈ Icc (ψ 1) (ψ 0) := by
      rw [hn₀, hn₁]
      have : (n₁ : ℝ) + 1 ≤ (n₀ : ℝ) := by exact_mod_cast hgt
      constructor <;> linarith
    obtain ⟨t, ht, hψt⟩ := intermediate_value_Icc' zero_le_one hcont hmem
    obtain ⟨k, hk⟩ := hnat t ht
    rw [hk] at hψt
    have h2 : (2 * k : ℝ) = (2 * n₁ + 1 : ℝ) := by linarith
    have h2' : 2 * k = 2 * n₁ + 1 := by exact_mod_cast h2
    omega

/-- **Rouché's Theorem for a disc**: if `f` and `g` are holomorphic on an open set
`U ⊇ closedBall c R` (`R > 0`) and `‖g w‖ < ‖f w‖` for all `w ∈ sphere c R`, then `f` and `f + g`
have the same total multiplicity of zeros in `ball c R`. -/
theorem rouche_ball {f g : ℂ → ℂ} {U : Set ℂ} {c : ℂ} {R : ℝ}
    (hU : IsOpen U) (hsub : closedBall c R ⊆ U) (hR : 0 < R)
    (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U)
    (hlt : ∀ w ∈ sphere c R, ‖g w‖ < ‖f w‖) :
    ∑ z ∈ (zeroSet_finite hU hsub hR hf (sphere_ne_zero_left_of_rouche hlt)).toFinset,
      analyticOrderNatAt f z =
    ∑ z ∈ (zeroSet_finite hU hsub hR (hf.add hg) (sphere_ne_zero_add_of_rouche hlt)).toFinset,
      analyticOrderNatAt (f + g) z := by
  let F : ℝ → ℂ → ℂ := fun t w => f w + (t : ℂ) * g w
  have hF_diff : ∀ t : ℝ, DifferentiableOn ℂ (F t) U := fun t =>
    hf.add (hg.const_mul (t : ℂ))
  have hF_sph : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w ∈ sphere c R, F t w ≠ 0 :=
    sphere_ne_zero_homotopy_of_rouche hlt
  have hF_deriv : ∀ t : ℝ, ∀ w ∈ sphere c R, deriv (F t) w = deriv f w + (t : ℂ) * deriv g w := by
    intro t w hw
    have hwU : w ∈ U := hsub (sphere_subset_closedBall hw)
    have hdf : HasDerivAt f (deriv f w) w := (hf.differentiableAt (hU.mem_nhds hwU)).hasDerivAt
    have hdg : HasDerivAt g (deriv g w) w := (hg.differentiableAt (hU.mem_nhds hwU)).hasDerivAt
    exact (hdf.add (hdg.const_mul (t : ℂ))).deriv
  -- Integrand on `[0, 1] × [0, 2π]`
  let G : ℝ → ℝ → ℂ := fun t θ =>
    deriv (circleMap c R) θ *
      ((deriv f (circleMap c R θ) + (t : ℂ) * deriv g (circleMap c R θ)) /
        (f (circleMap c R θ) + (t : ℂ) * g (circleMap c R θ)))
  have h_sph_maps : ∀ θ : ℝ, circleMap c R θ ∈ sphere c R := circleMap_mem_sphere c hR.le
  have h_U_maps : ∀ θ : ℝ, circleMap c R θ ∈ U := fun θ =>
    hsub (sphere_subset_closedBall (h_sph_maps θ))
  have hf_c : Continuous (fun θ : ℝ => f (circleMap c R θ)) :=
    hf.continuousOn.comp_continuous (continuous_circleMap c R) h_U_maps
  have hg_c : Continuous (fun θ : ℝ => g (circleMap c R θ)) :=
    hg.continuousOn.comp_continuous (continuous_circleMap c R) h_U_maps
  have hdf_c : Continuous (fun θ : ℝ => deriv f (circleMap c R θ)) :=
    (hf.deriv hU).continuousOn.comp_continuous (continuous_circleMap c R) h_U_maps
  have hdg_c : Continuous (fun θ : ℝ => deriv g (circleMap c R θ)) :=
    (hg.deriv hU).continuousOn.comp_continuous (continuous_circleMap c R) h_U_maps
  have hdcm_c : Continuous (fun θ : ℝ => deriv (circleMap c R) θ) := by
    simp only [deriv_circleMap]; fun_prop
  have hG_joint : ContinuousOn (fun p : ℝ × ℝ => G p.1 p.2)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * π)) := by
    have hnum : Continuous (fun p : ℝ × ℝ =>
        deriv (circleMap c R) p.2 *
          (deriv f (circleMap c R p.2) + (p.1 : ℂ) * deriv g (circleMap c R p.2))) := by
      exact (hdcm_c.comp continuous_snd).mul
        ((hdf_c.comp continuous_snd).add
          ((Complex.continuous_ofReal.comp continuous_fst).mul (hdg_c.comp continuous_snd)))
    have hden : Continuous (fun p : ℝ × ℝ =>
        f (circleMap c R p.2) + (p.1 : ℂ) * g (circleMap c R p.2)) :=
      (hf_c.comp continuous_snd).add
        ((Complex.continuous_ofReal.comp continuous_fst).mul (hg_c.comp continuous_snd))
    have hden_ne : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * π),
        f (circleMap c R p.2) + (p.1 : ℂ) * g (circleMap c R p.2) ≠ 0 := fun p hp =>
      hF_sph p.1 hp.1 (circleMap c R p.2) (h_sph_maps p.2)
    have hdiv := hnum.continuousOn.div hden.continuousOn hden_ne
    refine hdiv.congr fun p _ => ?_
    dsimp only [G, Pi.div_apply]
    rw [mul_div_assoc]
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hG_joint
  -- Show `I t := (2πi)⁻¹ • ∮ deriv (F t) / F t` is continuous on `Icc 0 1`
  let J : ℝ → ℂ := fun t => ∫ θ in Ioc (0 : ℝ) (2 * π), G t θ
  have hJ_cont : ContinuousOn J (Icc (0 : ℝ) 1) := by
    refine MeasureTheory.continuousOn_of_dominated (bound := fun _ => M) ?_ ?_ ?_ ?_
    · intro t ht
      have hGt : Continuous (G t) := by
        have h1 : Continuous (fun θ : ℝ =>
            deriv (circleMap c R) θ *
              (deriv f (circleMap c R θ) + (t : ℂ) * deriv g (circleMap c R θ))) :=
          hdcm_c.mul (hdf_c.add (continuous_const.mul hdg_c))
        have h2 : Continuous (fun θ : ℝ =>
            f (circleMap c R θ) + (t : ℂ) * g (circleMap c R θ)) :=
          hf_c.add (continuous_const.mul hg_c)
        have hne : ∀ θ : ℝ, f (circleMap c R θ) + (t : ℂ) * g (circleMap c R θ) ≠ 0 := fun θ =>
          hF_sph t ht (circleMap c R θ) (h_sph_maps θ)
        refine (h1.div h2 hne).congr fun θ => ?_
        dsimp only [G, Pi.div_apply]
        rw [mul_div_assoc]
      exact hGt.aestronglyMeasurable
    · intro t ht
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
      exact hM (t, θ) ⟨ht, Ioc_subset_Icc_self hθ⟩
    · exact integrableOn_const measure_Ioc_lt_top.ne
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
      exact hG_joint.comp (continuous_id.prodMk continuous_const).continuousOn
        fun t ht => ⟨ht, Ioc_subset_Icc_self hθ⟩
  let I_fun : ℝ → ℂ := fun t => (2 * π * I : ℂ)⁻¹ • J t
  have hI_cont : ContinuousOn (fun t : ℝ => (I_fun t).re) (Icc (0 : ℝ) 1) :=
    Complex.continuous_re.comp_continuousOn (hJ_cont.const_smul (2 * π * I : ℂ)⁻¹)
  -- Identify `I_fun t` with the argument-principle integral for every `t ∈ [0, 1]`
  have hI_eq_ap : ∀ t ∈ Icc (0 : ℝ) 1,
      I_fun t = (2 * π * I : ℂ)⁻¹ • ∮ w in C(c, R), deriv (F t) w / F t w := by
    intro t _
    dsimp only [I_fun, J]
    congr 1
    rw [circleIntegral, intervalIntegral.integral_of_le Real.two_pi_pos.le]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
    simp only [G, smul_eq_mul, hF_deriv t (circleMap c R θ) (h_sph_maps θ), F]
  have hI_nat : ∀ t ∈ Icc (0 : ℝ) 1, ∃ n : ℕ, (I_fun t).re = (n : ℝ) := by
    intro t ht
    rw [hI_eq_ap t ht, argument_principle_ball hU hsub hR (hF_diff t) (hF_sph t ht)]
    refine ⟨∑ z ∈ (zeroSet_finite hU hsub hR (hF_diff t) (hF_sph t ht)).toFinset,
      analyticOrderNatAt (F t) z, ?_⟩
    simp
  have h01 := nat_valued_continuousOn_Icc_eq hI_cont hI_nat
  have hF0 : F 0 = f := by ext w; simp [F]
  have hF1 : F 1 = f + g := by ext w; simp [F]
  have hre0 : (I_fun 0).re =
      ((∑ z ∈ (zeroSet_finite hU hsub hR hf (sphere_ne_zero_left_of_rouche hlt)).toFinset,
        analyticOrderNatAt f z : ℕ) : ℝ) := by
    rw [hI_eq_ap 0 (left_mem_Icc.mpr zero_le_one)]
    simp only [hF0]
    rw [argument_principle_ball hU hsub hR hf (sphere_ne_zero_left_of_rouche hlt)]
    simp
  have hre1 : (I_fun 1).re =
      ((∑ z ∈ (zeroSet_finite hU hsub hR (hf.add hg) (sphere_ne_zero_add_of_rouche hlt)).toFinset,
        analyticOrderNatAt (f + g) z : ℕ) : ℝ) := by
    rw [hI_eq_ap 1 (right_mem_Icc.mpr zero_le_one)]
    simp only [hF1]
    rw [argument_principle_ball hU hsub hR (hf.add hg) (sphere_ne_zero_add_of_rouche hlt)]
    simp
  rw [hre0, hre1] at h01
  exact_mod_cast h01

/-- Proof-irrelevant `zeroCount` form of Rouché's theorem. -/
theorem rouche_ball_zeroCount {f g : ℂ → ℂ} {U : Set ℂ} {c : ℂ} {R : ℝ}
    (hU : IsOpen U) (hsub : closedBall c R ⊆ U) (hR : 0 < R)
    (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U)
    (hlt : ∀ w ∈ sphere c R, ‖g w‖ < ‖f w‖) :
    zeroCount f c R = zeroCount (f + g) c R := by
  rw [zeroCount_eq_sum hU hsub hR hf (sphere_ne_zero_left_of_rouche hlt),
    zeroCount_eq_sum hU hsub hR (hf.add hg) (sphere_ne_zero_add_of_rouche hlt)]
  exact rouche_ball hU hsub hR hf hg hlt

/-!
## 4. Unique simple root extraction and holomorphic dependence
-/

/-- If `f` is holomorphic on an open set `U ⊇ closedBall c R` (`R > 0`), nonzero on `sphere c R`,
and its total zero multiplicity in `ball c R` equals `1`, then the contour integral
`w₀ = (2πi)⁻¹ ∮_{C(c, R)} w (f'(w)/f(w)) dw` is the unique root of `f` in `ball c R`, and it is
simple (`analyticOrderNatAt f w₀ = 1` and `deriv f w₀ ≠ 0`). -/
theorem existsUnique_simple_root_of_sum_order_eq_one {f : ℂ → ℂ} {U : Set ℂ} {c : ℂ} {R : ℝ}
    (hU : IsOpen U) (hsub : closedBall c R ⊆ U) (hR : 0 < R)
    (hf : DifferentiableOn ℂ f U) (hsph : ∀ w ∈ sphere c R, f w ≠ 0)
    (hsum : ∑ z ∈ (zeroSet_finite hU hsub hR hf hsph).toFinset, analyticOrderNatAt f z = 1) :
    let w₀ : ℂ := (2 * π * I : ℂ)⁻¹ • ∮ w in C(c, R), w * (deriv f w / f w)
    w₀ ∈ ball c R ∧ f w₀ = 0 ∧ (∀ w ∈ ball c R, f w = 0 → w = w₀) ∧
      analyticOrderNatAt f w₀ = 1 ∧ deriv f w₀ ≠ 0 := by
  set hZ := zeroSet_finite hU hsub hR hf hsph
  set S := hZ.toFinset
  have hpos : ∀ z ∈ S, 1 ≤ analyticOrderNatAt f z := by
    intro z hz
    obtain ⟨hzB, hfz⟩ := hZ.mem_toFinset.mp hz
    have hfan : AnalyticAt ℂ f z :=
      (hf.analyticOnNhd hU) z (hsub (ball_subset_closedBall hzB))
    have hne_top : analyticOrderAt f z ≠ ⊤ :=
      analyticOrderAt_ne_top_of_sphere_ne_zero hU hsub hR hf hsph z (ball_subset_closedBall hzB)
    have hne_zero : analyticOrderAt f z ≠ 0 := hfan.analyticOrderAt_ne_zero.mpr hfz
    have hnat_ne : analyticOrderNatAt f z ≠ 0 := by
      intro h0
      apply hne_zero
      rw [← Nat.cast_analyticOrderNatAt hne_top, h0, Nat.cast_zero]
    omega
  have hS_ne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hsum
    omega
  have hcard_le : S.card ≤ 1 := by
    calc S.card = ∑ _z ∈ S, 1 := by simp
      _ ≤ ∑ z ∈ S, analyticOrderNatAt f z := Finset.sum_le_sum hpos
      _ = 1 := hsum
  have hcard : S.card = 1 := le_antisymm hcard_le (Finset.card_pos.mpr hS_ne)
  obtain ⟨r₀, hS_eq⟩ := Finset.card_eq_one.mp hcard
  have hr₀_mem : r₀ ∈ S := by rw [hS_eq]; exact Finset.mem_singleton_self r₀
  have hr₀_ord : analyticOrderNatAt f r₀ = 1 := by
    simpa [hS_eq] using hsum
  obtain ⟨hr₀_ball, hr₀_zero⟩ := hZ.mem_toFinset.mp hr₀_mem
  have hr₀_int : (2 * π * I : ℂ)⁻¹ • ∮ w in C(c, R), w * (deriv f w / f w) = r₀ := by
    have hwap := weighted_argument_principle_ball (φ := id) hU hsub hR hf differentiableOn_id hsph
    change (2 * π * I : ℂ)⁻¹ • ∮ w in C(c, R), w * (deriv f w / f w) =
      ∑ z ∈ S, (analyticOrderNatAt f z : ℂ) * z at hwap
    rw [hwap, hS_eq, Finset.sum_singleton, hr₀_ord, Nat.cast_one, one_mul]
  have hr₀_deriv : deriv f r₀ ≠ 0 := by
    have hfan : AnalyticAt ℂ f r₀ :=
      (hf.analyticOnNhd hU) r₀ (hsub (ball_subset_closedBall hr₀_ball))
    have hne_top : analyticOrderAt f r₀ ≠ ⊤ :=
      analyticOrderAt_ne_top_of_sphere_ne_zero hU hsub hR hf hsph r₀
        (ball_subset_closedBall hr₀_ball)
    have hord1 : analyticOrderAt f r₀ = (0 : ℕ) + 1 := by
      rw [← Nat.cast_analyticOrderNatAt hne_top, hr₀_ord]
      simp
    have hdord : analyticOrderAt (deriv f) r₀ = (0 : ℕ) :=
      analyticOrderAt_deriv_of_pos hfan hord1
    exact (hfan.deriv.analyticOrderAt_eq_zero).mp (by simpa using hdord)
  dsimp only
  rw [hr₀_int]
  refine ⟨hr₀_ball, hr₀_zero, fun w hwB hfw => ?_, hr₀_ord, hr₀_deriv⟩
  have hwS : w ∈ S := hZ.mem_toFinset.mpr ⟨hwB, hfw⟩
  rw [hS_eq, Finset.mem_singleton] at hwS
  exact hwS

/-- `zeroCount`-form of `existsUnique_simple_root_of_sum_order_eq_one`. -/
theorem existsUnique_simple_root_of_zeroCount_eq_one {f : ℂ → ℂ} {U : Set ℂ} {c : ℂ} {R : ℝ}
    (hU : IsOpen U) (hsub : closedBall c R ⊆ U) (hR : 0 < R)
    (hf : DifferentiableOn ℂ f U) (hsph : ∀ w ∈ sphere c R, f w ≠ 0)
    (hcount : zeroCount f c R = 1) :
    let w₀ : ℂ := (2 * π * I : ℂ)⁻¹ • ∮ w in C(c, R), w * (deriv f w / f w)
    w₀ ∈ ball c R ∧ f w₀ = 0 ∧ (∀ w ∈ ball c R, f w = 0 → w = w₀) ∧
      analyticOrderNatAt f w₀ = 1 ∧ deriv f w₀ ≠ 0 := by
  rw [zeroCount_eq_sum hU hsub hR hf hsph] at hcount
  exact existsUnique_simple_root_of_sum_order_eq_one hU hsub hR hf hsph hcount

/-- A nondegenerate linear function `w ↦ a * (w - c₀)` with `a ≠ 0` and `c₀ ∈ ball c R` has
total zero multiplicity `1` inside `ball c R`. -/
lemma zeroCount_linear_eq_one {a c c₀ : ℂ} {R : ℝ} (ha : a ≠ 0) (hc₀ : c₀ ∈ ball c R) :
    zeroCount (fun w => a * (w - c₀)) c R = 1 := by
  have hR : 0 < R := pos_of_mem_ball hc₀
  let f₀ : ℂ → ℂ := fun w => a * (w - c₀)
  have hf₀_diff : DifferentiableOn ℂ f₀ univ :=
    (differentiableOn_id.sub_const c₀).const_mul a
  have hf₀_sph : ∀ w ∈ sphere c R, f₀ w ≠ 0 := by
    intro w hw
    exact mul_ne_zero ha (sub_ne_zero.mpr (Metric.sphere_disjoint_ball.ne_of_mem hw hc₀))
  rw [zeroCount_eq_sum isOpen_univ (subset_univ _) hR hf₀_diff hf₀_sph]
  have hset : (zeroSet_finite isOpen_univ (subset_univ _) hR hf₀_diff hf₀_sph).toFinset = {c₀} := by
    ext w
    rw [(zeroSet_finite isOpen_univ (subset_univ _) hR hf₀_diff hf₀_sph).mem_toFinset,
      Finset.mem_singleton]
    simp only [Set.mem_ofPred_eq, f₀, mul_eq_zero, ha, false_or, sub_eq_zero]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hc₀, h⟩⟩
  rw [hset, Finset.sum_singleton]
  have hf₀_an : AnalyticAt ℂ f₀ c₀ := (hf₀_diff.analyticOnNhd isOpen_univ) c₀ trivial
  have hderiv : deriv f₀ c₀ = a := by
    have : HasDerivAt f₀ (a * 1) c₀ := ((hasDerivAt_id c₀).sub_const c₀).const_mul a
    simpa using this.deriv
  have hord : analyticOrderAt f₀ c₀ = 1 :=
    hf₀_an.analyticOrderAt_eq_one_of_zero_deriv_ne_zero (by simp [f₀]) (by rwa [hderiv])
  simp [analyticOrderNatAt, hord]

/-- **Corollary 4a (Linear Rouché simple root)**: if `a ≠ 0`, `c₀ ∈ ball c R`, `g` is holomorphic on
an open set `U ⊇ closedBall c R`, and `‖g w‖ < ‖a * (w - c₀)‖` on `sphere c R`, then
`f(w) = a * (w - c₀) + g w` has a unique root `w₀ ∈ ball c R`, which is simple and given by
`w₀ = (2πi)⁻¹ ∮_{C(c, R)} w (f'(w)/f(w)) dw`. -/
theorem existsUnique_simple_root_of_rouche_linear {g : ℂ → ℂ} {U : Set ℂ} {a c c₀ : ℂ} {R : ℝ}
    (ha : a ≠ 0) (hc₀ : c₀ ∈ ball c R) (hU : IsOpen U) (hsub : closedBall c R ⊆ U)
    (hg : DifferentiableOn ℂ g U) (hlt : ∀ w ∈ sphere c R, ‖g w‖ < ‖a * (w - c₀)‖) :
    let f : ℂ → ℂ := fun w => a * (w - c₀) + g w
    let w₀ : ℂ := (2 * π * I : ℂ)⁻¹ • ∮ w in C(c, R), w * (deriv f w / f w)
    w₀ ∈ ball c R ∧ f w₀ = 0 ∧ (∀ w ∈ ball c R, f w = 0 → w = w₀) ∧
      analyticOrderNatAt f w₀ = 1 ∧ deriv f w₀ ≠ 0 := by
  have hR : 0 < R := pos_of_mem_ball hc₀
  let f₀ : ℂ → ℂ := fun w => a * (w - c₀)
  have hf₀_diff : DifferentiableOn ℂ f₀ U :=
    (differentiableOn_id.sub_const c₀).const_mul a
  have hf_sph : ∀ w ∈ sphere c R, (f₀ + g) w ≠ 0 := sphere_ne_zero_add_of_rouche hlt
  have hcount : zeroCount (f₀ + g) c R = 1 := by
    rw [← rouche_ball_zeroCount hU hsub hR hf₀_diff hg hlt]
    exact zeroCount_linear_eq_one ha hc₀
  exact existsUnique_simple_root_of_zeroCount_eq_one hU hsub hR (hf₀_diff.add hg) hf_sph hcount

/-!
### Holomorphic dependence of weighted logarithmic-derivative circle integrals and simple roots
-/

/-- **Holomorphic dependence of weighted log-derivative contour integrals**:
if `F : ℂ → ℂ → ℂ` is jointly continuous on `V ×ˢ U` (`V, U` open, `closedBall c R ⊆ U`, `0 < R`),
separately holomorphic in each variable, and `F z w ≠ 0` for `(z, w) ∈ V ×ˢ sphere c R`, then for
any `φ` continuous on `sphere c R`, the parametric contour integral
`z ↦ (2πi)⁻¹ ∮_{C(c, R)} φ(w) (∂_w F(z, w) / F(z, w)) dw`
is holomorphic on `V`. -/
theorem differentiableOn_weighted_logDeriv_circleIntegral
    {F : ℂ → ℂ → ℂ} {φ : ℂ → ℂ} {V U : Set ℂ} {c : ℂ} {R : ℝ}
    (hV : IsOpen V) (hU : IsOpen U) (hsub : closedBall c R ⊆ U) (hR : 0 < R)
    (hF_cont : ContinuousOn (Function.uncurry F) (V ×ˢ U))
    (hF_w : ∀ z ∈ V, DifferentiableOn ℂ (F z) U)
    (hF_z : ∀ w ∈ U, DifferentiableOn ℂ (fun z => F z w) V)
    (hsph : ∀ z ∈ V, ∀ w ∈ sphere c R, F z w ≠ 0)
    (hφ : ContinuousOn φ (sphere c R)) :
    DifferentiableOn ℂ
      (fun z => (2 * π * I : ℂ)⁻¹ • ∮ w in C(c, R), φ w * (deriv (F z) w / F z w)) V := by
  intro z₀ hz₀
  suffices DifferentiableAt ℂ
      (fun z => (2 * π * I : ℂ)⁻¹ • ∮ w in C(c, R), φ w * (deriv (F z) w / F z w)) z₀ from
    this.differentiableWithinAt
  -- Step A: choose `r > 0` with `closedBall z₀ (2 * r) ⊆ V` and `ρ > 0` with `closedBall c (R + ρ) ⊆ U`
  obtain ⟨ε, hε, hball_V⟩ := Metric.isOpen_iff.mp hV z₀ hz₀
  set r : ℝ := ε / 3
  have hr : 0 < r := by positivity
  have hcb_2r : closedBall z₀ (2 * r) ⊆ V :=
    (closedBall_subset_ball (by dsimp [r]; linarith)).trans hball_V
  have hcb_r_2r : closedBall z₀ r ⊆ ball z₀ (2 * r) := closedBall_subset_ball (by linarith)
  have hball_r_V : ball z₀ r ⊆ V := (ball_subset_closedBall.trans hcb_r_2r).trans
    (ball_subset_closedBall.trans hcb_2r)
  obtain ⟨R', hR', hball_U⟩ := exists_ball_subset_of_closedBall_subset_open hU hsub
  set ρ : ℝ := (R' - R) / 2
  have hρ : 0 < ρ := by dsimp [ρ]; linarith
  have hcb_Rρ : closedBall c (R + ρ) ⊆ U :=
    (closedBall_subset_ball (by dsimp [ρ]; linarith)).trans hball_U
  have hcb_w_sub : ∀ w ∈ sphere c R, closedBall w ρ ⊆ closedBall c (R + ρ) := by
    intro w hw ζ hζ
    rw [mem_closedBall] at hζ ⊢
    rw [mem_sphere] at hw
    linarith [dist_triangle ζ w c]
  -- Step B: uniform bound `M ≥ 0` for `‖F z ζ‖` on `closedBall z₀ (2 * r) ×ˢ closedBall c (R + ρ)`
  have hK_sub : closedBall z₀ (2 * r) ×ˢ closedBall c (R + ρ) ⊆ V ×ˢ U :=
    Set.prod_mono hcb_2r hcb_Rρ
  have hK_compact : IsCompact (closedBall z₀ (2 * r) ×ˢ closedBall c (R + ρ)) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨M₀, hM₀⟩ := hK_compact.exists_bound_of_continuousOn (hF_cont.mono hK_sub)
  set M : ℝ := max M₀ 0
  have hM_nonneg : 0 ≤ M := le_max_right _ _
  have hM : ∀ z ∈ closedBall z₀ (2 * r), ∀ ζ ∈ closedBall c (R + ρ), ‖F z ζ‖ ≤ M := fun z hz ζ hζ =>
    (hM₀ (z, ζ) ⟨hz, hζ⟩).trans (le_max_left _ _)
  -- Step C: Cauchy integral formula, bound, and continuity for `F_z z ζ := deriv (fun u => F u ζ) z`
  let F_z : ℂ → ℂ → ℂ := fun z ζ => deriv (fun u => F u ζ) z
  have hFz_cif : ∀ z ∈ closedBall z₀ r, ∀ ζ ∈ closedBall c (R + ρ),
      F_z z ζ = (2 * π * I : ℂ)⁻¹ • ∮ ξ in C(z₀, 2 * r), ((ξ - z) ^ 2)⁻¹ • F ξ ζ := fun z hz ζ hζ =>
    (Complex.two_pi_I_inv_smul_circleIntegral_sub_sq_inv_smul_of_differentiable
      hV hcb_2r (hF_z ζ (hcb_Rρ hζ)) (hcb_r_2r hz)).symm
  have hFz_bound : ∀ z ∈ closedBall z₀ r, ∀ ζ ∈ closedBall c (R + ρ),
      ‖F_z z ζ‖ ≤ 2 * M / r := by
    intro z hz ζ hζ
    rw [hFz_cif z hz ζ hζ]
    have h_est := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const
      (f := fun ξ => ((ξ - z) ^ 2)⁻¹ • F ξ ζ) (c := z₀) (R := 2 * r) (C := M / r ^ 2)
      (by positivity) fun ξ hξ => by
        rw [norm_smul, norm_inv, norm_pow]
        have hξz : r ≤ ‖ξ - z‖ := by
          rw [mem_sphere, dist_eq_norm] at hξ
          rw [mem_closedBall, dist_eq_norm] at hz
          have htri := norm_sub_le (ξ - z) (z₀ - z)
          have hsub_eq : (ξ - z) - (z₀ - z) = ξ - z₀ := by ring
          rw [hsub_eq, hξ, norm_sub_rev z₀ z] at htri
          linarith
        have hsq : r ^ 2 ≤ ‖ξ - z‖ ^ 2 := by nlinarith
        have hinv : (‖ξ - z‖ ^ 2)⁻¹ ≤ (r ^ 2)⁻¹ :=
          inv_anti₀ (by positivity) hsq
        calc (‖ξ - z‖ ^ 2)⁻¹ * ‖F ξ ζ‖
            ≤ (r ^ 2)⁻¹ * M := mul_le_mul hinv (hM ξ (sphere_subset_closedBall hξ) ζ hζ)
              (norm_nonneg _) (by positivity)
          _ = M / r ^ 2 := by ring
    calc ‖(2 * π * I : ℂ)⁻¹ • ∮ ξ in C(z₀, 2 * r), ((ξ - z) ^ 2)⁻¹ • F ξ ζ‖
        ≤ 2 * r * (M / r ^ 2) := h_est
      _ = 2 * M / r := by field_simp
  have hFz_cont_ζ : ∀ z ∈ closedBall z₀ r, ContinuousOn (fun ζ => F_z z ζ) (closedBall c (R + ρ)) := by
    intro z hz
    have heq : EqOn (fun ζ => F_z z ζ)
        (fun ζ => (2 * π * I : ℂ)⁻¹ * ∫ θ in Ioc (0 : ℝ) (2 * π),
          deriv (circleMap z₀ (2 * r)) θ *
            (((circleMap z₀ (2 * r) θ - z) ^ 2)⁻¹ * F (circleMap z₀ (2 * r) θ) ζ))
        (closedBall c (R + ρ)) := by
      intro ζ hζ
      dsimp only
      rw [hFz_cif z hz ζ hζ, circleIntegral, intervalIntegral.integral_of_le Real.two_pi_pos.le]
      simp only [smul_eq_mul]
    refine ContinuousOn.congr ?_ heq
    refine continuousOn_const.mul ?_
    have hdcm_c : Continuous (fun θ : ℝ => deriv (circleMap z₀ (2 * r)) θ) := by
      simp only [deriv_circleMap]; fun_prop
    have hne_z : ∀ θ : ℝ, circleMap z₀ (2 * r) θ - z ≠ 0 := by
      intro θ h0
      have h1 : circleMap z₀ (2 * r) θ ∈ sphere z₀ (2 * r) :=
        circleMap_mem_sphere z₀ (by positivity) θ
      have h2 : z ∈ ball z₀ (2 * r) := hcb_r_2r hz
      exact Metric.sphere_disjoint_ball.ne_of_mem h1 h2 (sub_eq_zero.mp h0)
    have hker_c : Continuous (fun θ : ℝ =>
        deriv (circleMap z₀ (2 * r)) θ * ((circleMap z₀ (2 * r) θ - z) ^ 2)⁻¹) :=
      hdcm_c.mul (((((continuous_circleMap z₀ (2 * r)).sub continuous_const).pow 2).inv₀
        fun θ => pow_ne_zero 2 (hne_z θ)))
    refine MeasureTheory.continuousOn_of_dominated
      (bound := fun _ => (2 * r) * (M / r ^ 2)) ?_ ?_ ?_ ?_
    · intro ζ hζ
      have hF_θ : Continuous (fun θ : ℝ => F (circleMap z₀ (2 * r) θ) ζ) :=
        (hF_z ζ (hcb_Rρ hζ)).continuousOn.comp_continuous (continuous_circleMap z₀ (2 * r))
          fun θ => hcb_2r (sphere_subset_closedBall (circleMap_mem_sphere z₀ (by positivity) θ))
      have hmul : Continuous (fun θ : ℝ =>
          deriv (circleMap z₀ (2 * r)) θ *
            (((circleMap z₀ (2 * r) θ - z) ^ 2)⁻¹ * F (circleMap z₀ (2 * r) θ) ζ)) := by
        refine (hker_c.mul hF_θ).congr fun θ => ?_
        dsimp only [Pi.mul_apply]
        ring
      exact hmul.aestronglyMeasurable
    · intro ζ hζ
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ _
      have hξ : circleMap z₀ (2 * r) θ ∈ sphere z₀ (2 * r) :=
        circleMap_mem_sphere z₀ (by positivity) θ
      have hξz : r ≤ ‖circleMap z₀ (2 * r) θ - z‖ := by
        rw [mem_sphere, dist_eq_norm] at hξ
        rw [mem_closedBall, dist_eq_norm] at hz
        have htri := norm_sub_le (circleMap z₀ (2 * r) θ - z) (z₀ - z)
        have hsub_eq : (circleMap z₀ (2 * r) θ - z) - (z₀ - z) = circleMap z₀ (2 * r) θ - z₀ := by
          ring
        rw [hsub_eq, hξ, norm_sub_rev z₀ z] at htri
        linarith
      have hinv : (‖circleMap z₀ (2 * r) θ - z‖ ^ 2)⁻¹ ≤ (r ^ 2)⁻¹ :=
        inv_anti₀ (by positivity) (by nlinarith)
      rw [norm_mul, norm_mul, norm_inv, norm_pow, deriv_circleMap, norm_mul, norm_I, mul_one,
        norm_circleMap_zero, abs_of_pos (by positivity : 0 < 2 * r)]
      gcongr
      calc (‖circleMap z₀ (2 * r) θ - z‖ ^ 2)⁻¹ * ‖F (circleMap z₀ (2 * r) θ) ζ‖
          ≤ (r ^ 2)⁻¹ * M := mul_le_mul hinv
            (hM _ (sphere_subset_closedBall hξ) ζ hζ) (norm_nonneg _) (by positivity)
        _ = M / r ^ 2 := by ring
    · exact integrableOn_const measure_Ioc_lt_top.ne
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ _
      have hξV : circleMap z₀ (2 * r) θ ∈ V :=
        hcb_2r (sphere_subset_closedBall (circleMap_mem_sphere z₀ (by positivity) θ))
      have hF_ζ : ContinuousOn (fun ζ => F (circleMap z₀ (2 * r) θ) ζ) (closedBall c (R + ρ)) :=
        (hF_w _ hξV).continuousOn.mono hcb_Rρ
      exact continuousOn_const.mul (continuousOn_const.mul hF_ζ)
  -- Step D: Cauchy formula, `z`-differentiability, and bounds for `deriv (F z) w` on `ball z₀ r × sphere c R`
  let F_wz : ℂ → ℂ → ℂ := fun z w =>
    (2 * π * I : ℂ)⁻¹ • ∮ ζ in C(w, ρ), (1 / (ζ - w) ^ 2) • F_z z ζ
  have hFw_cif : ∀ z ∈ V, ∀ w ∈ sphere c R,
      deriv (F z) w = (2 * π * I : ℂ)⁻¹ • ∮ ζ in C(w, ρ), (1 / (ζ - w) ^ 2) • F z ζ := by
    intro z hz w hw
    have hcif := ((hF_w z hz).mono ((hcb_w_sub w hw).trans hcb_Rρ)).deriv_eq_smul_circleIntegral hρ
    rw [hcif, inv_smul_smul₀ two_pi_I_ne_zero]
  have hFw_bound : ∀ z ∈ closedBall z₀ r, ∀ w ∈ sphere c R,
      ‖deriv (F z) w‖ ≤ M / ρ := by
    intro z hz w hw
    rw [hFw_cif z (hcb_2r (ball_subset_closedBall (hcb_r_2r hz))) w hw]
    have h_est := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const
      (f := fun ζ => (1 / (ζ - w) ^ 2) • F z ζ) (c := w) (R := ρ) (C := M / ρ ^ 2)
      hρ.le fun ζ hζ => by
        rw [mem_sphere, dist_eq_norm] at hζ
        rw [norm_smul, one_div, norm_inv, norm_pow, hζ]
        calc (ρ ^ 2)⁻¹ * ‖F z ζ‖
            ≤ (ρ ^ 2)⁻¹ * M := mul_le_mul_of_nonneg_left
              (hM z (ball_subset_closedBall (hcb_r_2r hz)) ζ
                (hcb_w_sub w hw (sphere_subset_closedBall (mem_sphere.mpr (by rwa [dist_eq_norm])))))
              (by positivity)
          _ = M / ρ ^ 2 := by ring
    calc ‖(2 * π * I : ℂ)⁻¹ • ∮ ζ in C(w, ρ), (1 / (ζ - w) ^ 2) • F z ζ‖
        ≤ ρ * (M / ρ ^ 2) := h_est
      _ = M / ρ := by field_simp
  have hFwz_bound : ∀ z ∈ closedBall z₀ r, ∀ w ∈ sphere c R,
      ‖F_wz z w‖ ≤ 2 * M / (r * ρ) := by
    intro z hz w hw
    dsimp only [F_wz]
    have h_est := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const
      (f := fun ζ => (1 / (ζ - w) ^ 2) • F_z z ζ) (c := w) (R := ρ)
      (C := (2 * M / r) / ρ ^ 2) hρ.le fun ζ hζ => by
        have hζ' : ζ ∈ closedBall c (R + ρ) := hcb_w_sub w hw (sphere_subset_closedBall hζ)
        rw [mem_sphere, dist_eq_norm] at hζ
        rw [norm_smul, one_div, norm_inv, norm_pow, hζ]
        calc (ρ ^ 2)⁻¹ * ‖F_z z ζ‖
            ≤ (ρ ^ 2)⁻¹ * (2 * M / r) := mul_le_mul_of_nonneg_left (hFz_bound z hz ζ hζ')
              (by positivity)
          _ = (2 * M / r) / ρ ^ 2 := by ring
    calc ‖(2 * π * I : ℂ)⁻¹ • ∮ ζ in C(w, ρ), (1 / (ζ - w) ^ 2) • F_z z ζ‖
        ≤ ρ * ((2 * M / r) / ρ ^ 2) := h_est
      _ = 2 * M / (r * ρ) := by field_simp
  have hFw_hasDeriv : ∀ w ∈ sphere c R, ∀ z ∈ ball z₀ r,
      HasDerivAt (fun u => deriv (F u) w) (F_wz z w) z := by
    intro w hw z hz
    have h_eq : (fun u => deriv (F u) w) =ᶠ[𝓝 z]
        fun u => (2 * π * I : ℂ)⁻¹ • ∮ ζ in C(w, ρ), (1 / (ζ - w) ^ 2) • F u ζ := by
      filter_upwards [isOpen_ball.mem_nhds hz] with u hu
      exact hFw_cif u (hball_r_V hu) w hw
    refine HasDerivAt.congr_of_eventuallyEq ?_ h_eq
    have hci : HasDerivAt
        (fun u => ∮ ζ in C(w, ρ), (1 / (ζ - w) ^ 2) • F u ζ)
        (∮ ζ in C(w, ρ), (1 / (ζ - w) ^ 2) • F_z z ζ) z := by
      refine (hasDerivAt_circleIntegral_of_dominated_loc_of_deriv_le
        (F := fun u ζ => (1 / (ζ - w) ^ 2) • F u ζ)
        (F' := fun u ζ => (1 / (ζ - w) ^ 2) • F_z u ζ)
        (bound := fun _ => (2 * M / r) / ρ ^ 2)
        (s := ball z₀ r) (isOpen_ball.mem_nhds hz) ?_ ?_ ?_ ?_ ?_ ?_).2
      · filter_upwards [isOpen_ball.mem_nhds hz] with u hu
        have hker : Continuous (fun θ : ℝ => (1 : ℂ) / (circleMap w ρ θ - w) ^ 2) := by
          refine continuous_const.div (((continuous_circleMap w ρ).sub continuous_const).pow 2) ?_
          intro θ
          exact pow_ne_zero 2 (sub_ne_zero.mpr (circleMap_ne_center hρ.ne'))
        have hFu : Continuous (fun θ : ℝ => F u (circleMap w ρ θ)) :=
          (hF_w u (hball_r_V hu)).continuousOn.comp_continuous (continuous_circleMap w ρ)
            fun θ => hcb_Rρ (hcb_w_sub w hw (sphere_subset_closedBall (circleMap_mem_sphere w hρ.le θ)))
        exact (hker.smul hFu).aestronglyMeasurable
      · have hker : ContinuousOn (fun ζ : ℂ => (1 : ℂ) / (ζ - w) ^ 2) (sphere w ρ) :=
          continuousOn_const.div ((continuousOn_id.sub continuousOn_const).pow 2)
            fun ζ hζ => pow_ne_zero 2 (sub_ne_zero.mpr (ne_of_mem_sphere hζ hρ.ne'))
        have hFz : ContinuousOn (F z) (sphere w ρ) :=
          (hF_w z (hball_r_V hz)).continuousOn.mono
            ((sphere_subset_closedBall.trans (hcb_w_sub w hw)).trans hcb_Rρ)
        exact (hker.smul hFz).circleIntegrable hρ.le
      · have hker : Continuous (fun θ : ℝ => (1 : ℂ) / (circleMap w ρ θ - w) ^ 2) := by
          refine continuous_const.div (((continuous_circleMap w ρ).sub continuous_const).pow 2) ?_
          intro θ
          exact pow_ne_zero 2 (sub_ne_zero.mpr (circleMap_ne_center hρ.ne'))
        have hFzz : Continuous (fun θ : ℝ => F_z z (circleMap w ρ θ)) :=
          (hFz_cont_ζ z (ball_subset_closedBall hz)).comp_continuous (continuous_circleMap w ρ)
            fun θ => hcb_w_sub w hw (sphere_subset_closedBall (circleMap_mem_sphere w hρ.le θ))
        exact (hker.smul hFzz).aestronglyMeasurable
      · intro ζ hζ x hx
        rw [abs_of_pos hρ] at hζ
        have hζ' : ζ ∈ closedBall c (R + ρ) := hcb_w_sub w hw (sphere_subset_closedBall hζ)
        rw [mem_sphere, dist_eq_norm] at hζ
        rw [norm_smul, one_div, norm_inv, norm_pow, hζ]
        calc (ρ ^ 2)⁻¹ * ‖F_z x ζ‖
            ≤ (ρ ^ 2)⁻¹ * (2 * M / r) :=
              mul_le_mul_of_nonneg_left (hFz_bound x (ball_subset_closedBall hx) ζ hζ')
                (by positivity)
          _ = (2 * M / r) / ρ ^ 2 := by ring
      · exact circleIntegrable_const _ w ρ
      · intro ζ hζ x hx
        rw [abs_of_pos hρ] at hζ
        have hζU : ζ ∈ U := hcb_Rρ (hcb_w_sub w hw (sphere_subset_closedBall hζ))
        have hdx : HasDerivAt (fun u => F u ζ) (F_z x ζ) x :=
          ((hF_z ζ hζU).differentiableAt (hV.mem_nhds (hball_r_V hx))).hasDerivAt
        simpa only [smul_eq_mul] using hdx.const_mul ((1 : ℂ) / (ζ - w) ^ 2)
    exact hci.const_smul (2 * π * I : ℂ)⁻¹
  -- Continuity of `w ↦ F_wz z₀ w` on `sphere c R` (for measurability of the differentiated integrand)
  have hFwz_cont_w : ContinuousOn (fun w => F_wz z₀ w) (sphere c R) := by
    have heq : EqOn (fun w => F_wz z₀ w)
        (fun w => (2 * π * I : ℂ)⁻¹ * ∫ θ in Ioc (0 : ℝ) (2 * π),
          deriv (circleMap 0 ρ) θ *
            ((1 / (circleMap 0 ρ θ) ^ 2) * F_z z₀ (w + circleMap 0 ρ θ)))
        (sphere c R) := by
      intro w _
      dsimp only [F_wz]
      rw [smul_eq_mul]
      congr 1
      rw [circleIntegral, intervalIntegral.integral_of_le Real.two_pi_pos.le]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
      simp only [deriv_circleMap, circleMap, zero_add, add_sub_cancel_left, smul_eq_mul]
    refine ContinuousOn.congr ?_ heq
    refine continuousOn_const.mul ?_
    have hcm0_ne : ∀ θ : ℝ, circleMap 0 ρ θ ≠ 0 := fun θ => by
      simpa using circleMap_ne_center (c := (0 : ℂ)) hρ.ne' (θ := θ)
    have hker_c : Continuous (fun θ : ℝ =>
        deriv (circleMap 0 ρ) θ * (1 / (circleMap 0 ρ θ) ^ 2)) := by
      have h1 : Continuous (fun θ : ℝ => deriv (circleMap 0 ρ) θ) := by
        simp only [deriv_circleMap]; fun_prop
      have h2 : Continuous (fun θ : ℝ => (1 : ℂ) / (circleMap 0 ρ θ) ^ 2) :=
        continuous_const.div ((continuous_circleMap 0 ρ).pow 2) fun θ => pow_ne_zero 2 (hcm0_ne θ)
      exact h1.mul h2
    have hadd_mem : ∀ w ∈ sphere c R, ∀ θ : ℝ, w + circleMap 0 ρ θ ∈ closedBall c (R + ρ) := by
      intro w hw θ
      have h1 : w + circleMap 0 ρ θ ∈ sphere w ρ := by
        simpa [circleMap] using circleMap_mem_sphere w hρ.le θ
      exact hcb_w_sub w hw (sphere_subset_closedBall h1)
    refine MeasureTheory.continuousOn_of_dominated
      (bound := fun _ => ρ * ((2 * M / r) / ρ ^ 2)) ?_ ?_ ?_ ?_
    · intro w hw
      have hF_θ : Continuous (fun θ : ℝ => F_z z₀ (w + circleMap 0 ρ θ)) :=
        (hFz_cont_ζ z₀ (mem_closedBall_self hr.le)).comp_continuous
          (continuous_const.add (continuous_circleMap 0 ρ)) (hadd_mem w hw)
      have hmul : Continuous (fun θ : ℝ =>
          deriv (circleMap 0 ρ) θ * ((1 / (circleMap 0 ρ θ) ^ 2) * F_z z₀ (w + circleMap 0 ρ θ))) := by
        refine (hker_c.mul hF_θ).congr fun θ => ?_
        dsimp only [Pi.mul_apply]
        ring
      exact hmul.aestronglyMeasurable
    · intro w hw
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ _
      rw [norm_mul, norm_mul, one_div, norm_inv, norm_pow, deriv_circleMap, norm_mul, norm_I,
        mul_one, norm_circleMap_zero, abs_of_pos hρ]
      gcongr
      calc (ρ ^ 2)⁻¹ * ‖F_z z₀ (w + circleMap 0 ρ θ)‖
          ≤ (ρ ^ 2)⁻¹ * (2 * M / r) :=
            mul_le_mul_of_nonneg_left
              (hFz_bound z₀ (mem_closedBall_self hr.le) _ (hadd_mem w hw θ)) (by positivity)
        _ = (2 * M / r) / ρ ^ 2 := by ring
    · exact integrableOn_const measure_Ioc_lt_top.ne
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ _
      have hF_w' : ContinuousOn (fun w => F_z z₀ (w + circleMap 0 ρ θ)) (sphere c R) :=
        (hFz_cont_ζ z₀ (mem_closedBall_self hr.le)).comp
          (continuousOn_id.add continuousOn_const) fun w hw => hadd_mem w hw θ
      exact continuousOn_const.mul (continuousOn_const.mul hF_w')
  -- Step E: uniform lower bound `δ > 0` for `‖F z w‖` on `closedBall z₀ (r / 2) ×ˢ sphere c R`,
  -- and final differentiation under the circle integral over `C(c, R)`
  have hK'_compact : IsCompact (closedBall z₀ (r / 2) ×ˢ sphere c R) :=
    (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
  have hK'_ne : (closedBall z₀ (r / 2) ×ˢ sphere c R).Nonempty :=
    ⟨(z₀, c + (R : ℂ)), mem_closedBall_self (by positivity), add_ofReal_mem_sphere hR⟩
  have hK'_sub : closedBall z₀ (r / 2) ×ˢ sphere c R ⊆ V ×ˢ U :=
    Set.prod_mono
      ((closedBall_subset_ball (by linarith : r / 2 < r)).trans hball_r_V)
      (sphere_subset_closedBall.trans hsub)
  obtain ⟨⟨z_m, w_m⟩, hzm_mem, hmin⟩ :=
    hK'_compact.exists_isMinOn hK'_ne (hF_cont.mono hK'_sub).norm
  set δ : ℝ := ‖F z_m w_m‖
  have hδ : 0 < δ := norm_pos_iff.mpr (hsph z_m (hK'_sub hzm_mem).1 w_m hzm_mem.2)
  have hF_low : ∀ z ∈ closedBall z₀ (r / 2), ∀ w ∈ sphere c R, δ ≤ ‖F z w‖ :=
    fun z hz w hw => hmin (show (z, w) ∈ closedBall z₀ (r / 2) ×ˢ sphere c R from ⟨hz, hw⟩)
  obtain ⟨Mφ₀, hMφ₀⟩ := (isCompact_sphere c R).exists_bound_of_continuousOn hφ
  set Mφ : ℝ := max Mφ₀ 0
  have hMφ_nonneg : 0 ≤ Mφ := le_max_right _ _
  have hMφ : ∀ w ∈ sphere c R, ‖φ w‖ ≤ Mφ := fun w hw => (hMφ₀ w hw).trans (le_max_left _ _)
  -- Apply `hasDerivAt_circleIntegral_of_dominated_loc_of_deriv_le` on `s₀ := ball z₀ (r / 2)`
  let Q : ℂ → ℂ → ℂ := fun z w => φ w * (deriv (F z) w / F z w)
  let Q' : ℂ → ℂ → ℂ := fun z w =>
    φ w * ((F_wz z w * F z w - deriv (F z) w * F_z z w) / (F z w) ^ 2)
  set B : ℝ := Mφ * (((2 * M / (r * ρ)) * M + (M / ρ) * (2 * M / r)) / δ ^ 2)
  have h_ci_deriv : HasDerivAt (fun z => ∮ w in C(c, R), Q z w)
      (∮ w in C(c, R), Q' z₀ w) z₀ := by
    refine (hasDerivAt_circleIntegral_of_dominated_loc_of_deriv_le
      (F := Q) (F' := Q') (bound := fun _ => B) (s := ball z₀ (r / 2))
      (ball_mem_nhds z₀ (by positivity)) ?_ ?_ ?_ ?_ ?_ ?_).2
    · filter_upwards [ball_mem_nhds z₀ (by positivity : 0 < r / 2)] with x hx
      have hxV : x ∈ V := hball_r_V (ball_subset_ball (by linarith) hx)
      have hQ_cont : ContinuousOn (Q x) (sphere c R) :=
        hφ.mul (((hF_w x hxV).deriv hU).continuousOn.mono (sphere_subset_closedBall.trans hsub) |>.div
          ((hF_w x hxV).continuousOn.mono (sphere_subset_closedBall.trans hsub))
          (hsph x hxV))
      exact (hQ_cont.comp_continuous (continuous_circleMap c R)
        (circleMap_mem_sphere c hR.le)).aestronglyMeasurable
    · have hQ0_cont : ContinuousOn (Q z₀) (sphere c R) :=
        hφ.mul (((hF_w z₀ hz₀).deriv hU).continuousOn.mono (sphere_subset_closedBall.trans hsub) |>.div
          ((hF_w z₀ hz₀).continuousOn.mono (sphere_subset_closedBall.trans hsub))
          (hsph z₀ hz₀))
      exact hQ0_cont.circleIntegrable hR.le
    · have hQ'0_cont : ContinuousOn (Q' z₀) (sphere c R) := by
        have h1 : ContinuousOn (F z₀) (sphere c R) :=
          (hF_w z₀ hz₀).continuousOn.mono (sphere_subset_closedBall.trans hsub)
        have h2 : ContinuousOn (deriv (F z₀)) (sphere c R) :=
          ((hF_w z₀ hz₀).deriv hU).continuousOn.mono (sphere_subset_closedBall.trans hsub)
        have h3 : ContinuousOn (F_z z₀) (sphere c R) :=
          (hFz_cont_ζ z₀ (mem_closedBall_self hr.le)).mono
            (sphere_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)))
        refine hφ.mul (((hFwz_cont_w.mul h1).sub (h2.mul h3)).div (h1.pow 2) ?_)
        intro w hw
        exact pow_ne_zero 2 (hsph z₀ hz₀ w hw)
      exact (hQ'0_cont.comp_continuous (continuous_circleMap c R)
        (circleMap_mem_sphere c hR.le)).aestronglyMeasurable
    · intro w hw x hx
      rw [abs_of_pos hR] at hw
      have hx_cb2 : x ∈ closedBall z₀ (r / 2) := ball_subset_closedBall hx
      have hx_cbr : x ∈ closedBall z₀ r := closedBall_subset_closedBall (by linarith) hx_cb2
      have hx_cb2r : x ∈ closedBall z₀ (2 * r) := closedBall_subset_closedBall (by linarith) hx_cbr
      have hw_cb : w ∈ closedBall c (R + ρ) :=
        closedBall_subset_closedBall (by linarith) (sphere_subset_closedBall hw)
      dsimp only [Q', B]
      rw [norm_mul, norm_div, norm_pow]
      have hnum_le : ‖F_wz x w * F x w - deriv (F x) w * F_z x w‖ ≤
          (2 * M / (r * ρ)) * M + (M / ρ) * (2 * M / r) := by
        calc ‖F_wz x w * F x w - deriv (F x) w * F_z x w‖
            ≤ ‖F_wz x w * F x w‖ + ‖deriv (F x) w * F_z x w‖ := norm_sub_le _ _
          _ = ‖F_wz x w‖ * ‖F x w‖ + ‖deriv (F x) w‖ * ‖F_z x w‖ := by rw [norm_mul, norm_mul]
          _ ≤ (2 * M / (r * ρ)) * M + (M / ρ) * (2 * M / r) := by
              gcongr
              · exact hFwz_bound x hx_cbr w hw
              · exact hM x hx_cb2r w hw_cb
              · exact hFw_bound x hx_cbr w hw
              · exact hFz_bound x hx_cbr w hw_cb
      have hden_ge : δ ^ 2 ≤ ‖F x w‖ ^ 2 := by
        have := hF_low x hx_cb2 w hw
        nlinarith
      have hdiv_le : ‖F_wz x w * F x w - deriv (F x) w * F_z x w‖ / ‖F x w‖ ^ 2 ≤
          ((2 * M / (r * ρ)) * M + (M / ρ) * (2 * M / r)) / δ ^ 2 := by
        exact div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
      exact mul_le_mul (hMφ w hw) hdiv_le (by positivity) hMφ_nonneg
    · exact circleIntegrable_const B c R
    · intro w hw x hx
      rw [abs_of_pos hR] at hw
      have hx_br : x ∈ ball z₀ r := ball_subset_ball (by linarith) hx
      have hxV : x ∈ V := hball_r_V hx_br
      have h1 : HasDerivAt (fun u => deriv (F u) w) (F_wz x w) x := hFw_hasDeriv w hw x hx_br
      have h2 : HasDerivAt (fun u => F u w) (F_z x w) x :=
        ((hF_z w (hsub (sphere_subset_closedBall hw))).differentiableAt (hV.mem_nhds hxV)).hasDerivAt
      exact ((h1.div h2 (hsph x hxV w hw)).const_mul (φ w))
  exact (h_ci_deriv.const_smul (2 * π * I : ℂ)⁻¹).differentiableAt

/-- **Theorem 4b (Holomorphic dependence of a unique simple root)**:
let `V, U ⊆ ℂ` be open with `closedBall c R ⊆ U` (`0 < R`), and let `F : ℂ → ℂ → ℂ` be jointly
continuous on `V ×ˢ U` and separately holomorphic in each variable. If for every `z ∈ V`, `F z`
has no zeros on `sphere c R` and total zero multiplicity `1` in `ball c R`, then the unique root
map `H z := (2πi)⁻¹ ∮_{C(c, R)} w (∂_w F(z, w) / F(z, w)) dw` satisfies:
1. `∀ z ∈ V, H z ∈ ball c R ∧ F z (H z) = 0 ∧ deriv (F z) (H z) ≠ 0`,
2. `∀ z ∈ V, ∀ w ∈ ball c R, F z w = 0 → w = H z`,
3. `DifferentiableOn ℂ H V`. -/
theorem differentiableOn_unique_simple_root {F : ℂ → ℂ → ℂ} {V U : Set ℂ} {c : ℂ} {R : ℝ}
    (hV : IsOpen V) (hU : IsOpen U) (hsub : closedBall c R ⊆ U) (hR : 0 < R)
    (hF_cont : ContinuousOn (Function.uncurry F) (V ×ˢ U))
    (hF_w : ∀ z ∈ V, DifferentiableOn ℂ (F z) U)
    (hF_z : ∀ w ∈ U, DifferentiableOn ℂ (fun z => F z w) V)
    (hsph : ∀ z ∈ V, ∀ w ∈ sphere c R, F z w ≠ 0)
    (hcount : ∀ z ∈ V, zeroCount (F z) c R = 1) :
    let H : ℂ → ℂ := fun z => (2 * π * I : ℂ)⁻¹ • ∮ w in C(c, R), w * (deriv (F z) w / F z w)
    (∀ z ∈ V, H z ∈ ball c R ∧ F z (H z) = 0 ∧ deriv (F z) (H z) ≠ 0) ∧
      (∀ z ∈ V, ∀ w ∈ ball c R, F z w = 0 → w = H z) ∧
      DifferentiableOn ℂ H V := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨hmem, hzero, _, _, hderiv⟩ :=
      existsUnique_simple_root_of_zeroCount_eq_one hU hsub hR (hF_w z hz) (hsph z hz) (hcount z hz)
    exact ⟨hmem, hzero, hderiv⟩
  · intro z hz w hwB hfw
    obtain ⟨_, _, huniq, _, _⟩ :=
      existsUnique_simple_root_of_zeroCount_eq_one hU hsub hR (hF_w z hz) (hsph z hz) (hcount z hz)
    exact huniq w hwB hfw
  · exact differentiableOn_weighted_logDeriv_circleIntegral (φ := id)
      hV hU hsub hR hF_cont hF_w hF_z hsph continuousOn_id

/-- Parametric linear Rouché simple-root theorem: if `a, c₀` are holomorphic on open `V` with
`a z ≠ 0` and `c₀ z ∈ ball c R` for all `z ∈ V`, `g : ℂ → ℂ → ℂ` is jointly continuous on
`V ×ˢ U` (`U` open, `closedBall c R ⊆ U`), separately holomorphic in each variable, and
`‖g z w‖ < ‖a z * (w - c₀ z)‖` for all `z ∈ V` and `w ∈ sphere c R`, then
`F z w := a z * (w - c₀ z) + g z w` has a unique simple root `H z ∈ ball c R` for every `z ∈ V`,
given by the contour integral, and `DifferentiableOn ℂ H V`. -/
theorem differentiableOn_unique_simple_root_of_rouche_linear
    {a c₀ : ℂ → ℂ} {g : ℂ → ℂ → ℂ} {V U : Set ℂ} {c : ℂ} {R : ℝ}
    (hV : IsOpen V) (hU : IsOpen U) (hsub : closedBall c R ⊆ U) (hR : 0 < R)
    (ha : DifferentiableOn ℂ a V) (hc₀ : DifferentiableOn ℂ c₀ V)
    (ha_ne : ∀ z ∈ V, a z ≠ 0) (hc₀_mem : ∀ z ∈ V, c₀ z ∈ ball c R)
    (hg_cont : ContinuousOn (Function.uncurry g) (V ×ˢ U))
    (hg_w : ∀ z ∈ V, DifferentiableOn ℂ (g z) U)
    (hg_z : ∀ w ∈ U, DifferentiableOn ℂ (fun z => g z w) V)
    (hlt : ∀ z ∈ V, ∀ w ∈ sphere c R, ‖g z w‖ < ‖a z * (w - c₀ z)‖) :
    let F : ℂ → ℂ → ℂ := fun z w => a z * (w - c₀ z) + g z w
    let H : ℂ → ℂ := fun z => (2 * π * I : ℂ)⁻¹ • ∮ w in C(c, R), w * (deriv (F z) w / F z w)
    (∀ z ∈ V, H z ∈ ball c R ∧ F z (H z) = 0 ∧ deriv (F z) (H z) ≠ 0) ∧
      (∀ z ∈ V, ∀ w ∈ ball c R, F z w = 0 → w = H z) ∧
      DifferentiableOn ℂ H V := by
  let F : ℂ → ℂ → ℂ := fun z w => a z * (w - c₀ z) + g z w
  have hF_cont : ContinuousOn (Function.uncurry F) (V ×ˢ U) := by
    have ha_c : ContinuousOn (fun p : ℂ × ℂ => a p.1) (V ×ˢ U) :=
      ha.continuousOn.comp continuousOn_fst fun p hp => hp.1
    have hc₀_c : ContinuousOn (fun p : ℂ × ℂ => c₀ p.1) (V ×ˢ U) :=
      hc₀.continuousOn.comp continuousOn_fst fun p hp => hp.1
    exact (ha_c.mul (continuousOn_snd.sub hc₀_c)).add hg_cont
  have hF_w : ∀ z ∈ V, DifferentiableOn ℂ (F z) U := fun z hz =>
    ((differentiableOn_id.sub_const (c₀ z)).const_mul (a z)).add (hg_w z hz)
  have hF_z : ∀ w ∈ U, DifferentiableOn ℂ (fun z => F z w) V := fun w hw =>
    (ha.mul ((differentiableOn_const w).sub hc₀)).add (hg_z w hw)
  have hsph : ∀ z ∈ V, ∀ w ∈ sphere c R, F z w ≠ 0 := fun z hz =>
    sphere_ne_zero_add_of_rouche (hlt z hz)
  have hcount : ∀ z ∈ V, zeroCount (F z) c R = 1 := by
    intro z hz
    have hf₀_diff : DifferentiableOn ℂ (fun w => a z * (w - c₀ z)) U :=
      (differentiableOn_id.sub_const (c₀ z)).const_mul (a z)
    have hEq : F z = (fun w => a z * (w - c₀ z)) + g z := rfl
    rw [hEq, ← rouche_ball_zeroCount hU hsub hR hf₀_diff (hg_w z hz) (hlt z hz)]
    exact zeroCount_linear_eq_one (ha_ne z hz) (hc₀_mem z hz)
  exact differentiableOn_unique_simple_root hV hU hsub hR hF_cont hF_w hF_z hsph hcount

/-!
## 5. Riemann removable singularity helpers
-/

/-- If `f` is holomorphic on the punctured disc `ball c r \ {c}` (`r > 0`) and tends to `v`
along `𝓝[≠] c`, then updating `f` to `v` at `c` is holomorphic on `ball c r`. -/
theorem differentiableOn_removable_of_tendsto {f : ℂ → ℂ} {c v : ℂ} {r : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (ball c r \ {c})) (hv : Tendsto f (𝓝[≠] c) (𝓝 v)) :
    DifferentiableOn ℂ (Function.update f c v) (ball c r) := by
  rw [← Complex.differentiableOn_compl_singleton_and_continuousAt_iff (ball_mem_nhds c hr)]
  refine ⟨hf.congr fun z hz => Function.update_of_ne hz.2 v f, ?_⟩
  exact continuousAt_update_same.mpr hv

/-- If `f` is holomorphic on `ball c r \ {c}` (`r > 0`) and satisfies `‖f z‖ ≤ C * ‖z - c‖` on
`ball c r \ {c}`, then updating `f` to `0` at `c` is holomorphic on `ball c r`. -/
theorem differentiableOn_removable_of_bound {f : ℂ → ℂ} {c : ℂ} {r C : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (ball c r \ {c}))
    (hb : ∀ z ∈ ball c r \ {c}, ‖f z‖ ≤ C * ‖z - c‖) :
    DifferentiableOn ℂ (Function.update f c 0) (ball c r) := by
  refine differentiableOn_removable_of_tendsto hr hf ?_
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h0 : Tendsto (fun z : ℂ => C * ‖z - c‖) (𝓝[≠] c) (𝓝 0) := by
    have hsub : Tendsto (fun z : ℂ => ‖z - c‖) (𝓝[≠] c) (𝓝 0) := by
      have hc : Continuous (fun z : ℂ => ‖z - c‖) := by fun_prop
      simpa using (hc.continuousWithinAt (s := {c}ᶜ) (x := c)).tendsto
    simpa using hsub.const_mul C
  refine squeeze_zero' (Eventually.of_forall fun z => norm_nonneg (f z)) ?_ h0
  filter_upwards [inter_mem (nhdsWithin_le_nhds (ball_mem_nhds c hr)) self_mem_nhdsWithin]
    with z hz
  exact hb z hz

end P256.ClaimI.Rouche
