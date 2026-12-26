module

public import P256.Challenge
public import P256.Sanity

@[expose] public section

/-!
# The graph of a regular arc in a scaled tangent frame (sorry-free)

If `frame(γ(σ x)) = (x, Re H(x))` on `[-3T, 3T]`, where `frame` scales by `2πλ`,
rotates by `φ`, reflects if `sg = -1` and translates, then at every
`x ∈ [-1, 1]` the real second derivative `Re H''(x)` has modulus `≥ κ/(2πλ)`, and
it has one sign on `[-1, 1]`.

Proof: `h'' = σ'³ (Γ₁'Γ₂'' - Γ₂'Γ₁'')` with `Γ = frame ∘ γ`; the determinant is
`±(2πλ)² det(γ', γ'')`, and `|det(γ', γ'')| = |γ''|` because `|γ'| = 1` forces
`γ' ⊥ γ''`; finally `|σ'| = 1/|Γ₁'| ≥ 1/(2πλ)`.
-/

noncomputable section

open Real Set Complex Filter Topology

namespace P256.Assembly

/-- The tangent frame: scale by `2πλ` (the coordinates `X = 2πλx` of FL1-U §7),
rotate by `φ`, reflect if `sg = -1`, translate by `(X₀, Y₀)`. -/
def frame (lam φ sg X₀ Y₀ : ℝ) (y : E2) : ℝ × ℝ :=
  (2 * π * lam * (Real.cos φ * y 0 - Real.sin φ * y 1) - X₀,
   sg * (2 * π * lam * (Real.sin φ * y 0 + Real.cos φ * y 1)) - Y₀)

lemma coord_deriv {f : ℝ → E2} {f' : E2} {s : ℝ} (i : Fin 2) (h : HasDerivAt f f' s) :
    HasDerivAt (fun s => f s i) (f' i) s := by
  have := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).hasFDerivAt.comp_hasDerivAt s h
  exact this

lemma norm_sq_E2 (v : E2) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

set_option maxHeartbeats 1000000 in
theorem graph_curv {γ : ℝ → E2} {ℓ κ : ℝ} (hreg : IsRegularArc γ ℓ κ) {lam : ℝ} (hlam : 0 < lam)
    {φ sg X₀ Y₀ T : ℝ} (hsg : sg = 1 ∨ sg = -1) (hT : 1 ≤ T) {H : ℂ → ℂ}
    (hH : DifferentiableOn ℂ H (Metric.ball 0 (4 * T)))
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ 2 σ) (hmono : StrictMonoOn σ (Icc (-3 * T) (3 * T)))
    (hσI : ∀ x ∈ Icc (-3 * T) (3 * T), σ x ∈ Icc 0 ℓ)
    (hgraph : ∀ x ∈ Icc (-3 * T) (3 * T), frame lam φ sg X₀ Y₀ (γ (σ x)) = (x, (H x).re)) :
    (∀ x ∈ Icc (-1 : ℝ) 1, κ / (2 * π * lam) ≤ (deriv (deriv H) x).re) ∨
    (∀ x ∈ Icc (-1 : ℝ) 1, κ / (2 * π * lam) ≤ -(deriv (deriv H) x).re) := by
  obtain ⟨hC, hℓ0, _, hunit, hcurv, _⟩ := hreg
  have hκ : 0 < κ := by have := hcurv 0 ⟨le_refl 0, hℓ0.le⟩; linarith
  have hd1 : ∀ s, HasDerivAt γ (deriv γ s) s :=
    fun s => ((hC.differentiable (by norm_num)) s).hasDerivAt
  have hC1 : ContDiff ℝ 1 (deriv γ) := (contDiff_succ_iff_deriv.mp hC).2.2
  have hd2 : ∀ s, HasDerivAt (deriv γ) (deriv (deriv γ) s) s :=
    fun s => ((hC1.differentiable (by norm_num)) s).hasDerivAt
  have hσ1 : ∀ y, HasDerivAt σ (deriv σ y) y :=
    fun y => ((hσ.differentiable (by norm_num)) y).hasDerivAt
  have hσC1 : ContDiff ℝ 1 (deriv σ) := (contDiff_succ_iff_deriv.mp hσ).2.2
  have hσ2 : ∀ y, HasDerivAt (deriv σ) (deriv (deriv σ) y) y :=
    fun y => ((hσC1.differentiable (by norm_num)) y).hasDerivAt
  set K := 2 * π * lam with hK
  have hKpos : 0 < K := by positivity
  set c := Real.cos φ
  set sn := Real.sin φ
  have hcs : c ^ 2 + sn ^ 2 = 1 := by rw [add_comm]; exact Real.sin_sq_add_cos_sq φ
  have hsg2 : sg ^ 2 = 1 := by rcases hsg with h | h <;> rw [h] <;> norm_num
  -- the components of Γ = frame ∘ γ and their derivatives
  set G1 : ℝ → ℝ := fun s => K * (c * γ s 0 - sn * γ s 1) - X₀ with hG1
  set G2 : ℝ → ℝ := fun s => sg * (K * (sn * γ s 0 + c * γ s 1)) - Y₀ with hG2
  set D1 : ℝ → ℝ := fun s => K * (c * deriv γ s 0 - sn * deriv γ s 1) with hD1
  set D2 : ℝ → ℝ := fun s => sg * (K * (sn * deriv γ s 0 + c * deriv γ s 1)) with hD2
  set E1 : ℝ → ℝ := fun s => K * (c * deriv (deriv γ) s 0 - sn * deriv (deriv γ) s 1) with hE1
  set E2' : ℝ → ℝ := fun s => sg * (K * (sn * deriv (deriv γ) s 0 + c * deriv (deriv γ) s 1))
    with hE2
  have hG1d : ∀ s, HasDerivAt G1 (D1 s) s := fun s =>
    ((((coord_deriv 0 (hd1 s)).const_mul c).sub ((coord_deriv 1 (hd1 s)).const_mul sn)).const_mul
      K).sub_const X₀
  have hG2d : ∀ s, HasDerivAt G2 (D2 s) s := fun s =>
    (((((coord_deriv 0 (hd1 s)).const_mul sn).add ((coord_deriv 1 (hd1 s)).const_mul c)).const_mul
      K).const_mul sg).sub_const Y₀
  have hD1d : ∀ s, HasDerivAt D1 (E1 s) s := fun s =>
    (((coord_deriv 0 (hd2 s)).const_mul c).sub ((coord_deriv 1 (hd2 s)).const_mul sn)).const_mul K
  have hD2d : ∀ s, HasDerivAt D2 (E2' s) s := fun s =>
    ((((coord_deriv 0 (hd2 s)).const_mul sn).add ((coord_deriv 1 (hd2 s)).const_mul c)).const_mul
      K).const_mul sg
  have hfr : ∀ s, frame lam φ sg X₀ Y₀ (γ s) = (G1 s, G2 s) := fun s => rfl
  -- holomorphy of H, H', H''
  have hH1 : DifferentiableOn ℂ (deriv H) (Metric.ball 0 (4 * T)) := hH.deriv Metric.isOpen_ball
  have hH2 : DifferentiableOn ℂ (deriv (deriv H)) (Metric.ball 0 (4 * T)) :=
    hH1.deriv Metric.isOpen_ball
  have hinball : ∀ y : ℝ, |y| < 4 * T → (y : ℂ) ∈ Metric.ball (0 : ℂ) (4 * T) := by
    intro y hy; simpa [Complex.norm_real] using hy
  -- pointwise bound |Re H''(x)| ≥ κ/K on [-1, 1]
  have hbound : ∀ x ∈ Icc (-1 : ℝ) 1, κ / K ≤ |(deriv (deriv H) x).re| := by
    intro x hx
    have hxT : x ∈ Ioo (-3 * T) (3 * T) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hnhds : Ioo (-3 * T) (3 * T) ∈ 𝓝 x := Ioo_mem_nhds hxT.1 hxT.2
    set u := σ x with hu
    have huI : u ∈ Ioo 0 ℓ := by
      have h1 := hmono ⟨le_refl _, by linarith⟩ (Ioo_subset_Icc_self hxT) hxT.1
      have h2 := hmono (Ioo_subset_Icc_self hxT) ⟨by linarith, le_refl _⟩ hxT.2
      exact ⟨lt_of_le_of_lt (hσI _ ⟨le_refl _, by linarith⟩).1 h1,
        lt_of_lt_of_le h2 (hσI _ ⟨by linarith, le_refl _⟩).2⟩
    -- first component: G1 ∘ σ = id near x
    have hG1σ : (fun y => G1 (σ y)) =ᶠ[𝓝 x] fun y => y := by
      filter_upwards [hnhds] with y hy
      have := hgraph y (Ioo_subset_Icc_self hy)
      rw [hfr] at this
      exact (Prod.mk.inj this).1
    have hG2σ : (fun y => G2 (σ y)) =ᶠ[𝓝 x] fun y => (H y).re := by
      filter_upwards [hnhds] with y hy
      have := hgraph y (Ioo_subset_Icc_self hy)
      rw [hfr] at this
      exact (Prod.mk.inj this).2
    have hdG1 : ∀ y, HasDerivAt (fun y => G1 (σ y)) (D1 (σ y) * deriv σ y) y :=
      fun y => (hG1d (σ y)).comp y (hσ1 y)
    have hdG2 : ∀ y, HasDerivAt (fun y => G2 (σ y)) (D2 (σ y) * deriv σ y) y :=
      fun y => (hG2d (σ y)).comp y (hσ1 y)
    have hdd1 : HasDerivAt (fun y => D1 (σ y) * deriv σ y)
        (E1 (σ x) * deriv σ x * deriv σ x + D1 (σ x) * deriv (deriv σ) x) x :=
      ((hD1d (σ x)).comp x (hσ1 x)).mul (hσ2 x)
    have hdd2 : HasDerivAt (fun y => D2 (σ y) * deriv σ y)
        (E2' (σ x) * deriv σ x * deriv σ x + D2 (σ x) * deriv (deriv σ) x) x :=
      ((hD2d (σ x)).comp x (hσ1 x)).mul (hσ2 x)
    -- (i) D1(u) σ'(x) = 1 and E1 σ'² + D1 σ'' = 0
    have hev1 : (fun y => D1 (σ y) * deriv σ y) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
      have := hG1σ.deriv
      filter_upwards [this] with y hy
      rw [← (hdG1 y).deriv, hy, deriv_id'']
    have h1 : D1 u * deriv σ x = 1 := hev1.eq_of_nhds
    have h0 : E1 u * deriv σ x * deriv σ x + D1 u * deriv (deriv σ) x = 0 := by
      have hc0 : HasDerivAt (fun y => D1 (σ y) * deriv σ y) 0 x :=
        (hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq hev1
      exact hdd1.unique hc0
    -- (ii) Re H''(x) = E2' σ'² + D2 σ''
    have hev2 : (fun y : ℝ => (deriv H y).re) =ᶠ[𝓝 x] fun y => D2 (σ y) * deriv σ y := by
      have hnb : {y : ℝ | |y| < 4 * T} ∈ 𝓝 x := by
        apply IsOpen.mem_nhds (isOpen_lt continuous_abs continuous_const)
        show |x| < 4 * T; rw [abs_lt]; constructor <;> linarith [hx.1, hx.2]
      have := hG2σ.deriv
      filter_upwards [this, hnb] with y hy hy'
      have hHy : HasDerivAt H (deriv H y) (y : ℂ) :=
        (hH.differentiableAt (Metric.isOpen_ball.mem_nhds (hinball y hy'))).hasDerivAt
      rw [← hHy.real_of_complex.deriv, ← hy, (hdG2 y).deriv]
    have hq : (deriv (deriv H) x).re = E2' u * deriv σ x * deriv σ x + D2 u * deriv (deriv σ) x := by
      have hxb : |x| < 4 * T := by rw [abs_lt]; constructor <;> linarith [hx.1, hx.2]
      have hH'x : HasDerivAt (deriv H) (deriv (deriv H) x) (x : ℂ) :=
        (hH1.differentiableAt (Metric.isOpen_ball.mem_nhds (hinball x hxb))).hasDerivAt
      have hA := hH'x.real_of_complex
      exact hA.unique (hdd2.congr_of_eventuallyEq hev2)
    -- (iii) geometry of γ at u: |γ'| = 1, γ' ⊥ γ''
    set v0 := deriv γ u 0
    set v1 := deriv γ u 1
    set A0 := deriv (deriv γ) u 0
    set A1 := deriv (deriv γ) u 1
    have hv : v0 ^ 2 + v1 ^ 2 = 1 := by
      rw [← norm_sq_E2, hunit u (Ioo_subset_Icc_self huI)]; norm_num
    have hA : κ ^ 2 < A0 ^ 2 + A1 ^ 2 := by
      rw [← norm_sq_E2]
      have := (hcurv u (Ioo_subset_Icc_self huI)).1
      exact pow_lt_pow_left₀ this hκ.le (by norm_num)
    have horth : v0 * A0 + v1 * A1 = 0 := by
      have hN : HasDerivAt (fun s => deriv γ s 0 ^ 2 + deriv γ s 1 ^ 2)
          (2 * v0 * A0 + 2 * v1 * A1) u := by
        have := ((coord_deriv 0 (hd2 u)).pow 2).add ((coord_deriv 1 (hd2 u)).pow 2)
        convert this using 1; push_cast; ring
      have hconst : (fun s => deriv γ s 0 ^ 2 + deriv γ s 1 ^ 2) =ᶠ[𝓝 u] fun _ => (1 : ℝ) := by
        filter_upwards [Ioo_mem_nhds huI.1 huI.2] with s hs
        rw [← norm_sq_E2, hunit s (Ioo_subset_Icc_self hs)]; norm_num
      have h0' : HasDerivAt (fun s => deriv γ s 0 ^ 2 + deriv γ s 1 ^ 2) 0 u :=
        (hasDerivAt_const u (1 : ℝ)).congr_of_eventuallyEq hconst
      have := hN.unique h0'
      linarith
    have hw2 : (v0 * A1 - v1 * A0) ^ 2 = A0 ^ 2 + A1 ^ 2 := by
      have hL : (v0 * A1 - v1 * A0) ^ 2 + (v0 * A0 + v1 * A1) ^ 2 =
          (v0 ^ 2 + v1 ^ 2) * (A0 ^ 2 + A1 ^ 2) := by ring
      rw [horth, hv] at hL; linarith
    have hw : κ < |v0 * A1 - v1 * A0| := by
      by_contra hcon; push Not at hcon
      have : (v0 * A1 - v1 * A0) ^ 2 ≤ κ ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hcon 2
      linarith
    -- (iv) algebra
    have hdet : D1 u * E2' u - D2 u * E1 u = sg * K ^ 2 * (v0 * A1 - v1 * A0) := by
      simp only [hD1, hD2, hE1, hE2]
      linear_combination (sg * K ^ 2 * (v0 * A1 - v1 * A0)) * hcs
    have hD1le : |D1 u| ≤ K := by
      have hsum : D1 u ^ 2 + D2 u ^ 2 = K ^ 2 := by
        simp only [hD1, hD2]
        linear_combination K ^ 2 * (sn * v0 + c * v1) ^ 2 * hsg2 + K ^ 2 * (c ^ 2 + sn ^ 2) * hv +
          K ^ 2 * hcs
      have : D1 u ^ 2 ≤ K ^ 2 := by nlinarith [sq_nonneg (D2 u)]
      rw [← abs_of_pos hKpos]
      exact sq_le_sq.mp this
    set q := (deriv (deriv H) x).re
    set σ1 := deriv σ x
    have hqf : q = σ1 ^ 3 * (D1 u * E2' u - D2 u * E1 u) := by
      have e1 : q * (D1 u * σ1) = σ1 ^ 3 * (D1 u * E2' u - D2 u * E1 u) := by
        rw [hq]
        linear_combination (D2 u * σ1) * h0
      rw [h1, mul_one] at e1; exact e1
    have hD1pos : 0 < |D1 u| := by
      rcases eq_or_lt_of_le (abs_nonneg (D1 u)) with h | h
      · have h1' : D1 u = 0 := abs_eq_zero.mp h.symm
        rw [h1', zero_mul] at h1; norm_num at h1
      · exact h
    have hσ1 : 1 / K ≤ |σ1| := by
      have hm : |D1 u| * |σ1| = 1 := by rw [← abs_mul, h1, abs_one]
      have he : |σ1| = 1 / |D1 u| := by
        rw [eq_div_iff hD1pos.ne']; linarith
      rw [he]
      exact one_div_le_one_div_of_le hD1pos hD1le
    have hsgabs : |sg| = 1 := by rcases hsg with h | h <;> rw [h] <;> norm_num
    have habs : |q| = |σ1| ^ 3 * (K ^ 2 * |v0 * A1 - v1 * A0|) := by
      rw [hqf, hdet]
      simp only [abs_mul, abs_pow, hsgabs, abs_of_pos hKpos, one_mul]
      try ring
    rw [habs]
    have hσ13 : (1 / K) ^ 3 ≤ |σ1| ^ 3 := pow_le_pow_left₀ (by positivity) hσ1 3
    have : κ / K = (1 / K) ^ 3 * (K ^ 2 * κ) := by field_simp
    rw [this]
    have hK2 : 0 ≤ K ^ 2 * κ := by positivity
    calc (1 / K) ^ 3 * (K ^ 2 * κ) ≤ |σ1| ^ 3 * (K ^ 2 * κ) :=
          mul_le_mul_of_nonneg_right hσ13 hK2
      _ ≤ |σ1| ^ 3 * (K ^ 2 * |v0 * A1 - v1 * A0|) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw.le (sq_nonneg K))
            (pow_nonneg (abs_nonneg _) 3)
  -- one sign on [-1, 1] by the intermediate value theorem
  have hcont : ContinuousOn (fun x : ℝ => (deriv (deriv H) x).re) (Icc (-1) 1) := by
    intro x hx
    have hxb : |x| < 4 * T := by rw [abs_lt]; constructor <;> linarith [hx.1, hx.2]
    have hca : ContinuousAt (deriv (deriv H)) (x : ℂ) :=
      (hH2.differentiableAt (Metric.isOpen_ball.mem_nhds (hinball x hxb))).continuousAt
    exact (Complex.continuous_re.continuousAt.comp
      (ContinuousAt.comp (g := deriv (deriv H)) hca
        Complex.continuous_ofReal.continuousAt)).continuousWithinAt
  have hκK : 0 < κ / K := by positivity
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨x₁, hx₁, h₁⟩, ⟨x₂, hx₂, h₂⟩⟩ := hcon
  have hb₁ := hbound x₁ hx₁
  have hb₂ := hbound x₂ hx₂
  have hneg : (deriv (deriv H) x₁).re < 0 := by
    rcases le_or_gt 0 (deriv (deriv H) x₁).re with h | h
    · rw [abs_of_nonneg h] at hb₁; linarith
    · exact h
  have hpos : 0 < (deriv (deriv H) x₂).re := by
    rcases le_or_gt 0 (deriv (deriv H) x₂).re with h | h
    · rcases eq_or_lt_of_le h with h' | h'
      · rw [← h', abs_zero] at hb₂; linarith
      · exact h'
    · rw [abs_of_neg h] at hb₂; linarith
  have hsub : uIcc x₁ x₂ ⊆ Icc (-1) 1 := uIcc_subset_Icc hx₁ hx₂
  obtain ⟨y, hy, hy0⟩ := intermediate_value_uIcc (hcont.mono hsub)
    (show (0:ℝ) ∈ uIcc ((deriv (deriv H) x₁).re) ((deriv (deriv H) x₂).re) from
      mem_uIcc.mpr (Or.inl ⟨hneg.le, hpos.le⟩))
  have := hbound y (hsub hy)
  simp only at hy0
  rw [hy0, abs_zero] at this
  linarith

end P256.Assembly
