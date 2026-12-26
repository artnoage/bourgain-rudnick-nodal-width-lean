module

public import P256.Assembly
public import P256.GraphCurv

@[expose] public section

noncomputable section

open Real Set Complex Filter Topology
open P256.Assembly

namespace P256.ClaimI.GraphFrame

/-!
## Part 1: Local Tangent-Frame Coordinates, Inversion, and Graph Bounds `(C)`
-/

/-- First (tangential) coordinate of `frame lam φ 1 X₀ Y₀ (γ s)`. -/
def Xcoord (lam φ X₀ Y₀ : ℝ) (γ : ℝ → E2) (s : ℝ) : ℝ :=
  (frame lam φ 1 X₀ Y₀ (γ s)).1

/-- Second (normal) coordinate of `frame lam φ 1 X₀ Y₀ (γ s)`. -/
def Ycoord (lam φ X₀ Y₀ : ℝ) (γ : ℝ → E2) (s : ℝ) : ℝ :=
  (frame lam φ 1 X₀ Y₀ (γ s)).2

lemma frame_eq_Xcoord_Ycoord (lam φ X₀ Y₀ : ℝ) (γ : ℝ → E2) (s : ℝ) :
    frame lam φ 1 X₀ Y₀ (γ s) = (Xcoord lam φ X₀ Y₀ γ s, Ycoord lam φ X₀ Y₀ γ s) :=
  rfl

lemma contDiff_coord {γ : ℝ → E2} (hC : ContDiff ℝ 2 γ) (i : Fin 2) :
    ContDiff ℝ 2 (fun s => γ s i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).contDiff.comp hC

lemma contDiff_Xcoord {γ : ℝ → E2} (hC : ContDiff ℝ 2 γ) (lam φ X₀ Y₀ : ℝ) :
    ContDiff ℝ 2 (Xcoord lam φ X₀ Y₀ γ) := by
  unfold Xcoord frame
  exact (contDiff_const.mul ((contDiff_const.mul (contDiff_coord hC 0)).sub
    (contDiff_const.mul (contDiff_coord hC 1)))).sub contDiff_const

lemma contDiff_Ycoord {γ : ℝ → E2} (hC : ContDiff ℝ 2 γ) (lam φ X₀ Y₀ : ℝ) :
    ContDiff ℝ 2 (Ycoord lam φ X₀ Y₀ γ) := by
  unfold Ycoord frame
  exact (contDiff_const.mul (contDiff_const.mul ((contDiff_const.mul (contDiff_coord hC 0)).add
    (contDiff_const.mul (contDiff_coord hC 1))))).sub contDiff_const

lemma hasDerivAt_Xcoord {γ : ℝ → E2} (hC : ContDiff ℝ 2 γ) (lam φ X₀ Y₀ s : ℝ) :
    HasDerivAt (Xcoord lam φ X₀ Y₀ γ)
      (2 * π * lam * (Real.cos φ * deriv γ s 0 - Real.sin φ * deriv γ s 1)) s := by
  have hd : HasDerivAt γ (deriv γ s) s := ((hC.differentiable (by norm_num)) s).hasDerivAt
  unfold Xcoord frame
  exact ((((coord_deriv 0 hd).const_mul (Real.cos φ)).sub
    ((coord_deriv 1 hd).const_mul (Real.sin φ))).const_mul (2 * π * lam)).sub_const X₀

lemma hasDerivAt_Ycoord {γ : ℝ → E2} (hC : ContDiff ℝ 2 γ) (lam φ X₀ Y₀ s : ℝ) :
    HasDerivAt (Ycoord lam φ X₀ Y₀ γ)
      (2 * π * lam * (Real.sin φ * deriv γ s 0 + Real.cos φ * deriv γ s 1)) s := by
  have hd : HasDerivAt γ (deriv γ s) s := ((hC.differentiable (by norm_num)) s).hasDerivAt
  unfold Ycoord frame
  simp only [one_mul]
  exact ((((coord_deriv 0 hd).const_mul (Real.sin φ)).add
    ((coord_deriv 1 hd).const_mul (Real.cos φ))).const_mul (2 * π * lam)).sub_const Y₀

lemma deriv_Xcoord_eq {γ : ℝ → E2} (hC : ContDiff ℝ 2 γ) (lam φ X₀ Y₀ s : ℝ) :
    deriv (Xcoord lam φ X₀ Y₀ γ) s =
      2 * π * lam * (Real.cos φ * deriv γ s 0 - Real.sin φ * deriv γ s 1) :=
  (hasDerivAt_Xcoord hC lam φ X₀ Y₀ s).deriv

lemma deriv_Ycoord_eq {γ : ℝ → E2} (hC : ContDiff ℝ 2 γ) (lam φ X₀ Y₀ s : ℝ) :
    deriv (Ycoord lam φ X₀ Y₀ γ) s =
      2 * π * lam * (Real.sin φ * deriv γ s 0 + Real.cos φ * deriv γ s 1) :=
  (hasDerivAt_Ycoord hC lam φ X₀ Y₀ s).deriv

lemma Xcoord_s₀ (lam φ : ℝ) (γ : ℝ → E2) (s₀ : ℝ) :
    Xcoord lam φ (frame lam φ 1 0 0 (γ s₀)).1 (frame lam φ 1 0 0 (γ s₀)).2 γ s₀ = 0 := by
  simp [Xcoord, frame]

lemma Ycoord_s₀ (lam φ : ℝ) (γ : ℝ → E2) (s₀ : ℝ) :
    Ycoord lam φ (frame lam φ 1 0 0 (γ s₀)).1 (frame lam φ 1 0 0 (γ s₀)).2 γ s₀ = 0 := by
  simp [Ycoord, frame]

/-- Mean value bound on the tangent vector: `‖γ'(s) - γ'(s₀)‖ ≤ 2κ |s - s₀|` for `s, s₀ ∈ [0, ℓ]`. -/
lemma norm_deriv_sub_le {γ : ℝ → E2} {ℓ κ s₀ s : ℝ}
    (hreg : IsRegularArc γ ℓ κ) (hs₀ : s₀ ∈ Icc 0 ℓ) (hs : s ∈ Icc 0 ℓ) :
    ‖deriv γ s - deriv γ s₀‖ ≤ 2 * κ * |s - s₀| := by
  have hC1 : ContDiff ℝ 1 (deriv γ) := (contDiff_succ_iff_deriv.mp hreg.1).2.2
  have hd2 : ∀ t ∈ Icc 0 ℓ, HasDerivWithinAt (deriv γ) (deriv (deriv γ) t) (Icc 0 ℓ) t :=
    fun t _ => ((hC1.differentiable (by norm_num)) t).hasDerivAt.hasDerivWithinAt
  have hbd : ∀ t ∈ Icc 0 ℓ, ‖deriv (deriv γ) t‖ ≤ 2 * κ :=
    fun t ht => (hreg.2.2.2.2.1 t ht).2.le
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd2 hbd (convex_Icc 0 ℓ) hs₀ hs
  simpa [Real.norm_eq_abs] using hmvt

/-- Exact unit-vector identity for `deriv Xcoord`:
`Xcoord'(s) = 2πλ (1 - (1/2) ‖γ'(s) - γ'(s₀)‖²)`. -/
lemma deriv_Xcoord_eq_sub_sq {γ : ℝ → E2} {ℓ κ lam φ X₀ Y₀ s₀ s : ℝ}
    (hreg : IsRegularArc γ ℓ κ) (hs₀ : s₀ ∈ Icc 0 ℓ) (hs : s ∈ Icc 0 ℓ)
    (hcos : Real.cos φ = deriv γ s₀ 0) (hsin : Real.sin φ = -(deriv γ s₀ 1)) :
    deriv (Xcoord lam φ X₀ Y₀ γ) s =
      2 * π * lam * (1 - (1 / 2) * ‖deriv γ s - deriv γ s₀‖ ^ 2) := by
  rw [deriv_Xcoord_eq hreg.1, hcos, hsin]
  have hu : deriv γ s₀ 0 ^ 2 + deriv γ s₀ 1 ^ 2 = 1 := by
    rw [← norm_sq_E2, hreg.2.2.2.1 s₀ hs₀]; norm_num
  have hv : deriv γ s 0 ^ 2 + deriv γ s 1 ^ 2 = 1 := by
    rw [← norm_sq_E2, hreg.2.2.2.1 s hs]; norm_num
  have hdiff : ‖deriv γ s - deriv γ s₀‖ ^ 2 =
      (deriv γ s 0 - deriv γ s₀ 0) ^ 2 + (deriv γ s 1 - deriv γ s₀ 1) ^ 2 := by
    rw [norm_sq_E2]
    rfl
  rw [hdiff]
  congr 1
  linarith

/-- On `[0, ℓ]`, `πλ < Xcoord'(s) ≤ 2πλ`. -/
lemma deriv_Xcoord_bounds {γ : ℝ → E2} {ℓ κ lam φ X₀ Y₀ s₀ s : ℝ}
    (hreg : IsRegularArc γ ℓ κ) (hlam : 0 < lam) (hs₀ : s₀ ∈ Icc 0 ℓ) (hs : s ∈ Icc 0 ℓ)
    (hcos : Real.cos φ = deriv γ s₀ 0) (hsin : Real.sin φ = -(deriv γ s₀ 1)) :
    π * lam < deriv (Xcoord lam φ X₀ Y₀ γ) s ∧
      deriv (Xcoord lam φ X₀ Y₀ γ) s ≤ 2 * π * lam := by
  rw [deriv_Xcoord_eq_sub_sq hreg hs₀ hs hcos hsin]
  have hκ : 0 < κ := by
    have := hreg.2.2.2.2.1 0 ⟨le_refl 0, hreg.2.1.le⟩; linarith
  have hdist : |s - s₀| ≤ ℓ := by
    rw [abs_le]
    constructor <;> linarith [hs.1, hs.2, hs₀.1, hs₀.2]
  have hnorm_lt : ‖deriv γ s - deriv γ s₀‖ < 1 := by
    calc ‖deriv γ s - deriv γ s₀‖ ≤ 2 * κ * |s - s₀| := norm_deriv_sub_le hreg hs₀ hs
      _ ≤ 2 * κ * ℓ := mul_le_mul_of_nonneg_left hdist (by positivity)
      _ < 1 := hreg.2.2.2.2.2
  have hsq_lt : ‖deriv γ s - deriv γ s₀‖ ^ 2 < 1 := by
    have h0 : 0 ≤ ‖deriv γ s - deriv γ s₀‖ := norm_nonneg _
    nlinarith
  have hpi : 0 < π * lam := by positivity
  constructor
  · nlinarith
  · nlinarith [sq_nonneg ‖deriv γ s - deriv γ s₀‖]

/-- `Xcoord` is strictly increasing on `[0, ℓ]`. -/
lemma strictMonoOn_Xcoord {γ : ℝ → E2} {ℓ κ lam φ X₀ Y₀ s₀ : ℝ}
    (hreg : IsRegularArc γ ℓ κ) (hlam : 0 < lam) (hs₀ : s₀ ∈ Icc 0 ℓ)
    (hcos : Real.cos φ = deriv γ s₀ 0) (hsin : Real.sin φ = -(deriv γ s₀ 1)) :
    StrictMonoOn (Xcoord lam φ X₀ Y₀ γ) (Icc 0 ℓ) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 ℓ)
  · exact (contDiff_Xcoord hreg.1 lam φ X₀ Y₀).continuous.continuousOn
  · intro s hs
    have hs' : s ∈ Icc 0 ℓ := interior_subset hs
    have hpos : 0 < π * lam := by positivity
    linarith [(deriv_Xcoord_bounds (X₀ := X₀) (Y₀ := Y₀) hreg hlam hs₀ hs' hcos hsin).1]

/-- Lower Lipschitz bound on `Xcoord`: for `s₁, s₂ ∈ [0, ℓ]`,
`πλ |s₁ - s₂| ≤ |Xcoord s₁ - Xcoord s₂|`. -/
lemma Xcoord_slope_lower {γ : ℝ → E2} {ℓ κ lam φ X₀ Y₀ s₀ s₁ s₂ : ℝ}
    (hreg : IsRegularArc γ ℓ κ) (hlam : 0 < lam) (hs₀ : s₀ ∈ Icc 0 ℓ)
    (hs₁ : s₁ ∈ Icc 0 ℓ) (hs₂ : s₂ ∈ Icc 0 ℓ)
    (hcos : Real.cos φ = deriv γ s₀ 0) (hsin : Real.sin φ = -(deriv γ s₀ 1)) :
    π * lam * |s₁ - s₂| ≤ |Xcoord lam φ X₀ Y₀ γ s₁ - Xcoord lam φ X₀ Y₀ γ s₂| := by
  have hcont : Continuous (Xcoord lam φ X₀ Y₀ γ) := (contDiff_Xcoord hreg.1 lam φ X₀ Y₀).continuous
  have hd : ∀ t, HasDerivAt (Xcoord lam φ X₀ Y₀ γ) (deriv (Xcoord lam φ X₀ Y₀ γ) t) t :=
    fun t => (((contDiff_Xcoord hreg.1 lam φ X₀ Y₀).differentiable (by norm_num)) t).hasDerivAt
  rcases lt_trichotomy s₁ s₂ with hlt | rfl | hgt
  · have hsub : Icc s₁ s₂ ⊆ Icc 0 ℓ := Icc_subset_Icc hs₁.1 hs₂.2
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (Xcoord lam φ X₀ Y₀ γ)
      (deriv (Xcoord lam φ X₀ Y₀ γ)) hlt hcont.continuousOn (fun t _ => hd t)
    have hcI : c ∈ Icc 0 ℓ := hsub (Ioo_subset_Icc_self hc)
    have hlb := (deriv_Xcoord_bounds (X₀ := X₀) (Y₀ := Y₀) hreg hlam hs₀ hcI hcos hsin).1
    have hdiff_pos : 0 < s₂ - s₁ := sub_pos.mpr hlt
    have hval : Xcoord lam φ X₀ Y₀ γ s₂ - Xcoord lam φ X₀ Y₀ γ s₁ =
        deriv (Xcoord lam φ X₀ Y₀ γ) c * (s₂ - s₁) := by
      rw [hslope, div_mul_cancel₀ _ hdiff_pos.ne']
    have hpos_rhs : π * lam * (s₂ - s₁) < Xcoord lam φ X₀ Y₀ γ s₂ - Xcoord lam φ X₀ Y₀ γ s₁ := by
      rw [hval]; nlinarith
    rw [abs_sub_comm, abs_of_pos hdiff_pos, abs_sub_comm,
      abs_of_pos (lt_trans (by positivity) hpos_rhs)]
    exact hpos_rhs.le
  · simp
  · have hsub : Icc s₂ s₁ ⊆ Icc 0 ℓ := Icc_subset_Icc hs₂.1 hs₁.2
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (Xcoord lam φ X₀ Y₀ γ)
      (deriv (Xcoord lam φ X₀ Y₀ γ)) hgt hcont.continuousOn (fun t _ => hd t)
    have hcI : c ∈ Icc 0 ℓ := hsub (Ioo_subset_Icc_self hc)
    have hlb := (deriv_Xcoord_bounds (X₀ := X₀) (Y₀ := Y₀) hreg hlam hs₀ hcI hcos hsin).1
    have hdiff_pos : 0 < s₁ - s₂ := sub_pos.mpr hgt
    have hval : Xcoord lam φ X₀ Y₀ γ s₁ - Xcoord lam φ X₀ Y₀ γ s₂ =
        deriv (Xcoord lam φ X₀ Y₀ γ) c * (s₁ - s₂) := by
      rw [hslope, div_mul_cancel₀ _ hdiff_pos.ne']
    have hpos_rhs : π * lam * (s₁ - s₂) < Xcoord lam φ X₀ Y₀ γ s₁ - Xcoord lam φ X₀ Y₀ γ s₂ := by
      rw [hval]; nlinarith
    rw [abs_of_pos hdiff_pos, abs_of_pos (lt_trans (by positivity) hpos_rhs)]
    exact hpos_rhs.le

/-- Centered parameter bound: `πλ |s - s₀| ≤ |Xcoord s|` for all `s ∈ [0, ℓ]`. -/
lemma abs_sub_le_abs_Xcoord {γ : ℝ → E2} {ℓ κ lam φ s₀ s : ℝ}
    (hreg : IsRegularArc γ ℓ κ) (hlam : 0 < lam) (hs₀ : s₀ ∈ Icc 0 ℓ) (hs : s ∈ Icc 0 ℓ)
    (hcos : Real.cos φ = deriv γ s₀ 0) (hsin : Real.sin φ = -(deriv γ s₀ 1)) :
    π * lam * |s - s₀| ≤
      |Xcoord lam φ (frame lam φ 1 0 0 (γ s₀)).1 (frame lam φ 1 0 0 (γ s₀)).2 γ s| := by
  have h := Xcoord_slope_lower (X₀ := (frame lam φ 1 0 0 (γ s₀)).1)
    (Y₀ := (frame lam φ 1 0 0 (γ s₀)).2) hreg hlam hs₀ hs hs₀ hcos hsin
  simpa [Xcoord_s₀] using h

/-- Strict endpoint bounds: when `s₀ ∈ [ℓ/4, 3ℓ/4]` and `L = 2πλℓ`,
`Xcoord 0 < -L / 8` and `L / 8 < Xcoord ℓ`. -/
lemma Xcoord_endpoints_lt {γ : ℝ → E2} {ℓ κ lam φ s₀ : ℝ}
    (hreg : IsRegularArc γ ℓ κ) (hlam : 0 < lam) (hs₀ : s₀ ∈ Icc (ℓ / 4) (3 * ℓ / 4))
    (hcos : Real.cos φ = deriv γ s₀ 0) (hsin : Real.sin φ = -(deriv γ s₀ 1)) :
    Xcoord lam φ (frame lam φ 1 0 0 (γ s₀)).1 (frame lam φ 1 0 0 (γ s₀)).2 γ 0 <
        -(2 * π * lam * ℓ / 8) ∧
      2 * π * lam * ℓ / 8 <
        Xcoord lam φ (frame lam φ 1 0 0 (γ s₀)).1 (frame lam φ 1 0 0 (γ s₀)).2 γ ℓ := by
  set X₀ := (frame lam φ 1 0 0 (γ s₀)).1
  set Y₀ := (frame lam φ 1 0 0 (γ s₀)).2
  have hℓ0 : 0 < ℓ := hreg.2.1
  have hs₀I : s₀ ∈ Icc 0 ℓ := ⟨by linarith [hs₀.1], by linarith [hs₀.2]⟩
  have hcont : Continuous (Xcoord lam φ X₀ Y₀ γ) := (contDiff_Xcoord hreg.1 lam φ X₀ Y₀).continuous
  have hd : ∀ t, HasDerivAt (Xcoord lam φ X₀ Y₀ γ) (deriv (Xcoord lam φ X₀ Y₀ γ) t) t :=
    fun t => (((contDiff_Xcoord hreg.1 lam φ X₀ Y₀).differentiable (by norm_num)) t).hasDerivAt
  constructor
  · have hlt : (0 : ℝ) < s₀ := by linarith [hs₀.1]
    have hsub : Icc 0 s₀ ⊆ Icc 0 ℓ := Icc_subset_Icc_right hs₀I.2
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (Xcoord lam φ X₀ Y₀ γ)
      (deriv (Xcoord lam φ X₀ Y₀ γ)) hlt hcont.continuousOn (fun t _ => hd t)
    have hlb := (deriv_Xcoord_bounds (X₀ := X₀) (Y₀ := Y₀) hreg hlam hs₀I
      (hsub (Ioo_subset_Icc_self hc)) hcos hsin).1
    have hval : Xcoord lam φ X₀ Y₀ γ s₀ - Xcoord lam φ X₀ Y₀ γ 0 =
        deriv (Xcoord lam φ X₀ Y₀ γ) c * (s₀ - 0) := by
      rw [hslope, div_mul_cancel₀ _ (sub_pos.mpr hlt).ne']
    rw [Xcoord_s₀, zero_sub, sub_zero] at hval
    have hpi : 0 < π * lam := by positivity
    have h1 : π * lam * (ℓ / 4) ≤ π * lam * s₀ := mul_le_mul_of_nonneg_left hs₀.1 hpi.le
    have h2 : π * lam * s₀ < deriv (Xcoord lam φ X₀ Y₀ γ) c * s₀ :=
      mul_lt_mul_of_pos_right hlb hlt
    linarith
  · have hlt : s₀ < ℓ := by linarith [hs₀.2]
    have hsub : Icc s₀ ℓ ⊆ Icc 0 ℓ := Icc_subset_Icc_left hs₀I.1
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (Xcoord lam φ X₀ Y₀ γ)
      (deriv (Xcoord lam φ X₀ Y₀ γ)) hlt hcont.continuousOn (fun t _ => hd t)
    have hlb := (deriv_Xcoord_bounds (X₀ := X₀) (Y₀ := Y₀) hreg hlam hs₀I
      (hsub (Ioo_subset_Icc_self hc)) hcos hsin).1
    have hval : Xcoord lam φ X₀ Y₀ γ ℓ - Xcoord lam φ X₀ Y₀ γ s₀ =
        deriv (Xcoord lam φ X₀ Y₀ γ) c * (ℓ - s₀) := by
      rw [hslope, div_mul_cancel₀ _ (sub_pos.mpr hlt).ne']
    rw [Xcoord_s₀, sub_zero] at hval
    have hpi : 0 < π * lam := by positivity
    have h1 : π * lam * (ℓ / 4) ≤ π * lam * (ℓ - s₀) :=
      mul_le_mul_of_nonneg_left (by linarith [hs₀.2]) hpi.le
    have h2 : π * lam * (ℓ - s₀) < deriv (Xcoord lam φ X₀ Y₀ γ) c * (ℓ - s₀) :=
      mul_lt_mul_of_pos_right hlb (sub_pos.mpr hlt)
    linarith

/-- Normal-coordinate derivative bound on `[0, ℓ]`:
`|Ycoord'(s)| ≤ 4πλκ |s - s₀|`. -/
lemma abs_deriv_Ycoord_le {γ : ℝ → E2} {ℓ κ lam φ X₀ Y₀ s₀ s : ℝ}
    (hreg : IsRegularArc γ ℓ κ) (hlam : 0 < lam) (hs₀ : s₀ ∈ Icc 0 ℓ) (hs : s ∈ Icc 0 ℓ)
    (hcos : Real.cos φ = deriv γ s₀ 0) (hsin : Real.sin φ = -(deriv γ s₀ 1)) :
    |deriv (Ycoord lam φ X₀ Y₀ γ) s| ≤ 4 * π * lam * κ * |s - s₀| := by
  rw [deriv_Ycoord_eq hreg.1, hcos, hsin, abs_mul, abs_of_pos (by positivity : 0 < 2 * π * lam)]
  set u0 := deriv γ s₀ 0
  set u1 := deriv γ s₀ 1
  set v0 := deriv γ s 0
  set v1 := deriv γ s 1
  have hu : u0 ^ 2 + u1 ^ 2 = 1 := by
    rw [← norm_sq_E2, hreg.2.2.2.1 s₀ hs₀]; norm_num
  have hdiff : ‖deriv γ s - deriv γ s₀‖ ^ 2 = (v0 - u0) ^ 2 + (v1 - u1) ^ 2 := by
    rw [norm_sq_E2]; rfl
  have hcs : (-u1 * v0 + u0 * v1) ^ 2 ≤ ‖deriv γ s - deriv γ s₀‖ ^ 2 := by
    rw [hdiff]
    have hident : -u1 * v0 + u0 * v1 = -u1 * (v0 - u0) + u0 * (v1 - u1) := by ring
    rw [hident]
    have hlag : (-u1 * (v0 - u0) + u0 * (v1 - u1)) ^ 2 + (u0 * (v0 - u0) + u1 * (v1 - u1)) ^ 2 =
        (u0 ^ 2 + u1 ^ 2) * ((v0 - u0) ^ 2 + (v1 - u1) ^ 2) := by ring
    rw [hu, one_mul] at hlag
    nlinarith [sq_nonneg (u0 * (v0 - u0) + u1 * (v1 - u1))]
  have habs_le : |-u1 * v0 + u0 * v1| ≤ ‖deriv γ s - deriv γ s₀‖ := by
    have h0 : 0 ≤ ‖deriv γ s - deriv γ s₀‖ := norm_nonneg _
    rw [← sq_abs] at hcs
    nlinarith [abs_nonneg (-u1 * v0 + u0 * v1)]
  have hnorm : ‖deriv γ s - deriv γ s₀‖ ≤ 2 * κ * |s - s₀| := norm_deriv_sub_le hreg hs₀ hs
  have hpi : 0 < 2 * π * lam := by positivity
  calc 2 * π * lam * |-u1 * v0 + u0 * v1|
      ≤ 2 * π * lam * (2 * κ * |s - s₀|) :=
        mul_le_mul_of_nonneg_left (habs_le.trans hnorm) hpi.le
    _ = 4 * π * lam * κ * |s - s₀| := by ring

/-- Strong version of Node `(C)`: constructs the `C²` inverse `s_inv` and graph `H₀ = Ycoord ∘ s_inv`
on the full open image `U = (Xcoord 0, Xcoord ℓ) ⊇ [-L/8, L/8]`, establishing the exact bounds
`|H₀'(x)| ≤ 8 κ_sc |x|` and `|H₀(x)| ≤ 4 κ_sc x²` on all of `[-L/8, L/8]`. -/
theorem tangent_frame_graph_on_eighth {γ : ℝ → E2} {ℓ κ lam φ s₀ : ℝ}
    (hreg : IsRegularArc γ ℓ κ) (hlam : 0 < lam) (hs₀ : s₀ ∈ Icc (ℓ / 4) (3 * ℓ / 4))
    (hcos : Real.cos φ = deriv γ s₀ 0) (hsin : Real.sin φ = -(deriv γ s₀ 1)) :
    let X₀ := (frame lam φ 1 0 0 (γ s₀)).1
    let Y₀ := (frame lam φ 1 0 0 (γ s₀)).2
    let L := 2 * π * lam * ℓ
    let κ_sc := κ / (2 * π * lam)
    ∃ s_inv : ℝ → ℝ,
      let H₀ : ℝ → ℝ := fun x => Ycoord lam φ X₀ Y₀ γ (s_inv x)
      s_inv 0 = s₀ ∧
      H₀ 0 = 0 ∧
      StrictMonoOn s_inv (Icc (-(L / 8)) (L / 8)) ∧
      (∀ x ∈ Icc (-(L / 8)) (L / 8), s_inv x ∈ Ioo 0 ℓ) ∧
      (∀ x ∈ Icc (-(L / 8)) (L / 8), Xcoord lam φ X₀ Y₀ γ (s_inv x) = x) ∧
      ContDiffOn ℝ 2 s_inv (Ioo (Xcoord lam φ X₀ Y₀ γ 0) (Xcoord lam φ X₀ Y₀ γ ℓ)) ∧
      Icc (-(L / 8)) (L / 8) ⊆ Ioo (Xcoord lam φ X₀ Y₀ γ 0) (Xcoord lam φ X₀ Y₀ γ ℓ) ∧
      (∀ x ∈ Icc (-(L / 8)) (L / 8),
        deriv s_inv x = (deriv (Xcoord lam φ X₀ Y₀ γ) (s_inv x))⁻¹) ∧
      (∀ x ∈ Icc (-(L / 8)) (L / 8), 0 < deriv s_inv x ∧ deriv s_inv x ≤ (π * lam)⁻¹) ∧
      (∀ x ∈ Icc (-(L / 8)) (L / 8), frame lam φ 1 X₀ Y₀ (γ (s_inv x)) = (x, H₀ x)) ∧
      ContDiffOn ℝ 2 H₀ (Ioo (Xcoord lam φ X₀ Y₀ γ 0) (Xcoord lam φ X₀ Y₀ γ ℓ)) ∧
      (∀ x ∈ Icc (-(L / 8)) (L / 8), |deriv H₀ x| ≤ 8 * κ_sc * |x|) ∧
      (∀ x ∈ Icc (-(L / 8)) (L / 8), |H₀ x| ≤ 4 * κ_sc * x ^ 2) := by
  intro X₀ Y₀ L κ_sc
  have hℓ0 : 0 < ℓ := hreg.2.1
  have hs₀I : s₀ ∈ Icc 0 ℓ := ⟨by linarith [hs₀.1], by linarith [hs₀.2]⟩
  have hs₀_oo : s₀ ∈ Ioo 0 ℓ := ⟨by linarith [hs₀.1], by linarith [hs₀.2]⟩
  have hκ : 0 < κ := by
    have := hreg.2.2.2.2.1 0 ⟨le_refl 0, hℓ0.le⟩; linarith
  set Xf : ℝ → ℝ := Xcoord lam φ X₀ Y₀ γ with hXf_def
  set Yf : ℝ → ℝ := Ycoord lam φ X₀ Y₀ γ with hYf_def
  set U : Set ℝ := Ioo (Xf 0) (Xf ℓ) with hU_def
  have hU_open : IsOpen U := isOpen_Ioo
  have hXC2 : ContDiff ℝ 2 Xf := contDiff_Xcoord hreg.1 lam φ X₀ Y₀
  have hYC2 : ContDiff ℝ 2 Yf := contDiff_Ycoord hreg.1 lam φ X₀ Y₀
  have hXmono : StrictMonoOn Xf (Icc 0 ℓ) := strictMonoOn_Xcoord hreg hlam hs₀I hcos hsin
  have hend := Xcoord_endpoints_lt hreg hlam hs₀ hcos hsin
  have hIcc_sub_U : Icc (-(L / 8)) (L / 8) ⊆ U := by
    intro x hx
    exact ⟨lt_of_lt_of_le hend.1 hx.1, lt_of_le_of_lt hx.2 hend.2⟩
  -- Existence of a unique preimage in `(0, ℓ)` for every `x ∈ U`
  have hex : ∀ x ∈ U, ∃ s ∈ Ioo 0 ℓ, Xf s = x := by
    intro x hx
    have hmem : x ∈ Icc (Xf 0) (Xf ℓ) := Ioo_subset_Icc_self hx
    obtain ⟨s, hs, hXs⟩ := intermediate_value_Icc hℓ0.le hXC2.continuous.continuousOn hmem
    refine ⟨s, ⟨?_, ?_⟩, hXs⟩
    · rcases eq_or_lt_of_le hs.1 with rfl | hpos
      · linarith [hx.1]
      · exact hpos
    · rcases eq_or_lt_of_le hs.2 with rfl | hlt
      · linarith [hx.2]
      · exact hlt
  classical
  let s_inv : ℝ → ℝ := fun x =>
    if h : ∃ s ∈ Ioo 0 ℓ, Xf s = x then Classical.choose h else s₀
  have hs_mem : ∀ x ∈ U, s_inv x ∈ Ioo 0 ℓ := by
    intro x hx
    have h := hex x hx
    simp only [s_inv, h, ↓reduceDIte]
    exact (Classical.choose_spec h).1
  have hs_right : ∀ x ∈ U, Xf (s_inv x) = x := by
    intro x hx
    have h := hex x hx
    simp only [s_inv, h, ↓reduceDIte]
    exact (Classical.choose_spec h).2
  have hs_left : ∀ s ∈ Ioo 0 ℓ, s_inv (Xf s) = s := by
    intro s hs
    have hxU : Xf s ∈ U :=
      ⟨hXmono ⟨le_refl 0, hℓ0.le⟩ (Ioo_subset_Icc_self hs) hs.1,
       hXmono (Ioo_subset_Icc_self hs) ⟨hℓ0.le, le_refl ℓ⟩ hs.2⟩
    exact hXmono.injOn (Ioo_subset_Icc_self (hs_mem _ hxU)) (Ioo_subset_Icc_self hs)
      (hs_right _ hxU)
  have hs_zero : s_inv 0 = s₀ := by
    have h0 : Xf s₀ = 0 := Xcoord_s₀ lam φ γ s₀
    rw [← h0]
    exact hs_left s₀ hs₀_oo
  have hs_mono_U : StrictMonoOn s_inv U := by
    intro x hx y hy hxy
    by_contra hle
    push Not at hle
    have hXle : Xf (s_inv y) ≤ Xf (s_inv x) :=
      hXmono.monotoneOn (Ioo_subset_Icc_self (hs_mem y hy))
        (Ioo_subset_Icc_self (hs_mem x hx)) hle
    rw [hs_right y hy, hs_right x hx] at hXle
    linarith
  -- Lipschitz continuity and differentiability of `s_inv` on `U`
  have hs_lip : ∀ x ∈ U, ∀ y ∈ U, π * lam * |s_inv y - s_inv x| ≤ |y - x| := by
    intro x hx y hy
    have h := Xcoord_slope_lower (X₀ := X₀) (Y₀ := Y₀) hreg hlam hs₀I
      (Ioo_subset_Icc_self (hs_mem y hy)) (Ioo_subset_Icc_self (hs_mem x hx)) hcos hsin
    simpa [Xf, hs_right y hy, hs_right x hx] using h
  have hs_contAt : ∀ x ∈ U, ContinuousAt s_inv x := by
    intro x hx
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU_open x hx
    refine ⟨min r (π * lam * ε), lt_min hr (by positivity), fun y hy => ?_⟩
    have hyU : y ∈ U := hball (lt_of_lt_of_le hy (min_le_left _ _))
    have hy_lt : |y - x| < π * lam * ε := by
      simpa [Real.dist_eq] using lt_of_lt_of_le hy (min_le_right _ _)
    have h1 : π * lam * |s_inv y - s_inv x| < π * lam * ε :=
      lt_of_le_of_lt (hs_lip x hx y hyU) hy_lt
    have hpi : 0 < π * lam := by positivity
    simpa [Real.dist_eq] using lt_of_mul_lt_mul_left h1 hpi.le
  have hs_deriv : ∀ x ∈ U, HasDerivAt s_inv (deriv Xf (s_inv x))⁻¹ x := by
    intro x hx
    have hXd : HasDerivAt Xf (deriv Xf (s_inv x)) (s_inv x) :=
      ((hXC2.differentiable (by norm_num)) (s_inv x)).hasDerivAt
    have hXpos : 0 < deriv Xf (s_inv x) := by
      have hlb := (deriv_Xcoord_bounds (X₀ := X₀) (Y₀ := Y₀) hreg hlam hs₀I
        (Ioo_subset_Icc_self (hs_mem x hx)) hcos hsin).1
      have hpi : 0 < π * lam := by positivity
      linarith
    have hev : ∀ᶠ y in 𝓝 x, Xf (s_inv y) = y := by
      filter_upwards [hU_open.mem_nhds hx] with y hy
      exact hs_right y hy
    exact HasDerivAt.of_local_left_inverse (hs_contAt x hx) hXd hXpos.ne' hev
  have hs_deriv_eq : ∀ x ∈ U, deriv s_inv x = (deriv Xf (s_inv x))⁻¹ :=
    fun x hx => (hs_deriv x hx).deriv
  -- `ContDiffOn ℝ 2 s_inv U` by differentiating `x ↦ (deriv Xf (s_inv x))⁻¹` on `U`
  have hXC1 : ContDiff ℝ 1 (deriv Xf) := (contDiff_succ_iff_deriv.mp hXC2).2.2
  have hXd2 : ∀ s, HasDerivAt (deriv Xf) (deriv (deriv Xf) s) s :=
    fun s => ((hXC1.differentiable (by norm_num)) s).hasDerivAt
  have hXd2_cont : Continuous (deriv (deriv Xf)) := (contDiff_one_iff_deriv.mp hXC1).2
  have hs_deriv2 : ∀ x ∈ U, HasDerivAt (deriv s_inv)
      (-(deriv (deriv Xf) (s_inv x) * (deriv Xf (s_inv x))⁻¹) / (deriv Xf (s_inv x)) ^ 2) x := by
    intro x hx
    have hXpos : 0 < deriv Xf (s_inv x) := by
      have hlb := (deriv_Xcoord_bounds (X₀ := X₀) (Y₀ := Y₀) hreg hlam hs₀I
        (Ioo_subset_Icc_self (hs_mem x hx)) hcos hsin).1
      have hpi : 0 < π * lam := by positivity
      linarith
    have hcomp : HasDerivAt (fun y => deriv Xf (s_inv y))
        (deriv (deriv Xf) (s_inv x) * (deriv Xf (s_inv x))⁻¹) x :=
      (hXd2 (s_inv x)).comp x (hs_deriv x hx)
    have hinv : HasDerivAt (fun y => (deriv Xf (s_inv y))⁻¹)
        (-(deriv (deriv Xf) (s_inv x) * (deriv Xf (s_inv x))⁻¹) / (deriv Xf (s_inv x)) ^ 2) x :=
      hcomp.inv hXpos.ne'
    have hev : deriv s_inv =ᶠ[𝓝 x] fun y => (deriv Xf (s_inv y))⁻¹ := by
      filter_upwards [hU_open.mem_nhds hx] with y hy
      exact hs_deriv_eq y hy
    exact hinv.congr_of_eventuallyEq hev
  have hs_C2 : ContDiffOn ℝ 2 s_inv U := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen hU_open]
    refine ⟨fun x hx => (hs_deriv x hx).differentiableAt.differentiableWithinAt,
      fun h => absurd h (by decide), ?_⟩
    rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen hU_open]
    refine ⟨fun x hx => (hs_deriv2 x hx).differentiableAt.differentiableWithinAt,
      fun h => absurd h (by decide), ?_⟩
    rw [contDiffOn_zero]
    have hcont_expr : ContinuousOn
        (fun x => -(deriv (deriv Xf) (s_inv x) * (deriv Xf (s_inv x))⁻¹) /
          (deriv Xf (s_inv x)) ^ 2) U := by
      have hs_contOn : ContinuousOn s_inv U := fun x hx => (hs_contAt x hx).continuousWithinAt
      have h1 : ContinuousOn (fun x => deriv (deriv Xf) (s_inv x)) U :=
        hXd2_cont.comp_continuousOn hs_contOn
      have h2 : ContinuousOn (fun x => deriv Xf (s_inv x)) U :=
        hXC1.continuous.comp_continuousOn hs_contOn
      have hne : ∀ x ∈ U, deriv Xf (s_inv x) ≠ 0 := by
        intro x hx
        have hlb := (deriv_Xcoord_bounds (X₀ := X₀) (Y₀ := Y₀) hreg hlam hs₀I
          (Ioo_subset_Icc_self (hs_mem x hx)) hcos hsin).1
        have hpi : 0 < π * lam := by positivity
        linarith
      exact ((h1.mul (h2.inv₀ hne)).neg).div (h2.pow 2) (fun x hx => pow_ne_zero 2 (hne x hx))
    refine hcont_expr.congr fun x hx => (hs_deriv2 x hx).deriv
  -- Graph `H₀ = Yf ∘ s_inv` and exact bounds `(C)`
  set H₀ : ℝ → ℝ := fun x => Yf (s_inv x) with hH₀_def
  have hH₀_zero : H₀ 0 = 0 := by
    simp only [hH₀_def, hs_zero, hYf_def]
    exact Ycoord_s₀ lam φ γ s₀
  have hH₀_C2 : ContDiffOn ℝ 2 H₀ U := hYC2.comp_contDiffOn hs_C2
  have hH₀_deriv : ∀ x ∈ U, HasDerivAt H₀ (deriv Yf (s_inv x) * deriv s_inv x) x := by
    intro x hx
    have hYd : HasDerivAt Yf (deriv Yf (s_inv x)) (s_inv x) :=
      ((hYC2.differentiable (by norm_num)) (s_inv x)).hasDerivAt
    rw [hs_deriv_eq x hx]
    exact hYd.comp x (hs_deriv x hx)
  have hderiv_s_inv_bd : ∀ x ∈ U, 0 < deriv s_inv x ∧ deriv s_inv x ≤ (π * lam)⁻¹ := by
    intro x hx
    rw [hs_deriv_eq x hx]
    have hpi : 0 < π * lam := by positivity
    have hlb := (deriv_Xcoord_bounds (X₀ := X₀) (Y₀ := Y₀) hreg hlam hs₀I
      (Ioo_subset_Icc_self (hs_mem x hx)) hcos hsin).1
    exact ⟨inv_pos.mpr (lt_trans hpi hlb), inv_anti₀ hpi hlb.le⟩
  have hH₀_deriv_bd : ∀ x ∈ U, |deriv H₀ x| ≤ 8 * κ_sc * |x| := by
    intro x hx
    rw [(hH₀_deriv x hx).deriv, abs_mul]
    have hsxI : s_inv x ∈ Icc 0 ℓ := Ioo_subset_Icc_self (hs_mem x hx)
    have hYbd : |deriv Yf (s_inv x)| ≤ 4 * π * lam * κ * |s_inv x - s₀| :=
      abs_deriv_Ycoord_le hreg hlam hs₀I hsxI hcos hsin
    have hXbd : π * lam * |s_inv x - s₀| ≤ |x| := by
      have h := abs_sub_le_abs_Xcoord hreg hlam hs₀I hsxI hcos hsin
      change π * lam * |s_inv x - s₀| ≤ |Xf (s_inv x)| at h
      rwa [hs_right x hx] at h
    have hYbd_x : |deriv Yf (s_inv x)| ≤ 4 * κ * |x| := by
      calc |deriv Yf (s_inv x)| ≤ 4 * π * lam * κ * |s_inv x - s₀| := hYbd
        _ = 4 * κ * (π * lam * |s_inv x - s₀|) := by ring
        _ ≤ 4 * κ * |x| := mul_le_mul_of_nonneg_left hXbd (by positivity)
    have hsbd := hderiv_s_inv_bd x hx
    rw [abs_of_pos hsbd.1]
    calc |deriv Yf (s_inv x)| * deriv s_inv x
        ≤ (4 * κ * |x|) * (π * lam)⁻¹ :=
          mul_le_mul hYbd_x hsbd.2 hsbd.1.le (by positivity)
      _ = 8 * κ_sc * |x| := by
          dsimp only [κ_sc]
          field_simp
          ring
  -- `|H₀ x| ≤ 4 * κ_sc * x ^ 2` on `[-L / 8, L / 8]` by monotonicity of `4 κ_sc x² ± H₀ x`
  have hH₀_bd : ∀ x ∈ Icc (-(L / 8)) (L / 8), |H₀ x| ≤ 4 * κ_sc * x ^ 2 := by
    have hL8_pos : 0 < L / 8 := by positivity
    set g_pos : ℝ → ℝ := fun x => 4 * κ_sc * x ^ 2 - H₀ x
    set g_neg : ℝ → ℝ := fun x => 4 * κ_sc * x ^ 2 + H₀ x
    have hgp_d : ∀ x ∈ U, HasDerivAt g_pos (8 * κ_sc * x - deriv H₀ x) x := by
      intro x hx
      have hsq : HasDerivAt (fun t : ℝ => 4 * κ_sc * t ^ 2) (8 * κ_sc * x) x := by
        have := ((hasDerivAt_pow 2 x).const_mul (4 * κ_sc))
        convert this using 1; ring
      exact hsq.sub ((hH₀_deriv x hx).congr_deriv (hH₀_deriv x hx).deriv.symm)
    have hgn_d : ∀ x ∈ U, HasDerivAt g_neg (8 * κ_sc * x + deriv H₀ x) x := by
      intro x hx
      have hsq : HasDerivAt (fun t : ℝ => 4 * κ_sc * t ^ 2) (8 * κ_sc * x) x := by
        have := ((hasDerivAt_pow 2 x).const_mul (4 * κ_sc))
        convert this using 1; ring
      exact hsq.add ((hH₀_deriv x hx).congr_deriv (hH₀_deriv x hx).deriv.symm)
    have hgp0 : g_pos 0 = 0 := by simp [g_pos, hH₀_zero]
    have hgn0 : g_neg 0 = 0 := by simp [g_neg, hH₀_zero]
    have hIpos_sub : Icc 0 (L / 8) ⊆ U := fun t ht => hIcc_sub_U ⟨by linarith [ht.1], ht.2⟩
    have hIneg_sub : Icc (-(L / 8)) 0 ⊆ U := fun t ht => hIcc_sub_U ⟨ht.1, by linarith [ht.2]⟩
    have hgp_mono : MonotoneOn g_pos (Icc 0 (L / 8)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (L / 8))
      · exact fun t ht => (hgp_d t (hIpos_sub ht)).continuousAt.continuousWithinAt
      · exact fun t ht => (hgp_d t (hIpos_sub (interior_subset ht))).differentiableAt.differentiableWithinAt
      · intro t ht
        have htI : t ∈ Icc 0 (L / 8) := interior_subset ht
        rw [(hgp_d t (hIpos_sub htI)).deriv]
        have hbd := hH₀_deriv_bd t (hIpos_sub htI)
        rw [abs_of_nonneg htI.1, abs_le] at hbd
        linarith
    have hgn_mono : MonotoneOn g_neg (Icc 0 (L / 8)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (L / 8))
      · exact fun t ht => (hgn_d t (hIpos_sub ht)).continuousAt.continuousWithinAt
      · exact fun t ht => (hgn_d t (hIpos_sub (interior_subset ht))).differentiableAt.differentiableWithinAt
      · intro t ht
        have htI : t ∈ Icc 0 (L / 8) := interior_subset ht
        rw [(hgn_d t (hIpos_sub htI)).deriv]
        have hbd := hH₀_deriv_bd t (hIpos_sub htI)
        rw [abs_of_nonneg htI.1, abs_le] at hbd
        linarith
    have hgp_anti : AntitoneOn g_pos (Icc (-(L / 8)) 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc (-(L / 8)) 0)
      · exact fun t ht => (hgp_d t (hIneg_sub ht)).continuousAt.continuousWithinAt
      · exact fun t ht => (hgp_d t (hIneg_sub (interior_subset ht))).differentiableAt.differentiableWithinAt
      · intro t ht
        have htI : t ∈ Icc (-(L / 8)) 0 := interior_subset ht
        rw [(hgp_d t (hIneg_sub htI)).deriv]
        have hbd := hH₀_deriv_bd t (hIneg_sub htI)
        rw [abs_of_nonpos htI.2, abs_le] at hbd
        linarith
    have hgn_anti : AntitoneOn g_neg (Icc (-(L / 8)) 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc (-(L / 8)) 0)
      · exact fun t ht => (hgn_d t (hIneg_sub ht)).continuousAt.continuousWithinAt
      · exact fun t ht => (hgn_d t (hIneg_sub (interior_subset ht))).differentiableAt.differentiableWithinAt
      · intro t ht
        have htI : t ∈ Icc (-(L / 8)) 0 := interior_subset ht
        rw [(hgn_d t (hIneg_sub htI)).deriv]
        have hbd := hH₀_deriv_bd t (hIneg_sub htI)
        rw [abs_of_nonpos htI.2, abs_le] at hbd
        linarith
    intro x hx
    rw [abs_le]
    rcases le_total 0 x with hx0 | hx0
    · have h1 := hgp_mono ⟨le_refl 0, hL8_pos.le⟩ ⟨hx0, hx.2⟩ hx0
      have h2 := hgn_mono ⟨le_refl 0, hL8_pos.le⟩ ⟨hx0, hx.2⟩ hx0
      rw [hgp0] at h1; rw [hgn0] at h2
      dsimp only [g_pos, g_neg] at h1 h2
      constructor <;> linarith
    · have h1 := hgp_anti ⟨hx.1, hx0⟩ ⟨by linarith, le_refl 0⟩ hx0
      have h2 := hgn_anti ⟨hx.1, hx0⟩ ⟨by linarith, le_refl 0⟩ hx0
      rw [hgp0] at h1; rw [hgn0] at h2
      dsimp only [g_pos, g_neg] at h1 h2
      constructor <;> linarith
  refine ⟨s_inv, hs_zero, hH₀_zero, hs_mono_U.mono hIcc_sub_U,
    fun x hx => hs_mem x (hIcc_sub_U hx),
    fun x hx => hs_right x (hIcc_sub_U hx),
    hs_C2, hIcc_sub_U,
    fun x hx => hs_deriv_eq x (hIcc_sub_U hx),
    fun x hx => hderiv_s_inv_bd x (hIcc_sub_U hx),
    fun x hx => ?_,
    hH₀_C2,
    fun x hx => hH₀_deriv_bd x (hIcc_sub_U hx),
    hH₀_bd⟩
  rw [frame_eq_Xcoord_Ycoord]
  exact Prod.ext (hs_right x (hIcc_sub_U hx)) rfl

/-!
## Part 2: Global `ContDiff ℝ 2` Quadratic Extension off `[a, b]`
-/

/-- Global `C²` extension of a function `f` that is `C²` on an open neighborhood `U` of `[a, b]`
(`a < b`), by matching quadratic Taylor polynomials at `a` and `b`. -/
theorem extend_contDiff2_Icc_of_open {f : ℝ → ℝ} {a b : ℝ} {U : Set ℝ}
    (hab : a < b) (hU : IsOpen U) (hsub : Icc a b ⊆ U) (hf : ContDiffOn ℝ 2 f U) :
    ∃ g : ℝ → ℝ, ContDiff ℝ 2 g ∧ ∀ x ∈ Icc a b, g x = f x := by
  set f₁ : ℝ → ℝ := deriv f with hf₁_def
  set f₂ : ℝ → ℝ := deriv f₁ with hf₂_def
  -- Unpack `ContDiffOn ℝ 2 f U` into pointwise derivatives and continuity on `U`
  have h1 : DifferentiableOn ℝ f U ∧ ContDiffOn ℝ 1 f₁ U := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen hU] at hf
    exact ⟨hf.1, hf.2.2⟩
  have h2 : DifferentiableOn ℝ f₁ U ∧ ContinuousOn f₂ U := by
    have hf1 := h1.2
    rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen hU] at hf1
    exact ⟨hf1.1, contDiffOn_zero.mp hf1.2.2⟩
  have hfd : ∀ x ∈ U, HasDerivAt f (f₁ x) x :=
    fun x hx => (h1.1.differentiableAt (hU.mem_nhds hx)).hasDerivAt
  have hf₁d : ∀ x ∈ U, HasDerivAt f₁ (f₂ x) x :=
    fun x hx => (h2.1.differentiableAt (hU.mem_nhds hx)).hasDerivAt
  have haU : a ∈ U := hsub ⟨le_refl a, hab.le⟩
  have hbU : b ∈ U := hsub ⟨hab.le, le_refl b⟩
  -- Piecewise quadratic Taylor extension and its explicit 1st and 2nd derivatives
  set g : ℝ → ℝ := fun x =>
    if x < a then f a + f₁ a * (x - a) + (1 / 2) * f₂ a * (x - a) ^ 2
    else if x ≤ b then f x
    else f b + f₁ b * (x - b) + (1 / 2) * f₂ b * (x - b) ^ 2 with hg_def
  set g₁ : ℝ → ℝ := fun x =>
    if x < a then f₁ a + f₂ a * (x - a)
    else if x ≤ b then f₁ x
    else f₁ b + f₂ b * (x - b) with hg₁_def
  set g₂ : ℝ → ℝ := fun x => f₂ (max a (min x b)) with hg₂_def
  -- Polynomial derivative helpers
  have hquad_d : ∀ (c₀ c₁ c₂ c x : ℝ),
      HasDerivAt (fun y : ℝ => c₀ + c₁ * (y - c) + (1 / 2) * c₂ * (y - c) ^ 2)
        (c₁ + c₂ * (x - c)) x := by
    intro c₀ c₁ c₂ c x
    have hsub_d : HasDerivAt (fun y : ℝ => y - c) 1 x := (hasDerivAt_id x).sub_const c
    have hlin : HasDerivAt (fun y : ℝ => c₀ + c₁ * (y - c)) c₁ x := by
      have := (hsub_d.const_mul c₁).const_add c₀
      simpa using this
    have hsq : HasDerivAt (fun y : ℝ => (1 / 2) * c₂ * (y - c) ^ 2) (c₂ * (x - c)) x := by
      have := (hsub_d.pow 2).const_mul ((1 / 2) * c₂)
      convert this using 1; ring
    exact hlin.add hsq
  have hlin_d : ∀ (c₁ c₂ c x : ℝ),
      HasDerivAt (fun y : ℝ => c₁ + c₂ * (y - c)) c₂ x := by
    intro c₁ c₂ c x
    have hsub_d : HasDerivAt (fun y : ℝ => y - c) 1 x := (hasDerivAt_id x).sub_const c
    have := (hsub_d.const_mul c₂).const_add c₁
    simpa using this
  -- Value of `g` on `[a, b]`
  have hg_on : ∀ x ∈ Icc a b, g x = f x := by
    intro x hx
    simp only [hg_def, not_lt.mpr hx.1, hx.2, ↓reduceIte]
  -- Pointwise 1st derivative: `HasDerivAt g (g₁ x) x` for all `x : ℝ`
  have hgd : ∀ x : ℝ, HasDerivAt g (g₁ x) x := by
    intro x
    rcases lt_trichotomy x a with hlt | hxa | hgt_a
    · -- `x < a`
      have hev : g =ᶠ[𝓝 x] fun y => f a + f₁ a * (y - a) + (1 / 2) * f₂ a * (y - a) ^ 2 := by
        filter_upwards [isOpen_Iio.mem_nhds hlt] with y hy
        have hy' : y < a := hy
        simp only [hg_def, hy', ↓reduceIte]
      have hval : g₁ x = f₁ a + f₂ a * (x - a) := by simp only [hg₁_def, hlt, ↓reduceIte]
      rw [hval]
      exact (hquad_d (f a) (f₁ a) (f₂ a) a x).congr_of_eventuallyEq hev
    · -- `x = a`
      rw [hxa]
      have hval : g₁ a = f₁ a := by simp [hg₁_def, hab.le]
      rw [hval]
      have hleft : HasDerivWithinAt g (f₁ a) (Iic a) a := by
        have hp := (hquad_d (f a) (f₁ a) (f₂ a) a a).hasDerivWithinAt (s := Iic a)
        simp only [sub_self, mul_zero, add_zero] at hp
        refine hp.congr (fun y hy => ?_) (by simp [hg_def, hab.le])
        rcases lt_or_eq_of_le (Set.mem_Iic.mp hy) with hya | rfl
        · simp only [hg_def, hya, ↓reduceIte]
        · simp [hg_def, hab.le]
      have hright : HasDerivWithinAt g (f₁ a) (Ici a) a := by
        have hev : g =ᶠ[𝓝[Ici a] a] f := by
          filter_upwards [Icc_mem_nhdsGE hab] with y hy
          exact hg_on y hy
        exact (hfd a haU).hasDerivWithinAt.congr_of_eventuallyEq hev (hg_on a ⟨le_refl a, hab.le⟩)
      have hunion := hleft.union hright
      rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
    · rcases lt_trichotomy x b with hlt_b | hxb | hgt_b
      · -- `a < x < b`
        have hev : g =ᶠ[𝓝 x] f := by
          filter_upwards [isOpen_Ioo.mem_nhds ⟨hgt_a, hlt_b⟩] with y hy
          exact hg_on y (Ioo_subset_Icc_self hy)
        have hval : g₁ x = f₁ x := by
          simp only [hg₁_def, not_lt.mpr hgt_a.le, hlt_b.le, ↓reduceIte]
        rw [hval]
        exact (hfd x (hsub ⟨hgt_a.le, hlt_b.le⟩)).congr_of_eventuallyEq hev
      · -- `x = b`
        rw [hxb]
        have hval : g₁ b = f₁ b := by simp [hg₁_def, not_lt.mpr hab.le]
        rw [hval]
        have hleft : HasDerivWithinAt g (f₁ b) (Iic b) b := by
          have hev : g =ᶠ[𝓝[Iic b] b] f := by
            filter_upwards [Icc_mem_nhdsLE hab] with y hy
            exact hg_on y hy
          exact (hfd b hbU).hasDerivWithinAt.congr_of_eventuallyEq hev (hg_on b ⟨hab.le, le_refl b⟩)
        have hright : HasDerivWithinAt g (f₁ b) (Ici b) b := by
          have hp := (hquad_d (f b) (f₁ b) (f₂ b) b b).hasDerivWithinAt (s := Ici b)
          simp only [sub_self, mul_zero, add_zero] at hp
          refine hp.congr (fun y hy => ?_) (by simp [hg_def, not_lt.mpr hab.le])
          rcases eq_or_lt_of_le (Set.mem_Ici.mp hy) with rfl | hby
          · simp [hg_def, not_lt.mpr hab.le]
          · simp only [hg_def, not_lt.mpr (lt_trans hab hby).le, not_le.mpr hby, ↓reduceIte]
        have hunion := hleft.union hright
        rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
      · -- `b < x`
        have hev : g =ᶠ[𝓝 x] fun y => f b + f₁ b * (y - b) + (1 / 2) * f₂ b * (y - b) ^ 2 := by
          filter_upwards [isOpen_Ioi.mem_nhds hgt_b] with y hy
          have hy' : b < y := hy
          simp only [hg_def, not_lt.mpr (lt_trans hab hy').le, not_le.mpr hy', ↓reduceIte]
        have hval : g₁ x = f₁ b + f₂ b * (x - b) := by
          simp only [hg₁_def, not_lt.mpr (lt_trans hab hgt_b).le, not_le.mpr hgt_b, ↓reduceIte]
        rw [hval]
        exact (hquad_d (f b) (f₁ b) (f₂ b) b x).congr_of_eventuallyEq hev
  -- Pointwise 2nd derivative: `HasDerivAt g₁ (g₂ x) x` for all `x : ℝ`
  have hg₁_on : ∀ x ∈ Icc a b, g₁ x = f₁ x := by
    intro x hx
    simp only [hg₁_def, not_lt.mpr hx.1, hx.2, ↓reduceIte]
  have hg₁d : ∀ x : ℝ, HasDerivAt g₁ (g₂ x) x := by
    intro x
    rcases lt_trichotomy x a with hlt | hxa | hgt_a
    · -- `x < a`
      have hev : g₁ =ᶠ[𝓝 x] fun y => f₁ a + f₂ a * (y - a) := by
        filter_upwards [isOpen_Iio.mem_nhds hlt] with y hy
        have hy' : y < a := hy
        simp only [hg₁_def, hy', ↓reduceIte]
      have hval : g₂ x = f₂ a := by
        simp only [hg₂_def, min_eq_left (lt_trans hlt hab).le, max_eq_left hlt.le]
      rw [hval]
      exact (hlin_d (f₁ a) (f₂ a) a x).congr_of_eventuallyEq hev
    · -- `x = a`
      rw [hxa]
      have hval : g₂ a = f₂ a := by
        simp only [hg₂_def, min_eq_left hab.le, max_self]
      rw [hval]
      have hleft : HasDerivWithinAt g₁ (f₂ a) (Iic a) a := by
        have hp := (hlin_d (f₁ a) (f₂ a) a a).hasDerivWithinAt (s := Iic a)
        refine hp.congr (fun y hy => ?_) (by simp [hg₁_def, hab.le])
        rcases lt_or_eq_of_le (Set.mem_Iic.mp hy) with hya | rfl
        · simp only [hg₁_def, hya, ↓reduceIte]
        · simp [hg₁_def, hab.le]
      have hright : HasDerivWithinAt g₁ (f₂ a) (Ici a) a := by
        have hev : g₁ =ᶠ[𝓝[Ici a] a] f₁ := by
          filter_upwards [Icc_mem_nhdsGE hab] with y hy
          exact hg₁_on y hy
        exact (hf₁d a haU).hasDerivWithinAt.congr_of_eventuallyEq hev
          (hg₁_on a ⟨le_refl a, hab.le⟩)
      have hunion := hleft.union hright
      rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
    · rcases lt_trichotomy x b with hlt_b | hxb | hgt_b
      · -- `a < x < b`
        have hev : g₁ =ᶠ[𝓝 x] f₁ := by
          filter_upwards [isOpen_Ioo.mem_nhds ⟨hgt_a, hlt_b⟩] with y hy
          exact hg₁_on y (Ioo_subset_Icc_self hy)
        have hval : g₂ x = f₂ x := by
          simp only [hg₂_def, min_eq_left hlt_b.le, max_eq_right hgt_a.le]
        rw [hval]
        exact (hf₁d x (hsub ⟨hgt_a.le, hlt_b.le⟩)).congr_of_eventuallyEq hev
      · -- `x = b`
        rw [hxb]
        have hval : g₂ b = f₂ b := by
          simp only [hg₂_def, min_self, max_eq_right hab.le]
        rw [hval]
        have hleft : HasDerivWithinAt g₁ (f₂ b) (Iic b) b := by
          have hev : g₁ =ᶠ[𝓝[Iic b] b] f₁ := by
            filter_upwards [Icc_mem_nhdsLE hab] with y hy
            exact hg₁_on y hy
          exact (hf₁d b hbU).hasDerivWithinAt.congr_of_eventuallyEq hev
            (hg₁_on b ⟨hab.le, le_refl b⟩)
        have hright : HasDerivWithinAt g₁ (f₂ b) (Ici b) b := by
          have hp := (hlin_d (f₁ b) (f₂ b) b b).hasDerivWithinAt (s := Ici b)
          refine hp.congr (fun y hy => ?_) (by simp [hg₁_def, not_lt.mpr hab.le])
          rcases eq_or_lt_of_le (Set.mem_Ici.mp hy) with rfl | hby
          · simp [hg₁_def, not_lt.mpr hab.le]
          · simp only [hg₁_def, not_lt.mpr (lt_trans hab hby).le, not_le.mpr hby, ↓reduceIte]
        have hunion := hleft.union hright
        rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
      · -- `b < x`
        have hev : g₁ =ᶠ[𝓝 x] fun y => f₁ b + f₂ b * (y - b) := by
          filter_upwards [isOpen_Ioi.mem_nhds hgt_b] with y hy
          have hy' : b < y := hy
          simp only [hg₁_def, not_lt.mpr (lt_trans hab hy').le, not_le.mpr hy', ↓reduceIte]
        have hval : g₂ x = f₂ b := by
          simp only [hg₂_def, min_eq_right hgt_b.le, max_eq_right hab.le]
        rw [hval]
        exact (hlin_d (f₁ b) (f₂ b) b x).congr_of_eventuallyEq hev
  -- Continuity of `g₂ = f₂ ∘ (fun x => max a (min x b))`
  have hg₂_cont : Continuous g₂ := by
    refine h2.2.comp_continuous (continuous_const.max (continuous_id.min continuous_const)) ?_
    intro x
    refine hsub ⟨le_max_left a _, ?_⟩
    exact max_le hab.le (min_le_right x b)
  -- Assemble `ContDiff ℝ 2 g`
  have hdg_eq : deriv g = g₁ := funext fun x => (hgd x).deriv
  have hdg₁_eq : deriv g₁ = g₂ := funext fun x => (hg₁d x).deriv
  refine ⟨g, ?_, hg_on⟩
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun x => (hgd x).differentiableAt, fun h => absurd h (by decide), ?_⟩
  rw [hdg_eq, contDiff_one_iff_deriv, hdg₁_eq]
  exact ⟨fun x => (hg₁d x).differentiableAt, hg₂_cont⟩

/-- **Part 2 (the direct Gaussian argument §5)**: any function `f` that is `C²` on
`(a - δ, b + δ)` (`a < b`, `δ > 0`) extends to a global `ContDiff ℝ 2` function `g : ℝ → ℝ`
matching `f` on `[a, b]`. -/
theorem extend_contDiff2_Icc {f : ℝ → ℝ} {a b δ : ℝ} (hab : a < b)
    (hf : ContDiffOn ℝ 2 f (Ioo (a - δ) (b + δ))) (hδ : 0 < δ) :
    ∃ g : ℝ → ℝ, ContDiff ℝ 2 g ∧ ∀ x ∈ Icc a b, g x = f x :=
  extend_contDiff2_Icc_of_open hab isOpen_Ioo
    (fun _ hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩) hf

/-!
## Part 3: Exact `frame ↔ packet ↔ eigenfn` Bridge
-/

lemma neg_mem_freqs {lam : ℝ} (hlam : 0 ≤ lam) {p : ℤ × ℤ} (hp : p ∈ freqs lam) :
    -p ∈ freqs lam := by
  rw [mem_freqs hlam] at hp ⊢
  change ((-p.1 : ℤ) : ℝ) ^ 2 + ((-p.2 : ℤ) : ℝ) ^ 2 = lam ^ 2
  push_cast
  linarith

lemma omX_neg (lam φ : ℝ) (p : ℤ × ℤ) : omX lam φ (-p) = -omX lam φ p := by
  unfold omX
  change (Real.cos φ * ((-p.1 : ℤ) : ℝ) - Real.sin φ * ((-p.2 : ℤ) : ℝ)) / lam =
    -((Real.cos φ * (p.1 : ℝ) - Real.sin φ * (p.2 : ℝ)) / lam)
  push_cast
  ring

lemma omY_neg (lam φ sg : ℝ) (p : ℤ × ℤ) : omY lam φ sg (-p) = -omY lam φ sg p := by
  unfold omY
  change sg * (Real.sin φ * ((-p.1 : ℤ) : ℝ) + Real.cos φ * ((-p.2 : ℤ) : ℝ)) / lam =
    -(sg * (Real.sin φ * (p.1 : ℝ) + Real.cos φ * (p.2 : ℝ)) / lam)
  push_cast
  ring

/-- Inner-product invariance of the scaled rotated/reflected tangent frame:
`ω_X(p) (X + X₀) + ω_Y(p) (Y + Y₀) = 2π (p₁ y₀ + p₂ y₁)`. -/
lemma frame_phase_identity {lam φ sg X₀ Y₀ : ℝ} (hlam : 0 < lam) (hsg : sg = 1 ∨ sg = -1)
    (p : ℤ × ℤ) (y : E2) :
    (omX lam φ p * X₀ + omY lam φ sg p * Y₀) +
      (omX lam φ p * (frame lam φ sg X₀ Y₀ y).1 +
        omY lam φ sg p * (frame lam φ sg X₀ Y₀ y).2) =
      2 * π * ((p.1 : ℝ) * y 0 + (p.2 : ℝ) * y 1) := by
  have hcs : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
  rcases hsg with rfl | rfl <;>
  · unfold omX omY frame
    dsimp only
    field_simp [hlam.ne']
    linear_combination 2 * π * lam * ((p.1 : ℝ) * y 0 + (p.2 : ℝ) * y 1) * hcs

/-- **Bridge 1 (`packet_frame_eq_sum_eigen`)**: evaluating the phase-shifted `packet` at
`frame lam φ sg X₀ Y₀ y` recovers the exact exponential sum of `eigenfn` over `S`. -/
theorem packet_frame_eq_sum_eigen {lam φ sg X₀ Y₀ : ℝ} (hlam : 0 < lam)
    (hsg : sg = 1 ∨ sg = -1) (S : Finset (ℤ × ℤ)) (a : ℤ × ℤ → ℂ) (y : E2) :
    packet lam φ sg S
      (fun p => a p * cexp (I * ((omX lam φ p * X₀ + omY lam φ sg p * Y₀ : ℝ) : ℂ)))
      ((frame lam φ sg X₀ Y₀ y).1 : ℂ) ((frame lam φ sg X₀ Y₀ y).2 : ℂ) =
    ∑ p ∈ S, a p * cexp (2 * π * I * ((p.1 : ℂ) * (y 0 : ℂ) + (p.2 : ℂ) * (y 1 : ℂ))) := by
  unfold packet
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [mul_assoc, ← Complex.exp_add]
  congr 2
  have hph := frame_phase_identity (φ := φ) (X₀ := X₀) (Y₀ := Y₀) hlam hsg p y
  have hphC := congrArg (fun r : ℝ => I * (r : ℂ)) hph
  push_cast at hphC ⊢
  linear_combination hphC

/-- **Bridge 2 (general symmetric spectrum)**: for any symmetric subset `S ⊆ freqs lam`
(`∀ p ∈ S, -p ∈ S`) and real eigenfunction coefficients `IsEigenCoeff lam a`, the phase-shifted
packet is real-valued on `ℝ × ℝ`. -/
theorem packet_real_on_real_of_symm {lam φ sg X₀ Y₀ : ℝ} {a : ℤ × ℤ → ℂ}
    (ha : IsEigenCoeff lam a) {S : Finset (ℤ × ℤ)}
    (hS : ∀ p ∈ S, p ∈ freqs lam) (hSneg : ∀ p ∈ S, -p ∈ S) (x y : ℝ) :
    (packet lam φ sg S
      (fun p => a p * cexp (I * ((omX lam φ p * X₀ + omY lam φ sg p * Y₀ : ℝ) : ℂ)))
      (x : ℂ) (y : ℂ)).im = 0 := by
  set T : ℤ × ℤ → ℂ := fun p =>
    a p * cexp (I * ((omX lam φ p * X₀ + omY lam φ sg p * Y₀ : ℝ) : ℂ)) *
      cexp (I * ((omX lam φ p : ℂ) * (x : ℂ) + (omY lam φ sg p : ℂ) * (y : ℂ))) with hT_def
  have hconj_term : ∀ p ∈ S, starRingEnd ℂ (T p) = T (-p) := by
    intro p hp
    simp only [hT_def, map_mul, ← Complex.exp_conj, Complex.conj_I, Complex.conj_ofReal,
      map_add, ha p (hS p hp), omX_neg, omY_neg]
    congr 1
    · congr 2; push_cast; ring
    · congr 1; push_cast; ring
  have hconj_sum : starRingEnd ℂ (∑ p ∈ S, T p) = ∑ p ∈ S, T p := by
    rw [map_sum, Finset.sum_congr rfl hconj_term]
    exact Finset.sum_nbij (fun p => -p) (fun p hp => hSneg p hp)
      (fun _ _ _ _ h => neg_inj.mp h)
      (fun p hp => ⟨-p, hSneg p hp, neg_neg p⟩) (fun _ _ => rfl)
  have him := congrArg Complex.im hconj_sum
  simp only [Complex.conj_im] at him
  change (∑ p ∈ S, T p).im = 0
  linarith

/-- **Bridge 2a (`packet_real_on_real`)**: for `S = freqs lam` under `IsEigenCoeff lam a`, the
phase-shifted packet is real-valued on `ℝ × ℝ`. -/
theorem packet_real_on_real {lam φ sg X₀ Y₀ : ℝ} (hlam : 0 ≤ lam) {a : ℤ × ℤ → ℂ}
    (ha : IsEigenCoeff lam a) (x y : ℝ) :
    (packet lam φ sg (freqs lam)
      (fun p => a p * cexp (I * ((omX lam φ p * X₀ + omY lam φ sg p * Y₀ : ℝ) : ℂ)))
      (x : ℂ) (y : ℂ)).im = 0 :=
  packet_real_on_real_of_symm ha (fun _ hp => hp) (fun _ hp => neg_mem_freqs hlam hp) x y

/-- **Bridge 2b (`packet_real_on_real_filter`)**: for `S = (freqs lam).filter (fun p => a p ≠ 0)`
under `IsEigenCoeff lam a`, the phase-shifted packet is real-valued on `ℝ × ℝ`. -/
theorem packet_real_on_real_filter {lam φ sg X₀ Y₀ : ℝ} (hlam : 0 ≤ lam) {a : ℤ × ℤ → ℂ}
    (ha : IsEigenCoeff lam a) [DecidablePred (fun p => a p ≠ 0)] (x y : ℝ) :
    (packet lam φ sg ((freqs lam).filter (fun p => a p ≠ 0))
      (fun p => a p * cexp (I * ((omX lam φ p * X₀ + omY lam φ sg p * Y₀ : ℝ) : ℂ)))
      (x : ℂ) (y : ℂ)).im = 0 := by
  refine packet_real_on_real_of_symm ha
    (fun _ hp => (Finset.mem_filter.mp hp).1) (fun p hp => ?_) x y
  obtain ⟨hpf, hpa⟩ := Finset.mem_filter.mp hp
  refine Finset.mem_filter.mpr ⟨neg_mem_freqs hlam hpf, ?_⟩
  rw [ha p hpf]
  exact (map_ne_zero (starRingEnd ℂ)).mpr hpa

/-- Evaluating the phase-shifted packet over `freqs lam` at `frame lam φ sg X₀ Y₀ y` equals the
complexified real eigenfunction `(eigenfn lam a y : ℂ)`. -/
theorem packet_frame_eq_eigenfn_freqs {lam φ sg X₀ Y₀ : ℝ} (hlam : 0 < lam)
    (hsg : sg = 1 ∨ sg = -1) {a : ℤ × ℤ → ℂ} (ha : IsEigenCoeff lam a) (y : E2) :
    packet lam φ sg (freqs lam)
      (fun p => a p * cexp (I * ((omX lam φ p * X₀ + omY lam φ sg p * Y₀ : ℝ) : ℂ)))
      ((frame lam φ sg X₀ Y₀ y).1 : ℂ) ((frame lam φ sg X₀ Y₀ y).2 : ℂ) =
    (eigenfn lam a y : ℂ) := by
  apply Complex.ext
  · rw [Complex.ofReal_re, packet_frame_eq_sum_eigen hlam hsg]
    unfold eigenfn
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    congr 2; push_cast; ring
  · rw [Complex.ofReal_im]
    exact packet_real_on_real hlam.le ha _ _

/-- Evaluating the phase-shifted packet over any support set `S` satisfying
`∀ p, p ∈ S ↔ p ∈ freqs lam ∧ a p ≠ 0` at `frame lam φ sg X₀ Y₀ y` equals `(eigenfn lam a y : ℂ)`. -/
theorem packet_frame_eq_eigenfn_of_support {lam φ sg X₀ Y₀ : ℝ} (hlam : 0 < lam)
    (hsg : sg = 1 ∨ sg = -1) {a : ℤ × ℤ → ℂ} (ha : IsEigenCoeff lam a)
    {S : Finset (ℤ × ℤ)} (hS : ∀ p, p ∈ S ↔ p ∈ freqs lam ∧ a p ≠ 0) (y : E2) :
    packet lam φ sg S
      (fun p => a p * cexp (I * ((omX lam φ p * X₀ + omY lam φ sg p * Y₀ : ℝ) : ℂ)))
      ((frame lam φ sg X₀ Y₀ y).1 : ℂ) ((frame lam φ sg X₀ Y₀ y).2 : ℂ) =
    (eigenfn lam a y : ℂ) := by
  have hsum_eq :
      packet lam φ sg S
        (fun p => a p * cexp (I * ((omX lam φ p * X₀ + omY lam φ sg p * Y₀ : ℝ) : ℂ)))
        ((frame lam φ sg X₀ Y₀ y).1 : ℂ) ((frame lam φ sg X₀ Y₀ y).2 : ℂ) =
      packet lam φ sg (freqs lam)
        (fun p => a p * cexp (I * ((omX lam φ p * X₀ + omY lam φ sg p * Y₀ : ℝ) : ℂ)))
        ((frame lam φ sg X₀ Y₀ y).1 : ℂ) ((frame lam φ sg X₀ Y₀ y).2 : ℂ) := by
    unfold packet
    refine Finset.sum_subset (fun p hp => (hS p).mp hp |>.1) fun p hpf hpS => ?_
    have hap : a p = 0 := by
      by_contra hne
      exact hpS ((hS p).mpr ⟨hpf, hne⟩)
    simp [hap]
  rw [hsum_eq]
  exact packet_frame_eq_eigenfn_freqs hlam hsg ha y

/-- **Bridge 3 (`packet_eq_zero_of_nodal`)**: for `S = (freqs lam).filter (fun p => a p ≠ 0)` and
any nodal point `y ∈ nodalSet lam a`, the phase-shifted packet vanishes at `frame lam φ sg X₀ Y₀ y`. -/
theorem packet_eq_zero_of_nodal {lam φ sg X₀ Y₀ : ℝ} (hlam : 0 < lam)
    (hsg : sg = 1 ∨ sg = -1) {a : ℤ × ℤ → ℂ} (ha : IsEigenCoeff lam a)
    [DecidablePred (fun p => a p ≠ 0)] {y : E2} (hy : y ∈ nodalSet lam a) :
    packet lam φ sg ((freqs lam).filter (fun p => a p ≠ 0))
      (fun p => a p * cexp (I * ((omX lam φ p * X₀ + omY lam φ sg p * Y₀ : ℝ) : ℂ)))
      ((frame lam φ sg X₀ Y₀ y).1 : ℂ) ((frame lam φ sg X₀ Y₀ y).2 : ℂ) = 0 := by
  rw [packet_frame_eq_eigenfn_of_support hlam hsg ha (fun p => Finset.mem_filter) y]
  rw [show eigenfn lam a y = 0 from hy, Complex.ofReal_zero]

/-- **Bridge 4a (`frame_translate_X`)**: shifting `X₀` by `X_*` subtracts `X_*` from the first
coordinate of `frame`. -/
lemma frame_translate_X (lam φ sg X₀ Y₀ X_star : ℝ) (y : E2) :
    frame lam φ sg (X₀ + X_star) Y₀ y =
      ((frame lam φ sg X₀ Y₀ y).1 - X_star, (frame lam φ sg X₀ Y₀ y).2) := by
  simp only [frame, Prod.mk.injEq, and_true]
  ring

/-- Positive scalar normalization cancels in the `ℓ¹`-normalized packet (the direct Gaussian argument §5). -/
lemma packet_normalize_pos_mul {lam φ sg : ℝ} (J : Finset (ℤ × ℤ)) (b : ℤ × ℤ → ℂ)
    {c : ℝ} (hc : 0 < c) (z w : ℂ) :
    packet lam φ sg J
      (fun p => ((c : ℂ) * b p) / ((∑ q ∈ J, ‖(c : ℂ) * b q‖ : ℝ) : ℂ)) z w =
    packet lam φ sg J
      (fun p => b p / ((∑ q ∈ J, ‖b q‖ : ℝ) : ℂ)) z w := by
  unfold packet
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  have hsum : (∑ q ∈ J, ‖(c : ℂ) * b q‖) = c * ∑ q ∈ J, ‖b q‖ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
  rw [hsum, Complex.ofReal_mul]
  dsimp only
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  rw [mul_div_mul_left _ _ hcC]

/-- **Ready-made `§5` shifted `C²` parametrization**: combining Part 1, Part 2, and
`frame_translate_X`, if `[X_* - 3T, X_* + 3T] ⊆ (-L/8, L/8)` (`T > 0`), extends
`x ↦ s_inv (X_* + x)` off `[-3T, 3T]` to a global `ContDiff ℝ 2` parametrization `σ : ℝ → ℝ`
matching the shifted tangent frame `frame lam φ 1 (X₀ + X_*) Y₀ (γ (σ x)) = (x, H₀ (X_* + x))`
on `[-3T, 3T]`. -/
theorem shifted_graph_parametrization {γ : ℝ → E2} {ℓ lam φ s₀ X_star T : ℝ}
    {s_inv : ℝ → ℝ}
    (hT : 0 < T)
    (hs_mono : StrictMonoOn s_inv (Icc (-(2 * π * lam * ℓ / 8)) (2 * π * lam * ℓ / 8)))
    (hs_mem : ∀ x ∈ Icc (-(2 * π * lam * ℓ / 8)) (2 * π * lam * ℓ / 8), s_inv x ∈ Ioo 0 ℓ)
    (hs_frame : ∀ x ∈ Icc (-(2 * π * lam * ℓ / 8)) (2 * π * lam * ℓ / 8),
      frame lam φ 1 (frame lam φ 1 0 0 (γ s₀)).1 (frame lam φ 1 0 0 (γ s₀)).2 (γ (s_inv x)) =
        (x, Ycoord lam φ (frame lam φ 1 0 0 (γ s₀)).1 (frame lam φ 1 0 0 (γ s₀)).2 γ (s_inv x)))
    (hs_C2 : ContDiffOn ℝ 2 s_inv (Ioo (-(2 * π * lam * ℓ / 8)) (2 * π * lam * ℓ / 8)))
    (hwin_lo : -(2 * π * lam * ℓ / 8) < X_star - 3 * T)
    (hwin_hi : X_star + 3 * T < 2 * π * lam * ℓ / 8) :
    let X₀ := (frame lam φ 1 0 0 (γ s₀)).1
    let Y₀ := (frame lam φ 1 0 0 (γ s₀)).2
    ∃ σ : ℝ → ℝ,
      ContDiff ℝ 2 σ ∧
      StrictMonoOn σ (Icc (-3 * T) (3 * T)) ∧
      (∀ x ∈ Icc (-3 * T) (3 * T), σ x ∈ Icc 0 ℓ) ∧
      (∀ x ∈ Icc (-3 * T) (3 * T),
        frame lam φ 1 (X₀ + X_star) Y₀ (γ (σ x)) =
          (x, Ycoord lam φ X₀ Y₀ γ (s_inv (X_star + x)))) := by
  intro X₀ Y₀
  set L8 := 2 * π * lam * ℓ / 8
  set δ := min (X_star - 3 * T - (-L8)) (L8 - (X_star + 3 * T))
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  have hshift_C2 : ContDiffOn ℝ 2 (fun x => s_inv (X_star + x))
      (Ioo (-3 * T - δ) (3 * T + δ)) := by
    refine hs_C2.comp (contDiffOn_const.add contDiffOn_id) ?_
    intro x hx
    have hδ1 : δ ≤ X_star - 3 * T - (-L8) := min_le_left _ _
    have hδ2 : δ ≤ L8 - (X_star + 3 * T) := min_le_right _ _
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨σ, hσC2, hσeq⟩ := extend_contDiff2_Icc (a := -3 * T) (b := 3 * T)
    (by linarith) hshift_C2 hδ
  have hmap : ∀ x ∈ Icc (-3 * T) (3 * T), X_star + x ∈ Icc (-L8) L8 := fun x hx =>
    ⟨by linarith [hx.1, hwin_lo], by linarith [hx.2, hwin_hi]⟩
  refine ⟨σ, hσC2, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    rw [hσeq x hx, hσeq y hy]
    exact hs_mono (hmap x hx) (hmap y hy) (by linarith)
  · intro x hx
    rw [hσeq x hx]
    exact Ioo_subset_Icc_self (hs_mem (X_star + x) (hmap x hx))
  · intro x hx
    rw [hσeq x hx, frame_translate_X, hs_frame (X_star + x) (hmap x hx)]
    exact Prod.ext (by ring) rfl

end P256.ClaimI.GraphFrame
