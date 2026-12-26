module

public import P256.GraphCurv
public import P256.Assembly
public import P256.TwoWave

@[expose] public section

/-!
# Choosing a tangent direction without projected collisions

Each chord can exclude at most one point of an equally spaced grid in the middle half.
The argument uses only the speed and curvature inequalities of IsRegularArc.
-/

noncomputable section

open Set Filter Topology P256.Assembly

namespace P256.Selection

variable {γ : ℝ → E2} {ℓ κ : ℝ}

def projection (γ : ℝ → E2) (a b s : ℝ) : ℝ :=
  deriv γ s 0 * a + deriv γ s 1 * b

private lemma projection_deriv (h : IsRegularArc γ ℓ κ) (a b s : ℝ) :
    HasDerivAt (projection γ a b)
      (deriv (deriv γ) s 0 * a + deriv (deriv γ) s 1 * b) s := by
  have hc : ContDiff ℝ 1 (deriv γ) := (contDiff_succ_iff_deriv.mp h.1).2.2
  have hd := ((hc.differentiable (by norm_num)) s).hasDerivAt
  exact ((coord_deriv 0 hd).mul_const a).add ((coord_deriv 1 hd).mul_const b)

private lemma projection_sq (h : IsRegularArc γ ℓ κ) {a b s : ℝ}
    (hu : a ^ 2 + b ^ 2 = 1) (hs : s ∈ Ioo 0 ℓ) :
    deriv (projection γ a b) s ^ 2 =
      ‖deriv (deriv γ) s‖ ^ 2 * (1 - projection γ a b s ^ 2) := by
  obtain ⟨hc, _, _, hunit, _, _⟩ := h
  have hc' : ContDiff ℝ 1 (deriv γ) := (contDiff_succ_iff_deriv.mp hc).2.2
  have hd := ((hc'.differentiable (by norm_num)) s).hasDerivAt
  let v := deriv γ s
  let w := deriv (deriv γ) s
  have hv : v 0 ^ 2 + v 1 ^ 2 = 1 := by
    rw [← norm_sq_E2, show ‖v‖ = 1 from hunit s (Ioo_subset_Icc_self hs)]
    norm_num
  have horth : v 0 * w 0 + v 1 * w 1 = 0 := by
    have hN : HasDerivAt (fun t ↦ deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2)
        (2 * v 0 * w 0 + 2 * v 1 * w 1) s := by
      convert ((coord_deriv 0 hd).pow 2).add ((coord_deriv 1 hd).pow 2) using 1
      push_cast
      ring
    have heq : (fun t ↦ deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2) =ᶠ[𝓝 s] fun _ ↦ (1 : ℝ) := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
      rw [← norm_sq_E2, hunit t (Ioo_subset_Icc_self ht)]
      norm_num
    have hz := hN.unique ((hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq heq)
    linarith
  have hdot : (v 0 * a + v 1 * b) ^ 2 * (w 0 ^ 2 + w 1 ^ 2) +
      (w 0 * a + w 1 * b) ^ 2 * (v 0 ^ 2 + v 1 ^ 2) -
      (v 0 ^ 2 + v 1 ^ 2) * (w 0 ^ 2 + w 1 ^ 2) * (a ^ 2 + b ^ 2) =
      (v 0 * w 0 + v 1 * w 1) * (2 * (v 0 * a + v 1 * b) * (w 0 * a + w 1 * b) -
        (v 0 * w 0 + v 1 * w 1) * (a ^ 2 + b ^ 2)) := by ring
  rw [hv, hu, horth] at hdot
  have hp := ((coord_deriv 0 hd).mul_const a).add ((coord_deriv 1 hd).mul_const b)
  rw [show deriv (projection γ a b) s = w 0 * a + w 1 * b from hp.deriv, norm_sq_E2]
  change _ = (w 0 ^ 2 + w 1 ^ 2) * (1 - (v 0 * a + v 1 * b) ^ 2)
  linarith only [hdot]

private lemma projection_grid (h : IsRegularArc γ ℓ κ) {a b δ x y : ℝ}
    (hu : a ^ 2 + b ^ 2 = 1) (hd : δ ≤ 1 / 8)
    (hx : ℓ / 4 ≤ x) (hy : y ≤ 3 * ℓ / 4) (hlt : x < y)
    (hgap : 4 * δ ≤ κ * (y - x)) (hbad : |projection γ a b x| < δ) :
    δ ≤ |projection γ a b y| := by
  let f := projection γ a b
  have hℓ := h.2.1
  have hcurve := h.2.2.2.2.1
  have hκ : 0 < κ := by
    have hb := hcurve 0 ⟨le_rfl, hℓ.le⟩
    linarith [hb.1, hb.2]
  have hf : Differentiable ℝ f := fun t ↦ (projection_deriv h a b t).differentiableAt
  obtain ⟨z, hz, he⟩ := exists_deriv_eq_slope f hlt hf.continuous.continuousOn hf.differentiableOn
  obtain ⟨w, hw, hw'⟩ := exists_deriv_eq_slope f hz.1 hf.continuous.continuousOn
    hf.differentiableOn
  have hz' : z ∈ Ioo 0 ℓ := ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hwI : w ∈ Ioo 0 ℓ := ⟨by linarith [hw.1], by linarith [hw.2, hz.2]⟩
  have hupper : |deriv f w| ≤ 2 * κ := by
    have hsq := projection_sq h hu hwI
    have hwc := (hcurve w (Ioo_subset_Icc_self hwI)).2
    have he' : deriv f w ^ 2 ≤ ‖deriv (deriv γ) w‖ ^ 2 := by
      rw [hsq]
      nlinarith [mul_nonneg (sq_nonneg ‖deriv (deriv γ) w‖) (sq_nonneg (f w))]
    nlinarith [sq_abs (deriv f w), norm_nonneg (deriv (deriv γ) w)]
  have hsmall : |f z| < 3 / 4 := by
    have hstep : |f z - f x| ≤ κ * ℓ := by
      rw [← (eq_div_iff (sub_ne_zero.mpr hz.1.ne')).mp hw', abs_mul,
        abs_of_pos (sub_pos.mpr hz.1)]
      nlinarith [mul_le_mul_of_nonneg_right hupper (sub_pos.mpr hz.1).le,
        mul_le_mul_of_nonneg_left (show z - x ≤ ℓ / 2 by linarith [hz.2]) hκ.le]
    change |f x| < δ at hbad
    linarith [abs_sub_abs_le_abs_sub (f z) (f x), h.2.2.2.2.2]
  have hlower : κ / 2 ≤ |deriv f z| := by
    have hzc := (hcurve z (Ioo_subset_Icc_self hz')).1
    have hh : 1 / 4 ≤ 1 - f z ^ 2 := by
      nlinarith [sq_abs (f z), abs_nonneg (f z)]
    have hbound := mul_le_mul (pow_le_pow_left₀ hκ.le hzc.le 2) hh
      (by norm_num) (sq_nonneg _)
    have hsq : deriv f z ^ 2 = ‖deriv (deriv γ) z‖ ^ 2 * (1 - f z ^ 2) :=
      projection_sq h hu hz'
    nlinarith [sq_abs (deriv f z), abs_nonneg (deriv f z)]
  have hdiff : 2 * δ ≤ |f y - f x| := by
    rw [← (eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp he, abs_mul,
      abs_of_pos (sub_pos.mpr hlt)]
    nlinarith [mul_le_mul_of_nonneg_right hlower (sub_pos.mpr hlt).le]
  change |f x| < δ at hbad
  change δ ≤ |f y|
  linarith [abs_sub (f y) (f x)]

/-- A middle-half point simultaneously avoiding any list of m² unit directions. -/
theorem exists_grid_projection (h : IsRegularArc γ ℓ κ) {m : ℕ} (hm : 1 ≤ m)
    (a b : Fin m × Fin m → ℝ) (hu : ∀ i, a i ^ 2 + b i ^ 2 = 1) :
    ∃ s ∈ Icc (ℓ / 4) (3 * ℓ / 4), ∀ i,
      κ * ℓ / (16 * (m : ℝ) ^ 2) ≤ |projection γ (a i) (b i) s| := by
  have hℓ := h.2.1
  have hκ : 0 < κ := by
    have hb := h.2.2.2.2.1 0 ⟨le_rfl, hℓ.le⟩
    linarith [hb.1, hb.2]
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmpos : 0 < (m : ℝ) := by linarith
  let δ := κ * ℓ / (16 * (m : ℝ) ^ 2)
  let d := ℓ / (2 * (m : ℝ) ^ 2)
  let g (j : Fin (m ^ 2 + 1)) := ℓ / 4 + j.val * d
  have hd : 0 < d := by unfold d; positivity
  have hδ : δ ≤ 1 / 8 := by
    unfold δ
    rw [div_le_iff₀ (by positivity)]
    nlinarith [h.2.2.2.2.2]
  have grid_mem (j) : g j ∈ Icc (ℓ / 4) (3 * ℓ / 4) := by
    constructor
    · exact le_add_of_nonneg_right (by positivity)
    · have hlim : (j.val : ℝ) ≤ (m : ℝ) ^ 2 := by
        exact_mod_cast Nat.le_of_lt_succ j.isLt
      have he : (m : ℝ) ^ 2 * d = ℓ / 2 := by unfold d; field_simp
      unfold g
      linarith [mul_le_mul_of_nonneg_right hlim hd.le]
  by_contra hn
  push Not at hn
  choose bad hbad using fun j ↦ hn (g j) (grid_mem j)
  have hc : Fintype.card (Fin m × Fin m) < Fintype.card (Fin (m ^ 2 + 1)) := by
    simp [sq]
  have hlt : ∀ i j, i < j → bad i ≠ bad j := by
    intro i j hij he
    have hs : (i.val : ℝ) + 1 ≤ j.val := by
      exact_mod_cast (show i.val + 1 ≤ j.val from hij)
    have hstep : d ≤ g j - g i := by
      unfold g
      linarith [mul_le_mul_of_nonneg_right hs hd.le]
    have hgap : 4 * δ ≤ κ * (g j - g i) := by
      have hkey : 8 * δ = κ * d := by unfold δ d; field_simp; ring
      nlinarith [mul_le_mul_of_nonneg_left hstep hκ.le, mul_pos hκ hd]
    have hi := projection_grid h (hu (bad i)) hδ (grid_mem i).1 (grid_mem j).2
      (show g i < g j by linarith) hgap (hbad i)
    rw [he] at hi
    exact (hbad j).not_ge hi
  obtain ⟨i, j, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt bad hc
  rcases hne.lt_or_gt with hij | hij
  · exact hlt _ _ hij he
  · exact hlt _ _ hij he.symm

private lemma tangent_angle (v : E2) (hv : ‖v‖ = 1) :
    ∃ φ : ℝ, Real.cos φ = v 0 ∧ Real.sin φ = -v 1 := by
  let z : ℂ := ⟨v 0, -v 1⟩
  have hz : ‖z‖ = 1 := by
    have hh : ‖z‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      change v 0 * v 0 + -v 1 * -v 1 = 1
      rw [neg_mul_neg, ← sq, ← sq, ← norm_sq_E2, hv]
      norm_num
    nlinarith [norm_nonneg z]
  refine ⟨z.arg, ?_, ?_⟩
  · simpa only [hz, one_mul] using Complex.norm_mul_cos_arg z
  · simpa only [hz, one_mul] using Complex.norm_mul_sin_arg z

/-- Estimate (B) in physical arc parameters. The second bound feeds moment inversion. -/
theorem exists_projected_centre (h : IsRegularArc γ ℓ κ) {m : ℕ} (hm : 1 ≤ m)
    {lam : ℝ} (hlam : 0 < lam) (p : Fin m → ℤ × ℤ) (hp : Function.Injective p) :
    let δ := κ * ℓ / (16 * (m : ℝ) ^ 2)
    ∃ (s : ℝ) (φ : ℝ), s ∈ Icc (ℓ / 4) (3 * ℓ / 4) ∧
      Real.cos φ = deriv γ s 0 ∧ Real.sin φ = -deriv γ s 1 ∧
      ∀ i j, i ≠ j →
        δ * Real.sqrt ((omX lam φ (p i) - omX lam φ (p j)) ^ 2 +
          (omY lam φ 1 (p i) - omY lam φ 1 (p j)) ^ 2) ≤
          |omX lam φ (p i) - omX lam φ (p j)| ∧
        1 / (lam / δ) ≤ |omX lam φ (p i) - omX lam φ (p j)| := by
  intro δ
  have hℓ := h.2.1
  have hκ : 0 < κ := by
    have hb := h.2.2.2.2.1 0 ⟨le_rfl, hℓ.le⟩
    linarith [hb.1, hb.2]
  have hmpos : 0 < m := hm
  have hδ : 0 < δ := by unfold δ; positivity
  let x (k : Fin m × Fin m) := ((p k.1).1 : ℝ) - (p k.2).1
  let y (k : Fin m × Fin m) := ((p k.1).2 : ℝ) - (p k.2).2
  let r (k) := Real.sqrt (x k ^ 2 + y k ^ 2)
  have hr (k : Fin m × Fin m) (hk : k.1 ≠ k.2) : 1 ≤ r k := by
    have hsep : (1 : ℝ) ≤ x k ^ 2 + y k ^ 2 := P256.TwoWave.int_sep (hp.ne hk)
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hsep
  let a (k : Fin m × Fin m) := if k.1 = k.2 then 1 else x k / r k
  let b (k : Fin m × Fin m) := if k.1 = k.2 then 0 else y k / r k
  have hu (k) : a k ^ 2 + b k ^ 2 = 1 := by
    by_cases hk : k.1 = k.2
    · simp [a, b, hk]
    have hn : 0 < r k := zero_lt_one.trans_le (hr k hk)
    simp only [a, b, ite_eq_right hk, div_pow, ← add_div]
    rw [div_eq_iff (by positivity), one_mul]
    exact (Real.sq_sqrt (by positivity)).symm
  obtain ⟨s, hs, hgood⟩ := exists_grid_projection h hm a b hu
  have hunit := h.2.2.2.1 s ⟨by linarith [hs.1], by linarith [hs.2]⟩
  obtain ⟨φ, hc, hsin⟩ := tangent_angle _ hunit
  refine ⟨s, φ, hs, hc, hsin, ?_⟩
  intro i j hij
  let k := (i, j)
  have hk : k.1 ≠ k.2 := hij
  have hrk : 0 < r k := zero_lt_one.trans_le (hr k hk)
  let dx := omX lam φ (p i) - omX lam φ (p j)
  let dy := omY lam φ 1 (p i) - omY lam φ 1 (p j)
  have hdx : dx = projection γ (a k) (b k) s * (r k / lam) := by
    unfold projection
    simp only [a, b, ite_eq_right hk, dx, omX, hc, hsin]
    field_simp
    unfold x y k
    ring
  have he : δ * (r k / lam) ≤ |dx| := by
    rw [hdx, abs_mul, abs_of_pos (div_pos hrk hlam)]
    exact mul_le_mul_of_nonneg_right (hgood k) (by positivity)
  have heq : dx ^ 2 + dy ^ 2 = (r k / lam) ^ 2 := by
    rw [div_pow (r k), show (r k) ^ 2 = x k ^ 2 + y k ^ 2 from
      Real.sq_sqrt (by positivity)]
    unfold dx dy omX omY x y k
    field_simp
    linear_combination
      (((p i).1 - (p j).1 : ℝ) ^ 2 + ((p i).2 - (p j).2 : ℝ) ^ 2) *
        Real.sin_sq_add_cos_sq φ
  constructor
  · change δ * Real.sqrt (dx ^ 2 + dy ^ 2) ≤ |dx|
    rwa [heq, Real.sqrt_sq (by positivity)]
  · refine le_trans ?_ he
    rw [one_div_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right hδ.le (hr k hk)) hlam.le

end P256.Selection
