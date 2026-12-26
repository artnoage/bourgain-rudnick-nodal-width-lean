module

public import P256.Moments
public import P256.Submean
public import P256.Assembly
public import P256.TwoWave
public import P256.ClaimI.DivisorBound

@[expose] public section

noncomputable section

open Real Complex Metric Set Filter MeasureTheory Finset Topology
open P256.Assembly

namespace P256.ClaimI.SpectralCut

/-! ### Frequency geometry helpers -/

/-- Complex direction `ω_X + i ω_Y` of a lattice point `p` in the rotated/reflected frame. -/
def omComplex (lam φ sg : ℝ) (p : ℤ × ℤ) : ℂ :=
  (omX lam φ p : ℂ) + I * (omY lam φ sg p : ℂ)

lemma omComplex_re (lam φ sg : ℝ) (p : ℤ × ℤ) :
    (omComplex lam φ sg p).re = omX lam φ p := by
  simp [omComplex]

lemma omComplex_im (lam φ sg : ℝ) (p : ℤ × ℤ) :
    (omComplex lam φ sg p).im = omY lam φ sg p := by
  simp [omComplex]

/-- Every frequency `p ∈ freqs lam` maps to a unit vector `(omX, omY)`. -/
lemma omX_sq_add_omY_sq {lam φ sg : ℝ} (hlam : 0 < lam) (hsg : sg = 1 ∨ sg = -1)
    {p : ℤ × ℤ} (hp : p ∈ freqs lam) :
    (omX lam φ p) ^ 2 + (omY lam φ sg p) ^ 2 = 1 := by
  have hfreq : (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 = lam ^ 2 := (mem_freqs hlam.le p).mp hp
  have hsg2 : sg ^ 2 = 1 := by rcases hsg with rfl | rfl <;> norm_num
  have hsc := Real.sin_sq_add_cos_sq φ
  unfold omX omY
  rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (by positivity)]
  rw [mul_pow, hsg2, one_mul, ← hfreq]
  linear_combination ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) * hsc

lemma abs_omX_le_one {lam φ sg : ℝ} (hlam : 0 < lam) (hsg : sg = 1 ∨ sg = -1)
    {p : ℤ × ℤ} (hp : p ∈ freqs lam) :
    |omX lam φ p| ≤ 1 := by
  have h := omX_sq_add_omY_sq (φ := φ) hlam hsg hp
  exact P256.TwoWave.abs_le_one_of_sq (by linarith : (omY lam φ sg p) ^ 2 + (omX lam φ p) ^ 2 = 1)

lemma abs_omY_le_one {lam φ sg : ℝ} (hlam : 0 < lam) (hsg : sg = 1 ∨ sg = -1)
    {p : ℤ × ℤ} (hp : p ∈ freqs lam) :
    |omY lam φ sg p| ≤ 1 :=
  P256.TwoWave.abs_le_one_of_sq (omX_sq_add_omY_sq hlam hsg hp)

lemma norm_omComplex_eq_one {lam φ sg : ℝ} (hlam : 0 < lam) (hsg : sg = 1 ∨ sg = -1)
    {p : ℤ × ℤ} (hp : p ∈ freqs lam) :
    ‖omComplex lam φ sg p‖ = 1 := by
  have hsq : ‖omComplex lam φ sg p‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply, omComplex_re, omComplex_im, ← sq, ← sq]
    exact omX_sq_add_omY_sq hlam hsg hp
  have hnonneg : 0 ≤ ‖omComplex lam φ sg p‖ := norm_nonneg _
  nlinarith

/-- Distinct lattice points are separated by at least `1 / lam` in the complex direction map. -/
lemma omComplex_sep {lam φ sg : ℝ} (hlam : 0 < lam) (hsg : sg = 1 ∨ sg = -1)
    {p q : ℤ × ℤ} (hpq : p ≠ q) :
    1 / lam ≤ ‖omComplex lam φ sg p - omComplex lam φ sg q‖ := by
  have hsg2 : sg ^ 2 = 1 := by rcases hsg with rfl | rfl <;> norm_num
  have hsc := Real.sin_sq_add_cos_sq φ
  have hint := P256.TwoWave.int_sep hpq
  have hsq : (1 / lam) ^ 2 ≤ ‖omComplex lam φ sg p - omComplex lam φ sg q‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [sub_re, sub_im, omComplex_re, omComplex_im, ← sq]
    have e : (omX lam φ p - omX lam φ q) ^ 2 + (omY lam φ sg p - omY lam φ sg q) ^ 2 =
        (((p.1 : ℝ) - q.1) ^ 2 + ((p.2 : ℝ) - q.2) ^ 2) / lam ^ 2 := by
      unfold omX omY
      field_simp [hlam.ne']
      rw [hsg2, one_mul]
      linear_combination (((p.1 : ℝ) - q.1) ^ 2 + ((p.2 : ℝ) - q.2) ^ 2) * hsc
    rw [e, div_pow, one_pow]
    exact div_le_div_of_nonneg_right hint (by positivity)
  have hnonneg : 0 ≤ ‖omComplex lam φ sg p - omComplex lam φ sg q‖ := norm_nonneg _
  nlinarith [div_nonneg zero_le_one hlam.le]

/-! ### Part 1: Cauchy-estimate moment bound & coefficient `ℓ¹` bound (eq. (7), Node I5) -/

/-- Exact `n`-th derivative of an exponential sum `t ↦ ∑ p ∈ S, b p * exp (w p * t)`. -/
lemma iteratedDeriv_expSum {ι : Type*} (S : Finset ι) (b w : ι → ℂ) (n : ℕ) :
    iteratedDeriv n (fun t : ℂ => ∑ p ∈ S, b p * cexp (w p * t)) =
      fun t : ℂ => ∑ p ∈ S, b p * w p ^ n * cexp (w p * t) := by
  induction n with
  | zero =>
    ext t
    simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    ext t
    have hderiv : HasDerivAt (fun s : ℂ => ∑ p ∈ S, b p * w p ^ n * cexp (w p * s))
        (∑ p ∈ S, b p * w p ^ (n + 1) * cexp (w p * t)) t := by
      have hterm : ∀ p ∈ S, HasDerivAt (fun s : ℂ => b p * w p ^ n * cexp (w p * s))
          (b p * w p ^ (n + 1) * cexp (w p * t)) t := by
        intro p _
        have h1 : HasDerivAt (fun s : ℂ => w p * s) (w p) t := by
          simpa using (hasDerivAt_id t).const_mul (w p)
        have h2 := (h1.cexp).const_mul (b p * w p ^ n)
        convert h2 using 1
        rw [pow_succ]
        ring
      simpa using HasDerivAt.fun_sum hterm
    exact hderiv.deriv

/-- **Cauchy-estimate moment bound**: if the packet `Φ(z, y)` is bounded by `M` on the unit
bidisc `‖z‖ ≤ 1, ‖y‖ ≤ 1`, then the `n`-th directional moment satisfies
`‖∑_{p ∈ S} b_p (ω_X + i ω_Y)^n‖ ≤ n! * M`.

Proved in one variable via `g(t) = Φ(t, i t)` on the unit circle `|t| = 1`. -/
theorem moment_bound_of_unit_bidisc_bound
    {lam φ sg M : ℝ} {S : Finset (ℤ × ℤ)} {b : ℤ × ℤ → ℂ}
    (hM : ∀ z y : ℂ, ‖z‖ ≤ 1 → ‖y‖ ≤ 1 → ‖packet lam φ sg S b z y‖ ≤ M)
    (n : ℕ) :
    ‖∑ p ∈ S, b p * (omComplex lam φ sg p) ^ n‖ ≤ (n.factorial : ℝ) * M := by
  let w : ℤ × ℤ → ℂ := fun p => I * omComplex lam φ sg p
  let g : ℂ → ℂ := fun t => ∑ p ∈ S, b p * cexp (w p * t)
  have hg_eq : ∀ t : ℂ, g t = packet lam φ sg S b t (I * t) := by
    intro t
    unfold g packet w omComplex
    refine Finset.sum_congr rfl fun p _ => ?_
    congr 2
    ring
  have hg_diff : Differentiable ℂ g := by
    refine Differentiable.fun_sum fun p _ => ?_
    exact (((differentiable_id).const_mul (w p)).cexp).const_mul (b p)
  have hbd : ∀ t ∈ sphere (0 : ℂ) 1, ‖g t‖ ≤ M := by
    intro t ht
    rw [mem_sphere_zero_iff_norm] at ht
    rw [hg_eq t]
    apply hM t (I * t) ht.le
    rw [norm_mul, norm_I, one_mul]
    exact ht.le
  have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n
    zero_lt_one (hg_diff.diffContOnCl) hbd
  rw [one_pow, div_one] at hcauchy
  have hderiv0 : iteratedDeriv n g 0 = I ^ n * ∑ p ∈ S, b p * (omComplex lam φ sg p) ^ n := by
    change iteratedDeriv n (fun t : ℂ => ∑ p ∈ S, b p * cexp (w p * t)) 0 = _
    rw [iteratedDeriv_expSum]
    simp only [mul_zero, Complex.exp_zero, mul_one, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    dsimp only [w]
    rw [mul_pow]
    ring
  rw [hderiv0, norm_mul, norm_pow, norm_I, one_pow, one_mul] at hcauchy
  exact hcauchy

/-- **Explicit coefficient `ℓ¹` bound (eq. (7))**: combining `moment_bound_of_unit_bidisc_bound`
with `P256.Moments.coeff_bound_lattice`. -/
theorem coeff_l1_bound_explicit
    {lam φ sg M : ℝ} (hlam : 0 < lam) (hsg : sg = 1 ∨ sg = -1)
    {S : Finset (ℤ × ℤ)} (hS : ∀ p ∈ S, p ∈ freqs lam)
    {b : ℤ × ℤ → ℂ}
    (hM : ∀ z y : ℂ, ‖z‖ ≤ 1 → ‖y‖ ≤ 1 → ‖packet lam φ sg S b z y‖ ≤ M) :
    ∑ p ∈ S, ‖b p‖ ≤
      (S.card : ℝ) * (2 * lam) ^ (S.card - 1) * ((S.card - 1).factorial : ℝ) * M := by
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 0 (by simp) (by simp))
  have hmom : ∀ h < S.card,
      ‖∑ p ∈ S, b p * (omComplex lam φ sg p) ^ h‖ ≤ ((S.card - 1).factorial : ℝ) * M := by
    intro h hh
    have h1 := moment_bound_of_unit_bidisc_bound hM h
    have hle : h ≤ S.card - 1 := by omega
    have hfac : (h.factorial : ℝ) ≤ ((S.card - 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le hle
    exact h1.trans (mul_le_mul_of_nonneg_right hfac hM0)
  have hterm : ∀ p ∈ S,
      ‖b p‖ ≤ (2 * lam) ^ (S.card - 1) * ((S.card - 1).factorial : ℝ) * M := by
    intro p hp
    have := P256.Moments.coeff_bound_lattice S b (omComplex lam φ sg) lam
      (((S.card - 1).factorial : ℝ) * M) hlam
      (fun j hj => (norm_omComplex_eq_one hlam hsg (hS j hj)).le)
      (fun j _ l _ hne => omComplex_sep hlam hsg hne) hmom hp
    linarith
  calc ∑ p ∈ S, ‖b p‖
      ≤ ∑ _p ∈ S, ((2 * lam) ^ (S.card - 1) * ((S.card - 1).factorial : ℝ) * M) :=
        Finset.sum_le_sum hterm
    _ = (S.card : ℝ) * (2 * lam) ^ (S.card - 1) * ((S.card - 1).factorial : ℝ) * M := by
        simp [mul_assoc]

private lemma factorial_le_pow_of_le {k m : ℕ} (hkm : k ≤ m) : k.factorial ≤ m ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, pow_succ']
    exact Nat.mul_le_mul hkm (ih (Nat.le_of_succ_le hkm))

/-- Exponential form of the coefficient `ℓ¹` bound (eq. (7)):
`∑_{p ∈ S} ‖b p‖ ≤ M * exp(2 m log(2 + m λ))`. -/
theorem coeff_l1_bound_exp
    {lam φ sg M : ℝ} (hlam : 1 ≤ lam) (hsg : sg = 1 ∨ sg = -1)
    {S : Finset (ℤ × ℤ)} (hS : ∀ p ∈ S, p ∈ freqs lam)
    {b : ℤ × ℤ → ℂ}
    (hM : ∀ z y : ℂ, ‖z‖ ≤ 1 → ‖y‖ ≤ 1 → ‖packet lam φ sg S b z y‖ ≤ M) :
    ∑ p ∈ S, ‖b p‖ ≤
      M * Real.exp (2 * (S.card : ℝ) * Real.log (2 + (S.card : ℝ) * lam)) := by
  have hlam0 : 0 < lam := by linarith
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 0 (by simp) (by simp))
  by_cases hS0 : S = ∅
  · subst hS0
    simp only [Finset.sum_empty, Finset.card_empty, Nat.cast_zero, mul_zero, zero_mul,
      Real.exp_zero, mul_one]
    exact hM0
  · have hm_pos : 1 ≤ S.card := Nat.one_le_iff_ne_zero.mpr (Finset.card_ne_zero.mpr
      (Finset.nonempty_iff_ne_empty.mpr hS0))
    set m : ℕ := S.card
    set B : ℝ := 2 + (m : ℝ) * lam with hB_def
    have hB_ge : 3 ≤ B := by
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm_pos
      nlinarith
    have hB_pos : 0 < B := by linarith
    have hfac : ((m - 1).factorial : ℝ) ≤ (m : ℝ) ^ (m - 1) := by
      exact_mod_cast factorial_le_pow_of_le (Nat.sub_le m 1)
    have h2ml : 2 * lam * (m : ℝ) ≤ B ^ 2 := by
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      rw [hB_def]
      nlinarith [sq_nonneg ((m : ℝ) * lam)]
    have hm_le_B : (m : ℝ) ≤ B := by
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      rw [hB_def]
      nlinarith
    have hcore : (m : ℝ) * (2 * lam) ^ (m - 1) * ((m - 1).factorial : ℝ) ≤
        Real.exp (2 * (m : ℝ) * Real.log B) := by
      have h1 : (m : ℝ) * (2 * lam) ^ (m - 1) * ((m - 1).factorial : ℝ) ≤
          (m : ℝ) * (2 * lam * (m : ℝ)) ^ (m - 1) := by
        calc (m : ℝ) * (2 * lam) ^ (m - 1) * ((m - 1).factorial : ℝ)
            ≤ (m : ℝ) * (2 * lam) ^ (m - 1) * (m : ℝ) ^ (m - 1) := by gcongr
          _ = (m : ℝ) * (2 * lam * (m : ℝ)) ^ (m - 1) := by rw [mul_assoc, ← mul_pow]
      have h2 : (m : ℝ) * (2 * lam * (m : ℝ)) ^ (m - 1) ≤ B * (B ^ 2) ^ (m - 1) := by
        exact mul_le_mul hm_le_B (pow_le_pow_left₀ (by positivity) h2ml _)
          (by positivity) hB_pos.le
      have h3 : B * (B ^ 2) ^ (m - 1) ≤ B ^ (2 * m) := by
        rw [← pow_mul, ← pow_succ']
        have hexp : 2 * (m - 1) + 1 ≤ 2 * m := by omega
        exact pow_le_pow_right₀ (by linarith) hexp
      have h4 : B ^ (2 * m) = Real.exp (2 * (m : ℝ) * Real.log B) := by
        rw [show 2 * (m : ℝ) * Real.log B = ((2 * m : ℕ) : ℝ) * Real.log B by push_cast; ring,
          Real.exp_nat_mul, Real.exp_log hB_pos]
      exact h1.trans (h2.trans (h3.trans h4.le))
    have hexpl := coeff_l1_bound_explicit hlam0 hsg hS hM
    calc ∑ p ∈ S, ‖b p‖
        ≤ (m : ℝ) * (2 * lam) ^ (m - 1) * ((m - 1).factorial : ℝ) * M := hexpl
      _ ≤ Real.exp (2 * (m : ℝ) * Real.log B) * M :=
          mul_le_mul_of_nonneg_right hcore hM0
      _ = M * Real.exp (2 * (m : ℝ) * Real.log B) := mul_comm _ _

/-- Elementary bound `‖cos (z - θ)‖ ≤ exp |Im z|` for real `θ`. -/
lemma norm_cos_sub_ofReal_le (z : ℂ) (θ : ℝ) :
    ‖Complex.cos (z - (θ : ℂ))‖ ≤ Real.exp |z.im| := by
  rw [Complex.cos]
  have h1 : ‖cexp ((z - (θ : ℂ)) * I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    simp only [mul_re, sub_re, sub_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one,
      sub_zero, zero_sub]
    exact neg_le_abs z.im
  have h2 : ‖cexp (-(z - (θ : ℂ)) * I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    simp only [mul_re, neg_re, neg_im, sub_re, sub_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero,
      mul_one, sub_zero, zero_sub, neg_neg]
    exact le_abs_self z.im
  calc ‖(cexp ((z - (θ : ℂ)) * I) + cexp (-(z - (θ : ℂ)) * I)) / 2‖
      = ‖cexp ((z - (θ : ℂ)) * I) + cexp (-(z - (θ : ℂ)) * I)‖ / 2 := by
        rw [norm_div, Complex.norm_ofNat]
    _ ≤ (‖cexp ((z - (θ : ℂ)) * I)‖ + ‖cexp (-(z - (θ : ℂ)) * I)‖) / 2 :=
        div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num)
    _ ≤ (Real.exp |z.im| + Real.exp |z.im|) / 2 := by linarith
    _ = Real.exp |z.im| := by ring

/-- **Coefficient `ℓ¹` bound directly from product approximation (6)** (`ρ ≤ 1`):
`∑_{p ∈ S} ‖b p‖ ≤ exp(4 m log(2 + m λ))`. -/
theorem coeff_l1_bound_of_product_approx
    {lam φ sg θ ρ : ℝ} (hlam : 1 ≤ lam) (hsg : sg = 1 ∨ sg = -1) (hρ : ρ ≤ 1)
    {S : Finset (ℤ × ℤ)} (hS : ∀ p ∈ S, p ∈ freqs lam)
    {b : ℤ × ℤ → ℂ}
    (happrox : ∀ z y : ℂ, ‖z‖ ≤ 1 → ‖y‖ ≤ 1 →
      ‖packet lam φ sg S b z y - y * Complex.cos (z - (θ : ℂ))‖ ≤ ρ * Real.exp |z.im|) :
    ∑ p ∈ S, ‖b p‖ ≤
      Real.exp (4 * (S.card : ℝ) * Real.log (2 + (S.card : ℝ) * lam)) := by
  by_cases hS0 : S = ∅
  · subst hS0
    simp
  · have hbidisc : ∀ z y : ℂ, ‖z‖ ≤ 1 → ‖y‖ ≤ 1 →
        ‖packet lam φ sg S b z y‖ ≤ 2 * Real.exp 1 := by
      intro z y hz hy
      have h1 := happrox z y hz hy
      have him : |z.im| ≤ 1 := (Complex.abs_im_le_norm z).trans hz
      have hexp : Real.exp |z.im| ≤ Real.exp 1 := Real.exp_le_exp.mpr him
      have hcos : ‖y * Complex.cos (z - (θ : ℂ))‖ ≤ Real.exp 1 := by
        rw [norm_mul]
        calc ‖y‖ * ‖Complex.cos (z - (θ : ℂ))‖
            ≤ 1 * Real.exp |z.im| :=
              mul_le_mul hy (norm_cos_sub_ofReal_le z θ) (norm_nonneg _) zero_le_one
          _ ≤ Real.exp 1 := by linarith
      have htri : ‖packet lam φ sg S b z y‖ ≤
          ‖packet lam φ sg S b z y - y * Complex.cos (z - (θ : ℂ))‖ +
            ‖y * Complex.cos (z - (θ : ℂ))‖ := by
        have := norm_add_le (packet lam φ sg S b z y - y * Complex.cos (z - (θ : ℂ)))
          (y * Complex.cos (z - (θ : ℂ)))
        simpa [sub_add_cancel] using this
      have hρexp : ρ * Real.exp |z.im| ≤ Real.exp 1 := by
        have : ρ * Real.exp |z.im| ≤ 1 * Real.exp |z.im| :=
          mul_le_mul_of_nonneg_right hρ (Real.exp_nonneg _)
        linarith
      linarith
    have hstep := coeff_l1_bound_exp hlam hsg hS hbidisc
    have he2 : 2 * Real.exp 1 ≤ Real.exp 2 := by
      have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      calc 2 * Real.exp 1 ≤ Real.exp 1 * Real.exp 1 :=
            mul_le_mul_of_nonneg_right he (Real.exp_nonneg _)
        _ = Real.exp 2 := by rw [← Real.exp_add]; norm_num
    have hm1 : (1 : ℝ) ≤ (S.card : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Finset.card_ne_zero.mpr
        (Finset.nonempty_iff_ne_empty.mpr hS0))
    have hlog1 : 1 ≤ Real.log (2 + (S.card : ℝ) * lam) := by
      rw [Real.le_log_iff_exp_le (by nlinarith)]
      have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      nlinarith
    have h2le : 2 ≤ 2 * (S.card : ℝ) * Real.log (2 + (S.card : ℝ) * lam) := by
      nlinarith
    calc ∑ p ∈ S, ‖b p‖
        ≤ (2 * Real.exp 1) * Real.exp (2 * (S.card : ℝ) * Real.log (2 + (S.card : ℝ) * lam)) :=
          hstep
      _ ≤ Real.exp 2 * Real.exp (2 * (S.card : ℝ) * Real.log (2 + (S.card : ℝ) * lam)) :=
          mul_le_mul_of_nonneg_right he2 (Real.exp_nonneg _)
      _ = Real.exp (2 + 2 * (S.card : ℝ) * Real.log (2 + (S.card : ℝ) * lam)) :=
          (Real.exp_add _ _).symm
      _ ≤ Real.exp (4 * (S.card : ℝ) * Real.log (2 + (S.card : ℝ) * lam)) :=
          Real.exp_le_exp.mpr (by linarith)

/-! ### Part 2: Spectral gap and Gaussian average lower bound (eq. (8), Node I6) -/

/-- The `y`-partial derivative `Φ_y(z, w)` of a packet `Φ(z, w)`. -/
def packetDerivY (lam φ sg : ℝ) (S : Finset (ℤ × ℤ)) (b : ℤ × ℤ → ℂ) (z w : ℂ) : ℂ :=
  ∑ p ∈ S, I * (omY lam φ sg p : ℂ) * b p *
    cexp (I * ((omX lam φ p : ℂ) * z + (omY lam φ sg p : ℂ) * w))

/-- `packetDerivY` is indeed the complex derivative of `packet` in its second argument. -/
lemma hasDerivAt_packet_y (lam φ sg : ℝ) (S : Finset (ℤ × ℤ)) (b : ℤ × ℤ → ℂ) (z w : ℂ) :
    HasDerivAt (fun y : ℂ => packet lam φ sg S b z y) (packetDerivY lam φ sg S b z w) w := by
  unfold packet packetDerivY
  have hterm : ∀ p ∈ S,
      HasDerivAt (fun y : ℂ => b p * cexp (I * ((omX lam φ p : ℂ) * z + (omY lam φ sg p : ℂ) * y)))
        (I * (omY lam φ sg p : ℂ) * b p *
          cexp (I * ((omX lam φ p : ℂ) * z + (omY lam φ sg p : ℂ) * w))) w := by
    intro p _
    have h1 : HasDerivAt (fun y : ℂ => (omX lam φ p : ℂ) * z + (omY lam φ sg p : ℂ) * y)
        (omY lam φ sg p : ℂ) w := by
      have := ((hasDerivAt_id w).const_mul (omY lam φ sg p : ℂ)).const_add
        ((omX lam φ p : ℂ) * z)
      simpa using this
    have h2 := ((h1.const_mul I).cexp).const_mul (b p)
    convert h2 using 1
    ring
  simpa using HasDerivAt.fun_sum hterm

/-- Cauchy's estimate in `y` turns the product approximation (6) on `|y| ≤ 2` into the
real-line normal-derivative approximation `‖Φ_y(x, 0) - cos(x - θ)‖ ≤ ρ / 2`. -/
theorem packetDerivY_approx_of_product_approx
    {lam φ sg θ ρ T : ℝ} {S : Finset (ℤ × ℤ)} {b : ℤ × ℤ → ℂ}
    (happrox : ∀ x ∈ Icc (-T) T, ∀ y : ℂ, ‖y‖ ≤ 2 →
      ‖packet lam φ sg S b (x : ℂ) y - y * Complex.cos ((x : ℂ) - (θ : ℂ))‖ ≤ ρ)
    {x : ℝ} (hx : x ∈ Icc (-T) T) :
    ‖packetDerivY lam φ sg S b (x : ℂ) 0 - Complex.cos ((x : ℂ) - (θ : ℂ))‖ ≤ ρ / 2 := by
  let f : ℂ → ℂ := fun y =>
    packet lam φ sg S b (x : ℂ) y - y * Complex.cos ((x : ℂ) - (θ : ℂ))
  have hf_diff : Differentiable ℂ f := by
    intro y
    have h1 := (hasDerivAt_packet_y lam φ sg S b (x : ℂ) y).differentiableAt
    have h2 : DifferentiableAt ℂ (fun y : ℂ => y * Complex.cos ((x : ℂ) - (θ : ℂ))) y :=
      differentiableAt_id.mul (differentiableAt_const _)
    exact h1.sub h2
  have hf_deriv0 : HasDerivAt f
      (packetDerivY lam φ sg S b (x : ℂ) 0 - Complex.cos ((x : ℂ) - (θ : ℂ))) 0 := by
    have h1 := hasDerivAt_packet_y lam φ sg S b (x : ℂ) 0
    have h2 : HasDerivAt (fun y : ℂ => y * Complex.cos ((x : ℂ) - (θ : ℂ)))
        (Complex.cos ((x : ℂ) - (θ : ℂ))) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).mul_const (Complex.cos ((x : ℂ) - (θ : ℂ)))
    exact h1.sub h2
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := (0 : ℂ)) (R := 2)
    (C := ρ) (by norm_num) hf_diff.diffContOnCl (fun y hy => by
      rw [mem_sphere_zero_iff_norm] at hy
      exact happrox x hx y hy.le)
  rwa [hf_deriv0.deriv] at hcauchy

/-- **Spectral gap choice** on `[1 - 2 a₀, 1 - a₀]` for the projected frequencies `omX lam φ`,
wrapping `P256.Submean.exists_gap`. -/
theorem exists_omX_gap (lam φ : ℝ) (S : Finset (ℤ × ℤ)) {a₀ : ℝ} (ha₀ : 0 < a₀) :
    ∃ q ∈ Set.Icc (1 - 2 * a₀) (1 - a₀),
      ∀ p ∈ S, a₀ / (2 * ((S.card : ℝ) + 1)) ≤ |omX lam φ p - q| := by
  classical
  let X : Finset ℝ := S.image (omX lam φ)
  obtain ⟨q, hq, hgap⟩ := P256.Submean.exists_gap X (u := 1 - 2 * a₀) (a := a₀) ha₀
  refine ⟨q, ⟨hq.1, by linarith [hq.2]⟩, fun p hp => ?_⟩
  have hcard : (X.card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast Finset.card_image_le
  have h1 : a₀ / (2 * ((S.card : ℝ) + 1)) ≤ a₀ / (2 * ((X.card : ℝ) + 1)) := by
    apply div_le_div_of_nonneg_left ha₀.le (by positivity)
    linarith
  exact h1.trans (hgap (omX lam φ p) (Finset.mem_image_of_mem _ hp))

/-- Centered Gaussian probability density with standard deviation `σ > 0`. -/
def gaussDensity (σ x : ℝ) : ℝ :=
  (Real.sqrt (2 * π) * σ)⁻¹ * Real.exp (-(x ^ 2) / (2 * σ ^ 2))

lemma gaussDensity_nonneg {σ : ℝ} (hσ : 0 < σ) (x : ℝ) : 0 ≤ gaussDensity σ x := by
  unfold gaussDensity
  positivity

lemma gaussDensity_neg (σ x : ℝ) : gaussDensity σ (-x) = gaussDensity σ x := by
  simp [gaussDensity]

lemma integrable_gaussDensity {σ : ℝ} (hσ : 0 < σ) : Integrable (gaussDensity σ) := by
  have hb : 0 < (1 / (2 * σ ^ 2) : ℝ) := by positivity
  have h1 := (integrable_exp_neg_mul_sq hb).const_mul (Real.sqrt (2 * π) * σ)⁻¹
  refine h1.congr (ae_of_all _ fun x => ?_)
  dsimp only [gaussDensity]
  rw [show -(1 / (2 * σ ^ 2)) * x ^ 2 = -(x ^ 2) / (2 * σ ^ 2) by ring]

/-- Exact Fourier transform of the centered Gaussian probability density:
`∫ x, exp (i ω x) * gaussDensity σ x = exp (-σ² ω² / 2)`. -/
lemma integral_cexp_mul_gaussDensity {σ : ℝ} (hσ : 0 < σ) (ω : ℝ) :
    ∫ x : ℝ, cexp (I * (ω : ℂ) * (x : ℂ)) * (gaussDensity σ x : ℂ) =
      (Real.exp (-(σ ^ 2 * ω ^ 2 / 2)) : ℂ) := by
  set b : ℝ := 1 / (2 * σ ^ 2) with hb_def
  have hb_pos : 0 < b := by positivity
  have hb_re : 0 < ((b : ℂ)).re := by simpa using hb_pos
  have hrew : ∀ x : ℝ,
      cexp (I * (ω : ℂ) * (x : ℂ)) * (gaussDensity σ x : ℂ) =
        ((Real.sqrt (2 * π) * σ : ℝ) : ℂ)⁻¹ *
          (cexp (I * (ω : ℂ) * (x : ℂ)) * cexp (-(b : ℂ) * (x : ℂ) ^ 2)) := by
    intro x
    unfold gaussDensity
    rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_exp]
    have hexp : ((-(x ^ 2) / (2 * σ ^ 2) : ℝ) : ℂ) = -(b : ℂ) * (x : ℂ) ^ 2 := by
      rw [hb_def]
      push_cast
      ring
    rw [hexp]
    ring
  simp_rw [hrew]
  rw [MeasureTheory.integral_const_mul, fourierIntegral_gaussian hb_re (ω : ℂ)]
  have hnorm : ((Real.sqrt (2 * π) * σ : ℝ) : ℂ)⁻¹ *
      ((π : ℂ) / (b : ℂ)) ^ (1 / 2 : ℂ) = 1 := by
    have hdiv : (π : ℂ) / (b : ℂ) = ((2 * π * σ ^ 2 : ℝ) : ℂ) := by
      rw [hb_def]
      push_cast
      field_simp [hσ.ne']
    rw [hdiv, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ 2 * π * σ ^ 2),
      ← Real.sqrt_eq_rpow]
    have hsqrt : Real.sqrt (2 * π * σ ^ 2) = Real.sqrt (2 * π) * σ := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]
    rw [hsqrt]
    have hne : ((Real.sqrt (2 * π) * σ : ℝ) : ℂ) ≠ 0 := by
      exact Complex.ofReal_ne_zero.mpr (by positivity)
    exact inv_mul_cancel₀ hne
  have hexp2 : -((ω : ℂ) ^ 2) / (4 * (b : ℂ)) = ((-(σ ^ 2 * ω ^ 2 / 2) : ℝ) : ℂ) := by
    rw [hb_def]
    push_cast
    field_simp [hσ.ne']
    ring
  rw [← mul_assoc, hnorm, one_mul, hexp2, Complex.ofReal_exp]

lemma integral_gaussDensity_eq_one {σ : ℝ} (hσ : 0 < σ) :
    ∫ x : ℝ, gaussDensity σ x = 1 := by
  have hrew : ∀ x : ℝ, gaussDensity σ x =
      (Real.sqrt (2 * π) * σ)⁻¹ * Real.exp (-(1 / (2 * σ ^ 2)) * x ^ 2) := by
    intro x
    unfold gaussDensity
    rw [show -(x ^ 2) / (2 * σ ^ 2) = -(1 / (2 * σ ^ 2)) * x ^ 2 by ring]
  simp_rw [hrew]
  rw [MeasureTheory.integral_const_mul, integral_gaussian]
  have hdiv : π / (1 / (2 * σ ^ 2)) = 2 * π * σ ^ 2 := by field_simp [hσ.ne']
  have hsqrt : Real.sqrt (2 * π * σ ^ 2) = Real.sqrt (2 * π) * σ := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]
  rw [hdiv, hsqrt]
  exact inv_mul_cancel₀ (by positivity)

/-- Elementary upper-tail bound for the Gaussian density via the exact antiderivative
`-(σ²/T) exp(-x²/(2σ²))` of `(x/T) exp(-x²/(2σ²))`. -/
lemma integral_gaussDensity_Ioi_le {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T) :
    ∫ x in Ioi T, gaussDensity σ x ≤
      (σ / (Real.sqrt (2 * π) * T)) * Real.exp (-(T ^ 2) / (2 * σ ^ 2)) := by
  let F : ℝ → ℝ := fun x => -(σ ^ 2 / T) * Real.exp (-(x ^ 2) / (2 * σ ^ 2))
  let f' : ℝ → ℝ := fun x => (x / T) * Real.exp (-(x ^ 2) / (2 * σ ^ 2))
  have hderiv : ∀ x : ℝ, HasDerivAt F (f' x) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => -(y ^ 2) / (2 * σ ^ 2)) (-(x / σ ^ 2)) x := by
      have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      have := (hsq.neg).div_const (2 * σ ^ 2)
      convert this using 1
      field_simp [hσ.ne']
    have h2 := (h1.exp).const_mul (-(σ ^ 2 / T))
    convert h2 using 1
    dsimp only [f']
    field_simp [hσ.ne', hT.ne']
  have htend : Tendsto F atTop (𝓝 0) := by
    have hquad : Tendsto (fun x : ℝ => -(x ^ 2) / (2 * σ ^ 2)) atTop atBot := by
      have hsq : Tendsto (fun x : ℝ => x ^ 2) atTop atTop :=
        tendsto_pow_atTop two_ne_zero
      have hneg : Tendsto (fun x : ℝ => -(x ^ 2)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp hsq
      have hdiv : Tendsto (fun x : ℝ => -(x ^ 2) * (2 * σ ^ 2)⁻¹) atTop atBot :=
        hneg.atBot_mul_const (by positivity)
      simpa only [div_eq_mul_inv] using hdiv
    have hexp : Tendsto (fun x : ℝ => Real.exp (-(x ^ 2) / (2 * σ ^ 2))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hquad
    simpa [F] using hexp.const_mul (-(σ ^ 2 / T))
  have hf'_int : IntegrableOn f' (Ioi T) :=
    MeasureTheory.integrableOn_Ioi_deriv_of_nonneg
      (hderiv T).continuousAt.continuousWithinAt
      (fun x _ => hderiv x)
      (fun x hx => by
        dsimp only [f']
        have hx0 : 0 < x := lt_trans hT hx
        positivity)
      htend
  have hint_f' : ∫ x in Ioi T, f' x = (σ ^ 2 / T) * Real.exp (-(T ^ 2) / (2 * σ ^ 2)) := by
    have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
      (fun x _ => hderiv x) hf'_int htend
    simpa [F] using h
  have hexp_int : IntegrableOn (fun x : ℝ => Real.exp (-(x ^ 2) / (2 * σ ^ 2))) (Ioi T) := by
    have hb : 0 < (1 / (2 * σ ^ 2) : ℝ) := by positivity
    refine ((integrable_exp_neg_mul_sq hb).integrableOn).congr_fun (fun x _ => ?_) measurableSet_Ioi
    dsimp only
    rw [show -(1 / (2 * σ ^ 2)) * x ^ 2 = -(x ^ 2) / (2 * σ ^ 2) by ring]
  have hmono : ∫ x in Ioi T, Real.exp (-(x ^ 2) / (2 * σ ^ 2)) ≤ ∫ x in Ioi T, f' x := by
    refine MeasureTheory.setIntegral_mono_on hexp_int hf'_int measurableSet_Ioi fun x hx => ?_
    dsimp only [f']
    have h1 : 1 ≤ x / T := (one_le_div hT).mpr (le_of_lt hx)
    nlinarith [Real.exp_pos (-(x ^ 2) / (2 * σ ^ 2))]
  have hmul : ∫ x in Ioi T, gaussDensity σ x =
      (Real.sqrt (2 * π) * σ)⁻¹ * ∫ x in Ioi T, Real.exp (-(x ^ 2) / (2 * σ ^ 2)) := by
    unfold gaussDensity
    exact MeasureTheory.integral_const_mul _ _
  rw [hmul]
  calc (Real.sqrt (2 * π) * σ)⁻¹ * ∫ x in Ioi T, Real.exp (-(x ^ 2) / (2 * σ ^ 2))
      ≤ (Real.sqrt (2 * π) * σ)⁻¹ * ((σ ^ 2 / T) * Real.exp (-(T ^ 2) / (2 * σ ^ 2))) := by
        rw [← hint_f']
        exact mul_le_mul_of_nonneg_left hmono (by positivity)
    _ = (σ / (Real.sqrt (2 * π) * T)) * Real.exp (-(T ^ 2) / (2 * σ ^ 2)) := by
        field_simp [hσ.ne', hT.ne']

/-- Two-sided Gaussian tail bound on `(-∞, -T) ∪ (T, ∞)`. -/
lemma integral_gaussDensity_compl_Icc_le {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T) :
    ∫ x in (Icc (-T) T)ᶜ, gaussDensity σ x ≤
      (2 * σ / (Real.sqrt (2 * π) * T)) * Real.exp (-(T ^ 2) / (2 * σ ^ 2)) := by
  have hcompl : (Icc (-T) T)ᶜ = Iio (-T) ∪ Ioi T := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le, Set.mem_union, Set.mem_Iio,
      Set.mem_Ioi]
  have hdisj : Disjoint (Iio (-T)) (Ioi T) := Set.disjoint_left.mpr fun x hx1 hx2 => by
    have h1 : x < -T := hx1
    have h2 : T < x := hx2
    linarith
  have hint := integrable_gaussDensity hσ
  rw [hcompl, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
    hint.integrableOn hint.integrableOn]
  have hsym : ∫ x in Iio (-T), gaussDensity σ x = ∫ x in Ioi T, gaussDensity σ x := by
    have h1 : ∫ x in Iio (-T), gaussDensity σ x = ∫ x in Ioi T, gaussDensity σ (-x) := by
      have := integral_comp_neg_Ioi T (gaussDensity σ)
      -- `Iic (-T)` and `Iio (-T)` differ by a single point of measure zero.
      have hae : (Iio (-T) : Set ℝ) =ᵐ[volume] Iic (-T) := Iio_ae_eq_Iic
      rw [MeasureTheory.setIntegral_congr_set hae]
      exact this.symm
    rw [h1]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x _ => gaussDensity_neg σ x
  rw [hsym]
  have hIoi := integral_gaussDensity_Ioi_le hσ hT
  linarith [show 2 * (σ / (Real.sqrt (2 * π) * T) * Real.exp (-(T ^ 2) / (2 * σ ^ 2))) =
    2 * σ / (Real.sqrt (2 * π) * T) * Real.exp (-(T ^ 2) / (2 * σ ^ 2)) by ring]

/-- Simplified Gaussian tail bound when `0 < σ ≤ T`:
`∫_{|x| > T} gaussDensity σ x ≤ exp(-T² / (2 σ²))`. -/
lemma integral_gaussDensity_compl_Icc_le_exp {σ T : ℝ} (hσ : 0 < σ) (hσT : σ ≤ T) :
    ∫ x in (Icc (-T) T)ᶜ, gaussDensity σ x ≤ Real.exp (-(T ^ 2) / (2 * σ ^ 2)) := by
  have hT : 0 < T := lt_of_lt_of_le hσ hσT
  have h1 := integral_gaussDensity_compl_Icc_le hσ hT
  have hsqrt : (2 : ℝ) ≤ Real.sqrt (2 * π) := by
    calc (2 : ℝ) = Real.sqrt 4 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      _ ≤ Real.sqrt (2 * π) := Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
  have hcoef : 2 * σ / (Real.sqrt (2 * π) * T) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  calc ∫ x in (Icc (-T) T)ᶜ, gaussDensity σ x
      ≤ (2 * σ / (Real.sqrt (2 * π) * T)) * Real.exp (-(T ^ 2) / (2 * σ ^ 2)) := h1
    _ ≤ 1 * Real.exp (-(T ^ 2) / (2 * σ ^ 2)) :=
        mul_le_mul_of_nonneg_right hcoef (Real.exp_nonneg _)
    _ = Real.exp (-(T ^ 2) / (2 * σ ^ 2)) := one_mul _

/-- Helper: integrability of `x ↦ f x * gaussDensity σ x` when `f` is continuous and bounded. -/
private lemma integrable_mul_gaussDensity {σ C : ℝ} (hσ : 0 < σ) {f : ℝ → ℂ}
    (hcont : Continuous f) (hbdd : ∀ x : ℝ, ‖f x‖ ≤ C) :
    Integrable (fun x : ℝ => f x * (gaussDensity σ x : ℂ)) := by
  refine ((integrable_gaussDensity hσ).const_mul (max C 0)).mono' ?_ (ae_of_all _ fun x => ?_)
  · exact (hcont.mul (Complex.continuous_ofReal.comp
      (by unfold gaussDensity; fun_prop))).aestronglyMeasurable
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (gaussDensity_nonneg hσ x)]
    exact mul_le_mul_of_nonneg_right ((hbdd x).trans (le_max_left _ _)) (gaussDensity_nonneg hσ x)

/-- **Quantitative Gaussian average lower bound on the cap mass** (eq. (8), raw form). -/
theorem cap_mass_lower_bound_raw
    {lam φ sg θ ρ T q : ℝ} (hlam : 0 < lam) (hsg : sg = 1 ∨ sg = -1) (hT : 1 ≤ T)
    (hq : q ≤ 1 - T ^ (-(1 / 2) : ℝ))
    {S : Finset (ℤ × ℤ)} (hS : ∀ p ∈ S, p ∈ freqs lam)
    {b : ℤ × ℤ → ℂ}
    (happrox : ∀ x ∈ Icc (-T) T,
      ‖packetDerivY lam φ sg S b (x : ℂ) 0 - Complex.cos ((x : ℂ) - (θ : ℂ))‖ ≤ ρ) :
    1 / 2 - (1 / 2) * Real.exp (-2 * T ^ (3 / 2 : ℝ)) - ρ -
        (2 * (∑ p ∈ S, ‖b p‖) + 1) * Real.exp (-(T ^ (1 / 2 : ℝ) / 2)) ≤
      ∑ p ∈ S.filter (fun p => q < omX lam φ p), ‖b p‖ := by
  have hT0 : 0 < T := by linarith
  set σ : ℝ := T ^ (3 / 4 : ℝ) with hσ_def
  have hσ_pos : 0 < σ := Real.rpow_pos_of_pos hT0 _
  have hσ_le_T : σ ≤ T := by
    rw [hσ_def]
    calc T ^ (3 / 4 : ℝ) ≤ T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
      _ = T := Real.rpow_one T
  have hσ_sq : σ ^ 2 = T ^ (3 / 2 : ℝ) := by
    rw [hσ_def, ← Real.rpow_natCast, ← Real.rpow_mul hT0.le]
    congr 1; norm_num
  have htail_exp : T ^ 2 / (2 * σ ^ 2) = T ^ (1 / 2 : ℝ) / 2 := by
    rw [hσ_sq]
    have hTsq : T ^ 2 = T ^ (1 / 2 : ℝ) * T ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_add hT0, show (1 / 2 : ℝ) + 3 / 2 = (2 : ℕ) by norm_num, Real.rpow_natCast]
    rw [hTsq]
    have hpos : (T ^ (3 / 2 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hT0 _).ne'
    field_simp [hpos]
  set J := S.filter (fun p => q < omX lam φ p) with hJ_def
  set L₁ : ℝ := ∑ p ∈ S, ‖b p‖ with hL₁_def
  -- Define the two full Gaussian averages.
  set I_full : ℂ := ∫ x : ℝ,
    cexp (-I * (x : ℂ)) * packetDerivY lam φ sg S b (x : ℂ) 0 * (gaussDensity σ x : ℂ)
  set I_cos : ℂ := ∫ x : ℝ,
    cexp (-I * (x : ℂ)) * Complex.cos ((x : ℂ) - (θ : ℂ)) * (gaussDensity σ x : ℂ)
  -- Pointwise norm bounds for integrability and tail estimates.
  have hΦy_bd : ∀ x : ℝ, ‖packetDerivY lam φ sg S b (x : ℂ) 0‖ ≤ L₁ := by
    intro x
    unfold packetDerivY
    calc ‖∑ p ∈ S, I * (omY lam φ sg p : ℂ) * b p *
            cexp (I * ((omX lam φ p : ℂ) * (x : ℂ) + (omY lam φ sg p : ℂ) * 0))‖
        ≤ ∑ p ∈ S, ‖I * (omY lam φ sg p : ℂ) * b p *
            cexp (I * ((omX lam φ p : ℂ) * (x : ℂ) + (omY lam φ sg p : ℂ) * 0))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ p ∈ S, ‖b p‖ := by
          refine Finset.sum_le_sum fun p hp => ?_
          rw [mul_zero, add_zero, ← Complex.ofReal_mul, norm_mul, norm_mul, norm_mul, norm_I,
            one_mul, Complex.norm_exp_I_mul_ofReal, mul_one, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_of_le_one_left (norm_nonneg _) (abs_omY_le_one hlam hsg (hS p hp))
  have hcos_bd : ∀ x : ℝ, ‖Complex.cos ((x : ℂ) - (θ : ℂ))‖ ≤ 1 := by
    intro x
    rw [← Complex.ofReal_sub, ← Complex.ofReal_cos, Complex.norm_real, Real.norm_eq_abs]
    exact Real.abs_cos_le_one _
  have hI_full_int : Integrable (fun x : ℝ =>
      cexp (-I * (x : ℂ)) * packetDerivY lam φ sg S b (x : ℂ) 0 * (gaussDensity σ x : ℂ)) := by
    refine integrable_mul_gaussDensity (C := L₁) hσ_pos ?_ (fun x => ?_)
    · unfold packetDerivY
      fun_prop
    · rw [norm_mul, show -I * (x : ℂ) = I * ((-x : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_exp_I_mul_ofReal, one_mul]
      exact hΦy_bd x
  have hI_cos_int : Integrable (fun x : ℝ =>
      cexp (-I * (x : ℂ)) * Complex.cos ((x : ℂ) - (θ : ℂ)) * (gaussDensity σ x : ℂ)) := by
    refine integrable_mul_gaussDensity (C := 1) hσ_pos (by fun_prop) (fun x => ?_)
    rw [norm_mul, show -I * (x : ℂ) = I * ((-x : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp_I_mul_ofReal, one_mul]
    exact hcos_bd x
  -- Step A: Exact evaluation and upper bound for `I_full`.
  have hI_full_eq : I_full = ∑ p ∈ S,
      I * (omY lam φ sg p : ℂ) * b p *
        (Real.exp (-(σ ^ 2 * (omX lam φ p - 1) ^ 2 / 2)) : ℂ) := by
    have hrew : ∀ x : ℝ,
        cexp (-I * (x : ℂ)) * packetDerivY lam φ sg S b (x : ℂ) 0 * (gaussDensity σ x : ℂ) =
        ∑ p ∈ S, (I * (omY lam φ sg p : ℂ) * b p) *
          (cexp (I * ((omX lam φ p - 1 : ℝ) : ℂ) * (x : ℂ)) * (gaussDensity σ x : ℂ)) := by
      intro x
      unfold packetDerivY
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hexp : cexp (-I * (x : ℂ)) *
          cexp (I * ((omX lam φ p : ℂ) * (x : ℂ) + (omY lam φ sg p : ℂ) * 0)) =
          cexp (I * ((omX lam φ p - 1 : ℝ) : ℂ) * (x : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      calc cexp (-I * (x : ℂ)) *
            (I * (omY lam φ sg p : ℂ) * b p *
              cexp (I * ((omX lam φ p : ℂ) * (x : ℂ) + (omY lam φ sg p : ℂ) * 0))) *
            (gaussDensity σ x : ℂ)
          = (I * (omY lam φ sg p : ℂ) * b p) *
            ((cexp (-I * (x : ℂ)) *
              cexp (I * ((omX lam φ p : ℂ) * (x : ℂ) + (omY lam φ sg p : ℂ) * 0))) *
              (gaussDensity σ x : ℂ)) := by ring
        _ = _ := by rw [hexp]
    have hterm_int : ∀ p ∈ S, Integrable (fun x : ℝ =>
        (I * (omY lam φ sg p : ℂ) * b p) *
          (cexp (I * ((omX lam φ p - 1 : ℝ) : ℂ) * (x : ℂ)) * (gaussDensity σ x : ℂ))) := by
      intro p _
      apply Integrable.const_mul
      refine integrable_mul_gaussDensity (C := 1) hσ_pos (by fun_prop) (fun x => ?_)
      rw [mul_assoc, ← Complex.ofReal_mul, Complex.norm_exp_I_mul_ofReal]
    change ∫ x : ℝ, _ = _
    simp_rw [hrew]
    rw [MeasureTheory.integral_finsetSum S hterm_int]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [MeasureTheory.integral_const_mul, integral_cexp_mul_gaussDensity hσ_pos]
  have hI_full_le : ‖I_full‖ ≤ (∑ p ∈ J, ‖b p‖) + L₁ * Real.exp (-(T ^ (1 / 2 : ℝ) / 2)) := by
    rw [hI_full_eq, ← Finset.sum_filter_add_sum_filter_not S (fun p => q < omX lam φ p)]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · calc ‖∑ p ∈ J, I * (omY lam φ sg p : ℂ) * b p *
              (Real.exp (-(σ ^ 2 * (omX lam φ p - 1) ^ 2 / 2)) : ℂ)‖
          ≤ ∑ p ∈ J, ‖I * (omY lam φ sg p : ℂ) * b p *
              (Real.exp (-(σ ^ 2 * (omX lam φ p - 1) ^ 2 / 2)) : ℂ)‖ := norm_sum_le _ _
        _ ≤ ∑ p ∈ J, ‖b p‖ := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hpS : p ∈ S := (Finset.mem_filter.mp hp).1
            rw [norm_mul, norm_mul, norm_mul, norm_I, one_mul, Complex.norm_real,
              Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg (Real.exp_nonneg _)]
            have h1 : |omY lam φ sg p| ≤ 1 := abs_omY_le_one hlam hsg (hS p hpS)
            have hnonneg_sq : 0 ≤ σ ^ 2 * (omX lam φ p - 1) ^ 2 / 2 := by positivity
            have h2 : Real.exp (-(σ ^ 2 * (omX lam φ p - 1) ^ 2 / 2)) ≤ 1 :=
              Real.exp_le_one_iff.mpr (by linarith)
            calc |omY lam φ sg p| * ‖b p‖ * Real.exp (-(σ ^ 2 * (omX lam φ p - 1) ^ 2 / 2))
                ≤ 1 * ‖b p‖ * 1 :=
                  mul_le_mul (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) h2
                    (Real.exp_nonneg _) (by positivity)
              _ = ‖b p‖ := by ring
    · calc ‖∑ p ∈ S.filter (fun p => ¬ q < omX lam φ p),
              I * (omY lam φ sg p : ℂ) * b p *
                (Real.exp (-(σ ^ 2 * (omX lam φ p - 1) ^ 2 / 2)) : ℂ)‖
          ≤ ∑ p ∈ S.filter (fun p => ¬ q < omX lam φ p),
              ‖I * (omY lam φ sg p : ℂ) * b p *
                (Real.exp (-(σ ^ 2 * (omX lam φ p - 1) ^ 2 / 2)) : ℂ)‖ := norm_sum_le _ _
        _ ≤ ∑ p ∈ S.filter (fun p => ¬ q < omX lam φ p),
              ‖b p‖ * Real.exp (-(T ^ (1 / 2 : ℝ) / 2)) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hpS : p ∈ S := (Finset.mem_filter.mp hp).1
            have hp_le : omX lam φ p ≤ q := not_lt.mp (Finset.mem_filter.mp hp).2
            rw [norm_mul, norm_mul, norm_mul, norm_I, one_mul, Complex.norm_real,
              Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg (Real.exp_nonneg _)]
            have h1 : |omY lam φ sg p| ≤ 1 := abs_omY_le_one hlam hsg (hS p hpS)
            have hgap : T ^ (-(1 / 2) : ℝ) ≤ 1 - omX lam φ p := by linarith
            have ha0_nonneg : 0 ≤ T ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg hT0.le _
            have hsq_ge : (T ^ (-(1 / 2) : ℝ)) ^ 2 ≤ (omX lam φ p - 1) ^ 2 := by
              have : (1 - omX lam φ p) ^ 2 = (omX lam φ p - 1) ^ 2 := by ring
              rw [← this]
              exact pow_le_pow_left₀ ha0_nonneg hgap 2
            have hprod_eq : σ ^ 2 * (T ^ (-(1 / 2) : ℝ)) ^ 2 = T ^ (1 / 2 : ℝ) := by
              rw [hσ_sq, ← Real.rpow_natCast, ← Real.rpow_mul hT0.le, ← Real.rpow_add hT0]
              congr 1; norm_num
            have hexp_le : Real.exp (-(σ ^ 2 * (omX lam φ p - 1) ^ 2 / 2)) ≤
                Real.exp (-(T ^ (1 / 2 : ℝ) / 2)) := by
              apply Real.exp_le_exp.mpr
              have : σ ^ 2 * (T ^ (-(1 / 2) : ℝ)) ^ 2 ≤ σ ^ 2 * (omX lam φ p - 1) ^ 2 :=
                mul_le_mul_of_nonneg_left hsq_ge (sq_nonneg σ)
              linarith
            calc |omY lam φ sg p| * ‖b p‖ * Real.exp (-(σ ^ 2 * (omX lam φ p - 1) ^ 2 / 2))
                ≤ 1 * ‖b p‖ * Real.exp (-(T ^ (1 / 2 : ℝ) / 2)) := by
                  exact mul_le_mul (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) hexp_le
                    (Real.exp_nonneg _) (by positivity)
              _ = ‖b p‖ * Real.exp (-(T ^ (1 / 2 : ℝ) / 2)) := by ring
        _ = (∑ p ∈ S.filter (fun p => ¬ q < omX lam φ p), ‖b p‖) *
              Real.exp (-(T ^ (1 / 2 : ℝ) / 2)) := (Finset.sum_mul _ _ _).symm
        _ ≤ L₁ * Real.exp (-(T ^ (1 / 2 : ℝ) / 2)) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => norm_nonneg _)
  -- Step B: Exact evaluation and lower bound for `I_cos`.
  have hI_cos_eq : I_cos =
      (1 / 2 : ℂ) * cexp (-I * (θ : ℂ)) +
      (1 / 2 : ℂ) * cexp (I * (θ : ℂ)) * (Real.exp (-2 * T ^ (3 / 2 : ℝ)) : ℂ) := by
    have hrew : ∀ x : ℝ,
        cexp (-I * (x : ℂ)) * Complex.cos ((x : ℂ) - (θ : ℂ)) * (gaussDensity σ x : ℂ) =
        ((1 / 2 : ℂ) * cexp (-I * (θ : ℂ))) *
          (cexp (I * ((0 : ℝ) : ℂ) * (x : ℂ)) * (gaussDensity σ x : ℂ)) +
        ((1 / 2 : ℂ) * cexp (I * (θ : ℂ))) *
          (cexp (I * ((-2 : ℝ) : ℂ) * (x : ℂ)) * (gaussDensity σ x : ℂ)) := by
      intro x
      rw [Complex.cos]
      have e1 : cexp (-I * (x : ℂ)) * cexp (((x : ℂ) - (θ : ℂ)) * I) =
          cexp (-I * (θ : ℂ)) * cexp (I * ((0 : ℝ) : ℂ) * (x : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1; push_cast; ring
      have e2 : cexp (-I * (x : ℂ)) * cexp (-((x : ℂ) - (θ : ℂ)) * I) =
          cexp (I * (θ : ℂ)) * cexp (I * ((-2 : ℝ) : ℂ) * (x : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1; push_cast; ring
      calc cexp (-I * (x : ℂ)) *
            ((cexp (((x : ℂ) - (θ : ℂ)) * I) + cexp (-((x : ℂ) - (θ : ℂ)) * I)) / 2) *
            (gaussDensity σ x : ℂ)
          = (1 / 2 : ℂ) * (cexp (-I * (x : ℂ)) * cexp (((x : ℂ) - (θ : ℂ)) * I)) *
              (gaussDensity σ x : ℂ) +
            (1 / 2 : ℂ) * (cexp (-I * (x : ℂ)) * cexp (-((x : ℂ) - (θ : ℂ)) * I)) *
              (gaussDensity σ x : ℂ) := by ring
        _ = _ := by rw [e1, e2]; ring
    have hint1 : Integrable (fun x : ℝ =>
        ((1 / 2 : ℂ) * cexp (-I * (θ : ℂ))) *
          (cexp (I * ((0 : ℝ) : ℂ) * (x : ℂ)) * (gaussDensity σ x : ℂ))) := by
      apply Integrable.const_mul
      refine integrable_mul_gaussDensity (C := 1) hσ_pos (by fun_prop) (fun x => ?_)
      simp
    have hint2 : Integrable (fun x : ℝ =>
        ((1 / 2 : ℂ) * cexp (I * (θ : ℂ))) *
          (cexp (I * ((-2 : ℝ) : ℂ) * (x : ℂ)) * (gaussDensity σ x : ℂ))) := by
      apply Integrable.const_mul
      refine integrable_mul_gaussDensity (C := 1) hσ_pos (by fun_prop) (fun x => ?_)
      rw [mul_assoc, ← Complex.ofReal_mul, Complex.norm_exp_I_mul_ofReal]
    change ∫ x : ℝ, _ = _
    simp_rw [hrew]
    rw [MeasureTheory.integral_add hint1 hint2,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      integral_cexp_mul_gaussDensity hσ_pos 0,
      integral_cexp_mul_gaussDensity hσ_pos (-2)]
    have he0 : -(σ ^ 2 * (0 : ℝ) ^ 2 / 2) = 0 := by ring
    have he2 : -(σ ^ 2 * (-2 : ℝ) ^ 2 / 2) = -2 * T ^ (3 / 2 : ℝ) := by
      rw [hσ_sq]; ring
    rw [he0, he2, Real.exp_zero, Complex.ofReal_one, mul_one]
  have hI_cos_ge : 1 / 2 - (1 / 2) * Real.exp (-2 * T ^ (3 / 2 : ℝ)) ≤ ‖I_cos‖ := by
    rw [hI_cos_eq]
    have hn1 : ‖(1 / 2 : ℂ) * cexp (-I * (θ : ℂ))‖ = 1 / 2 := by
      rw [norm_mul, show -I * (θ : ℂ) = I * ((-θ : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_exp_I_mul_ofReal, mul_one, norm_div, norm_one, Complex.norm_ofNat]
    have hn2 : ‖(1 / 2 : ℂ) * cexp (I * (θ : ℂ)) * (Real.exp (-2 * T ^ (3 / 2 : ℝ)) : ℂ)‖ =
        (1 / 2) * Real.exp (-2 * T ^ (3 / 2 : ℝ)) := by
      rw [norm_mul, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _), norm_div, norm_one, Complex.norm_ofNat]
    have htri := norm_sub_le ((1 / 2 : ℂ) * cexp (-I * (θ : ℂ)) +
      (1 / 2 : ℂ) * cexp (I * (θ : ℂ)) * (Real.exp (-2 * T ^ (3 / 2 : ℝ)) : ℂ))
      ((1 / 2 : ℂ) * cexp (I * (θ : ℂ)) * (Real.exp (-2 * T ^ (3 / 2 : ℝ)) : ℂ))
    rw [add_sub_cancel_right, hn1, hn2] at htri
    linarith
  -- Step C: Bound `‖I_full - I_cos‖` by splitting into `[-T, T]` and its complement.
  have hdiff_le : ‖I_full - I_cos‖ ≤ ρ + (L₁ + 1) * Real.exp (-(T ^ (1 / 2 : ℝ) / 2)) := by
    let g : ℝ → ℂ := fun x =>
      cexp (-I * (x : ℂ)) * (packetDerivY lam φ sg S b (x : ℂ) 0 -
        Complex.cos ((x : ℂ) - (θ : ℂ))) * (gaussDensity σ x : ℂ)
    have hg_eq : ∀ x : ℝ, g x =
        cexp (-I * (x : ℂ)) * packetDerivY lam φ sg S b (x : ℂ) 0 * (gaussDensity σ x : ℂ) -
        cexp (-I * (x : ℂ)) * Complex.cos ((x : ℂ) - (θ : ℂ)) * (gaussDensity σ x : ℂ) := by
      intro x; dsimp only [g]; ring
    have hg_int : Integrable g :=
      (hI_full_int.sub hI_cos_int).congr (ae_of_all _ fun x => (hg_eq x).symm)
    have hsub : I_full - I_cos = ∫ x : ℝ, g x := by
      change (∫ x : ℝ, _) - (∫ x : ℝ, _) = _
      rw [← MeasureTheory.integral_sub hI_full_int hI_cos_int]
      exact MeasureTheory.integral_congr_ae (ae_of_all _ fun x => (hg_eq x).symm)
    rw [hsub, ← MeasureTheory.integral_add_compl measurableSet_Icc hg_int]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · -- Interior `x ∈ [-T, T]`.
      have hρ0 : 0 ≤ ρ :=
        le_trans (norm_nonneg _) (happrox 0 ⟨by linarith, by linarith⟩)
      calc ‖∫ x in Icc (-T) T, g x‖
          ≤ ∫ x in Icc (-T) T, ‖g x‖ := MeasureTheory.norm_integral_le_integral_norm _
        _ ≤ ∫ x in Icc (-T) T, ρ * gaussDensity σ x := by
            refine MeasureTheory.setIntegral_mono_on hg_int.norm.integrableOn
              ((integrable_gaussDensity hσ_pos).const_mul ρ).integrableOn measurableSet_Icc
              fun x hx => ?_
            dsimp only [g]
            rw [norm_mul, norm_mul,
              show -I * (x : ℂ) = I * ((-x : ℝ) : ℂ) by push_cast; ring,
              Complex.norm_exp_I_mul_ofReal, one_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (gaussDensity_nonneg hσ_pos x)]
            exact mul_le_mul_of_nonneg_right (happrox x hx) (gaussDensity_nonneg hσ_pos x)
        _ = ρ * ∫ x in Icc (-T) T, gaussDensity σ x := MeasureTheory.integral_const_mul _ _
        _ ≤ ρ * ∫ x : ℝ, gaussDensity σ x := by
            refine mul_le_mul_of_nonneg_left ?_ hρ0
            exact MeasureTheory.setIntegral_le_integral (integrable_gaussDensity hσ_pos)
              (ae_of_all _ (gaussDensity_nonneg hσ_pos))
        _ = ρ := by rw [integral_gaussDensity_eq_one hσ_pos, mul_one]
    · -- Tail `x ∈ (Icc (-T) T)ᶜ`.
      calc ‖∫ x in (Icc (-T) T)ᶜ, g x‖
          ≤ ∫ x in (Icc (-T) T)ᶜ, ‖g x‖ := MeasureTheory.norm_integral_le_integral_norm _
        _ ≤ ∫ x in (Icc (-T) T)ᶜ, (L₁ + 1) * gaussDensity σ x := by
            refine MeasureTheory.setIntegral_mono_on hg_int.norm.integrableOn
              ((integrable_gaussDensity hσ_pos).const_mul (L₁ + 1)).integrableOn
              measurableSet_Icc.compl fun x _ => ?_
            dsimp only [g]
            rw [norm_mul, norm_mul,
              show -I * (x : ℂ) = I * ((-x : ℝ) : ℂ) by push_cast; ring,
              Complex.norm_exp_I_mul_ofReal, one_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (gaussDensity_nonneg hσ_pos x)]
            have hbd : ‖packetDerivY lam φ sg S b (x : ℂ) 0 - Complex.cos ((x : ℂ) - (θ : ℂ))‖ ≤
                L₁ + 1 :=
              (norm_sub_le _ _).trans (add_le_add (hΦy_bd x) (hcos_bd x))
            exact mul_le_mul_of_nonneg_right hbd (gaussDensity_nonneg hσ_pos x)
        _ = (L₁ + 1) * ∫ x in (Icc (-T) T)ᶜ, gaussDensity σ x :=
            MeasureTheory.integral_const_mul _ _
        _ ≤ (L₁ + 1) * Real.exp (-(T ^ 2) / (2 * σ ^ 2)) := by
            have hL1_nonneg : 0 ≤ L₁ + 1 := by
              have : 0 ≤ L₁ := Finset.sum_nonneg fun _ _ => norm_nonneg _
              linarith
            exact mul_le_mul_of_nonneg_left
              (integral_gaussDensity_compl_Icc_le_exp hσ_pos hσ_le_T) hL1_nonneg
        _ = (L₁ + 1) * Real.exp (-(T ^ (1 / 2 : ℝ) / 2)) := by
            rw [neg_div, htail_exp]
  -- Step D: Combine `‖I_cos‖ ≤ ‖I_full‖ + ‖I_full - I_cos‖`.
  have htri : ‖I_cos‖ ≤ ‖I_full‖ + ‖I_full - I_cos‖ := by
    have := norm_sub_le I_full (I_full - I_cos)
    simpa [sub_sub_cancel] using this
  linarith

/-- **Cap mass lower bound (eq. (8))**: under explicit smallness hypotheses,
`1 / 4 ≤ ∑_{p ∈ J} ‖b p‖` (and in particular `J.Nonempty`). -/
theorem cap_mass_lower_bound
    {lam φ sg θ ρ T q : ℝ} (hlam : 0 < lam) (hsg : sg = 1 ∨ sg = -1) (hT : 1 ≤ T)
    (hq : q ≤ 1 - T ^ (-(1 / 2) : ℝ))
    {S : Finset (ℤ × ℤ)} (hS : ∀ p ∈ S, p ∈ freqs lam)
    {b : ℤ × ℤ → ℂ}
    (happrox : ∀ x ∈ Icc (-T) T,
      ‖packetDerivY lam φ sg S b (x : ℂ) 0 - Complex.cos ((x : ℂ) - (θ : ℂ))‖ ≤ ρ)
    (hρ : ρ ≤ 1 / 16)
    (hexp1 : Real.exp (-2 * T ^ (3 / 2 : ℝ)) ≤ 1 / 16)
    (hexp2 : ((∑ p ∈ S, ‖b p‖) + 1) * 4 * Real.exp (-(T ^ (1 / 2 : ℝ) / 2)) ≤ 1 / 16) :
    1 / 4 ≤ ∑ p ∈ S.filter (fun p => q < omX lam φ p), ‖b p‖ := by
  have hraw := cap_mass_lower_bound_raw hlam hsg hT hq hS happrox
  have hL1 : 0 ≤ ∑ p ∈ S, ‖b p‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have htail : (2 * (∑ p ∈ S, ‖b p‖) + 1) * Real.exp (-(T ^ (1 / 2 : ℝ) / 2)) ≤
      ((∑ p ∈ S, ‖b p‖) + 1) * 4 * Real.exp (-(T ^ (1 / 2 : ℝ) / 2)) := by
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)
  linarith

/-- Any finset with positive coefficient `ℓ¹` mass is nonempty. -/
lemma nonempty_of_sum_norm_pos {ι : Type*} {J : Finset ι} {b : ι → ℂ}
    (h : 0 < ∑ p ∈ J, ‖b p‖) : J.Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at h
  exact lt_irrefl 0 h

/-! ### Part 3: Submean transfer `(8) + (9) ⇒ (10)` (Section 5.2 / Node I7) -/

/-- The frequency-shifted cut packet `V(z) = exp(-i q z) * packet lam φ sg J b z (H z)`. -/
def cutPacket (lam φ sg q : ℝ) (J : Finset (ℤ × ℤ)) (b : ℤ × ℤ → ℂ) (H : ℂ → ℂ) (z : ℂ) : ℂ :=
  cexp (-I * (q : ℂ) * z) * packet lam φ sg J b z (H z)

lemma differentiableOn_cutPacket {lam φ sg q : ℝ} {J : Finset (ℤ × ℤ)} {b : ℤ × ℤ → ℂ}
    {H : ℂ → ℂ} {U : Set ℂ} (hH : DifferentiableOn ℂ H U) :
    DifferentiableOn ℂ (cutPacket lam φ sg q J b H) U := by
  unfold cutPacket packet
  refine (((differentiable_id.const_mul (-I * (q : ℂ))).cexp).differentiableOn).mul ?_
  refine DifferentiableOn.fun_sum fun p _ => ?_
  refine (((((differentiableOn_id.const_mul (omX lam φ p : ℂ)).add
    (hH.const_mul (omY lam φ sg p : ℂ))).const_mul I).cexp).const_mul (b p))

/-- **Half-plane exponential decay (eq. (9))**: for `J = S.filter (q < omX)` and a nodal graph
`H` with `‖H z‖ ≤ 1` and `packet S b z (H z) = 0` on `|z| < 4T`, we have
`‖V(z)‖ ≤ exp(D + 1 - d |Im z|)` on both upper and lower half-planes inside `|z| < 4T`. -/
theorem cutPacket_norm_le
    {lam φ sg T q d D : ℝ} (hlam : 0 < lam) (hsg : sg = 1 ∨ sg = -1)
    {S : Finset (ℤ × ℤ)} (hS : ∀ p ∈ S, p ∈ freqs lam)
    {b : ℤ × ℤ → ℂ} (hL1 : ∑ p ∈ S, ‖b p‖ ≤ Real.exp D)
    (hsep : ∀ p ∈ S, d ≤ |omX lam φ p - q|)
    {H : ℂ → ℂ}
    (hH_bd : ∀ z ∈ ball (0 : ℂ) (4 * T), ‖H z‖ ≤ 1)
    (hH_zero : ∀ z ∈ ball (0 : ℂ) (4 * T), packet lam φ sg S b z (H z) = 0)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) (4 * T)) :
    ‖cutPacket lam φ sg q (S.filter (fun p => q < omX lam φ p)) b H z‖ ≤
      Real.exp (D + 1 - d * |z.im|) := by
  set J := S.filter (fun p => q < omX lam φ p) with hJ_def
  set K := S.filter (fun p => ¬ q < omX lam φ p) with hK_def
  -- Helper: real part of `I * ((omX p - q) * z + omY p * H z)`.
  have hre : ∀ p : ℤ × ℤ,
      (I * (((omX lam φ p - q : ℝ) : ℂ) * z + (omY lam φ sg p : ℂ) * H z)).re =
      -(omX lam φ p - q) * z.im - omY lam φ sg p * (H z).im := by
    intro p
    simp [Complex.mul_re, Complex.add_re, Complex.mul_im, Complex.add_im]
    ring
  have hH_im : ∀ p ∈ S, -omY lam φ sg p * (H z).im ≤ 1 := by
    intro p hp
    have hy1 : |omY lam φ sg p| ≤ 1 := abs_omY_le_one hlam hsg (hS p hp)
    have hHim : |(H z).im| ≤ 1 := (Complex.abs_im_le_norm (H z)).trans (hH_bd z hz)
    have hmul : |-omY lam φ sg p * (H z).im| ≤ 1 := by
      rw [abs_mul, abs_neg]
      nlinarith [abs_nonneg (omY lam φ sg p), abs_nonneg (H z).im]
    exact (le_abs_self _).trans hmul
  have hfac_term : ∀ (T' : Finset (ℤ × ℤ)),
      cexp (-I * (q : ℂ) * z) * packet lam φ sg T' b z (H z) =
      ∑ p ∈ T', b p * cexp (I * (((omX lam φ p - q : ℝ) : ℂ) * z +
        (omY lam φ sg p : ℂ) * H z)) := by
    intro T'
    unfold packet
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    calc cexp (-I * (q : ℂ) * z) *
          (b p * cexp (I * ((omX lam φ p : ℂ) * z + (omY lam φ sg p : ℂ) * H z)))
        = b p * (cexp (-I * (q : ℂ) * z) *
            cexp (I * ((omX lam φ p : ℂ) * z + (omY lam φ sg p : ℂ) * H z))) := by ring
      _ = b p * cexp (-I * (q : ℂ) * z +
            I * ((omX lam φ p : ℂ) * z + (omY lam φ sg p : ℂ) * H z)) := by rw [← Complex.exp_add]
      _ = _ := by congr 2; push_cast; ring
  rcases le_total 0 z.im with him_ge | him_le
  · -- Upper half-plane `Im z ≥ 0`: use `J` directly (`omX p - q ≥ d`).
    unfold cutPacket
    rw [hfac_term J]
    calc ‖∑ p ∈ J, b p * cexp (I * (((omX lam φ p - q : ℝ) : ℂ) * z +
            (omY lam φ sg p : ℂ) * H z))‖
        ≤ ∑ p ∈ J, ‖b p * cexp (I * (((omX lam φ p - q : ℝ) : ℂ) * z +
            (omY lam φ sg p : ℂ) * H z))‖ := norm_sum_le _ _
      _ ≤ ∑ p ∈ J, ‖b p‖ * Real.exp (1 - d * |z.im|) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpS : p ∈ S := (Finset.mem_filter.mp hp).1
          have hgt : q < omX lam φ p := (Finset.mem_filter.mp hp).2
          rw [norm_mul, Complex.norm_exp, hre]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
          have hdiff : d ≤ omX lam φ p - q := by
            have := hsep p hpS
            rwa [abs_of_pos (sub_pos.mpr hgt)] at this
          have h1 : -(omX lam φ p - q) * z.im ≤ -d * |z.im| := by
            rw [abs_of_nonneg him_ge]
            nlinarith
          linarith [hH_im p hpS]
      _ = (∑ p ∈ J, ‖b p‖) * Real.exp (1 - d * |z.im|) := (Finset.sum_mul _ _ _).symm
      _ ≤ Real.exp D * Real.exp (1 - d * |z.im|) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
          exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => norm_nonneg _)).trans hL1
      _ = Real.exp (D + 1 - d * |z.im|) := by
          rw [← Real.exp_add]; congr 1; ring
  · -- Lower half-plane `Im z ≤ 0`: use `packet J = -packet K` (`q - omX p ≥ d`).
    have hsum_zero : packet lam φ sg J b z (H z) + packet lam φ sg K b z (H z) = 0 := by
      have hsplit : packet lam φ sg J b z (H z) + packet lam φ sg K b z (H z) =
          packet lam φ sg S b z (H z) := by
        unfold packet
        exact Finset.sum_filter_add_sum_filter_not S (fun p => q < omX lam φ p) _
      rw [hsplit, hH_zero z hz]
    have hJK : packet lam φ sg J b z (H z) = -packet lam φ sg K b z (H z) :=
      eq_neg_of_add_eq_zero_left hsum_zero
    unfold cutPacket
    rw [hJK, mul_neg, norm_neg, hfac_term K]
    calc ‖∑ p ∈ K, b p * cexp (I * (((omX lam φ p - q : ℝ) : ℂ) * z +
            (omY lam φ sg p : ℂ) * H z))‖
        ≤ ∑ p ∈ K, ‖b p * cexp (I * (((omX lam φ p - q : ℝ) : ℂ) * z +
            (omY lam φ sg p : ℂ) * H z))‖ := norm_sum_le _ _
      _ ≤ ∑ p ∈ K, ‖b p‖ * Real.exp (1 - d * |z.im|) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpS : p ∈ S := (Finset.mem_filter.mp hp).1
          have hle : omX lam φ p ≤ q := not_lt.mp (Finset.mem_filter.mp hp).2
          rw [norm_mul, Complex.norm_exp, hre]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
          have hdiff : d ≤ q - omX lam φ p := by
            have := hsep p hpS
            rw [abs_of_nonpos (sub_nonpos.mpr hle)] at this
            linarith
          have h1 : -(omX lam φ p - q) * z.im ≤ -d * |z.im| := by
            rw [abs_of_nonpos him_le]
            nlinarith
          linarith [hH_im p hpS]
      _ = (∑ p ∈ K, ‖b p‖) * Real.exp (1 - d * |z.im|) := (Finset.sum_mul _ _ _).symm
      _ ≤ Real.exp D * Real.exp (1 - d * |z.im|) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
          exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => norm_nonneg _)).trans hL1
      _ = Real.exp (D + 1 - d * |z.im|) := by
          rw [← Real.exp_add]; congr 1; ring

/-- Helper: if `f` is analytic on `closedBall c R₁` (`R₁ > 0`) and `f c ≠ 0`, then its zero set
in `ball c R₁` is finite. -/
private lemma zeroSet_ball_finite_of_center_ne_zero {f : ℂ → ℂ} {c : ℂ} {R₁ : ℝ}
    (hR₁ : 0 < R₁) (hf : AnalyticOnNhd ℂ f (closedBall c R₁)) (hc : f c ≠ 0) :
    ({w ∈ ball c R₁ | f w = 0}).Finite := by
  have hc_mem : c ∈ closedBall c R₁ := mem_closedBall_self hR₁.le
  have hord_c : analyticOrderAt f c ≠ ⊤ := by
    rw [(hf c hc_mem).analyticOrderAt_eq_zero.mpr hc]
    exact ENat.zero_ne_top
  have hfin := hf.meromorphicOn.divisor_ball_support_finite
  refine hfin.subset ?_
  intro z ⟨hzB, hfz⟩
  rw [Function.mem_support]
  have hz_cb : z ∈ closedBall c R₁ := ball_subset_closedBall hzB
  have hne_top : analyticOrderAt f z ≠ ⊤ :=
    hf.analyticOrderAt_ne_top_of_isPreconnected (convex_closedBall c R₁).isPreconnected
      hc_mem hz_cb hord_c
  have hdiv : MeromorphicOn.divisor f (ball c R₁) z = (analyticOrderNatAt f z : ℤ) := by
    rw [MeromorphicOn.AnalyticOnNhd.divisor_apply (hf.mono ball_subset_closedBall) hzB]
    rw [← Nat.cast_analyticOrderNatAt hne_top]
    rfl
  rw [hdiv]
  have hord_ne : analyticOrderAt f z ≠ 0 :=
    (hf z hz_cb).analyticOrderAt_ne_zero.mpr hfz
  have hnat_ne : analyticOrderNatAt f z ≠ 0 := by
    intro h0
    apply hord_ne
    rw [← Nat.cast_analyticOrderNatAt hne_top, h0, Nat.cast_zero]
  exact_mod_cast hnat_ne

/-- **Submean transfer for the cut packet**: for `1 ≤ T` and `‖z₀‖ ≤ 2`,
`‖V(z₀)‖ ≤ exp(D + 1 - d (2(4T - 3)/π - 2))`.

Uses a tiny radius perturbation `R' ∈ (4T - 3, 4T - 5/2)` to avoid any zeros of `V` on the
integration circle, so `P256.Submean.submean_decay` applies directly without side conditions. -/
theorem cutPacket_submean_bound
    {lam φ sg T q d D : ℝ} (hlam : 0 < lam) (hsg : sg = 1 ∨ sg = -1)
    (hT : 1 ≤ T) (hd : 0 ≤ d)
    {S : Finset (ℤ × ℤ)} (hS : ∀ p ∈ S, p ∈ freqs lam)
    {b : ℤ × ℤ → ℂ} (hL1 : ∑ p ∈ S, ‖b p‖ ≤ Real.exp D)
    (hsep : ∀ p ∈ S, d ≤ |omX lam φ p - q|)
    {H : ℂ → ℂ}
    (hH_diff : DifferentiableOn ℂ H (ball (0 : ℂ) (4 * T)))
    (hH_bd : ∀ z ∈ ball (0 : ℂ) (4 * T), ‖H z‖ ≤ 1)
    (hH_zero : ∀ z ∈ ball (0 : ℂ) (4 * T), packet lam φ sg S b z (H z) = 0)
    {z₀ : ℂ} (hz₀ : ‖z₀‖ ≤ 2) :
    ‖cutPacket lam φ sg q (S.filter (fun p => q < omX lam φ p)) b H z₀‖ ≤
      Real.exp (D + 1 - d * (2 * (4 * T - 3) / π - 2)) := by
  set J := S.filter (fun p => q < omX lam φ p)
  set V := cutPacket lam φ sg q J b H
  by_cases hV0 : V z₀ = 0
  · rw [hV0, norm_zero]
    exact Real.exp_nonneg _
  · set R₀ : ℝ := 4 * T - 3 with hR₀_def
    set R₁ : ℝ := 4 * T - 9 / 4 with hR₁_def
    have hR₀ : 0 < R₀ := by linarith
    have hR₁ : 0 < R₁ := by linarith
    have hsub₁ : closedBall z₀ R₁ ⊆ ball (0 : ℂ) (4 * T) := by
      intro z hz
      rw [mem_ball_zero_iff]
      rw [mem_closedBall, dist_eq_norm] at hz
      have htri : ‖z‖ ≤ ‖z - z₀‖ + ‖z₀‖ := by
        simpa [sub_add_cancel] using norm_add_le (z - z₀) z₀
      linarith
    have hV_an : AnalyticOnNhd ℂ V (closedBall z₀ R₁) :=
      ((differentiableOn_cutPacket hH_diff).analyticOnNhd isOpen_ball).mono hsub₁
    have hZ_fin : ({w ∈ ball z₀ R₁ | V w = 0}).Finite :=
      zeroSet_ball_finite_of_center_ne_zero hR₁ hV_an hV0
    have hImg_fin : ((fun w : ℂ => dist w z₀) '' {w ∈ ball z₀ R₁ | V w = 0}).Finite :=
      hZ_fin.image _
    have hIoo_inf : (Ioo R₀ (R₀ + 1 / 2)).Infinite := Set.Ioo_infinite (by linarith)
    obtain ⟨R', hR'_mem, hR'_not⟩ := (hIoo_inf.sdiff hImg_fin).nonempty
    have hR'_pos : 0 < R' := lt_trans hR₀ hR'_mem.1
    have hR'_lt_R₁ : R' < R₁ := by
      have : R' < R₀ + 1 / 2 := hR'_mem.2
      linarith
    have hcb_sub : closedBall z₀ R' ⊆ closedBall z₀ R₁ := closedBall_subset_closedBall hR'_lt_R₁.le
    have hV_an' : AnalyticOnNhd ℂ V (closedBall z₀ R') := hV_an.mono hcb_sub
    have hsph_ne : ∀ z ∈ sphere z₀ R', V z ≠ 0 := by
      intro z hz hVz
      apply hR'_not
      refine ⟨z, ⟨?_, hVz⟩, ?_⟩
      · rw [mem_ball]
        rw [mem_sphere] at hz
        linarith
      · exact mem_sphere.mp hz
    have hlog_bd : ∀ z ∈ sphere z₀ R', Real.log ‖V z‖ ≤ (D + 1) - d * |z.im| := by
      intro z hz
      have hz_ball : z ∈ ball (0 : ℂ) (4 * T) := hsub₁ (hcb_sub (sphere_subset_closedBall hz))
      have hpos : 0 < ‖V z‖ := norm_pos_iff.mpr (hsph_ne z hz)
      rw [Real.log_le_iff_le_exp hpos]
      exact cutPacket_norm_le hlam hsg hS hL1 hsep hH_bd hH_zero hz_ball
    have hsubm := P256.Submean.submean_decay hR'_pos hd hV_an' hV0 hlog_bd
    have him_le : |z₀.im| ≤ 2 := (Complex.abs_im_le_norm z₀).trans hz₀
    have hR'_ge : 2 * R₀ / π - 2 ≤ 2 * R' / π - |z₀.im| := by
      have hpi := Real.pi_pos
      have hfrac : 2 * R₀ / π ≤ 2 * R' / π :=
        div_le_div_of_nonneg_right (by linarith [hR'_mem.1]) hpi.le
      linarith
    have hlog_final : Real.log ‖V z₀‖ ≤ D + 1 - d * (2 * R₀ / π - 2) := by
      have : d * (2 * R₀ / π - 2) ≤ d * (2 * R' / π - |z₀.im|) :=
        mul_le_mul_of_nonneg_left hR'_ge hd
      linarith
    rw [← Real.exp_log (norm_pos_iff.mpr hV0)]
    exact Real.exp_le_exp.mpr hlog_final

/-- **Normalized cap-packet decay bound (eq. (10))**: unwrapping `exp(-i q z)` and dividing by
the cap mass `∑_{r ∈ J} ‖b r‖ ≥ 1/4`. -/
theorem normalized_cap_packet_bound
    {lam φ sg T q d D : ℝ} (hlam : 0 < lam) (hsg : sg = 1 ∨ sg = -1)
    (hT : 1 ≤ T) (hq : |q| ≤ 1) (hd : 0 ≤ d)
    {S : Finset (ℤ × ℤ)} (hS : ∀ p ∈ S, p ∈ freqs lam)
    {b : ℤ × ℤ → ℂ}
    (hL1 : ∑ p ∈ S, ‖b p‖ ≤ Real.exp D)
    (hsep : ∀ p ∈ S, d ≤ |omX lam φ p - q|)
    (hcap : 1 / 4 ≤ ∑ p ∈ S.filter (fun p => q < omX lam φ p), ‖b p‖)
    {H : ℂ → ℂ}
    (hH_diff : DifferentiableOn ℂ H (ball (0 : ℂ) (4 * T)))
    (hH_bd : ∀ z ∈ ball (0 : ℂ) (4 * T), ‖H z‖ ≤ 1)
    (hH_zero : ∀ z ∈ ball (0 : ℂ) (4 * T), packet lam φ sg S b z (H z) = 0)
    (hthresh : D + 5 - d * (2 * (4 * T - 3) / π - 2) ≤ -(T ^ (1 / 3 : ℝ)))
    {z : ℂ} (hz : ‖z‖ ≤ 2) :
    ‖packet lam φ sg (S.filter (fun p => q < omX lam φ p))
        (fun p => b p / ((∑ r ∈ S.filter (fun p => q < omX lam φ p), ‖b r‖ : ℝ) : ℂ)) z (H z)‖ ≤
      Real.exp (-(T ^ (1 / 3 : ℝ))) := by
  set J := S.filter (fun p => q < omX lam φ p) with hJ_def
  set N : ℝ := ∑ r ∈ J, ‖b r‖ with hN_def
  have hN_pos : 0 < N := by linarith
  have hdiv : packet lam φ sg J (fun p => b p / (N : ℂ)) z (H z) =
      packet lam φ sg J b z (H z) / (N : ℂ) := by
    unfold packet
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  have hunwrap : packet lam φ sg J b z (H z) =
      cexp (I * (q : ℂ) * z) * cutPacket lam φ sg q J b H z := by
    unfold cutPacket
    rw [← mul_assoc, ← Complex.exp_add]
    have : I * (q : ℂ) * z + -I * (q : ℂ) * z = 0 := by ring
    rw [this, Complex.exp_zero, one_mul]
  have hexp_q : ‖cexp (I * (q : ℂ) * z)‖ ≤ Real.exp 2 := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have hre : (I * (q : ℂ) * z).re = -q * z.im := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [hre]
    have him : |z.im| ≤ 2 := (Complex.abs_im_le_norm z).trans hz
    have hmul : |-q * z.im| ≤ 2 := by
      rw [abs_mul, abs_neg]
      nlinarith [abs_nonneg q, abs_nonneg z.im]
    exact (le_abs_self _).trans hmul
  have h4_le : (4 : ℝ) ≤ Real.exp 2 := by
    have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith
  have hN_inv : N⁻¹ ≤ Real.exp 2 := by
    have h1 : N⁻¹ ≤ 4 := by
      rw [inv_le_comm₀ hN_pos (by norm_num)]
      linarith
    exact h1.trans h4_le
  have hV := cutPacket_submean_bound hlam hsg hT hd hS hL1 hsep hH_diff hH_bd hH_zero hz
  rw [hdiv, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hN_pos, hunwrap, norm_mul,
    div_eq_mul_inv, mul_comm _ N⁻¹]
  calc N⁻¹ * (‖cexp (I * (q : ℂ) * z)‖ * ‖cutPacket lam φ sg q J b H z‖)
      ≤ Real.exp 2 * (Real.exp 2 * Real.exp (D + 1 - d * (2 * (4 * T - 3) / π - 2))) := by
        refine mul_le_mul hN_inv
          (mul_le_mul hexp_q hV (norm_nonneg _) (Real.exp_nonneg _))
          (by positivity) (Real.exp_nonneg _)
    _ = Real.exp (D + 5 - d * (2 * (4 * T - 3) / π - 2)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1; ring
    _ ≤ Real.exp (-(T ^ (1 / 3 : ℝ))) := Real.exp_le_exp.mpr hthresh

/-! ### Part 4: End-to-end Section 5 wiring and asymptotic corollaries -/

/-- **Complete Section 5 theorem (explicit threshold form)**:
from §4's product approximation (6) and holomorphic nodal graph `H` on `|z| < 4T`,
produces a nonempty cap `J ⊆ S` with `ω_X ≥ 1 - 2 T^{-1/2}` whose normalized packet
satisfies `‖U(z, H z)‖ ≤ exp(-T^{1/3})` on `‖z‖ ≤ 2`. -/
theorem spectralCut_of_product_approx
    {lam φ sg θ ρ T : ℝ} (hlam : 1 ≤ lam) (hsg : sg = 1 ∨ sg = -1) (hT : 4 ≤ T)
    {S : Finset (ℤ × ℤ)} (hS : ∀ p ∈ S, p ∈ freqs lam)
    {b : ℤ × ℤ → ℂ}
    (happrox_bidisc : ∀ z y : ℂ, ‖z‖ ≤ 1 → ‖y‖ ≤ 1 →
      ‖packet lam φ sg S b z y - y * Complex.cos (z - (θ : ℂ))‖ ≤ ρ * Real.exp |z.im|)
    (happrox_real : ∀ x ∈ Icc (-T) T, ∀ y : ℂ, ‖y‖ ≤ 2 →
      ‖packet lam φ sg S b (x : ℂ) y - y * Complex.cos ((x : ℂ) - (θ : ℂ))‖ ≤ ρ)
    {H : ℂ → ℂ}
    (hH_diff : DifferentiableOn ℂ H (ball (0 : ℂ) (4 * T)))
    (hH_bd : ∀ z ∈ ball (0 : ℂ) (4 * T), ‖H z‖ ≤ 1)
    (hH_zero : ∀ z ∈ ball (0 : ℂ) (4 * T), packet lam φ sg S b z (H z) = 0)
    (hρ : ρ ≤ 1 / 16)
    (hexp1 : Real.exp (-2 * T ^ (3 / 2 : ℝ)) ≤ 1 / 16)
    (hexp2 : (Real.exp (4 * (S.card : ℝ) * Real.log (2 + (S.card : ℝ) * lam)) + 1) * 4 *
        Real.exp (-(T ^ (1 / 2 : ℝ) / 2)) ≤ 1 / 16)
    (hthresh : 4 * (S.card : ℝ) * Real.log (2 + (S.card : ℝ) * lam) + 5 -
        (T ^ (-(1 / 2) : ℝ) / (2 * ((S.card : ℝ) + 1))) * (2 * (4 * T - 3) / π - 2) ≤
        -(T ^ (1 / 3 : ℝ))) :
    ∃ J : Finset (ℤ × ℤ), J ⊆ S ∧ J.Nonempty ∧
      (∀ p ∈ J, 1 - 2 * T ^ (-(1 / 2) : ℝ) ≤ omX lam φ p) ∧
      (∀ z : ℂ, ‖z‖ ≤ 2 →
        ‖packet lam φ sg J
            (fun p => b p / ((∑ r ∈ J, ‖b r‖ : ℝ) : ℂ)) z (H z)‖ ≤
          Real.exp (-(T ^ (1 / 3 : ℝ)))) := by
  have hlam0 : 0 < lam := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  set D : ℝ := 4 * (S.card : ℝ) * Real.log (2 + (S.card : ℝ) * lam)
  set a₀ : ℝ := T ^ (-(1 / 2) : ℝ)
  set d : ℝ := a₀ / (2 * ((S.card : ℝ) + 1))
  have ha₀_pos : 0 < a₀ := Real.rpow_pos_of_pos hT0 _
  have ha₀_le : a₀ ≤ 1 / 2 := by
    have hsqrt : (2 : ℝ) ≤ Real.sqrt T := by
      rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by linarith)
    rw [show a₀ = (Real.sqrt T)⁻¹ by rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hT0.le]]
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    linarith
  have hd_nonneg : 0 ≤ d := by positivity
  -- Part 1: eq. (7).
  have hL1 : ∑ p ∈ S, ‖b p‖ ≤ Real.exp D :=
    coeff_l1_bound_of_product_approx hlam hsg (by linarith) hS happrox_bidisc
  -- Part 2: gap choice + eq. (8).
  obtain ⟨q, hq, hsep⟩ := exists_omX_gap lam φ S ha₀_pos
  have hq_abs : |q| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [hq.1, hq.2]
  set J := S.filter (fun p => q < omX lam φ p)
  have hΦy_approx : ∀ x ∈ Icc (-T) T,
      ‖packetDerivY lam φ sg S b (x : ℂ) 0 - Complex.cos ((x : ℂ) - (θ : ℂ))‖ ≤ ρ := by
    intro x hx
    have h1 := packetDerivY_approx_of_product_approx happrox_real hx
    have hρ0 : 0 ≤ ρ := le_trans (norm_nonneg _)
      (happrox_real 0 ⟨by linarith, by linarith⟩ 0 (by simp))
    linarith
  have hexp2' : ((∑ p ∈ S, ‖b p‖) + 1) * 4 * Real.exp (-(T ^ (1 / 2 : ℝ) / 2)) ≤ 1 / 16 := by
    refine le_trans ?_ hexp2
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by norm_num))
      (Real.exp_nonneg _)
  have hcap_mass : 1 / 4 ≤ ∑ p ∈ J, ‖b p‖ :=
    cap_mass_lower_bound hlam0 hsg hT1 hq.2 hS hΦy_approx hρ hexp1 hexp2'
  have hJ_ne : J.Nonempty := nonempty_of_sum_norm_pos (by linarith)
  -- Part 3: eq. (10).
  refine ⟨J, Finset.filter_subset _ _, hJ_ne, fun p hp => ?_, fun z hz => ?_⟩
  · have hlt : q < omX lam φ p := (Finset.mem_filter.mp hp).2
    linarith [hq.1]
  · exact normalized_cap_packet_bound hlam0 hsg hT1 hq_abs hd_nonneg hS hL1 hsep hcap_mass
      hH_diff hH_bd hH_zero hthresh hz

/-- Verification of the §5.2 threshold under `m ≤ T^{1/6}`, using `4/π > 1` (`π < 3.15`). -/
lemma submean_threshold_of_card_le_rpow {T D m : ℝ}
    (hT : 10 ^ 6 ≤ T) (hm0 : 0 ≤ m) (hm : m ≤ T ^ (1 / 6 : ℝ))
    (hD : D ≤ (1 / 20) * T ^ (1 / 3 : ℝ)) :
    D + 5 - (T ^ (-(1 / 2) : ℝ) / (2 * (m + 1))) * (2 * (4 * T - 3) / π - 2) ≤
      -(T ^ (1 / 3 : ℝ)) := by
  have hT0 : 0 < T := by linarith
  have hpi := Real.pi_pos
  have hpi_gt : 3 < π := Real.pi_gt_three
  have hpi_lt : π < 3.15 := Real.pi_lt_d2
  have hT16_ge : (10 : ℝ) ≤ T ^ (1 / 6 : ℝ) := by
    calc (10 : ℝ) = ((10 : ℝ) ^ (6 : ℝ)) ^ (1 / 6 : ℝ) := by
          rw [← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ T ^ (1 / 6 : ℝ) := by
          apply Real.rpow_le_rpow (by positivity)
          · norm_num at hT ⊢; exact_mod_cast hT
          · norm_num
  have hT13_eq : T ^ (1 / 3 : ℝ) = (T ^ (1 / 6 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT0.le]
    congr 1; norm_num
  have hT13_ge : (100 : ℝ) ≤ T ^ (1 / 3 : ℝ) := by
    rw [hT13_eq]; nlinarith
  have hm1_le : m + 1 ≤ (11 / 10) * T ^ (1 / 6 : ℝ) := by linarith
  have hm1_pos : 0 < m + 1 := by linarith
  have hT16_pos : 0 < T ^ (1 / 6 : ℝ) := by linarith
  have hd_ge : T ^ (-(1 / 2) : ℝ) / (2 * ((11 / 10) * T ^ (1 / 6 : ℝ))) ≤
      T ^ (-(1 / 2) : ℝ) / (2 * (m + 1)) := by
    apply div_le_div_of_nonneg_left (Real.rpow_nonneg hT0.le _) (by positivity)
    linarith
  have hnum_ge : (8 / π) * T - 4 ≤ 2 * (4 * T - 3) / π - 2 := by
    have h6 : 6 / π ≤ 2 := by rw [div_le_iff₀ hpi]; linarith
    have e : 2 * (4 * T - 3) / π - 2 = (8 / π) * T - (6 / π + 2) := by ring
    linarith
  have hnum_nonneg : 0 ≤ (8 / π) * T - 4 := by
    have : 2 * T ≤ (8 / π) * T := by
      have : 2 ≤ 8 / π := by rw [le_div_iff₀ hpi]; linarith
      nlinarith
    linarith
  have hprod_ge :
      (T ^ (-(1 / 2) : ℝ) / (2 * ((11 / 10) * T ^ (1 / 6 : ℝ)))) * ((8 / π) * T - 4) ≤
      (T ^ (-(1 / 2) : ℝ) / (2 * (m + 1))) * (2 * (4 * T - 3) / π - 2) := by
    exact mul_le_mul hd_ge hnum_ge hnum_nonneg (by positivity)
  have hpow1 : T ^ (-(1 / 2) : ℝ) / T ^ (1 / 6 : ℝ) * T = T ^ (1 / 3 : ℝ) := by
    calc T ^ (-(1 / 2) : ℝ) / T ^ (1 / 6 : ℝ) * T
        = T ^ (-(1 / 2) : ℝ) * T ^ (-(1 / 6) : ℝ) * T ^ (1 : ℝ) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg hT0.le, Real.rpow_one]
      _ = T ^ (-(1 / 2) + -(1 / 6) + 1 : ℝ) := by
          rw [← Real.rpow_add hT0, ← Real.rpow_add hT0]
      _ = T ^ (1 / 3 : ℝ) := by congr 1; norm_num
  have hpow2 : T ^ (-(1 / 2) : ℝ) / T ^ (1 / 6 : ℝ) ≤ 1 := by
    rw [div_le_one hT16_pos]
    have : T ^ (-(1 / 2) : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    linarith
  have hsimp :
      (T ^ (-(1 / 2) : ℝ) / (2 * ((11 / 10) * T ^ (1 / 6 : ℝ)))) * ((8 / π) * T - 4) =
      (40 / (11 * π)) * (T ^ (-(1 / 2) : ℝ) / T ^ (1 / 6 : ℝ) * T) -
      (20 / 11) * (T ^ (-(1 / 2) : ℝ) / T ^ (1 / 6 : ℝ)) := by
    field_simp [hpi.ne', hT16_pos.ne']
    ring
  rw [hsimp, hpow1] at hprod_ge
  have h40 : (23 / 20 : ℝ) ≤ 40 / (11 * π) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hmain : (23 / 20) * T ^ (1 / 3 : ℝ) - 2 ≤
      (40 / (11 * π)) * T ^ (1 / 3 : ℝ) - (20 / 11) * (T ^ (-(1 / 2) : ℝ) / T ^ (1 / 6 : ℝ)) := by
    have h1 : (23 / 20) * T ^ (1 / 3 : ℝ) ≤ (40 / (11 * π)) * T ^ (1 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_right h40 (by linarith)
    have h2 : (20 / 11) * (T ^ (-(1 / 2) : ℝ) / T ^ (1 / 6 : ℝ)) ≤ 2 := by
      nlinarith
    linarith
  linarith

/-- **Asymptotic Section 5 corollary (wired with `DivisorBound`)**:
for any `ε > 0`, there is a threshold `lam₀` such that for all `lam ≥ lam₀`, setting
`T = lam ^ (ε / 32)`, every packet on `S ⊆ freqs lam` satisfying §4's product approximation (6)
with `ρ ≤ 1 / 16` and vanishing along a holomorphic graph `H` (`|H| ≤ 1` on `|z| < 4T`)
admits a nonempty cap `J ⊆ S` (`ω_X ≥ 1 - 2 T^{-1/2}`) satisfying Claim I's bound (10). -/
theorem spectralCut_eventually {ε : ℝ} (hε : 0 < ε) :
    ∃ lam₀ : ℝ, 1 ≤ lam₀ ∧ ∀ lam : ℝ, lam₀ ≤ lam →
      ∀ (φ sg θ ρ : ℝ), (sg = 1 ∨ sg = -1) → ρ ≤ 1 / 16 →
      ∀ (S : Finset (ℤ × ℤ)), (∀ p ∈ S, p ∈ freqs lam) →
      ∀ (b : ℤ × ℤ → ℂ),
        (∀ z y : ℂ, ‖z‖ ≤ 1 → ‖y‖ ≤ 1 →
          ‖packet lam φ sg S b z y - y * Complex.cos (z - (θ : ℂ))‖ ≤ ρ * Real.exp |z.im|) →
        (∀ x ∈ Icc (-(lam ^ (ε / 32))) (lam ^ (ε / 32)), ∀ y : ℂ, ‖y‖ ≤ 2 →
          ‖packet lam φ sg S b (x : ℂ) y - y * Complex.cos ((x : ℂ) - (θ : ℂ))‖ ≤ ρ) →
      ∀ (H : ℂ → ℂ),
        DifferentiableOn ℂ H (ball (0 : ℂ) (4 * lam ^ (ε / 32))) →
        (∀ z ∈ ball (0 : ℂ) (4 * lam ^ (ε / 32)), ‖H z‖ ≤ 1) →
        (∀ z ∈ ball (0 : ℂ) (4 * lam ^ (ε / 32)), packet lam φ sg S b z (H z) = 0) →
      ∃ J : Finset (ℤ × ℤ), J ⊆ S ∧ J.Nonempty ∧
        (∀ p ∈ J, 1 - 2 * (lam ^ (ε / 32)) ^ (-(1 / 2) : ℝ) ≤ omX lam φ p) ∧
        (∀ z : ℂ, ‖z‖ ≤ 2 →
          ‖packet lam φ sg J
              (fun p => b p / ((∑ r ∈ J, ‖b r‖ : ℝ) : ℂ)) z (H z)‖ ≤
            Real.exp (-((lam ^ (ε / 32)) ^ (1 / 3 : ℝ)))) := by
  -- Choose `η = min (ε / 384) (1 / 2)` so `#ℰ_λ ≤ λ^η ≤ min(T^{1/12}, λ)`.
  set η : ℝ := min (ε / 384) (1 / 2) with hη_def
  have hη_pos : 0 < η := lt_min (by positivity) (by norm_num)
  have hη_le1 : η ≤ ε / 384 := min_le_left _ _
  have hη_le2 : η ≤ 1 / 2 := min_le_right _ _
  obtain ⟨lam₁, hdiv⟩ := P256.ClaimI.DivisorBound.freqs_card_le_rpow_eventually hη_pos
  obtain ⟨lam₂, -, hTlarge⟩ := rpow_large (ε / 32) (10 ^ 6) (by positivity)
  have hlo := (isLittleO_log_rpow_atTop (show (0 : ℝ) < ε / 384 by positivity)).bound
    (c := 1 / 240) (by norm_num)
  obtain ⟨lam₃, hlog_bd⟩ := Filter.eventually_atTop.mp hlo
  refine ⟨max (max (max lam₁ lam₂) lam₃) 2, le_trans (by norm_num) (le_max_right _ _),
    fun lam hlam φ sg θ ρ hsg hρ S hS b hbid hreal H hH_diff hH_bd hH_zero => ?_⟩
  have hlam1 : lam₁ ≤ lam :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _) |>.trans hlam
  have hlam2 : lam₂ ≤ lam :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _) |>.trans hlam
  have hlam3 : lam₃ ≤ lam :=
    le_trans (le_max_right _ _) (le_max_left _ _) |>.trans hlam
  have hlam_ge2 : 2 ≤ lam := (le_max_right _ _).trans hlam
  have hlam_ge1 : 1 ≤ lam := by linarith
  have hlam_pos : 0 < lam := by linarith
  set T : ℝ := lam ^ (ε / 32) with hT_def
  have hT_ge : (10 ^ 6 : ℝ) ≤ T := hTlarge lam hlam2
  have hT_pos : 0 < T := by linarith
  have hT_ge4 : 4 ≤ T := by linarith
  -- Bound `m = S.card ≤ T^{1/12} ≤ T^{1/6}` and `D ≤ (1/20) T^{1/6}`.
  have hS_sub : S ⊆ freqs lam := fun p hp => hS p hp
  have hm_le_rpow : (S.card : ℝ) ≤ lam ^ η :=
    (Nat.cast_le.mpr (Finset.card_le_card hS_sub)).trans (hdiv lam hlam1)
  have hT112 : lam ^ (ε / 384) = T ^ (1 / 12 : ℝ) := by
    rw [hT_def, ← Real.rpow_mul hlam_pos.le]; congr 1; ring
  have hm_le_T112 : (S.card : ℝ) ≤ T ^ (1 / 12 : ℝ) := by
    rw [← hT112]
    exact hm_le_rpow.trans (Real.rpow_le_rpow_of_exponent_le hlam_ge1 hη_le1)
  have hm_le_T16 : (S.card : ℝ) ≤ T ^ (1 / 6 : ℝ) :=
    hm_le_T112.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
  have hm_le_lam : (S.card : ℝ) ≤ lam := by
    calc (S.card : ℝ) ≤ lam ^ η := hm_le_rpow
      _ ≤ lam ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hlam_ge1 (by linarith)
      _ = lam := Real.rpow_one lam
  have hlog_le : Real.log (2 + (S.card : ℝ) * lam) ≤ 3 * Real.log lam := by
    have harg : 2 + (S.card : ℝ) * lam ≤ lam ^ 3 := by
      have : (S.card : ℝ) * lam ≤ lam * lam :=
        mul_le_mul_of_nonneg_right hm_le_lam hlam_pos.le
      nlinarith
    calc Real.log (2 + (S.card : ℝ) * lam)
        ≤ Real.log (lam ^ 3) := Real.log_le_log (by positivity) harg
      _ = 3 * Real.log lam := by rw [Real.log_pow]; norm_num
  have hlog_small : 12 * Real.log lam ≤ (1 / 20) * T ^ (1 / 12 : ℝ) := by
    have hb := hlog_bd lam hlam3
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hlam_ge1),
      abs_of_pos (Real.rpow_pos_of_pos hlam_pos _), hT112] at hb
    linarith
  set D : ℝ := 4 * (S.card : ℝ) * Real.log (2 + (S.card : ℝ) * lam)
  have hD_le_T16 : D ≤ (1 / 20) * T ^ (1 / 6 : ℝ) := by
    have hsq : T ^ (1 / 12 : ℝ) * T ^ (1 / 12 : ℝ) = T ^ (1 / 6 : ℝ) := by
      rw [← Real.rpow_add hT_pos]; congr 1; norm_num
    have h1 : D ≤ (S.card : ℝ) * (12 * Real.log lam) := by
      have hm0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
      dsimp only [D]
      nlinarith
    have h2 : (S.card : ℝ) * (12 * Real.log lam) ≤
        T ^ (1 / 12 : ℝ) * ((1 / 20) * T ^ (1 / 12 : ℝ)) := by
      exact mul_le_mul hm_le_T112 hlog_small
        (mul_nonneg (by norm_num) (Real.log_nonneg hlam_ge1))
        (Real.rpow_nonneg hT_pos.le _)
    calc D ≤ T ^ (1 / 12 : ℝ) * ((1 / 20) * T ^ (1 / 12 : ℝ)) := h1.trans h2
      _ = (1 / 20) * (T ^ (1 / 12 : ℝ) * T ^ (1 / 12 : ℝ)) := by ring
      _ = (1 / 20) * T ^ (1 / 6 : ℝ) := by rw [hsq]
  have hT16_ge : (10 : ℝ) ≤ T ^ (1 / 6 : ℝ) := by
    calc (10 : ℝ) = ((10 : ℝ) ^ (6 : ℝ)) ^ (1 / 6 : ℝ) := by
          rw [← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ T ^ (1 / 6 : ℝ) := by
          apply Real.rpow_le_rpow (by positivity)
          · norm_num at hT_ge ⊢; exact_mod_cast hT_ge
          · norm_num
  have hD_le_T13 : D ≤ (1 / 20) * T ^ (1 / 3 : ℝ) := by
    have : T ^ (1 / 6 : ℝ) ≤ T ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    linarith
  -- Check the three exponential / submean thresholds.
  have he_gt2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hexp_neg4 : Real.exp (-4) ≤ 1 / 16 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    have h16 : (16 : ℝ) = 2 ^ (4 : ℕ) := by norm_num
    rw [show (1 / 16 : ℝ)⁻¹ = 16 by norm_num, h16, show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num,
      Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) he_gt2 4
  have hexp1 : Real.exp (-2 * T ^ (3 / 2 : ℝ)) ≤ 1 / 16 := by
    have hT32 : (2 : ℝ) ≤ T ^ (3 / 2 : ℝ) := by
      calc (2 : ℝ) ≤ T ^ (1 : ℝ) := by rw [Real.rpow_one]; linarith
        _ ≤ T ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    exact (Real.exp_le_exp.mpr (by linarith)).trans hexp_neg4
  have hexp2 : (Real.exp D + 1) * 4 * Real.exp (-(T ^ (1 / 2 : ℝ) / 2)) ≤ 1 / 16 := by
    have hD0 : 0 ≤ D := by
      dsimp only [D]
      have hml : (0 : ℝ) ≤ (S.card : ℝ) * lam := by positivity
      have : 0 ≤ Real.log (2 + (S.card : ℝ) * lam) := Real.log_nonneg (by linarith)
      positivity
    have h1 : Real.exp D + 1 ≤ 2 * Real.exp D := by linarith [Real.one_le_exp hD0]
    have hT12_ge : (1000 : ℝ) ≤ T ^ (1 / 2 : ℝ) := by
      have hcube : T ^ (1 / 2 : ℝ) = (T ^ (1 / 6 : ℝ)) ^ 3 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le]; congr 1; norm_num
      rw [hcube]
      exact le_trans (by norm_num : (1000 : ℝ) ≤ 10 ^ 3)
        (pow_le_pow_left₀ (by norm_num) hT16_ge 3)
    have hT16_le_T12 : T ^ (1 / 6 : ℝ) ≤ T ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hdiff_exp : D - T ^ (1 / 2 : ℝ) / 2 ≤ -7 := by
      linarith
    have hexp_neg7 : Real.exp (-7) ≤ 1 / 128 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      have h128 : (128 : ℝ) = 2 ^ (7 : ℕ) := by norm_num
      rw [show (1 / 128 : ℝ)⁻¹ = 128 by norm_num, h128,
        show (7 : ℝ) = ((7 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) he_gt2 7
    calc (Real.exp D + 1) * 4 * Real.exp (-(T ^ (1 / 2 : ℝ) / 2))
        ≤ (2 * Real.exp D) * 4 * Real.exp (-(T ^ (1 / 2 : ℝ) / 2)) := by
          gcongr
      _ = 8 * (Real.exp D * Real.exp (-(T ^ (1 / 2 : ℝ) / 2))) := by ring
      _ = 8 * Real.exp (D - T ^ (1 / 2 : ℝ) / 2) := by rw [← Real.exp_add]; ring_nf
      _ ≤ 8 * Real.exp (-7) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hdiff_exp) (by norm_num)
      _ ≤ 8 * (1 / 128) := mul_le_mul_of_nonneg_left hexp_neg7 (by norm_num)
      _ = 1 / 16 := by norm_num
  have hthresh : D + 5 -
      (T ^ (-(1 / 2) : ℝ) / (2 * ((S.card : ℝ) + 1))) * (2 * (4 * T - 3) / π - 2) ≤
      -(T ^ (1 / 3 : ℝ)) :=
    submean_threshold_of_card_le_rpow hT_ge (Nat.cast_nonneg _) hm_le_T16 hD_le_T13
  exact spectralCut_of_product_approx hlam_ge1 hsg hT_ge4 hS hbid hreal
    hH_diff hH_bd hH_zero hρ hexp1 hexp2 hthresh

end P256.ClaimI.SpectralCut
