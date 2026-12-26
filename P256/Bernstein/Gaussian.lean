module

public import P256.Bernstein.Triangular

/-!
# Gaussian Bernstein inequalities for sums of plane waves

We prove both inequalities of FL1U-final, Lemma 2.2, equation (2.6). The inverse width
is denoted by s in the calculation. The Gaussian is included in each vector, so all
inner products use Lebesgue measure. The scalar identities follow by integrating
derivatives of integrable products on the whole line. The final section proves (4)
and (5) in CG-implies-Conj1 §3.2 by a Sobolev estimate and vertical translation.
-/

open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Complex Finset

noncomputable section

namespace P256.Bernstein

variable {m : ℕ} {s : ℝ}

private abbrev Space := Lp ℂ 2 (volume : Measure ℝ)

/-- The Gaussian with width σ. -/
@[expose] public def gaussian (σ x : ℝ) : ℂ := ↑(Real.exp (-(x ^ 2) / (2 * σ ^ 2)))

/-- The exponential sum with real frequencies α and complex amplitudes c. -/
@[expose] public def waves (α : Fin m → ℝ) (c : Fin m → ℂ) (x : ℝ) : ℂ :=
  ∑ j, c j * Complex.exp (I * α j * x)

private def window (s x : ℝ) : ℂ := ↑(Real.exp (-(s ^ 2) * x ^ 2 / 2))

private def tone (a x : ℝ) : ℂ := Complex.exp (I * a * x)

private def wave (s a x : ℝ) := tone a x * window s x

private def raised (s a x : ℝ) := (2 * (s : ℂ) ^ 2 * x - I * a) * wave s a x

private theorem window_inv (σ x : ℝ) : window σ⁻¹ x = gaussian σ x := by
  unfold window gaussian
  congr 2
  simp only [inv_pow, div_eq_mul_inv, mul_inv]
  ring

private theorem hasDeriv_tone (a x : ℝ) :
    HasDerivAt (tone a) (I * a * tone a x) x := by
  have hx := (hasDerivAt_id' x).ofReal_comp
  convert! ((hx.const_mul (I * (a : ℂ))).cexp) using 1
  unfold tone
  push_cast
  ring

private theorem hasDeriv_window (s x : ℝ) :
    HasDerivAt (window s) (-((s : ℂ) ^ 2) * x * window s x) x := by
  have hx := hasDerivAt_id' x
  convert! (((hx.pow 2).const_mul (-(s ^ 2))).div_const 2).exp.ofReal_comp using 1
  simp only [window, Pi.pow_apply]
  push_cast
  ring

private theorem hasDeriv_wave (s a x : ℝ) :
    HasDerivAt (wave s a) (I * a * wave s a x - (s : ℂ) ^ 2 * x * wave s a x) x := by
  convert! (hasDeriv_tone a x).fun_mul (hasDeriv_window s x) using 1
  unfold wave
  ring

private theorem hasDeriv_raised (s a x : ℝ) :
    HasDerivAt (raised s a) (2 * (s : ℂ) ^ 2 * wave s a x +
      I * a * raised s a x - (s : ℂ) ^ 2 * x * raised s a x) x := by
  have hx := (hasDerivAt_id' x).ofReal_comp
  convert! ((hx.const_mul (2 * (s : ℂ) ^ 2)).sub_const (I * a)).fun_mul
    (hasDeriv_wave s a x) using 1
  unfold raised
  push_cast
  ring

private theorem norm_wave_sq (s a x : ℝ) : ‖wave s a x‖ ^ 2 = Real.exp (-(s ^ 2) * x ^ 2) := by
  have ht : ‖tone a x‖ = 1 := by simp [tone, Complex.norm_exp]
  rw [wave, norm_mul, ht, one_mul, window, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), sq, ← Real.exp_add]
  congr 1
  ring

private theorem wave_mem (hs : 0 < s) (a : ℝ) : MemLp (wave s a) 2 volume := by
  have hc : Continuous (wave s a) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDeriv_wave s a x).continuousAt
  rw [memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable]
  simp only [norm_wave_sq]
  exact integrable_exp_neg_mul_sq (sq_pos_of_pos hs)

private theorem raised_mem (hs : 0 < s) (a : ℝ) : MemLp (raised s a) 2 volume := by
  have h : MemLp (fun x : ℝ ↦ (x : ℂ) * wave s a x) 2 volume := by
    have hc : Continuous (wave s a) :=
      continuous_iff_continuousAt.mpr fun x ↦ (hasDeriv_wave s a x).continuousAt
    rw [memLp_two_iff_integrable_sq_norm
      (Complex.continuous_ofReal.fun_mul hc).aestronglyMeasurable]
    simp only [norm_mul, mul_pow, norm_wave_sq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simpa only [Real.rpow_two] using
      integrable_rpow_mul_exp_neg_mul_sq (sq_pos_of_pos hs) (by norm_num : (-1 : ℝ) < 2)
  have ht := (h.const_mul (2 * (s : ℂ) ^ 2)).sub ((wave_mem hs a).const_mul (I * a))
  convert! ht using 1
  ext x
  simp only [raised, Pi.sub_apply]
  ring

private def U (hs : 0 < s) (a : ℝ) : Space := (wave_mem hs a).toLp _

private def V (hs : 0 < s) (a : ℝ) : Space := (raised_mem hs a).toLp _

/-- A pointwise formula for an L² vector, up to almost everywhere equality. -/
private def Rep (X : Space) (f : ℝ → ℂ) : Prop := ∀ᵐ x, X x = f x

private theorem rep_u (hs : 0 < s) (a : ℝ) : Rep (U hs a) (wave s a) :=
  (wave_mem hs a).coeFn_toLp

private theorem rep_v (hs : 0 < s) (a : ℝ) : Rep (V hs a) (raised s a) :=
  (raised_mem hs a).coeFn_toLp

namespace Rep

variable {X Y : Space} {f g : ℝ → ℂ}

private theorem smul (h : Rep X f) (z : ℂ) : Rep (z • X) (fun x ↦ z * f x) := by
  filter_upwards [Lp.coeFn_smul z X, h] with x hx h'
  rw [hx, Pi.smul_apply, smul_eq_mul, h']

private theorem sub (h : Rep X f) (k : Rep Y g) : Rep (X - Y) (fun x ↦ f x - g x) := by
  filter_upwards [Lp.coeFn_sub X Y, h, k] with x hx h' k'
  rw [hx, Pi.sub_apply, h', k']

private theorem add (h : Rep X f) (k : Rep Y g) : Rep (X + Y) (fun x ↦ f x + g x) := by
  filter_upwards [Lp.coeFn_add X Y, h, k] with x hx h' k'
  rw [hx, Pi.add_apply, h', k']

private theorem sum {Z : Fin m → Space} {p : Fin m → ℝ → ℂ} (h : ∀ i, Rep (Z i) (p i)) :
    Rep (∑ i, Z i) (fun x ↦ ∑ i, p i x) := by
  have hall : ∀ᵐ x, ∀ i, Z i x = p i x := ae_all_iff.mpr h
  filter_upwards [Lp.coeFn_finsetSum univ Z, hall] with x hx hx'
  rw [hx, Finset.sum_apply]
  exact sum_congr rfl fun i _ ↦ hx' i

private theorem integrable (h : Rep X f) (k : Rep Y g) :
    Integrable (fun x ↦ g x * conj (f x)) := by
  apply (L2.integrable_inner (𝕜 := ℂ) X Y).congr
  filter_upwards [h, k] with x hx kx
  simp only [RCLike.inner_apply, hx, kx]

private theorem inner_eq (h : Rep X f) (k : Rep Y g) :
    ⟪X, Y⟫_ℂ = ∫ x, g x * conj (f x) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h, k] with x hx kx
  simp only [RCLike.inner_apply, hx, kx]

end Rep

private theorem conj_wave (s a x : ℝ) : conj (wave s a x) = wave s (-a) x := by
  simp only [wave, tone, window, map_mul, ← Complex.exp_conj, Complex.conj_I,
    Complex.conj_ofReal, Complex.ofReal_neg, neg_mul, mul_neg]

/-- Integrating the derivative of the product transfers the Gaussian derivative from
the second vector to the ambient adjoint on the first vector. -/
private theorem transfer (hs : 0 < s) (a : ℝ) {Y T : Space} {y t : ℝ → ℂ}
    (hy : Rep Y y) (ht : Rep T t)
    (hd : ∀ x : ℝ, HasDerivAt y (t x - (s : ℂ) ^ 2 * x * y x) x) :
    ⟪V hs a, Y⟫_ℂ = ⟪U hs a, T⟫_ℂ := by
  have hu := rep_u hs a
  have hv := rep_v hs a
  have hder (x : ℝ) : HasDerivAt (fun r ↦ y r * conj (wave s a r))
      (t x * conj (wave s a x) - y x * conj (raised s a x)) x := by
    simp only [raised, map_mul, map_sub, map_pow, Complex.conj_ofReal, Complex.conj_I,
      map_ofNat, conj_wave]
    convert! (hd x).fun_mul (hasDeriv_wave s (-a) x) using 1
    push_cast
    ring
  have h1 := hu.integrable ht
  have h2 := hv.integrable hy
  have heq := integral_eq_zero_of_hasDerivAt_of_integrable hder (h1.sub h2) (hu.integrable hy)
  rw [integral_sub h1 h2, sub_eq_zero] at heq
  rw [hv.inner_eq hy, hu.inner_eq ht]
  exact heq.symm

private theorem wave_data (hs : 0 < s) (α : Fin m → ℝ) :
    WaveData (fun i ↦ U hs (α i)) (fun i ↦ V hs (α i)) (fun i ↦ I * α i) s := by
  have adj (a b : ℝ) : ⟪V hs a, U hs b⟫_ℂ = ⟪U hs a, (I * b) • U hs b⟫_ℂ :=
    transfer hs a (rep_u hs b) ((rep_u hs b).smul (I * b)) (hasDeriv_wave s b)
  refine ⟨fun i j ↦ adj _ _, fun i j ↦ ?_⟩
  have ht := transfer hs (α i) (rep_v hs (α j))
    (((rep_u hs (α j)).smul (2 * (s : ℂ) ^ 2)).add ((rep_v hs (α j)).smul (I * α j)))
    (hasDeriv_raised s (α j))
  have hs' : ⟪U hs (α i), V hs (α j)⟫_ℂ =
      ⟪(I * α i) • U hs (α i), U hs (α j)⟫_ℂ := by
    rw [← inner_conj_symm, adj, inner_conj_symm]
  rw [ht, inner_add_right, inner_smul_right, inner_smul_right, hs',
    inner_smul_right, add_comm]

/-- The L² norm against Lebesgue measure. The main theorem also supplies MemLp
for all three functions that occur in the inequalities. -/
@[expose] public def l2 (f : ℝ → ℂ) : ℝ := Real.sqrt (∫ x, ‖f x‖ ^ 2)

private theorem Rep.mem {X : Space} {f : ℝ → ℂ} (h : Rep X f) : MemLp f 2 volume :=
  MemLp.ae_eq h (Lp.memLp X)

private theorem Rep.norm_eq {X : Space} {f : ℝ → ℂ} (h : Rep X f) : l2 f = ‖X‖ := by
  have heq : (∫ x, ‖f x‖ ^ 2) = ‖X‖ ^ 2 := by
    apply Complex.ofReal_injective
    have hc := h.inner_eq h
    simp only [inner_self_eq_norm_sq_to_K, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      integral_complex_ofReal] at hc
    simpa using hc.symm
  rw [l2, heq, Real.sqrt_sq (norm_nonneg X)]

/-- The derivative of the unweighted exponential sum. -/
public theorem hasDerivAt_waves (α : Fin m → ℝ) (c : Fin m → ℂ) (x : ℝ) :
    HasDerivAt (waves α c) (waves α (fun i ↦ c i * (I * α i)) x) x := by
  unfold waves
  refine HasDerivAt.fun_sum fun j _ ↦ ?_
  rw [mul_assoc (c j)]
  exact (hasDeriv_tone (α j) x).const_mul (c j)

private theorem weighted_rep (hs : 0 < s) (α : Fin m → ℝ) (c : Fin m → ℂ) :
    Rep (∑ i, c i • U hs (α i)) (fun x ↦ waves α c x * window s x) := by
  have hr := Rep.sum (fun i ↦ (rep_u hs (α i)).smul (c i))
  simpa only [waves, sum_mul, mul_assoc, wave, tone] using hr

private theorem weighted_deriv_rep (hs : 0 < s) (α : Fin m → ℝ) (c : Fin m → ℂ) :
    Rep (∑ i, c i • (I * α i) • U hs (α i)) (fun x ↦ deriv (waves α c) x * window s x) := by
  have hr := weighted_rep hs α (fun i ↦ c i * (I * α i))
  simpa only [mul_smul, (hasDerivAt_waves α c _).deriv] using hr

private theorem deriv_weighted_rep (hs : 0 < s) (α : Fin m → ℝ) (c : Fin m → ℂ) :
    Rep ((-I / 2) • ((∑ i, c i • (I * α i) • U hs (α i)) - ∑ i, c i • V hs (α i)))
      (fun x ↦ -I * deriv (fun t ↦ waves α c t * window s t) x) := by
  have hr := ((weighted_deriv_rep hs α c).sub
    (Rep.sum fun i ↦ (rep_v hs (α i)).smul (c i))).smul (-I / 2)
  filter_upwards [hr] with x hx
  rw [hx, ((hasDerivAt_waves α c x).fun_mul (hasDeriv_window s x)).deriv,
    (hasDerivAt_waves α c x).deriv]
  simp only [waves, raised, wave, tone, sum_mul, mul_sum, ← sum_sub_distrib,
    ← sum_add_distrib]
  exact sum_congr rfl fun i _ ↦ by ring

/-- Gaussian Bernstein inequalities (FL1U-final, Lemma 2.2, equation (2.6)).
Here f is the original exponential sum and G the real Gaussian of width σ.
All derivatives are with respect to the real coordinate. -/
public theorem gaussian_bernstein {σ L : ℝ} (hσ : 0 < σ) (hL : 0 ≤ L)
    (α : Fin m → ℝ) (c : Fin m → ℂ) (hα : ∀ i, |α i| ≤ L) :
    let f := waves α c
    let G := gaussian σ
    MemLp (fun x ↦ f x * G x) 2 volume ∧
    MemLp (fun x ↦ deriv f x * G x) 2 volume ∧
    MemLp (fun x ↦ -I * deriv (fun t ↦ f t * G t) x) 2 volume ∧
    l2 (fun x ↦ deriv f x * G x) ≤
      (L + Real.sqrt ((m : ℝ) * (m - 1)) / σ) * l2 (fun x ↦ f x * G x) ∧
    l2 (fun x ↦ -I * deriv (fun t ↦ f t * G t) x) ≤
      (L + ((m : ℝ) + 1) / σ) * l2 (fun x ↦ f x * G x) := by
  have hs := inv_pos.mpr hσ
  have h := wave_data hs α
  have hz (i : Fin m) : ‖I * (α i : ℂ)‖ ≤ L := by
    simpa only [norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs] using hα i
  have ha := weighted_rep hs α c
  have hb := weighted_deriv_rep hs α c
  have hd := deriv_weighted_rep hs α c
  simp only [window_inv] at ha hb hd
  refine ⟨ha.mem, hb.mem, hd.mem, ?_, ?_⟩
  · rw [hb.norm_eq, ha.norm_eq, div_eq_mul_inv]
    exact h.bernstein hL hz hs.le c
  · rw [hd.norm_eq, ha.norm_eq, norm_smul, norm_div, norm_neg, norm_I,
      Complex.norm_ofNat, div_eq_mul_inv _ σ]
    linarith only [h.skew hL hz hs.le c]

/-- The first Gaussian inequality as used by Claim I, equation (F5). -/
public theorem f5 {σ L : ℝ} (hσ : 0 < σ) (hL : 0 ≤ L)
    (α : Fin m → ℝ) (c : Fin m → ℂ) (hα : ∀ i, |α i| ≤ L) :
    l2 (fun x ↦ deriv (waves α c) x * gaussian σ x) ≤
      (L + Real.sqrt ((m : ℝ) * (m - 1)) / σ) * l2 (fun x ↦ waves α c x * gaussian σ x) :=
  (gaussian_bernstein hσ hL α c hα).2.2.2.1

/-! ## Pointwise evaluation via one-dimensional Sobolev and the triangular estimate -/

private theorem Rep.integral_sq {X : Space} {f : ℝ → ℂ} (h : Rep X f) :
    (∫ x, ‖f x‖ ^ 2) = ‖X‖ ^ 2 := by
  rw [← h.norm_eq, l2, Real.sq_sqrt (integral_nonneg (fun _ ↦ sq_nonneg _))]

private theorem sobolev {X P : Space} {f p : ℝ → ℂ} (hf : Rep X f) (hp : Rep P p)
    {a : ℝ} (hd : ∀ x, HasDerivAt f (p x + I * a * f x) x) (t x : ℝ) :
    t * ‖f x‖ ^ 2 ≤ t ^ 2 * ‖X‖ ^ 2 + ‖P‖ ^ 2 := by
  let d (r : ℝ) := t * (2 * ⟪f r, p r⟫_ℝ)
  have he (r : ℝ) : HasDerivAt (fun y ↦ t * ‖f y‖ ^ 2) (d r) r := by
    have hz : ⟪f r, I * a * f r⟫_ℝ = 0 := by
      rw [real_inner_eq_re_inner ℂ, RCLike.inner_apply, mul_assoc (I * a),
        Complex.mul_conj, RCLike.re_to_complex]
      simp
    simpa only [inner_add_right, hz, add_zero, d] using (hd r).norm_sq.const_mul t
  have hi : Integrable (fun r ↦ ⟪f r, p r⟫_ℝ) := by
    apply (L2.integrable_inner (𝕜 := ℝ) X P).congr
    filter_upwards [hf, hp] with r h1 h2
    rw [h1, h2]
  have hid : Integrable d := (hi.const_mul 2).const_mul t
  have hif := hf.mem.norm.integrable_sq
  have hip := hp.mem.norm.integrable_sq
  have hlim := tendsto_zero_of_hasDerivAt_of_integrableOn_Iic (a := x)
    (fun r _ ↦ he r) hid.integrableOn (hif.const_mul t).integrableOn
  have ht := integral_Iic_of_hasDerivAt_of_tendsto' (a := x) (fun r _ ↦ he r)
    hid.integrableOn hlim
  rw [sub_zero] at ht
  have hib := (hif.const_mul (t ^ 2)).add hip
  calc
    _ = ∫ r in Set.Iic x, d r := ht.symm
    _ ≤ ∫ r in Set.Iic x, (t ^ 2 * ‖f r‖ ^ 2 + ‖p r‖ ^ 2) := by
      refine integral_mono hid.integrableOn hib.integrableOn fun r ↦ ?_
      have hn := sq_nonneg ‖t • f r - p r‖
      rw [norm_sub_sq (𝕜 := ℝ), inner_smul_left, norm_smul, mul_pow, Real.norm_eq_abs,
        sq_abs] at hn
      simp only [RCLike.conj_to_real, RCLike.re_to_real] at hn
      dsimp only [d]
      linarith
    _ ≤ ∫ r, (t ^ 2 * ‖f r‖ ^ 2 + ‖p r‖ ^ 2) :=
      setIntegral_le_integral hib (Filter.Eventually.of_forall fun r ↦ by
        exact add_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
    _ = _ := by
      rw [integral_add (hif.const_mul (t ^ 2)) hip, integral_const_mul, hf.integral_sq,
        hp.integral_sq]

private theorem centered_norm (X D V : Space) (a : ℝ)
    (hadj : ⟪V, X⟫_ℂ = ⟪X, D⟫_ℂ)
    (he : ‖V‖ ^ 2 = ‖D‖ ^ 2 + 2 * s ^ 2 * ‖X‖ ^ 2) :
    ‖(1 / 2 : ℂ) • (D - V) - (I * a) • X‖ ^ 2 ≤
      ‖D - (I * a) • X‖ ^ 2 + s ^ 2 * ‖X‖ ^ 2 := by
  let Z := (I * a) • X
  have hz : RCLike.re ⟪V, Z⟫_ℂ = -RCLike.re ⟪D, Z⟫_ℂ := by
    unfold Z
    rw [inner_smul_right, inner_smul_right, hadj, ← inner_conj_symm D X]
    simp only [RCLike.re_to_complex, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hadd : ‖V + Z‖ ^ 2 = ‖D - Z‖ ^ 2 + 2 * s ^ 2 * ‖X‖ ^ 2 := by
    rw [norm_add_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ), hz, he]
    ring
  have hdiff : (1 / 2 : ℂ) • (D - V) - Z = (1 / 2 : ℂ) • (D - Z - (V + Z)) := by
    module
  change ‖(1 / 2 : ℂ) • (D - V) - Z‖ ^ 2 ≤ ‖D - Z‖ ^ 2 + _
  rw [hdiff, norm_smul, norm_div, norm_one, Complex.norm_ofNat, mul_pow, norm_sub_sq (𝕜 := ℂ)]
  have hn := sq_nonneg ‖D - Z + (V + Z)‖
  rw [norm_add_sq (𝕜 := ℂ)] at hn
  linarith

private theorem wave_eval (hs : 0 < s) (α : Fin m → ℝ) (c : Fin m → ℂ) (a t x : ℝ) :
    t * ‖waves α c x * window s x‖ ^ 2 ≤
      (t ^ 2 + s ^ 2) * ‖∑ j, c j • U hs (α j)‖ ^ 2 +
      ‖(∑ j, c j • (I * α j) • U hs (α j)) - (I * a) • ∑ j, c j • U hs (α j)‖ ^ 2 := by
  let X := ∑ j, c j • U hs (α j)
  let D := ∑ j, c j • (I * α j) • U hs (α j)
  let W := ∑ j, c j • V hs (α j)
  let g (r : ℝ) := waves α c r * window s r
  have hx : Rep X g := weighted_rep hs α c
  have hd : Rep ((1 / 2 : ℂ) • (D - W)) (deriv g) := by
    have h := (deriv_weighted_rep hs α c).smul I
    rw [smul_smul, show I * (-I / 2) = 1 / 2 by rw [← mul_div_assoc, mul_neg, I_mul_I]; ring] at h
    simpa only [← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul] using h
  have hdiff (r : ℝ) : HasDerivAt g (deriv g r - I * a * g r + I * a * g r) r := by
    rw [sub_add_cancel]
    exact ((hasDerivAt_waves α c r).fun_mul (hasDeriv_window s r)).differentiableAt.hasDerivAt
  have hv : ⟪W, X⟫_ℂ = ⟪X, D⟫_ℂ := by
    have ha (i j : Fin m) : ⟪V hs (α i), U hs (α j)⟫_ℂ =
        ⟪U hs (α i), (I * α j) • U hs (α j)⟫_ℂ := (wave_data hs α).adj i j
    simp only [W, D, X, sum_inner, inner_sum, inner_smul_left, inner_smul_right, ha, mul_sum]
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring
  have hnorm := centered_norm X D W a hv ((wave_data hs α).norm_adjoint c)
  have he := sobolev hx (hd.sub (hx.smul (I * a))) hdiff t x
  change t * ‖g x‖ ^ 2 ≤ (t ^ 2 + s ^ 2) * ‖X‖ ^ 2 + ‖D - (I * a) • X‖ ^ 2
  linarith only [he, hnorm]

/-- Evaluation with a free Sobolev parameter. Taking t = 1/σ suffices for (4).
The optimized choice t = √m/σ improves the growth in m to m^(3/4). -/
public theorem pointwise_sq {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t)
    (α : Fin m → ℝ) (c : Fin m → ℂ) (x : ℝ) :
    t * ‖waves α c x * gaussian σ x‖ ^ 2 ≤
      ((m : ℝ) * t ^ 2 + m ^ 2 * (σ⁻¹) ^ 2) * l2 (fun r ↦ waves α c r * gaussian σ r) ^ 2 := by
  let F : (Fin m → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun d ↦ waves α d x * window σ⁻¹ x
      map_add' := by
        intro d b
        simp [waves, add_mul, sum_add_distrib]
      map_smul' := by
        intro z d
        simp [waves, ← mul_sum, mul_assoc] }
  have hs := inv_pos.mpr hσ
  have h := (wave_data hs α).evaluation ht F (fun i d ↦ wave_eval hs α d (α i) t x) c
  rw [← (weighted_rep hs α c).norm_eq] at h
  simpa only [F, LinearMap.coe_mk, AddHom.coe_mk, window_inv] using h

/-- The uniform evaluation bound (4) in CG-implies-Conj1, §3.2. No frequency
or separation bound enters this estimate. -/
public theorem pointwise {σ : ℝ} (hσ : 0 < σ) (α : Fin m → ℝ) (c : Fin m → ℂ) (x : ℝ) :
    ‖waves α c x * gaussian σ x‖ ≤
      (2 * m / Real.sqrt σ) * l2 (fun r ↦ waves α c r * gaussian σ r) := by
  let N := l2 (fun r ↦ waves α c r * gaussian σ r)
  have hn : 0 ≤ N := Real.sqrt_nonneg _
  have hm : (m : ℝ) ≤ (m : ℝ) ^ 2 := by
    exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) m
  have hs := inv_pos.mpr hσ
  change _ ≤ (2 * m / Real.sqrt σ) * N
  refine le_of_sq_le_sq ((mul_le_mul_iff_right₀ hs).mp ?_) (by positivity)
  apply (pointwise_sq hσ hs α c x).trans
  rw [mul_pow (_ / _), div_pow, Real.sq_sqrt hσ.le, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  calc
    _ ≤ (4 * (m : ℝ) ^ 2) * (σ⁻¹) ^ 2 := by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
    _ = _ := by rw [div_eq_mul_inv]; ring

/-- Entire extension of the exponential sum. -/
@[expose] public def wavesC (α : Fin m → ℝ) (c : Fin m → ℂ) (z : ℂ) : ℂ :=
  ∑ j, c j * Complex.exp (I * α j * z)

@[simp] public theorem wavesC_real (α : Fin m → ℝ) (c : Fin m → ℂ) (x : ℝ) :
    wavesC α c x = waves α c x := rfl

/-- Amplitudes after a translation by iy. -/
@[expose] public def shift (α : Fin m → ℝ) (c : Fin m → ℂ) (y : ℝ) (i : Fin m) :=
  c i * Complex.exp (-(α i : ℂ) * y)

public theorem wavesC_shift (α : Fin m → ℝ) (c : Fin m → ℂ) (z : ℂ) :
    wavesC α c z = waves α (shift α c z.im) z.re := by
  unfold wavesC waves shift
  refine sum_congr rfl fun i _ ↦ ?_
  have h : I * α i * z = -(α i : ℂ) * z.im + I * α i * z.re := by
    calc
      _ = I * α i * ((z.re : ℂ) + z.im * I) := by rw [Complex.re_add_im]
      _ = _ := by linear_combination (α i : ℂ) * z.im * Complex.I_sq
  rw [h, Complex.exp_add, ← mul_assoc]

private theorem shift_deriv (α : Fin m → ℝ) (c : Fin m → ℂ) (y t : ℝ) (j : Fin m) :
    HasDerivAt (fun r ↦ shift α c (r * y) j)
      ((I * y) * (shift α c (t * y) j * (I * α j))) t := by
  unfold shift
  have h := (((hasDerivAt_id' t).mul_const y).ofReal_comp.const_mul (-(α j : ℂ))).cexp
  convert! h.const_mul (c j) using 1
  push_cast
  linear_combination (y : ℂ) * c j * α j * Complex.exp (-(α j : ℂ) * (t * (y : ℂ))) *
    Complex.I_sq

/-- The vertical translation estimate in the weighted space. Apply Grönwall to
the finite sum along the segment from 0 to iy. -/
public theorem shift_l2 {σ L : ℝ} (hσ : 0 < σ) (hL : 0 ≤ L)
    (α : Fin m → ℝ) (c : Fin m → ℂ) (hα : ∀ i, |α i| ≤ L) (y : ℝ) :
    l2 (fun r ↦ waves α (shift α c y) r * gaussian σ r) ≤
      l2 (fun r ↦ waves α c r * gaussian σ r) * Real.exp ((L + m / σ) * |y|) := by
  have hs := inv_pos.mpr hσ
  let F (t : ℝ) := ∑ j, shift α c (t * y) j • U hs (α j)
  let D (t : ℝ) := ∑ j, shift α c (t * y) j • (I * α j) • U hs (α j)
  have hd (t : ℝ) : HasDerivAt F ((I * y) • D t) t := by
    unfold F D
    rw [smul_sum]
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    simpa only [mul_smul] using (shift_deriv α c y t j).smul_const (U hs (α j))
  have hz (i : Fin m) : ‖I * (α i : ℂ)‖ ≤ L := by
    simpa only [norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs] using hα i
  have hm : Real.sqrt ((m : ℝ) * (m - 1)) ≤ m := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith [(Nat.cast_nonneg (α := ℝ) m)]
  have hb (t : ℝ) :
      ‖(I * y) • D t‖ ≤ (L + (m : ℝ) / σ) * |y| * ‖F t‖ + 0 := by
    rw [norm_smul, norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      add_zero, mul_comm _ |y|, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    apply ((wave_data hs α).bernstein hL hz hs.le (shift α c (t * y))).trans
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right hm hs.le)) (norm_nonneg _)
  have hc : Continuous F := continuous_iff_continuousAt.mpr fun t ↦ (hd t).continuousAt
  have h := norm_le_gronwallBound_of_norm_deriv_right_le
    (f := F) (f' := fun t ↦ (I * y) • D t) (a := 0) (b := 1) hc.continuousOn
    (fun t _ ↦ (hd t).hasDerivWithinAt) (le_refl _) (fun t _ ↦ hb t)
    1 ⟨zero_le_one, le_rfl⟩
  have he (d : Fin m → ℂ) : l2 (fun r ↦ waves α d r * gaussian σ r) =
      ‖∑ j, d j • U hs (α j)‖ := by
    simpa only [window_inv] using (weighted_rep hs α d).norm_eq
  have h0 : shift α c 0 = c := by ext j; simp [shift]
  rw [he, he]
  simpa only [F, gronwallBound_ε0, sub_zero, mul_one, zero_mul, one_mul, h0] using h

/-- Complex evaluation (5) with an explicit constant and no inverse frequency gaps. -/
public theorem pointwise_complex {σ L : ℝ} (hσ : 0 < σ) (hL : 0 ≤ L)
    (α : Fin m → ℝ) (c : Fin m → ℂ) (hα : ∀ i, |α i| ≤ L) (z : ℂ) :
    ‖wavesC α c z * gaussian σ z.re‖ ≤
      (2 * m / Real.sqrt σ) * l2 (fun r ↦ waves α c r * gaussian σ r) *
        Real.exp ((L + m / σ) * |z.im|) := by
  rw [wavesC_shift, mul_assoc]
  exact (pointwise hσ α (shift α c z.im) z.re).trans
    (mul_le_mul_of_nonneg_left (shift_l2 hσ hL α c hα z.im) (by positivity))

end P256.Bernstein
