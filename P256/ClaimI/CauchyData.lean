module

public import P256.Bernstein.Gaussian
public import P256.Assembly

@[expose] public section

noncomputable section

open Real Complex Set Filter MeasureTheory Finset Topology
open scoped InnerProductSpace ComplexConjugate
open P256.Bernstein P256.Assembly

namespace P256.ClaimI.CauchyData

/-! ### Section 0: `L²` norm helpers and Gaussian integrability toolkit -/

lemma l2_nonneg (f : ℝ → ℂ) : 0 ≤ l2 f := Real.sqrt_nonneg _

lemma l2_sq (f : ℝ → ℂ) : l2 f ^ 2 = ∫ x, ‖f x‖ ^ 2 :=
  Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

lemma l2_eq_norm_toLp {f : ℝ → ℂ} (hf : MemLp f 2 volume) :
    l2 f = ‖hf.toLp f‖ := by
  have heq : (∫ x, ‖f x‖ ^ 2) = ‖hf.toLp f‖ ^ 2 := by
    apply Complex.ofReal_injective
    have hc : ⟪hf.toLp f, hf.toLp f⟫_ℂ = ∫ x, f x * conj (f x) := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hf.coeFn_toLp] with x hx
      simp only [RCLike.inner_apply, hx]
    simp only [inner_self_eq_norm_sq_to_K, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      integral_complex_ofReal] at hc
    simpa using hc.symm
  rw [l2, heq, Real.sqrt_sq (norm_nonneg _)]

lemma l2_const_mul (c : ℂ) (f : ℝ → ℂ) :
    l2 (fun x => c * f x) = ‖c‖ * l2 f := by
  unfold l2
  have h1 : (fun x => ‖c * f x‖ ^ 2) = fun x => ‖c‖ ^ 2 * ‖f x‖ ^ 2 := by
    ext x; rw [norm_mul, mul_pow]
  rw [h1, integral_const_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

lemma l2_neg (f : ℝ → ℂ) : l2 (fun x => -f x) = l2 f := by
  unfold l2
  simp only [norm_neg]

lemma l2_add_le {f g : ℝ → ℂ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    l2 (fun x => f x + g x) ≤ l2 f + l2 g := by
  have hfg : MemLp (fun x => f x + g x) 2 volume := hf.add hg
  rw [l2_eq_norm_toLp hfg, l2_eq_norm_toLp hf, l2_eq_norm_toLp hg]
  have hsum : hfg.toLp (fun x => f x + g x) = hf.toLp f + hg.toLp g := by
    apply Lp.ext_iff.mpr
    filter_upwards [hfg.coeFn_toLp, Lp.coeFn_add (hf.toLp f) (hg.toLp g),
      hf.coeFn_toLp, hg.coeFn_toLp] with x hx hadd hfx hgx
    rw [hx, hadd, Pi.add_apply, hfx, hgx]
  rw [hsum]
  exact norm_add_le _ _

lemma l2_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, MemLp (f i) 2 volume) :
    l2 (fun x => ∑ i ∈ s, f i x) ≤ ∑ i ∈ s, l2 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [l2]
  | @insert a s ha ih =>
    have ha_mem : MemLp (f a) 2 volume := hf a (Finset.mem_insert_self a s)
    have hs_mem : ∀ i ∈ s, MemLp (f i) 2 volume := fun i hi =>
      hf i (Finset.mem_insert_of_mem hi)
    have hsum_mem : MemLp (fun x => ∑ i ∈ s, f i x) 2 volume := by
      have := memLp_finsetSum s hs_mem
      simpa [Finset.sum_apply] using this
    have hrew : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hrew, Finset.sum_insert ha]
    exact (l2_add_le ha_mem hsum_mem).trans (add_le_add le_rfl (ih hs_mem))

lemma integrable_sq_norm_of_memLp {f : ℝ → ℂ} (hf : MemLp f 2 volume) :
    Integrable (fun x => ‖f x‖ ^ 2) volume :=
  (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf

lemma l2_mono_norm {f g : ℝ → ℂ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (hfg : ∀ x, ‖f x‖ ≤ ‖g x‖) : l2 f ≤ l2 g := by
  apply Real.sqrt_le_sqrt
  refine integral_mono (integrable_sq_norm_of_memLp hf) (integrable_sq_norm_of_memLp hg) fun x => ?_
  exact pow_le_pow_left₀ (norm_nonneg _) (hfg x) 2

lemma l2_indicator_add_compl_le {S : Set ℝ} (hS : MeasurableSet S) {f : ℝ → ℂ}
    (hf : MemLp f 2 volume) :
    l2 f ≤ l2 (S.indicator f) + l2 (Sᶜ.indicator f) := by
  have h1 : f = fun x => S.indicator f x + Sᶜ.indicator f x := by
    ext x
    by_cases hx : x ∈ S <;> simp [Set.indicator, hx]
  conv_lhs => rw [h1]
  exact l2_add_le (hf.indicator hS.nullMeasurableSet) (hf.indicator hS.compl.nullMeasurableSet)

/-- The `L²` norm restricted to a subset `S ⊆ ℝ`. -/
def l2Set (S : Set ℝ) (f : ℝ → ℂ) : ℝ := Real.sqrt (∫ x in S, ‖f x‖ ^ 2)

lemma l2Set_nonneg (S : Set ℝ) (f : ℝ → ℂ) : 0 ≤ l2Set S f := Real.sqrt_nonneg _

lemma l2Set_sq (S : Set ℝ) (f : ℝ → ℂ) : l2Set S f ^ 2 = ∫ x in S, ‖f x‖ ^ 2 :=
  Real.sq_sqrt (setIntegral_nonneg_of_ae (Eventually.of_forall fun _ => sq_nonneg _))

lemma l2Set_eq_l2_indicator {S : Set ℝ} (hS : MeasurableSet S) (f : ℝ → ℂ) :
    l2Set S f = l2 (S.indicator f) := by
  unfold l2Set l2
  congr 1
  rw [← integral_indicator hS]
  congr 1
  ext x
  by_cases hx : x ∈ S <;> simp [Set.indicator, hx]

lemma l2Set_mono_set {S T : Set ℝ} (hST : S ⊆ T) {f : ℝ → ℂ} (hf : MemLp f 2 volume) :
    l2Set S f ≤ l2Set T f := by
  apply Real.sqrt_le_sqrt
  exact setIntegral_mono_set (integrable_sq_norm_of_memLp hf).integrableOn
    (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall hST)

/-! #### Elementary Gaussian facts and integrability -/

lemma norm_gaussian (σ x : ℝ) : ‖gaussian σ x‖ = Real.exp (-(x ^ 2) / (2 * σ ^ 2)) := by
  rw [gaussian, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

lemma norm_gaussian_sq (σ x : ℝ) : ‖gaussian σ x‖ ^ 2 = Real.exp (-(x ^ 2) / σ ^ 2) := by
  rw [norm_gaussian, sq, ← Real.exp_add]
  congr 1
  ring

lemma continuous_gaussian (σ : ℝ) : Continuous (gaussian σ) := by
  unfold gaussian
  fun_prop

lemma integrable_exp_neg_div_sq {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ => Real.exp (-(x ^ 2) / a)) volume := by
  have h : (fun x : ℝ => Real.exp (-(x ^ 2) / a)) = fun x : ℝ => Real.exp (-a⁻¹ * x ^ 2) := by
    ext x; congr 1; ring
  rw [h]
  exact integrable_exp_neg_mul_sq (inv_pos.mpr ha)

lemma memLp_gaussian {σ : ℝ} (hσ : 0 < σ) : MemLp (gaussian σ) 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm (continuous_gaussian σ).aestronglyMeasurable]
  simp only [norm_gaussian_sq]
  exact integrable_exp_neg_div_sq (sq_pos_of_pos hσ)

lemma continuous_waves {m : ℕ} (α : Fin m → ℝ) (c : Fin m → ℂ) : Continuous (waves α c) := by
  unfold waves
  exact continuous_finsetSum _ fun i _ =>
    continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))

lemma norm_waves_le {m : ℕ} (α : Fin m → ℝ) (c : Fin m → ℂ) (x : ℝ) :
    ‖waves α c x‖ ≤ ∑ i, ‖c i‖ := by
  unfold waves
  calc ‖∑ j, c j * Complex.exp (I * α j * x)‖
      ≤ ∑ j, ‖c j * Complex.exp (I * α j * x)‖ := norm_sum_le _ _
    _ = ∑ j, ‖c j‖ := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [norm_mul, show I * (α j : ℂ) * (x : ℂ) = I * ((α j * x : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_exp_I_mul_ofReal, mul_one]

lemma memLp_waves_gaussian {m : ℕ} {σ : ℝ} (hσ : 0 < σ) (α : Fin m → ℝ) (c : Fin m → ℂ) :
    MemLp (fun x => waves α c x * gaussian σ x) 2 volume := by
  have hL : 0 ≤ ∑ i, |α i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hα : ∀ i, |α i| ≤ ∑ j, |α j| := fun i =>
    Finset.single_le_sum (f := fun j => |α j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  exact (gaussian_bernstein hσ hL α c hα).1

/-! ### Section 1: Wave space, Helmholtz operator `A = 1 + D²`, and eq. (2) -/

/-- The one-dimensional Helmholtz operator `A q = q + q''`. -/
def helmA (q : ℝ → ℂ) (x : ℝ) : ℂ := q x + deriv (deriv q) x

/-- The Bernstein constant `b = 1 + √(m(m - 1)) / σ` from (F5) with `L = 1`. -/
def bernB (m : ℕ) (σ : ℝ) : ℝ := 1 + Real.sqrt ((m : ℝ) * (m - 1)) / σ

lemma one_le_bernB (m : ℕ) {σ : ℝ} (hσ : 0 < σ) : 1 ≤ bernB m σ := by
  unfold bernB
  have : 0 ≤ Real.sqrt ((m : ℝ) * (m - 1)) / σ := div_nonneg (Real.sqrt_nonneg _) hσ.le
  linarith

lemma bernB_pos (m : ℕ) {σ : ℝ} (hσ : 0 < σ) : 0 < bernB m σ :=
  lt_of_lt_of_le zero_lt_one (one_le_bernB m hσ)

lemma deriv_waves {m : ℕ} (α : Fin m → ℝ) (c : Fin m → ℂ) :
    deriv (waves α c) = waves α (fun i => I * (α i : ℂ) * c i) := by
  ext x
  rw [(hasDerivAt_waves α c x).deriv]
  unfold waves
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma deriv_deriv_waves {m : ℕ} (α : Fin m → ℝ) (c : Fin m → ℂ) :
    deriv (deriv (waves α c)) = waves α (fun i => -((α i : ℂ) ^ 2) * c i) := by
  rw [deriv_waves, deriv_waves]
  congr 1
  ext i
  have hI : I * I = -1 := Complex.I_mul_I
  linear_combination ((α i : ℂ) ^ 2 * c i) * hI

lemma helmA_waves {m : ℕ} (α : Fin m → ℝ) (c : Fin m → ℂ) :
    helmA (waves α c) = waves α (fun i => (1 - (α i : ℂ) ^ 2) * c i) := by
  ext x
  simp only [helmA, deriv_deriv_waves, waves, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma iter_helmA_waves {m : ℕ} (α : Fin m → ℝ) (c : Fin m → ℂ) (r : ℕ) :
    helmA^[r] (waves α c) = waves α (fun i => (1 - (α i : ℂ) ^ 2) ^ r * c i) := by
  induction r with
  | zero =>
    simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, helmA_waves]
    congr 1
    ext i
    ring

/-- First-derivative Gaussian Bernstein bound from (F5) with `L = 1`. -/
theorem l2_deriv_le {m : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (α : Fin m → ℝ) (c : Fin m → ℂ) (hα : ∀ i, |α i| ≤ 1) :
    l2 (fun x => deriv (waves α c) x * gaussian σ x) ≤
      bernB m σ * l2 (fun x => waves α c x * gaussian σ x) :=
  P256.Bernstein.f5 hσ zero_le_one α c hα

/-- Second-derivative Gaussian Bernstein bound by applying (F5) twice. -/
theorem l2_deriv2_le {m : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (α : Fin m → ℝ) (c : Fin m → ℂ) (hα : ∀ i, |α i| ≤ 1) :
    l2 (fun x => deriv (deriv (waves α c)) x * gaussian σ x) ≤
      bernB m σ ^ 2 * l2 (fun x => waves α c x * gaussian σ x) := by
  have h1 := l2_deriv_le hσ α (fun i => I * (α i : ℂ) * c i) hα
  rw [← deriv_waves] at h1
  have h2 := l2_deriv_le hσ α c hα
  calc l2 (fun x => deriv (deriv (waves α c)) x * gaussian σ x)
      ≤ bernB m σ * l2 (fun x => deriv (waves α c) x * gaussian σ x) := h1
    _ ≤ bernB m σ * (bernB m σ * l2 (fun x => waves α c x * gaussian σ x)) :=
        mul_le_mul_of_nonneg_left h2 (bernB_pos m hσ).le
    _ = bernB m σ ^ 2 * l2 (fun x => waves α c x * gaussian σ x) := by ring

/-- Weighted `L²` operator bound for `A = 1 + D²` on the wave space. -/
theorem l2_helmA_le {m : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (α : Fin m → ℝ) (c : Fin m → ℂ) (hα : ∀ i, |α i| ≤ 1) :
    l2 (fun x => helmA (waves α c) x * gaussian σ x) ≤
      (1 + bernB m σ ^ 2) * l2 (fun x => waves α c x * gaussian σ x) := by
  have hrew : (fun x => helmA (waves α c) x * gaussian σ x) =
      fun x => waves α c x * gaussian σ x + deriv (deriv (waves α c)) x * gaussian σ x := by
    ext x; simp only [helmA]; ring
  have hmem0 : MemLp (fun x => waves α c x * gaussian σ x) 2 volume :=
    memLp_waves_gaussian hσ α c
  have hmem2 : MemLp (fun x => deriv (deriv (waves α c)) x * gaussian σ x) 2 volume := by
    rw [deriv_deriv_waves]
    exact memLp_waves_gaussian hσ α _
  rw [hrew]
  calc l2 (fun x => waves α c x * gaussian σ x + deriv (deriv (waves α c)) x * gaussian σ x)
      ≤ l2 (fun x => waves α c x * gaussian σ x) +
          l2 (fun x => deriv (deriv (waves α c)) x * gaussian σ x) :=
        l2_add_le hmem0 hmem2
    _ ≤ l2 (fun x => waves α c x * gaussian σ x) +
          bernB m σ ^ 2 * l2 (fun x => waves α c x * gaussian σ x) :=
        add_le_add le_rfl (l2_deriv2_le hσ α c hα)
    _ = (1 + bernB m σ ^ 2) * l2 (fun x => waves α c x * gaussian σ x) := by ring

/-- Iterated weighted `L²` bound for `A^r` on the wave space. -/
theorem l2_iter_helmA_le {m : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (α : Fin m → ℝ) (c : Fin m → ℂ) (hα : ∀ i, |α i| ≤ 1) (r : ℕ) :
    l2 (fun x => helmA^[r] (waves α c) x * gaussian σ x) ≤
      (1 + bernB m σ ^ 2) ^ r * l2 (fun x => waves α c x * gaussian σ x) := by
  induction r with
  | zero =>
    simp
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    have hstep := l2_helmA_le hσ α (fun i => (1 - (α i : ℂ) ^ 2) ^ r * c i) hα
    rw [← iter_helmA_waves α c r] at hstep
    have hM0 : 0 ≤ 1 + bernB m σ ^ 2 := by positivity
    calc l2 (fun x => helmA (helmA^[r] (waves α c)) x * gaussian σ x)
        ≤ (1 + bernB m σ ^ 2) * l2 (fun x => helmA^[r] (waves α c) x * gaussian σ x) := hstep
      _ ≤ (1 + bernB m σ ^ 2) *
            ((1 + bernB m σ ^ 2) ^ r * l2 (fun x => waves α c x * gaussian σ x)) :=
          mul_le_mul_of_nonneg_left ih hM0
      _ = (1 + bernB m σ ^ 2) ^ (r + 1) * l2 (fun x => waves α c x * gaussian σ x) := by ring

theorem l2_iter_helmA_le_three_pow {m : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (α : Fin m → ℝ) (c : Fin m → ℂ) (hα : ∀ i, |α i| ≤ 1)
    (h3 : 1 + bernB m σ ^ 2 ≤ 3) (r : ℕ) :
    l2 (fun x => helmA^[r] (waves α c) x * gaussian σ x) ≤
      (3 : ℝ) ^ r * l2 (fun x => waves α c x * gaussian σ x) := by
  calc l2 (fun x => helmA^[r] (waves α c) x * gaussian σ x)
      ≤ (1 + bernB m σ ^ 2) ^ r * l2 (fun x => waves α c x * gaussian σ x) :=
        l2_iter_helmA_le hσ α c hα r
    _ ≤ (3 : ℝ) ^ r * l2 (fun x => waves α c x * gaussian σ x) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h3 r) (l2_nonneg _)

/-! #### 2D circle-wave sum, Cauchy data, and exact Helmholtz recursion (eq. (2)) -/

/-- A 2D circle-wave sum `φ(X, Y) = ∑ i, c i * exp(i(α i * X + β i * Y))`. -/
def circleWave {m : ℕ} (α β : Fin m → ℝ) (c : Fin m → ℂ) (X Y : ℝ) : ℂ :=
  ∑ i, c i * cexp (I * ((α i : ℂ) * X + (β i : ℂ) * Y))

/-- The `k`-th normal derivative on the tangent line `Y = 0`:
`f_k(X) = ∂_Y^k φ(X, 0) = waves α (fun i => (I * β i)^k * c i) X`. -/
def cauchyData {m : ℕ} (α β : Fin m → ℝ) (c : Fin m → ℂ) (k : ℕ) (X : ℝ) : ℂ :=
  waves α (fun i => (I * (β i : ℂ)) ^ k * c i) X

lemma abs_le_one_of_sq_add_sq_eq_one {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) :
    |a| ≤ 1 ∧ |b| ≤ 1 := by
  have ha : a ^ 2 ≤ 1 := by nlinarith [sq_nonneg b]
  have hb : b ^ 2 ≤ 1 := by nlinarith [sq_nonneg a]
  exact ⟨by nlinarith [sq_abs a, abs_nonneg a], by nlinarith [sq_abs b, abs_nonneg b]⟩

lemma norm_cauchyData_le {m : ℕ} (α β : Fin m → ℝ) (c : Fin m → ℂ)
    (hunit : ∀ i, α i ^ 2 + β i ^ 2 = 1) (k : ℕ) (X : ℝ) :
    ‖cauchyData α β c k X‖ ≤ ∑ i, ‖c i‖ := by
  calc ‖cauchyData α β c k X‖
      ≤ ∑ i, ‖(I * (β i : ℂ)) ^ k * c i‖ := norm_waves_le α _ X
    _ ≤ ∑ i, ‖c i‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hβ : |β i| ≤ 1 := (abs_le_one_of_sq_add_sq_eq_one (hunit i)).2
        rw [norm_mul, norm_pow, norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        have hpow : |β i| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg _) hβ
        calc |β i| ^ k * ‖c i‖ ≤ 1 * ‖c i‖ := mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
          _ = ‖c i‖ := one_mul _

/-- Bridge expressing `P256.Assembly.packet` on real coordinates `(X, Y)` as a `circleWave`. -/
lemma packet_eq_circleWave (lam φ sg : ℝ) (J : Finset (ℤ × ℤ)) (c : ℤ × ℤ → ℂ)
    (e : Fin J.card ≃ J) (X Y : ℝ) :
    packet lam φ sg J c (X : ℂ) (Y : ℂ) =
      circleWave (fun i => omX lam φ (e i).1) (fun i => omY lam φ sg (e i).1)
        (fun i => c (e i).1) X Y := by
  unfold packet circleWave
  rw [← Finset.sum_attach J]
  exact (Fintype.sum_equiv e _ _ fun _ => rfl).symm

/-- Exact Helmholtz recursion for even normal derivatives (eq. (2)):
`f_{2r} = (-1)^r A^r f_0`. -/
theorem cauchyData_even {m : ℕ} (α β : Fin m → ℝ) (c : Fin m → ℂ)
    (hunit : ∀ i, α i ^ 2 + β i ^ 2 = 1) (r : ℕ) :
    cauchyData α β c (2 * r) =
      fun X => (-1 : ℂ) ^ r * (helmA^[r] (cauchyData α β c 0)) X := by
  ext X
  unfold cauchyData
  rw [iter_helmA_waves]
  simp only [waves, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hβ2 : (I * (β i : ℂ)) ^ 2 = -(1 - (α i : ℂ) ^ 2) := by
    have hu : ((α i : ℂ) ^ 2 + (β i : ℂ) ^ 2) = 1 := by exact_mod_cast hunit i
    have hI : I ^ 2 = -1 := Complex.I_sq
    linear_combination (β i : ℂ) ^ 2 * hI - hu
  have hpow : (I * (β i : ℂ)) ^ (2 * r) = (-1 : ℂ) ^ r * (1 - (α i : ℂ) ^ 2) ^ r := by
    rw [pow_mul, hβ2, show -(1 - (α i : ℂ) ^ 2) = (-1 : ℂ) * (1 - (α i : ℂ) ^ 2) by ring, mul_pow]
  rw [hpow]
  ring

/-- Exact Helmholtz recursion for odd normal derivatives (eq. (2)):
`f_{2r+1} = (-1)^r A^r f_1`. -/
theorem cauchyData_odd {m : ℕ} (α β : Fin m → ℝ) (c : Fin m → ℂ)
    (hunit : ∀ i, α i ^ 2 + β i ^ 2 = 1) (r : ℕ) :
    cauchyData α β c (2 * r + 1) =
      fun X => (-1 : ℂ) ^ r * (helmA^[r] (cauchyData α β c 1)) X := by
  ext X
  unfold cauchyData
  rw [iter_helmA_waves]
  simp only [waves, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hβ2 : (I * (β i : ℂ)) ^ 2 = -(1 - (α i : ℂ) ^ 2) := by
    have hu : ((α i : ℂ) ^ 2 + (β i : ℂ) ^ 2) = 1 := by exact_mod_cast hunit i
    have hI : I ^ 2 = -1 := Complex.I_sq
    linear_combination (β i : ℂ) ^ 2 * hI - hu
  have hpow : (I * (β i : ℂ)) ^ (2 * r + 1) =
      (-1 : ℂ) ^ r * (1 - (α i : ℂ) ^ 2) ^ r * (I * (β i : ℂ)) := by
    rw [pow_succ, pow_mul, hβ2,
      show -(1 - (α i : ℂ) ^ 2) = (-1 : ℂ) * (1 - (α i : ℂ) ^ 2) by ring, mul_pow]
  rw [hpow]
  ring

/-- Weighted `L²` bound on even Cauchy data `f_{2r} G`. -/
theorem l2_cauchyData_even_le {m : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (α β : Fin m → ℝ) (c : Fin m → ℂ) (hunit : ∀ i, α i ^ 2 + β i ^ 2 = 1) (r : ℕ) :
    l2 (fun X => cauchyData α β c (2 * r) X * gaussian σ X) ≤
      (1 + bernB m σ ^ 2) ^ r * l2 (fun X => cauchyData α β c 0 X * gaussian σ X) := by
  have hα : ∀ i, |α i| ≤ 1 := fun i => (abs_le_one_of_sq_add_sq_eq_one (hunit i)).1
  have hrew : (fun X => cauchyData α β c (2 * r) X * gaussian σ X) =
      fun X => (-1 : ℂ) ^ r * ((helmA^[r] (cauchyData α β c 0)) X * gaussian σ X) := by
    ext X
    rw [cauchyData_even α β c hunit r]
    ring
  rw [hrew, l2_const_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  exact l2_iter_helmA_le hσ α (fun i => (I * (β i : ℂ)) ^ 0 * c i) hα r

/-- Weighted `L²` bound on odd Cauchy data `f_{2r+1} G`. -/
theorem l2_cauchyData_odd_le {m : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (α β : Fin m → ℝ) (c : Fin m → ℂ) (hunit : ∀ i, α i ^ 2 + β i ^ 2 = 1) (r : ℕ) :
    l2 (fun X => cauchyData α β c (2 * r + 1) X * gaussian σ X) ≤
      (1 + bernB m σ ^ 2) ^ r * l2 (fun X => cauchyData α β c 1 X * gaussian σ X) := by
  have hα : ∀ i, |α i| ≤ 1 := fun i => (abs_le_one_of_sq_add_sq_eq_one (hunit i)).1
  have hrew : (fun X => cauchyData α β c (2 * r + 1) X * gaussian σ X) =
      fun X => (-1 : ℂ) ^ r * ((helmA^[r] (cauchyData α β c 1)) X * gaussian σ X) := by
    ext X
    rw [cauchyData_odd α β c hunit r]
    ring
  rw [hrew, l2_const_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  exact l2_iter_helmA_le hσ α (fun i => (I * (β i : ℂ)) ^ 1 * c i) hα r

/-! ### Section 2: Uniform Gaussian tail bound (eq. (E)) & Nodal Taylor expansion (eq. (F) / (1)) -/

/-- Exact Gaussian integral `∫ x, exp(-x² / (2 σ²)) = √(2 π) * σ`. -/
lemma integral_exp_neg_div_two_sq {σ : ℝ} (hσ : 0 < σ) :
    ∫ x : ℝ, Real.exp (-(x ^ 2) / (2 * σ ^ 2)) = Real.sqrt (2 * π) * σ := by
  have hrew : (fun x : ℝ => Real.exp (-(x ^ 2) / (2 * σ ^ 2))) =
      fun x : ℝ => Real.exp (-((2 * σ ^ 2)⁻¹) * x ^ 2) := by
    ext x; congr 1; ring
  rw [hrew, integral_gaussian, div_inv_eq_mul,
    show π * (2 * σ ^ 2) = (2 * π) * σ ^ 2 by ring,
    Real.sqrt_mul (by positivity : 0 ≤ 2 * π), Real.sqrt_sq hσ.le]

/-- Uniform Gaussian tail estimate (eq. `(E)` of the direct Gaussian argument):
if `‖q x‖ ≤ S` everywhere, then for any `r ≥ 0`,
`‖q G‖_{L²(|x| ≥ r)} ≤ S * (2π)^{1/4} * √σ * exp(-r² / (4 σ²))`. -/
theorem l2Set_tail_le_of_bound {σ r S : ℝ} (hσ : 0 < σ) (hr : 0 ≤ r) (hS : 0 ≤ S)
    {q : ℝ → ℂ} (hq_meas : AEStronglyMeasurable q volume) (hq : ∀ x, ‖q x‖ ≤ S) :
    l2Set {x : ℝ | r ≤ |x|} (fun x => q x * gaussian σ x) ≤
      S * (2 * π) ^ ((1 : ℝ) / 4) * Real.sqrt σ * Real.exp (-(r ^ 2) / (4 * σ ^ 2)) := by
  set E : Set ℝ := {x : ℝ | r ≤ |x|}
  have hE : MeasurableSet E := measurableSet_le measurable_const continuous_abs.measurable
  have hmem : MemLp (fun x => q x * gaussian σ x) 2 volume := by
    refine ((memLp_gaussian hσ).const_mul (S : ℂ)).norm.mono'
      (hq_meas.mul (continuous_gaussian σ).aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hS]
    exact mul_le_mul_of_nonneg_right (hq x) (norm_nonneg _)
  have hint_exp : Integrable (fun x : ℝ => Real.exp (-(x ^ 2) / (2 * σ ^ 2))) volume :=
    integrable_exp_neg_div_sq (by positivity : 0 < 2 * σ ^ 2)
  have hsq : ∫ x in E, ‖q x * gaussian σ x‖ ^ 2 ≤
      S ^ 2 * Real.exp (-(r ^ 2) / (2 * σ ^ 2)) * (Real.sqrt (2 * π) * σ) := by
    calc ∫ x in E, ‖q x * gaussian σ x‖ ^ 2
        ≤ ∫ x in E, (S ^ 2 * Real.exp (-(r ^ 2) / (2 * σ ^ 2))) *
            Real.exp (-(x ^ 2) / (2 * σ ^ 2)) := by
          refine setIntegral_mono_on (integrable_sq_norm_of_memLp hmem).integrableOn
            (hint_exp.const_mul _).integrableOn hE fun x hx => ?_
          rw [norm_mul, mul_pow, norm_gaussian_sq]
          have hxr : r ^ 2 ≤ x ^ 2 := by
            have := pow_le_pow_left₀ hr hx 2
            rwa [sq_abs] at this
          have hexp_split : Real.exp (-(x ^ 2) / σ ^ 2) =
              Real.exp (-(x ^ 2) / (2 * σ ^ 2)) * Real.exp (-(x ^ 2) / (2 * σ ^ 2)) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [hexp_split]
          have hexp_le : Real.exp (-(x ^ 2) / (2 * σ ^ 2)) ≤ Real.exp (-(r ^ 2) / (2 * σ ^ 2)) := by
            apply Real.exp_le_exp.mpr
            exact div_le_div_of_nonneg_right (neg_le_neg hxr) (by positivity)
          have hq2 : ‖q x‖ ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hq x) 2
          calc ‖q x‖ ^ 2 * (Real.exp (-(x ^ 2) / (2 * σ ^ 2)) * Real.exp (-(x ^ 2) / (2 * σ ^ 2)))
              ≤ S ^ 2 * (Real.exp (-(r ^ 2) / (2 * σ ^ 2)) * Real.exp (-(x ^ 2) / (2 * σ ^ 2))) := by
                gcongr
            _ = (S ^ 2 * Real.exp (-(r ^ 2) / (2 * σ ^ 2))) * Real.exp (-(x ^ 2) / (2 * σ ^ 2)) := by
                ring
      _ = S ^ 2 * Real.exp (-(r ^ 2) / (2 * σ ^ 2)) *
            ∫ x in E, Real.exp (-(x ^ 2) / (2 * σ ^ 2)) := by
          rw [integral_const_mul]
      _ ≤ S ^ 2 * Real.exp (-(r ^ 2) / (2 * σ ^ 2)) *
            ∫ x : ℝ, Real.exp (-(x ^ 2) / (2 * σ ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (setIntegral_le_integral hint_exp (Eventually.of_forall fun _ => (Real.exp_pos _).le))
            (by positivity)
      _ = S ^ 2 * Real.exp (-(r ^ 2) / (2 * σ ^ 2)) * (Real.sqrt (2 * π) * σ) := by
          rw [integral_exp_neg_div_two_sq hσ]
  have hrhs_sq : (S * (2 * π) ^ ((1 : ℝ) / 4) * Real.sqrt σ * Real.exp (-(r ^ 2) / (4 * σ ^ 2))) ^ 2 =
      S ^ 2 * Real.exp (-(r ^ 2) / (2 * σ ^ 2)) * (Real.sqrt (2 * π) * σ) := by
    have h2pi : ((2 * π) ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt (2 * π) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((2 * π) ^ _), ← Real.rpow_mul (by positivity)]
      norm_num
    have hexp2 : Real.exp (-(r ^ 2) / (4 * σ ^ 2)) ^ 2 = Real.exp (-(r ^ 2) / (2 * σ ^ 2)) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    calc (S * (2 * π) ^ ((1 : ℝ) / 4) * Real.sqrt σ * Real.exp (-(r ^ 2) / (4 * σ ^ 2))) ^ 2
        = S ^ 2 * ((2 * π) ^ ((1 : ℝ) / 4)) ^ 2 * (Real.sqrt σ) ^ 2 *
            Real.exp (-(r ^ 2) / (4 * σ ^ 2)) ^ 2 := by ring
      _ = S ^ 2 * Real.sqrt (2 * π) * σ * Real.exp (-(r ^ 2) / (2 * σ ^ 2)) := by
          rw [h2pi, Real.sq_sqrt hσ.le, hexp2]
      _ = S ^ 2 * Real.exp (-(r ^ 2) / (2 * σ ^ 2)) * (Real.sqrt (2 * π) * σ) := by ring
  unfold l2Set
  rw [← Real.sqrt_sq (by positivity :
      0 ≤ S * (2 * π) ^ ((1 : ℝ) / 4) * Real.sqrt σ * Real.exp (-(r ^ 2) / (4 * σ ^ 2))),
    hrhs_sq]
  exact Real.sqrt_le_sqrt hsq

/-- Uniform Gaussian tail estimate for every Cauchy datum `f_k = cauchyData α β c k` (eq. `(E)`). -/
theorem l2Set_cauchyData_tail_le {m : ℕ} {σ r : ℝ} (hσ : 0 < σ) (hr : 0 ≤ r)
    (α β : Fin m → ℝ) (c : Fin m → ℂ) (hunit : ∀ i, α i ^ 2 + β i ^ 2 = 1) (k : ℕ) :
    l2Set {x : ℝ | r ≤ |x|} (fun x => cauchyData α β c k x * gaussian σ x) ≤
      (∑ i, ‖c i‖) * (2 * π) ^ ((1 : ℝ) / 4) * Real.sqrt σ * Real.exp (-(r ^ 2) / (4 * σ ^ 2)) :=
  l2Set_tail_le_of_bound hσ hr (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    (continuous_waves α _).aestronglyMeasurable (norm_cauchyData_le α β c hunit k)

/-- Eq. `(E)` of the direct Gaussian argument at `r = R / 2` with `R = √T * σ`:
`‖f_k G‖_{L²(|x| ≥ R/2)} ≤ S * (2π)^{1/4} * √σ * exp(-T/16)`. -/
theorem l2Set_cauchyData_tail_half_R {m : ℕ} {σ T : ℝ} (hσ : 0 < σ) (hT : 0 ≤ T)
    (α β : Fin m → ℝ) (c : Fin m → ℂ) (hunit : ∀ i, α i ^ 2 + β i ^ 2 = 1) (k : ℕ) :
    l2Set {x : ℝ | Real.sqrt T * σ / 2 ≤ |x|} (fun x => cauchyData α β c k x * gaussian σ x) ≤
      (∑ i, ‖c i‖) * (2 * π) ^ ((1 : ℝ) / 4) * Real.sqrt σ * Real.exp (-T / 16) := by
  have hr : 0 ≤ Real.sqrt T * σ / 2 := by positivity
  have h := l2Set_cauchyData_tail_le hσ hr α β c hunit k
  have hexp : -((Real.sqrt T * σ / 2) ^ 2) / (4 * σ ^ 2) = -T / 16 := by
    have hσ2 : σ ^ 2 ≠ 0 := (sq_pos_of_pos hσ).ne'
    have hTsq : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT
    field_simp [hσ2]
    nlinarith [hTsq]
  rwa [hexp] at h

private lemma two_pow_le_two_mul_factorial (r : ℕ) : (2 : ℝ) ^ r ≤ ((2 * r).factorial : ℝ) := by
  induction r with
  | zero => norm_num
  | succ r ih =>
    have hstep : (2 * (r + 1)).factorial = (2 * r + 2) * (2 * r + 1) * (2 * r).factorial := by
      have h1 : 2 * (r + 1) = (2 * r + 1) + 1 := by omega
      rw [h1, Nat.factorial_succ, Nat.factorial_succ]
      ring
    rw [hstep]
    push_cast
    have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    have hfac : (0 : ℝ) ≤ ((2 * r).factorial : ℝ) := Nat.cast_nonneg _
    have hge : (2 : ℝ) ≤ (2 * (r : ℝ) + 2) * (2 * (r : ℝ) + 1) := by nlinarith
    rw [pow_succ]
    calc (2 : ℝ) ^ r * 2 = 2 * (2 : ℝ) ^ r := by ring
      _ ≤ 2 * ((2 * r).factorial : ℝ) := mul_le_mul_of_nonneg_left ih zero_le_two
      _ ≤ (2 * (r : ℝ) + 2) * (2 * (r : ℝ) + 1) * ((2 * r).factorial : ℝ) :=
          mul_le_mul_of_nonneg_right hge hfac

private lemma two_pow_le_two_mul_add_one_factorial (r : ℕ) :
    (2 : ℝ) ^ r ≤ ((2 * r + 1).factorial : ℝ) := by
  have hle : (2 * r).factorial ≤ (2 * r + 1).factorial := Nat.factorial_le (by omega)
  exact (two_pow_le_two_mul_factorial r).trans (Nat.cast_le.mpr hle)

private lemma sum_geom_range_le {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 2) (N : ℕ) :
    ∑ r ∈ Finset.range N, q ^ r ≤ 2 := by
  have hne : q ≠ 1 := by linarith
  rw [geom_sum_eq hne]
  have hnum : 1 - q ^ N ≤ 1 := by linarith [pow_nonneg hq0 N]
  rw [show (q ^ N - 1) / (q - 1) = (1 - q ^ N) / (1 - q) by
    field_simp [sub_ne_zero.mpr hne, sub_ne_zero.mpr hne.symm]; ring]
  rw [div_le_iff₀ (by linarith : 0 < 1 - q)]
  linarith

private lemma sum_geom_Ico_le {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 2) (N : ℕ) :
    ∑ r ∈ Finset.Ico 1 N, q ^ r ≤ 2 * q := by
  cases N with
  | zero =>
    simp; linarith
  | succ N =>
    have hrew : ∑ r ∈ Finset.Ico 1 (N + 1), q ^ r = q * ∑ j ∈ Finset.range N, q ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun r _ => r - 1) ?_ ?_ ?_ ?_
      · intro r hr
        rw [Finset.mem_Ico] at hr
        rw [Finset.mem_range]
        omega
      · intro r₁ hr₁ r₂ hr₂ h
        rw [Finset.mem_Ico] at hr₁ hr₂
        omega
      · intro j hj
        rw [Finset.mem_range] at hj
        exact ⟨j + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro r hr
        rw [Finset.mem_Ico] at hr
        have : r = (r - 1) + 1 := by omega
        conv_lhs => rw [this]
        rw [pow_succ']
    rw [hrew]
    calc q * ∑ j ∈ Finset.range N, q ^ j ≤ q * 2 :=
          mul_le_mul_of_nonneg_left (sum_geom_range_le hq0 hq N) hq0
      _ = 2 * q := by ring

private lemma circleWave_sub_taylor_norm_le {m : ℕ} (α β : Fin m → ℝ) (c : Fin m → ℂ)
    (hunit : ∀ i, α i ^ 2 + β i ^ 2 = 1) {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀)
    {X Y : ℝ} (hY : |Y| ≤ ε₀) (N : ℕ) :
    ‖circleWave α β c X Y -
        ∑ k ∈ Finset.range N, ((Y : ℂ) ^ k / (k.factorial : ℂ)) * cauchyData α β c k X‖ ≤
      (∑ i, ‖c i‖) * (ε₀ ^ N * Real.exp ε₀) := by
  have hrew : circleWave α β c X Y -
      ∑ k ∈ Finset.range N, ((Y : ℂ) ^ k / (k.factorial : ℂ)) * cauchyData α β c k X =
      ∑ i, c i * cexp (I * (α i : ℂ) * X) *
        (cexp (I * (β i : ℂ) * Y) -
          ∑ k ∈ Finset.range N, (I * (β i : ℂ) * Y) ^ k / (k.factorial : ℂ)) := by
    unfold circleWave cauchyData waves
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_sub, Finset.mul_sum]
    congr 1
    · rw [mul_assoc, ← Complex.exp_add]
      congr 2; ring
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_pow]
      ring
  rw [hrew]
  calc ‖∑ i, c i * cexp (I * (α i : ℂ) * X) *
          (cexp (I * (β i : ℂ) * Y) -
            ∑ k ∈ Finset.range N, (I * (β i : ℂ) * Y) ^ k / (k.factorial : ℂ))‖
      ≤ ∑ i, ‖c i * cexp (I * (α i : ℂ) * X) *
          (cexp (I * (β i : ℂ) * Y) -
            ∑ k ∈ Finset.range N, (I * (β i : ℂ) * Y) ^ k / (k.factorial : ℂ))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ i, ‖c i‖ * (ε₀ ^ N * Real.exp ε₀) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hβ : |β i| ≤ 1 := (abs_le_one_of_sq_add_sq_eq_one (hunit i)).2
        have hnormX : ‖cexp (I * (α i : ℂ) * X)‖ = 1 := by
          rw [show I * (α i : ℂ) * (X : ℂ) = I * ((α i * X : ℝ) : ℂ) by push_cast; ring,
            Complex.norm_exp_I_mul_ofReal]
        have hz : ‖I * (β i : ℂ) * (Y : ℂ)‖ ≤ ε₀ := by
          rw [norm_mul, norm_mul, norm_I, one_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs]
          calc |β i| * |Y| ≤ 1 * ε₀ := mul_le_mul hβ hY (abs_nonneg _) zero_le_one
            _ = ε₀ := one_mul _
        rw [norm_mul, norm_mul, hnormX, mul_one]
        gcongr
        calc ‖cexp (I * (β i : ℂ) * Y) -
                ∑ k ∈ Finset.range N, (I * (β i : ℂ) * Y) ^ k / (k.factorial : ℂ)‖
            ≤ ‖I * (β i : ℂ) * Y‖ ^ N * Real.exp ‖I * (β i : ℂ) * Y‖ :=
              Complex.norm_exp_sub_sum_le_norm_mul_exp _ N
          _ ≤ ε₀ ^ N * Real.exp ε₀ :=
              mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz N)
                (Real.exp_le_exp.mpr hz) (Real.exp_pos _).le (pow_nonneg hε₀ N)
    _ = (∑ i, ‖c i‖) * (ε₀ ^ N * Real.exp ε₀) := by rw [← Finset.sum_mul]

/-- Splitting a finite sum over `Ico 1 N` into even and odd indices. -/
private lemma sum_Ico_even_odd_le (a : ℕ → ℝ) (ha : ∀ k, 0 ≤ a k) (N : ℕ) :
    ∑ k ∈ Finset.Ico 1 N, a k ≤
      ∑ r ∈ Finset.Ico 1 N, a (2 * r) + ∑ r ∈ Finset.range N, a (2 * r + 1) := by
  have hpart : ∑ k ∈ Finset.Ico 1 N, a k =
      ∑ k ∈ (Finset.Ico 1 N).filter (fun k => k % 2 = 0), a k +
      ∑ k ∈ (Finset.Ico 1 N).filter (fun k => k % 2 ≠ 0), a k := by
    rw [Finset.sum_filter_add_sum_filter_not]
  rw [hpart]
  refine add_le_add ?_ ?_
  · have hmap : (Finset.Ico 1 N).filter (fun k => k % 2 = 0) ⊆
        (Finset.Ico 1 N).image (fun r => 2 * r) := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_Ico] at hk
      refine Finset.mem_image.mpr ⟨k / 2, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    calc ∑ k ∈ (Finset.Ico 1 N).filter (fun k => k % 2 = 0), a k
        ≤ ∑ k ∈ (Finset.Ico 1 N).image (fun r => 2 * r), a k :=
          Finset.sum_le_sum_of_subset_of_nonneg hmap (fun _ _ _ => ha _)
      _ = ∑ r ∈ Finset.Ico 1 N, a (2 * r) :=
          Finset.sum_image (fun _ _ _ _ h => by omega)
  · have hmap : (Finset.Ico 1 N).filter (fun k => k % 2 ≠ 0) ⊆
        (Finset.range N).image (fun r => 2 * r + 1) := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_Ico] at hk
      refine Finset.mem_image.mpr ⟨k / 2, Finset.mem_range.mpr (by omega), by omega⟩
    calc ∑ k ∈ (Finset.Ico 1 N).filter (fun k => k % 2 ≠ 0), a k
        ≤ ∑ k ∈ (Finset.range N).image (fun r => 2 * r + 1), a k :=
          Finset.sum_le_sum_of_subset_of_nonneg hmap (fun _ _ _ => ha _)
      _ = ∑ r ∈ Finset.range N, a (2 * r + 1) :=
          Finset.sum_image (fun _ _ _ _ h => by omega)

private lemma aestronglyMeasurable_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, AEStronglyMeasurable (f i) volume) :
    AEStronglyMeasurable (fun X => ∑ i ∈ s, f i X) volume := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : ℝ => (0 : ℂ)) volume)
  | @insert a s ha ih =>
    have hrew : (fun X => ∑ i ∈ insert a s, f i X) = fun X => f a X + ∑ i ∈ s, f i X := by
      ext X; exact Finset.sum_insert ha
    rw [hrew]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma aestronglyMeasurable_circleWave_comp {m : ℕ} (α β : Fin m → ℝ) (c : Fin m → ℂ)
    {H₀ : ℝ → ℝ} (hH₀ : AEStronglyMeasurable H₀ volume) :
    AEStronglyMeasurable (fun X => circleWave α β c X (H₀ X)) volume := by
  unfold circleWave
  refine aestronglyMeasurable_finset_sum _ _ fun i _ => ?_
  have hX : AEStronglyMeasurable (fun X : ℝ => (X : ℂ)) volume :=
    Complex.continuous_ofReal.aestronglyMeasurable
  have hY : AEStronglyMeasurable (fun X : ℝ => (H₀ X : ℂ)) volume :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable hH₀
  have harg : AEStronglyMeasurable
      (fun X : ℝ => I * ((α i : ℂ) * (X : ℂ) + (β i : ℂ) * (H₀ X : ℂ))) volume :=
    ((hX.const_mul _).add (hY.const_mul _)).const_mul I
  exact (Complex.continuous_exp.comp_aestronglyMeasurable harg).const_mul (c i)

/-- Helper: `MemLp` and `l2` bound for each Taylor term `1_S * ((H₀ X)^k / k!) * f_j(X) * G(X)`. -/
private lemma taylor_term_memLp_and_l2 {m : ℕ} {σ R ε₀ : ℝ} (hσ : 0 < σ) (hε₀ : 0 ≤ ε₀)
    (α β : Fin m → ℝ) (c : Fin m → ℂ)
    (H₀ : ℝ → ℝ) (hH₀_meas : AEStronglyMeasurable H₀ volume)
    (hH₀ : ∀ X ∈ Icc (-R) R, |H₀ X| ≤ ε₀) (k j : ℕ) :
    let g : ℝ → ℂ := (Icc (-R) R).indicator (fun X =>
      ((H₀ X : ℂ) ^ k / (k.factorial : ℂ)) * cauchyData α β c j X * gaussian σ X)
    MemLp g 2 volume ∧
      l2 g ≤ (ε₀ ^ k / (k.factorial : ℝ)) * l2 (fun X => cauchyData α β c j X * gaussian σ X) := by
  intro g
  have hfk : MemLp (fun X => cauchyData α β c j X * gaussian σ X) 2 volume :=
    memLp_waves_gaussian hσ α _
  have hmeas : AEStronglyMeasurable g volume := by
    refine AEStronglyMeasurable.indicator ?_ measurableSet_Icc
    have h1 : AEStronglyMeasurable (fun X => (H₀ X : ℂ)) volume :=
      Complex.continuous_ofReal.comp_aestronglyMeasurable hH₀_meas
    have hpow : AEStronglyMeasurable (fun X => (H₀ X : ℂ) ^ k / (k.factorial : ℂ)) volume :=
      ((continuous_pow k).div_const (k.factorial : ℂ)).comp_aestronglyMeasurable h1
    exact (hpow.mul (continuous_waves α _).aestronglyMeasurable).mul
      (continuous_gaussian σ).aestronglyMeasurable
  set C : ℝ := ε₀ ^ k / (k.factorial : ℝ)
  have hC0 : 0 ≤ C := by positivity
  have hpt : ∀ X : ℝ, ‖g X‖ ≤ ‖(C : ℂ) * (cauchyData α β c j X * gaussian σ X)‖ := by
    intro X
    by_cases hX : X ∈ Icc (-R) R
    · simp only [g, Set.indicator_of_mem hX, norm_mul, norm_div, norm_pow,
        Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
      rw [abs_of_nonneg hC0, mul_assoc (|H₀ X| ^ k / (k.factorial : ℝ))]
      change |H₀ X| ^ k / (k.factorial : ℝ) * (‖cauchyData α β c j X‖ * ‖gaussian σ X‖) ≤
        ε₀ ^ k / (k.factorial : ℝ) * (‖cauchyData α β c j X‖ * ‖gaussian σ X‖)
      gcongr
      exact hH₀ X hX
    · simp only [g, Set.indicator_of_notMem hX, norm_zero]
      exact norm_nonneg _
  have hmem : MemLp g 2 volume :=
    (hfk.const_mul (C : ℂ)).norm.mono' hmeas (Eventually.of_forall hpt)
  refine ⟨hmem, ?_⟩
  have hl2 := l2_mono_norm hmem (hfk.const_mul (C : ℂ)) hpt
  rw [l2_const_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hC0] at hl2
  exact hl2

/-- Shallow-graph `L²` nodal Taylor bound for `f_0 G` on `[-R, R]`. -/
theorem cauchy_f0_indicator_le {m : ℕ} {σ R ε₀ : ℝ} (hσ : 0 < σ) (hε₀ : 0 ≤ ε₀)
    (α β : Fin m → ℝ) (c : Fin m → ℂ) (hunit : ∀ i, α i ^ 2 + β i ^ 2 = 1)
    (hMε : (1 + bernB m σ ^ 2) * ε₀ ^ 2 ≤ 1)
    (H₀ : ℝ → ℝ) (hH₀_meas : AEStronglyMeasurable H₀ volume)
    (hH₀ : ∀ X ∈ Icc (-R) R, |H₀ X| ≤ ε₀)
    (hnod : ∀ X ∈ Icc (-R) R, circleWave α β c X (H₀ X) = 0) :
    l2 ((Icc (-R) R).indicator (fun X => cauchyData α β c 0 X * gaussian σ X)) ≤
      (1 + bernB m σ ^ 2) * ε₀ ^ 2 *
        l2 (fun X => cauchyData α β c 0 X * gaussian σ X) +
      2 * ε₀ * l2 (fun X => cauchyData α β c 1 X * gaussian σ X) := by
  set S : Set ℝ := Icc (-R) R
  have hS : MeasurableSet S := measurableSet_Icc
  set M : ℝ := 1 + bernB m σ ^ 2 with hM_def
  have hM2 : 2 ≤ M := by
    have hb := one_le_bernB m hσ
    nlinarith
  have hε_lt1 : ε₀ < 1 := by nlinarith
  set q : ℝ := M * ε₀ ^ 2 / 2 with hq_def
  have hq0 : 0 ≤ q := by positivity
  have hq_half : q ≤ 1 / 2 := by linarith
  have hN_bound : ∀ N : ℕ, 1 ≤ N →
      l2 (S.indicator (fun X => cauchyData α β c 0 X * gaussian σ X)) ≤
        M * ε₀ ^ 2 * l2 (fun X => cauchyData α β c 0 X * gaussian σ X) +
        2 * ε₀ * l2 (fun X => cauchyData α β c 1 X * gaussian σ X) +
        ((∑ i, ‖c i‖) * Real.exp ε₀ * l2 (gaussian σ)) * ε₀ ^ N := by
    intro N hN
    let g : ℕ → ℝ → ℂ := fun k => S.indicator (fun X =>
      ((H₀ X : ℂ) ^ k / (k.factorial : ℂ)) * cauchyData α β c k X * gaussian σ X)
    let rem : ℝ → ℂ := S.indicator (fun X =>
      (circleWave α β c X (H₀ X) -
        ∑ k ∈ Finset.range N, ((H₀ X : ℂ) ^ k / (k.factorial : ℂ)) * cauchyData α β c k X) *
        gaussian σ X)
    have hg_mem : ∀ k, MemLp (g k) 2 volume := fun k =>
      (taylor_term_memLp_and_l2 hσ hε₀ α β c H₀ hH₀_meas hH₀ k k).1
    have hg_l2 : ∀ k, l2 (g k) ≤
        (ε₀ ^ k / (k.factorial : ℝ)) * l2 (fun X => cauchyData α β c k X * gaussian σ X) := fun k =>
      (taylor_term_memLp_and_l2 hσ hε₀ α β c H₀ hH₀_meas hH₀ k k).2
    have hrem_meas : AEStronglyMeasurable rem volume := by
      refine AEStronglyMeasurable.indicator ?_ hS
      have hcw_meas : AEStronglyMeasurable (fun X => circleWave α β c X (H₀ X)) volume :=
        aestronglyMeasurable_circleWave_comp α β c hH₀_meas
      have hsum_meas : AEStronglyMeasurable
          (fun X => ∑ k ∈ Finset.range N,
            ((H₀ X : ℂ) ^ k / (k.factorial : ℂ)) * cauchyData α β c k X) volume := by
        refine aestronglyMeasurable_finset_sum _ _ fun k _ => ?_
        have h1 : AEStronglyMeasurable (fun X => (H₀ X : ℂ)) volume :=
          Complex.continuous_ofReal.comp_aestronglyMeasurable hH₀_meas
        have hpow : AEStronglyMeasurable (fun X => (H₀ X : ℂ) ^ k / (k.factorial : ℂ)) volume :=
          ((continuous_pow k).div_const (k.factorial : ℂ)).comp_aestronglyMeasurable h1
        exact hpow.mul (continuous_waves α _).aestronglyMeasurable
      exact (hcw_meas.sub hsum_meas).mul (continuous_gaussian σ).aestronglyMeasurable
    set Crem : ℝ := (∑ i, ‖c i‖) * (ε₀ ^ N * Real.exp ε₀)
    have hCrem0 : 0 ≤ Crem := by positivity
    have hrem_bound : ∀ X : ℝ, ‖rem X‖ ≤ ‖(Crem : ℂ) * gaussian σ X‖ := by
      intro X
      by_cases hX : X ∈ S
      · simp only [rem, Set.indicator_of_mem hX, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        rw [abs_of_nonneg hCrem0]
        exact mul_le_mul_of_nonneg_right
          (circleWave_sub_taylor_norm_le α β c hunit hε₀ (hH₀ X hX) N) (norm_nonneg _)
      · simp only [rem, Set.indicator_of_notMem hX, norm_zero]
        exact norm_nonneg _
    have hrem_mem : MemLp rem 2 volume :=
      ((memLp_gaussian hσ).const_mul (Crem : ℂ)).norm.mono' hrem_meas
        (Eventually.of_forall hrem_bound)
    have hrem_l2 : l2 rem ≤ ((∑ i, ‖c i‖) * Real.exp ε₀ * l2 (gaussian σ)) * ε₀ ^ N := by
      have h1 := l2_mono_norm hrem_mem ((memLp_gaussian hσ).const_mul (Crem : ℂ)) hrem_bound
      rw [l2_const_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hCrem0] at h1
      linarith
    have hid : S.indicator (fun X => cauchyData α β c 0 X * gaussian σ X) =
        fun X => -(∑ k ∈ Finset.Ico 1 N, g k X + rem X) := by
      ext X
      by_cases hX : X ∈ S
      · simp only [Set.indicator_of_mem hX, g, rem]
        have hrange_eq : Finset.range N = insert 0 (Finset.Ico 1 N) := by
          ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
        have hrange : ∑ k ∈ Finset.range N,
            ((H₀ X : ℂ) ^ k / (k.factorial : ℂ)) * cauchyData α β c k X =
            cauchyData α β c 0 X +
            ∑ k ∈ Finset.Ico 1 N,
              ((H₀ X : ℂ) ^ k / (k.factorial : ℂ)) * cauchyData α β c k X := by
          rw [hrange_eq, Finset.sum_insert (by simp)]
          simp
        rw [hnod X hX, zero_sub, neg_mul, ← Finset.sum_mul, hrange]
        ring
      · simp [Set.indicator_of_notMem hX, g, rem]
    have hsum_mem : MemLp (fun X => ∑ k ∈ Finset.Ico 1 N, g k X) 2 volume := by
      have := memLp_finsetSum (Finset.Ico 1 N) (fun k _ => hg_mem k)
      simpa [Finset.sum_apply] using this
    calc l2 (S.indicator (fun X => cauchyData α β c 0 X * gaussian σ X))
        = l2 (fun X => -(∑ k ∈ Finset.Ico 1 N, g k X + rem X)) := by rw [hid]
      _ = l2 (fun X => ∑ k ∈ Finset.Ico 1 N, g k X + rem X) := l2_neg _
      _ ≤ l2 (fun X => ∑ k ∈ Finset.Ico 1 N, g k X) + l2 rem := l2_add_le hsum_mem hrem_mem
      _ ≤ (∑ k ∈ Finset.Ico 1 N, l2 (g k)) + l2 rem :=
          add_le_add (l2_sum_le _ _ fun k _ => hg_mem k) le_rfl
      _ ≤ (∑ k ∈ Finset.Ico 1 N,
            (ε₀ ^ k / (k.factorial : ℝ)) * l2 (fun X => cauchyData α β c k X * gaussian σ X)) +
          ((∑ i, ‖c i‖) * Real.exp ε₀ * l2 (gaussian σ)) * ε₀ ^ N :=
          add_le_add (Finset.sum_le_sum fun k _ => hg_l2 k) hrem_l2
      _ ≤ (∑ r ∈ Finset.Ico 1 N,
            (ε₀ ^ (2 * r) / ((2 * r).factorial : ℝ)) *
              l2 (fun X => cauchyData α β c (2 * r) X * gaussian σ X) +
          ∑ r ∈ Finset.range N,
            (ε₀ ^ (2 * r + 1) / ((2 * r + 1).factorial : ℝ)) *
              l2 (fun X => cauchyData α β c (2 * r + 1) X * gaussian σ X)) +
          ((∑ i, ‖c i‖) * Real.exp ε₀ * l2 (gaussian σ)) * ε₀ ^ N := by
          gcongr
          exact sum_Ico_even_odd_le _ (fun k => mul_nonneg (by positivity) (l2_nonneg _)) N
      _ ≤ (M * ε₀ ^ 2 * l2 (fun X => cauchyData α β c 0 X * gaussian σ X) +
          2 * ε₀ * l2 (fun X => cauchyData α β c 1 X * gaussian σ X)) +
          ((∑ i, ‖c i‖) * Real.exp ε₀ * l2 (gaussian σ)) * ε₀ ^ N := by
          gcongr
          · calc ∑ r ∈ Finset.Ico 1 N,
                    (ε₀ ^ (2 * r) / ((2 * r).factorial : ℝ)) *
                      l2 (fun X => cauchyData α β c (2 * r) X * gaussian σ X)
                ≤ ∑ r ∈ Finset.Ico 1 N,
                    q ^ r * l2 (fun X => cauchyData α β c 0 X * gaussian σ X) := by
                  refine Finset.sum_le_sum fun r _ => ?_
                  have hev := l2_cauchyData_even_le hσ α β c hunit r
                  calc (ε₀ ^ (2 * r) / ((2 * r).factorial : ℝ)) *
                          l2 (fun X => cauchyData α β c (2 * r) X * gaussian σ X)
                      ≤ (ε₀ ^ (2 * r) / ((2 * r).factorial : ℝ)) *
                          (M ^ r * l2 (fun X => cauchyData α β c 0 X * gaussian σ X)) :=
                        mul_le_mul_of_nonneg_left hev (by positivity)
                    _ = ((M * ε₀ ^ 2) ^ r / ((2 * r).factorial : ℝ)) *
                          l2 (fun X => cauchyData α β c 0 X * gaussian σ X) := by
                        rw [mul_pow, pow_mul]; ring
                    _ ≤ ((M * ε₀ ^ 2) ^ r / (2 : ℝ) ^ r) *
                          l2 (fun X => cauchyData α β c 0 X * gaussian σ X) := by
                        refine mul_le_mul_of_nonneg_right ?_ (l2_nonneg _)
                        exact div_le_div_of_nonneg_left (by positivity) (by positivity)
                          (two_pow_le_two_mul_factorial r)
                    _ = q ^ r * l2 (fun X => cauchyData α β c 0 X * gaussian σ X) := by
                        rw [hq_def, div_pow]
              _ = (∑ r ∈ Finset.Ico 1 N, q ^ r) *
                    l2 (fun X => cauchyData α β c 0 X * gaussian σ X) := by
                  rw [← Finset.sum_mul]
              _ ≤ (2 * q) * l2 (fun X => cauchyData α β c 0 X * gaussian σ X) :=
                  mul_le_mul_of_nonneg_right (sum_geom_Ico_le hq0 hq_half N) (l2_nonneg _)
              _ = M * ε₀ ^ 2 * l2 (fun X => cauchyData α β c 0 X * gaussian σ X) := by
                  rw [hq_def]; ring
          · calc ∑ r ∈ Finset.range N,
                    (ε₀ ^ (2 * r + 1) / ((2 * r + 1).factorial : ℝ)) *
                      l2 (fun X => cauchyData α β c (2 * r + 1) X * gaussian σ X)
                ≤ ∑ r ∈ Finset.range N,
                    (ε₀ * q ^ r) * l2 (fun X => cauchyData α β c 1 X * gaussian σ X) := by
                  refine Finset.sum_le_sum fun r _ => ?_
                  have hodd := l2_cauchyData_odd_le hσ α β c hunit r
                  calc (ε₀ ^ (2 * r + 1) / ((2 * r + 1).factorial : ℝ)) *
                          l2 (fun X => cauchyData α β c (2 * r + 1) X * gaussian σ X)
                      ≤ (ε₀ ^ (2 * r + 1) / ((2 * r + 1).factorial : ℝ)) *
                          (M ^ r * l2 (fun X => cauchyData α β c 1 X * gaussian σ X)) :=
                        mul_le_mul_of_nonneg_left hodd (by positivity)
                    _ = (ε₀ * ((M * ε₀ ^ 2) ^ r / ((2 * r + 1).factorial : ℝ))) *
                          l2 (fun X => cauchyData α β c 1 X * gaussian σ X) := by
                        rw [pow_succ, mul_pow, pow_mul]; ring
                    _ ≤ (ε₀ * ((M * ε₀ ^ 2) ^ r / (2 : ℝ) ^ r)) *
                          l2 (fun X => cauchyData α β c 1 X * gaussian σ X) := by
                        refine mul_le_mul_of_nonneg_right ?_ (l2_nonneg _)
                        refine mul_le_mul_of_nonneg_left ?_ hε₀
                        exact div_le_div_of_nonneg_left (by positivity) (by positivity)
                          (two_pow_le_two_mul_add_one_factorial r)
                    _ = (ε₀ * q ^ r) * l2 (fun X => cauchyData α β c 1 X * gaussian σ X) := by
                        rw [hq_def, div_pow]
              _ = ε₀ * (∑ r ∈ Finset.range N, q ^ r) *
                    l2 (fun X => cauchyData α β c 1 X * gaussian σ X) := by
                  rw [← Finset.sum_mul, ← Finset.mul_sum]
              _ ≤ ε₀ * 2 * l2 (fun X => cauchyData α β c 1 X * gaussian σ X) := by
                  refine mul_le_mul_of_nonneg_right ?_ (l2_nonneg _)
                  exact mul_le_mul_of_nonneg_left (sum_geom_range_le hq0 hq_half N) hε₀
              _ = 2 * ε₀ * l2 (fun X => cauchyData α β c 1 X * gaussian σ X) := by ring
  have htend : Tendsto (fun N : ℕ =>
      M * ε₀ ^ 2 * l2 (fun X => cauchyData α β c 0 X * gaussian σ X) +
      2 * ε₀ * l2 (fun X => cauchyData α β c 1 X * gaussian σ X) +
      ((∑ i, ‖c i‖) * Real.exp ε₀ * l2 (gaussian σ)) * ε₀ ^ N)
      atTop (𝓝 (M * ε₀ ^ 2 * l2 (fun X => cauchyData α β c 0 X * gaussian σ X) +
        2 * ε₀ * l2 (fun X => cauchyData α β c 1 X * gaussian σ X))) := by
    have h0 : Tendsto (fun N : ℕ => ε₀ ^ N) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hε₀ hε_lt1
    simpa using (tendsto_const_nhds.add (h0.const_mul _))
  exact ge_of_tendsto htend (eventually_atTop.mpr ⟨1, hN_bound⟩)

/-- Full pre-absorption `L²` nodal Taylor bound on `f_0 G`, adding the tail on `|X| > R`. -/
theorem cauchy_f0_raw {m : ℕ} {σ R ε₀ : ℝ} (hσ : 0 < σ) (hε₀ : 0 ≤ ε₀)
    (α β : Fin m → ℝ) (c : Fin m → ℂ) (hunit : ∀ i, α i ^ 2 + β i ^ 2 = 1)
    (hMε : (1 + bernB m σ ^ 2) * ε₀ ^ 2 ≤ 1)
    (H₀ : ℝ → ℝ) (hH₀_meas : AEStronglyMeasurable H₀ volume)
    (hH₀ : ∀ X ∈ Icc (-R) R, |H₀ X| ≤ ε₀)
    (hnod : ∀ X ∈ Icc (-R) R, circleWave α β c X (H₀ X) = 0) :
    l2 (fun X => cauchyData α β c 0 X * gaussian σ X) ≤
      (1 + bernB m σ ^ 2) * ε₀ ^ 2 *
        l2 (fun X => cauchyData α β c 0 X * gaussian σ X) +
      2 * ε₀ * l2 (fun X => cauchyData α β c 1 X * gaussian σ X) +
      l2 ((Icc (-R) R)ᶜ.indicator (fun X => cauchyData α β c 0 X * gaussian σ X)) := by
  have hsplit := l2_indicator_add_compl_le (S := Icc (-R) R) measurableSet_Icc
    (memLp_waves_gaussian hσ α (fun i => (I * (β i : ℂ)) ^ 0 * c i))
  have hind := cauchy_f0_indicator_le hσ hε₀ α β c hunit hMε H₀ hH₀_meas hH₀ hnod
  exact hsplit.trans (add_le_add hind le_rfl)

/-- **Equation `(F)` of the direct Gaussian argument (§3):**
under `1 + b² ≤ 3`, `|H₀ x| ≤ u` and `φ(x, H₀ x) = 0` on `[-R, R]`, tail bound
`‖f_0 G‖_{L²(|x| > R)} ≤ δ_tail * B_0`, and `3 u² + δ_tail ≤ 1/2` (`0 ≤ u`, `0 ≤ δ_tail`),
we obtain `B_0 ≤ 4 u B_1`. -/
theorem cauchy_B0_le_four_mul_u_B1 {m : ℕ} {σ R u δ_tail : ℝ}
    (hσ : 0 < σ) (hu : 0 ≤ u) (hδ : 0 ≤ δ_tail)
    (α β : Fin m → ℝ) (c : Fin m → ℂ) (hunit : ∀ i, α i ^ 2 + β i ^ 2 = 1)
    (h3 : 1 + bernB m σ ^ 2 ≤ 3)
    (hsmall : 3 * u ^ 2 + δ_tail ≤ 1 / 2)
    (H₀ : ℝ → ℝ) (hH₀_meas : AEStronglyMeasurable H₀ volume)
    (hH₀ : ∀ X ∈ Icc (-R) R, |H₀ X| ≤ u)
    (hnod : ∀ X ∈ Icc (-R) R, circleWave α β c X (H₀ X) = 0)
    (htail : l2Set (Icc (-R) R)ᶜ (fun X => cauchyData α β c 0 X * gaussian σ X) ≤
      δ_tail * l2 (fun X => cauchyData α β c 0 X * gaussian σ X)) :
    l2 (fun X => cauchyData α β c 0 X * gaussian σ X) ≤
      4 * u * l2 (fun X => cauchyData α β c 1 X * gaussian σ X) := by
  have hMε : (1 + bernB m σ ^ 2) * u ^ 2 ≤ 1 := by
    calc (1 + bernB m σ ^ 2) * u ^ 2 ≤ 3 * u ^ 2 := mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
      _ ≤ 1 := by linarith
  have hraw := cauchy_f0_raw hσ hu α β c hunit hMε H₀ hH₀_meas hH₀ hnod
  rw [← l2Set_eq_l2_indicator measurableSet_Icc.compl] at hraw
  have hB0 : 0 ≤ l2 (fun X => cauchyData α β c 0 X * gaussian σ X) := l2_nonneg _
  have hM3 : (1 + bernB m σ ^ 2) * u ^ 2 * l2 (fun X => cauchyData α β c 0 X * gaussian σ X) ≤
      3 * u ^ 2 * l2 (fun X => cauchyData α β c 0 X * gaussian σ X) := by
    gcongr
  have hcomb : (3 * u ^ 2 + δ_tail) * l2 (fun X => cauchyData α β c 0 X * gaussian σ X) ≤
      (1 / 2 : ℝ) * l2 (fun X => cauchyData α β c 0 X * gaussian σ X) :=
    mul_le_mul_of_nonneg_right hsmall hB0
  linarith

/-! ### Section 3: Exact integration by parts & the `A f₁` estimate (eq. (3)) -/

end P256.ClaimI.CauchyData
