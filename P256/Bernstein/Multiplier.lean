module

public import P256.Bernstein.Gaussian

/-!
# Multipliers for the Gaussian norm

The synthesis map keeps coincident frequencies and zero amplitudes. We prove the
square-root estimate of the direct Gaussian argument, §4, by iterating a scalar
recurrence and using F5 on the same finite family at each step.
-/

open MeasureTheory Complex Finset Filter Topology
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace P256.Bernstein

variable {m : ℕ} {σ L : ℝ}

/-- The Gaussian-weighted plane wave at a single real frequency. -/
@[expose] public def atom (σ b x : ℝ) : ℂ := Complex.exp (I * b * x) * gaussian σ x

private theorem atom_mem (hσ : 0 < σ) (b : ℝ) : MemLp (atom σ b) 2 volume := by
  have h := (gaussian_bernstein hσ (abs_nonneg b) (fun _ : Fin 1 ↦ b)
    (fun _ ↦ 1) (fun _ ↦ le_rfl)).1
  unfold atom
  simpa [waves] using h

/-- Synthesis in unweighted L², with the Gaussian included in every column. -/
public def synth (hσ : 0 < σ) (α : Fin m → ℝ) :
    (Fin m → ℂ) →ₗ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  Fintype.linearCombination ℂ (fun j ↦ (atom_mem hσ (α j)).toLp _)

public theorem synth_ae (hσ : 0 < σ) (α : Fin m → ℝ) (a : Fin m → ℂ) :
    ∀ᵐ x, synth hσ α a x = waves α a x * gaussian σ x := by
  let v := fun j ↦ (atom_mem hσ (α j)).toLp _
  have hx : ∀ᵐ x, ∀ j, (a j • v j) x = a j * atom σ (α j) x := by
    refine ae_all_iff.mpr fun j ↦ ?_
    filter_upwards [Lp.coeFn_smul (a j) (v j), (atom_mem hσ (α j)).coeFn_toLp] with x h k
    rw [h, Pi.smul_apply, smul_eq_mul, show v j x = _ from k]
  unfold synth
  rw [Fintype.linearCombination_apply]
  filter_upwards [hx, Lp.coeFn_finsetSum univ (fun j ↦ a j • v j)] with x k h
  rw [h, Finset.sum_apply, waves, sum_mul]
  exact sum_congr rfl fun j _ ↦ by rw [k, atom, ← mul_assoc (a j)]

public theorem norm_synth (hσ : 0 < σ) (α : Fin m → ℝ) (a : Fin m → ℂ) :
    ‖synth hσ α a‖ = l2 (fun x ↦ waves α a x * gaussian σ x) := by
  let X := synth hσ α a
  have h : ⟪X, X⟫_ℂ = ↑(∫ x, ‖waves α a x * gaussian σ x‖ ^ 2) := by
    rw [L2.inner_def, ← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [synth_ae hσ α a] with x hx
    simp only [X, RCLike.inner_apply, hx, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hsq : ‖X‖ ^ 2 = ∫ x, ‖waves α a x * gaussian σ x‖ ^ 2 := by
    apply Complex.ofReal_injective
    rw [inner_self_eq_norm_sq_to_K] at h
    simpa using h
  rw [l2, ← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- Multiplication by the frequency, in coefficient coordinates. -/
public theorem freq_bound (hσ : 0 < σ) (hL : 0 ≤ L) (α : Fin m → ℝ)
    (a : Fin m → ℂ) (hα : ∀ i, |α i| ≤ L) :
    ‖synth hσ α (fun i ↦ (α i : ℂ) * a i)‖ ≤ (L + m / σ) * ‖synth hσ α a‖ := by
  have hd : deriv (waves α a) = waves α (I • fun i ↦ (α i : ℂ) * a i) := by
    funext x
    rw [(hasDerivAt_waves α a x).deriv]
    congr 2
    funext i
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have he := f5 hσ hL α a hα
  rw [hd, ← norm_synth hσ, ← norm_synth hσ, map_smul, norm_smul, norm_I, one_mul] at he
  refine he.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl ?_) (norm_nonneg _))
  apply div_le_div_of_nonneg_right _ hσ.le
  exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [Nat.cast_nonneg (α := ℝ) m]⟩

public theorem freq_sq_bound (hσ : 0 < σ) (hL : 0 ≤ L) (α : Fin m → ℝ)
    (a : Fin m → ℂ) (hα : ∀ i, |α i| ≤ L) :
    ‖synth hσ α (fun i ↦ (α i : ℂ) ^ 2 * a i)‖ ≤
      (L + m / σ) ^ 2 * ‖synth hσ α a‖ := by
  simp only [sq, mul_assoc]
  exact (freq_bound hσ hL α _ hα).trans
    (mul_le_mul_of_nonneg_left (freq_bound hσ hL α a hα) (by positivity))

private def iter (x : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => (x + iter x n ^ 2) / 2

private theorem iter_limit {x : ℝ} (hx : 0 ≤ x) (h1 : x ≤ 1) :
    Tendsto (iter x) atTop (𝓝 (1 - Real.sqrt (1 - x))) := by
  have hn (n : ℕ) : 0 ≤ iter x n := by
    cases n with
    | zero => simp [iter]
    | succ n => rw [iter]; positivity
  have hmono : Monotone (iter x) := by
    refine monotone_nat_of_le_succ fun n ↦ ?_
    induction n with
    | zero => exact hn 1
    | succ n ih =>
      change (x + iter x n ^ 2) / 2 ≤ (x + iter x (n + 1) ^ 2) / 2
      exact div_le_div_of_nonneg_right
        (add_le_add le_rfl (pow_le_pow_left₀ (hn n) ih 2)) (by norm_num)
  have hb (n : ℕ) : iter x n ≤ 1 := by
    induction n with
    | zero => simp [iter]
    | succ n ih =>
      rw [iter]
      linarith [pow_le_one₀ (hn n) ih (n := 2)]
  have hu : BddAbove (Set.range (iter x)) := ⟨1, Set.forall_mem_range.mpr hb⟩
  let r := ⨆ n, iter x n
  have hlim : Tendsto (iter x) atTop (𝓝 r) := tendsto_atTop_ciSup hmono hu
  have hr : r ≤ 1 := le_of_tendsto hlim (Eventually.of_forall hb)
  have heq : r = (x + r ^ 2) / 2 :=
    tendsto_nhds_unique (hlim.comp (tendsto_add_atTop_nat 1))
      ((tendsto_const_nhds.add (hlim.pow 2)).div_const 2)
  have hs : Real.sqrt (1 - x) = 1 - r :=
    Real.sqrt_eq_iff_eq_sq (by linarith) (by linarith) |>.mpr (by linarith)
  rwa [hs, sub_sub_cancel]

private theorem iter_bound (hσ : 0 < σ) (hL : 0 ≤ L) (α : Fin m → ℝ)
    (hα : ∀ i, |α i| ≤ L) (hsmall : L + m / σ ≤ 1) (n : ℕ) (a : Fin m → ℂ) :
    ‖synth hσ α (fun i ↦ (iter (α i ^ 2) n : ℂ) * a i)‖ ≤ ‖synth hσ α a‖ := by
  induction n generalizing a with
  | zero =>
    simp only [iter, ofReal_zero, zero_mul, show (fun _ : Fin m ↦ (0 : ℂ)) = 0 from rfl,
      map_zero, norm_zero, norm_nonneg]
  | succ n ih =>
    let f (i : Fin m) := (iter (α i ^ 2) n : ℂ)
    have hdecomp : (fun i ↦ (iter (α i ^ 2) (n + 1) : ℂ) * a i) =
        (1 / 2 : ℂ) • ((fun i ↦ (α i : ℂ) ^ 2 * a i) + fun i ↦ f i * (f i * a i)) := by
      funext i
      simp only [iter, f, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
    rw [hdecomp, map_smul, map_add, norm_smul, norm_div, norm_one, Complex.norm_ofNat]
    have hsq := (freq_sq_bound hσ hL α a hα).trans
      (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (by positivity) hsmall))
    have hit : ‖synth hσ α (fun i ↦ f i * (f i * a i))‖ ≤ ‖synth hσ α a‖ :=
      (ih _).trans (ih a)
    apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans
    linarith

/-- Bounded square-root multiplier on any frequency window with Bernstein constant ≤ 1.
The iterates need no convergence estimate uniform in the number of frequencies. -/
public theorem sqrt_multiplier (hσ : 0 < σ) (hL : 0 ≤ L) (α : Fin m → ℝ)
    (a : Fin m → ℂ) (hα : ∀ i, |α i| ≤ L) (hsmall : L + m / σ ≤ 1) :
    ‖synth hσ α (fun i ↦ (Real.sqrt (1 - α i ^ 2) : ℂ) * a i)‖ ≤ 2 * ‖synth hσ α a‖ := by
  let d (n : ℕ) (i : Fin m) := (iter (α i ^ 2) n : ℂ) * a i
  let b (i : Fin m) := (Real.sqrt (1 - α i ^ 2) : ℂ) * a i
  have hd : Tendsto d atTop (𝓝 (a - b)) := by
    refine tendsto_pi_nhds.mpr fun i ↦ ?_
    have hi : |α i| ≤ 1 := (hα i).trans ((le_add_of_nonneg_right (by positivity)).trans hsmall)
    have hi2 : α i ^ 2 ≤ 1 := by
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) hi
    have h := (iter_limit (sq_nonneg _) hi2).ofReal.mul_const (a i)
    simpa only [d, b, Pi.sub_apply, ofReal_sub, ofReal_one, sub_mul, one_mul] using h
  have hc := (synth hσ α).continuous_of_finiteDimensional
  have hp : ‖synth hσ α (a - b)‖ ≤ ‖synth hσ α a‖ :=
    le_of_tendsto (hc.continuousAt.tendsto.comp hd).norm
      (Eventually.of_forall fun n ↦ iter_bound hσ hL α hα hsmall n a)
  have he : synth hσ α b = synth hσ α a - synth hσ α (a - b) := by
    rw [map_sub, sub_sub_cancel]
  change ‖synth hσ α b‖ ≤ _
  rw [he, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl hp)

/-- Frequencies with zero coefficient may be moved back to the middle of a window. -/
public theorem synth_congr (hσ : 0 < σ) {α γ : Fin m → ℝ} {a : Fin m → ℂ}
    (h : ∀ i, a i ≠ 0 → α i = γ i) : synth hσ α a = synth hσ γ a := by
  apply Lp.ext
  filter_upwards [synth_ae hσ α a, synth_ae hσ γ a] with x hx hy
  rw [hx, hy, waves, waves]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases ha : a i = 0
  · simp [ha]
  · rw [h i ha]

/-- A common modulation preserves the Gaussian norm. -/
public theorem norm_synth_translate (hσ : 0 < σ) (α : Fin m → ℝ) (a : Fin m → ℂ) (b : ℝ) :
    ‖synth hσ (fun i ↦ α i - b) a‖ = ‖synth hσ α a‖ := by
  rw [norm_synth, norm_synth, l2, l2]
  congr 1
  apply integral_congr_ae
  refine Eventually.of_forall fun x ↦ ?_
  have h : waves (fun i ↦ α i - b) a x =
      waves α a x * Complex.exp (I * (-b) * x) := by
    rw [waves, waves, sum_mul]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [mul_assoc (a i), ← Complex.exp_add, Complex.ofReal_sub]
    congr 2
    ring
  have hn : ‖Complex.exp (I * (-(b : ℂ)) * x)‖ = 1 := by simp [Complex.norm_exp]
  simp only [h, norm_mul, hn, mul_one]

/-- The window centered at zero can be specified only on the support. -/
private theorem window_bounds (hσ : 0 < σ) (hL : 0 ≤ L) (α : Fin m → ℝ)
    (a : Fin m → ℂ) (hα : ∀ i, a i ≠ 0 → |α i| ≤ L) :
    ‖synth hσ α (fun i ↦ (α i : ℂ) * a i)‖ ≤ (L + m / σ) * ‖synth hσ α a‖ ∧
    ‖synth hσ α (fun i ↦ (α i : ℂ) ^ 2 * a i)‖ ≤
      (L + m / σ) ^ 2 * ‖synth hσ α a‖ := by
  let γ (i : Fin m) := if a i = 0 then 0 else α i
  have hg (i : Fin m) : |γ i| ≤ L := by
    by_cases h : a i = 0
    · simpa [γ, h] using hL
    · simpa [γ, h] using hα i h
  have hc (i : Fin m) (hi : a i ≠ 0) : α i = γ i := by simp [γ, hi]
  have hw (f : ℝ → ℂ) :
      synth hσ α (fun i ↦ f (α i) * a i) = synth hσ γ (fun i ↦ f (γ i) * a i) := by
    rw [synth_congr hσ (γ := γ) (fun i hi ↦ hc i (right_ne_zero_of_mul hi))]
    congr 1
    funext i
    by_cases hi : a i = 0
    · simp [hi]
    · rw [hc i hi]
  rw [hw (fun r ↦ r), hw (fun r ↦ (r : ℂ) ^ 2), synth_congr hσ hc]
  exact ⟨freq_bound hσ hL γ a hg, freq_sq_bound hσ hL γ a hg⟩

/-- On a near group, recenter at the endpoint of the unit interval before applying F5. -/
public theorem near_bound {c : ℝ} (hσ : 0 < σ) (hc : 0 < c) (hc2 : c ≤ 2 / 9)
    (hm : (m : ℝ) / σ ≤ c) (α : Fin m → ℝ) (a : Fin m → ℂ)
    (b : ℝ) (hb : |b| = 1) (hα : ∀ i, a i ≠ 0 → |α i - b| ≤ 2 * c) :
    ‖synth hσ α (fun i ↦ (1 - (α i : ℂ) ^ 2) * a i)‖ ≤ 8 * c * ‖synth hσ α a‖ := by
  let γ (i : Fin m) := α i - b
  let d (i : Fin m) := (γ i : ℂ) * a i
  let e (i : Fin m) := (γ i : ℂ) ^ 2 * a i
  obtain ⟨hd, he⟩ := window_bounds hσ (by positivity : 0 ≤ 2 * c) γ a hα
  have hb2 : (b : ℂ) ^ 2 = 1 := by
    have hr : b ^ 2 = 1 := by rw [← sq_abs, hb, one_pow]
    exact_mod_cast hr
  have hde : (fun i ↦ (1 - (α i : ℂ) ^ 2) * a i) = -((2 : ℂ) * b) • d - e := by
    funext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, d, e, γ, ofReal_sub]
    linear_combination -(a i) * hb2
  rw [← norm_synth_translate hσ α _ b, ← norm_synth_translate hσ α a b, hde,
    map_sub, map_smul]
  apply (norm_sub_le _ _).trans
  rw [norm_smul, norm_neg, norm_mul, Complex.norm_ofNat, norm_real, Real.norm_eq_abs, hb,
    mul_one]
  refine (add_le_add (mul_le_mul_of_nonneg_left hd (by norm_num : (0 : ℝ) ≤ 2)) he).trans ?_
  rw [← mul_assoc, ← add_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have he2 : (2 * c + m / σ) ^ 2 ≤ (3 * c) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  nlinarith

/-- On a far group all normal components have the same sign. The square-root
multiplier controls the normal derivative, and two applications of F5 control A. -/
public theorem far_bound (hσ : 0 < σ) (hL : 0 ≤ L) (hsmall : L + m / σ ≤ 1)
    (α β : Fin m → ℝ) (a : Fin m → ℂ) (b : ℝ) (hb : |b| = 1)
    (hα : ∀ i, a i ≠ 0 → |α i| ≤ L)
    (hβ : ∀ i, a i ≠ 0 → β i = b * Real.sqrt (1 - α i ^ 2)) :
    ‖synth hσ α (fun i ↦ (1 - (α i : ℂ) ^ 2) * (I * β i * a i))‖ ≤ 4 * ‖synth hσ α a‖ := by
  let γ (i : Fin m) := if a i = 0 then 0 else α i
  have hg (i : Fin m) : |γ i| ≤ L := by
    by_cases h : a i = 0
    · simpa [γ, h] using hL
    · simpa [γ, h] using hα i h
  have hc (i : Fin m) (hi : a i ≠ 0) : α i = γ i := by simp [γ, hi]
  let d (i : Fin m) := I * β i * a i
  have hd (i : Fin m) (hi : d i ≠ 0) : a i ≠ 0 := right_ne_zero_of_mul hi
  have he : d = (I * b) • fun i ↦ (Real.sqrt (1 - γ i ^ 2) : ℂ) * a i := by
    funext i
    by_cases hi : a i = 0
    · simp [d, hi]
    · simp only [d, hβ i hi, hc i hi, ofReal_mul, Pi.smul_apply, smul_eq_mul, mul_assoc]
  have h1 : ‖synth hσ α d‖ ≤ 2 * ‖synth hσ α a‖ := by
    rw [synth_congr hσ (γ := γ) (fun i hi ↦ hc i (hd i hi)), synth_congr hσ hc, he,
      map_smul, norm_smul, norm_mul, norm_I, norm_real, Real.norm_eq_abs, hb, one_mul, one_mul]
    exact sqrt_multiplier hσ hL γ a hg hsmall
  have h2 := (window_bounds hσ hL α d (fun i hi ↦ hα i (hd i hi))).2
  have h3 := h2.trans (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (by positivity) hsmall))
  have heq : (fun i ↦ (1 - (α i : ℂ) ^ 2) * (I * β i * a i)) =
      d - (fun i ↦ (α i : ℂ) ^ 2 * d i) := by
    funext i
    rw [sub_mul, one_mul]
    rfl
  rw [heq, map_sub]
  apply (norm_sub_le _ _).trans
  linarith only [h1, h3]

/-- One column of the synthesis map. -/
public def column (hσ : 0 < σ) (b : ℝ) : Lp ℂ 2 (volume : Measure ℝ) :=
  (atom_mem hσ b).toLp _

public theorem column_ae (hσ : 0 < σ) (b : ℝ) :
    ∀ᵐ x, column hσ b x = atom σ b x := (atom_mem hσ b).coeFn_toLp

public theorem synth_eq_sum (hσ : 0 < σ) (α : Fin m → ℝ) (a : Fin m → ℂ) :
    synth hσ α a = ∑ j, a j • column hσ (α j) := by
  rw [synth, Fintype.linearCombination_apply]
  rfl

end P256.Bernstein
