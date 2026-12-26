module

public import P256.ClaimII.Equations

@[expose] public section

/-!
# Evaluating the polynomial equations on a packet

An enumeration of the support keeps the polynomial ring fixed along a sequence.
The entries of the frame are variables, so no Diophantine condition on its angle
is required. The extra row is the phase of each positive amplitude, with zero at zero.
-/

noncomputable section

open Complex Filter Topology
open scoped ComplexConjugate

namespace P256.ClaimII.Data

open _root_.P256.ClaimII.Algebraic

variable {q : ℕ} (a : Data) (u : Fin q ≃ ↥a.J)

def parameters : Param q → ℤ :=
  fun i ↦ if i.2 then (u i.1).val.1 else (u i.1).val.2

def values (z : ℂ) : Var q → ℂ :=
  Sum.elim
    ![((Real.cos a.φ / a.lam : ℝ) : ℂ), ((-Real.sin a.φ / a.lam : ℝ) : ℂ),
      ((a.sg * Real.sin a.φ / a.lam : ℝ) : ℂ), ((a.sg * Real.cos a.φ / a.lam : ℝ) : ℂ)]
    (fun j ↦ ![a.wave (u j.1) z, a.term false (u j.1) z,
      a.wave (u j.1) z / ‖a.wave (u j.1) z‖] j.2)

lemma admissible : Admissible (a.parameters u) := by
  constructor
  · intro j k he
    apply u.injective
    apply Subtype.ext
    simpa [parameters] using he
  refine ⟨a.lam, Real.cos a.φ, -Real.sin a.φ, a.pos, ?_⟩
  intro j
  have hp := (u j).property
  have ht := a.cap _ hp
  unfold Assembly.omX at ht
  have hpos := (div_pos_iff_of_pos_right a.pos).mp
    (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) ht)
  simpa [parameters, sub_eq_add_neg] using
    And.intro ((mem_freqs a.pos.le _).mp (a.lattice _ hp)) hpos

lemma parameters_bound (i : Param q) : ‖(a.parameters u i : ℂ)‖ ≤ a.lam := by
  have ht := (mem_freqs a.pos.le _).mp (a.lattice _ (u i.1).property)
  have hl := a.pos
  rw [Complex.norm_intCast]
  unfold parameters
  split <;> apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ (0 : ℕ)) hl.le <;>
    rw [sq_abs] <;> nlinarith [sq_nonneg ((u i.1).val.1 : ℝ), sq_nonneg ((u i.1).val.2 : ℝ)]

lemma term_false {x : ℝ} (hx : |x| < 3) (p : Point) :
    a.term false p x = conj (a.wave p x) := by
  have hh : conj (a.H x) = a.H x := by
    apply Complex.ext <;> simp [a.real x hx]
  simp [wave, term, amplitude, signed, ← exp_conj, hh]
  rw [← neg_add, mul_neg]
  exact Or.inl rfl

lemma phase_bound (y : ℂ) : ‖y / (‖y‖ : ℂ)‖ ≤ 1 := by
  by_cases hy : y = 0
  · simp [hy]
  simp [hy]

lemma phase_pair (y : ℂ) : y / (‖y‖ : ℂ) * conj y = (‖y‖ : ℂ) := by
  by_cases hy : y = 0
  · simp [hy]
  rw [div_mul_eq_mul_div, mul_comm y, Complex.conj_mul', sq, mul_div_cancel_right₀]
  exact_mod_cast norm_ne_zero_iff.mpr hy

lemma values_bound (i : Var q) {x : ℝ} (hx : |x| < 3) : ‖a.values u x i‖ ≤ 1 := by
  have hl := a.large
  have hl' := a.pos
  have hs : |a.sg| = 1 := by rcases a.sign with h | h <;> simp [h]
  rcases i with j | ⟨j, l⟩
  · fin_cases j <;> simp [values, hs, abs_of_pos hl', div_le_one hl', -ofReal_cos, -ofReal_sin]
      <;> first | exact (Real.abs_cos_le_one _).trans hl | exact (Real.abs_sin_le_one _).trans hl
  · have hc : ‖a.c (u j)‖ ≤ 1 :=
      (Finset.single_le_sum (f := fun p ↦ ‖a.c p‖) (fun p _ ↦ norm_nonneg _)
        (u j).property).trans_eq a.normalized
    fin_cases l
    · simpa [values, a.norm_wave_real _ hx] using hc
    · simpa [values, a.term_false hx, a.norm_wave_real _ hx] using hc
    · exact phase_bound _

lemma det_values (z : ℂ) : ‖det (a.values u z)‖ = (1 / a.lam) ^ 2 := by
  have he : det (a.values u z) = ((a.sg * (1 / a.lam) ^ 2 : ℝ) : ℂ) := by
    change ((Real.cos a.φ / a.lam : ℝ) : ℂ) * ((a.sg * Real.cos a.φ / a.lam : ℝ) : ℂ) -
      ((-Real.sin a.φ / a.lam : ℝ) : ℂ) * ((a.sg * Real.sin a.φ / a.lam : ℝ) : ℂ) = _
    rw [← ofReal_mul, ← ofReal_mul, ← ofReal_sub, ofReal_inj]
    have hl := a.pos
    field_simp
    linear_combination a.sg * Real.sin_sq_add_cos_sq a.φ
  have hs : |a.sg| = 1 := by rcases a.sign with h | h <;> simp [h]
  rw [he, norm_real, Real.norm_eq_abs, abs_mul, hs, one_mul, abs_of_nonneg (sq_nonneg _)]

lemma Xdir_eval (z : ℂ) (j : Fin q) :
    Xdir (fun i ↦ (a.parameters u i : ℂ)) (a.values u z) j = a.α (u j) := by
  simp [Xdir, values, parameters, α, Assembly.omX]
  ring

lemma Ydir_eval (z : ℂ) (j : Fin q) :
    Ydir (fun i ↦ (a.parameters u i : ℂ)) (a.values u z) j = a.β (u j) := by
  simp [Ydir, values, parameters, β, Assembly.omY]
  ring

lemma enum_sum (f : Point → ℂ) : ∑ j : Fin q, f (u j) = ∑ p ∈ a.J, f p := by
  rw [u.sum_comp (fun j ↦ f j.val)]
  exact a.J.sum_coe_sort f

lemma pairing_values {x : ℝ} (hx : |x| < 3) : pairing (a.values u x) = 1 := by
  change ∑ j : Fin q, a.wave (u j) x / (‖a.wave (u j) x‖ : ℂ) * a.term false (u j) x = 1
  simp_rw [a.term_false hx, phase_pair, a.norm_wave_real _ hx]
  rw [a.enum_sum u (fun p ↦ (‖a.c p‖ : ℂ)), ← Complex.ofReal_sum, a.normalized, ofReal_one]

lemma moments_eval (z : ℂ) :
    moments (fun i ↦ (a.parameters u i : ℂ)) (a.values u z) = a.table z := by
  funext e r s
  unfold moments table
  rw [← a.enum_sum u]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [a.Xdir_eval, a.Ydir_eval]
  cases e <;> rfl

lemma curvature_table (z : ℂ) : curvature (a.table z) = a.K z := by
  simp [curvature, table, K, XX, XY, YY, X, Y, mode, signed, term, amplitude, wave, sq]

lemma target_eval (z : ℂ) :
    target (fun i ↦ (a.parameters u i : ℂ)) (a.values u z) =
      det (a.values u z) * a.K z := by
  rw [target, a.moments_eval, a.curvature_table]

end P256.ClaimII.Data
