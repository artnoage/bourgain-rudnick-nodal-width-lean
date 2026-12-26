module

public import Mathlib

/-!
# The finite dimensional estimate for Gaussian Bernstein

Source: FL1U-final, §2.3 and CG-implies-Conj1, §3.2. The Gaussian adjoint is only needed
on the spanning waves. We allow a dependent family and keep the zero outputs of Gram–Schmidt.
-/

open scoped InnerProductSpace ComplexConjugate
open Finset Submodule InnerProductSpace

noncomputable section

namespace P256.Bernstein

variable {m : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Weight row i by the number of cuts above i. Each strictly upper entry crosses
at least one such cut. The diagonal cancels. -/
public theorem triangular_energy {a : Fin m → Fin m → ℝ} {s : ℝ}
    (ha : ∀ i j, 0 ≤ a i j) (ht : ∀ i j, j < i → a i j = 0)
    (hc : ∀ i, ∑ j, a i j ≤ ∑ j, a j i + 2 * s ^ 2) :
    (∑ i, ∑ j, if i = j then 0 else a i j) ≤ (m : ℝ) * (m - 1) * s ^ 2 := by
  let w (i : Fin m) : ℝ := (m : ℝ) - 1 - i.val
  have hw (i : Fin m) : 0 ≤ w i := by
    have h : (i.val : ℝ) + 1 ≤ m := by exact_mod_cast i.isLt
    unfold w
    linarith
  have hs : (∑ i, w i) * 2 = (m : ℝ) * (m - 1) := by
    have h : (∑ i : Fin m, (i.val : ℝ)) * 2 = (m : ℝ) * (m - 1) := by
      rw [Fin.sum_univ_eq_sum_range (fun i ↦ (i : ℝ))]
      clear hw w hc ht ha a
      induction m with
      | zero => simp
      | succ n ih => rw [sum_range_succ, Nat.cast_succ]; linarith
    simp only [w, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith
  calc
    _ ≤ ∑ i, ∑ j, (w i - w j) * a i j := by
      refine sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ ?_
      rcases lt_trichotomy i j with hij | hij | hij
      · rw [ite_eq_right hij.ne]
        have h : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hij
        exact le_mul_of_one_le_left (ha i j) (by unfold w; linarith)
      · subst j; simp
      · simp [ht i j hij]
    _ = ∑ i, w i * ((∑ j, a i j) - ∑ j, a j i) := by
      simp only [sub_mul, mul_sub, mul_sum, sum_sub_distrib]
      rw [sum_comm (f := fun i j ↦ w j * a i j)]
    _ ≤ ∑ i, w i * (2 * s ^ 2) :=
      sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (by linarith [hc i]) (hw i)
    _ = _ := by rw [← sum_mul, ← mul_assoc, hs]

private structure Frame (e : Fin m → H) : Prop where
  orth : ∀ i j, i ≠ j → ⟪e i, e j⟫_ℂ = 0
  unit : ∀ i, e i = 0 ∨ ‖e i‖ = 1

private theorem gs_frame (u : Fin m → H) : Frame (gramSchmidtNormed ℂ u) where
  orth i j hij := by
    simp only [gramSchmidtNormed, inner_smul_left, inner_smul_right,
      gramSchmidt_orthogonal ℂ u hij, mul_zero]
  unit i := or_iff_not_imp_left.mpr fun h ↦ gramSchmidtNormed_unit_length' h

namespace Frame

variable {e : Fin m → H} (he : Frame e)

include he

private theorem length (i : Fin m) : ‖e i‖ ≤ 1 := by
  rcases he.unit i with h | h <;> simp [h]

private theorem expand {x : H} (hx : x ∈ span ℂ (Set.range e)) :
    ∑ i, ⟪e i, x⟫_ℂ • e i = x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    rw [sum_eq_single j]
    · rcases he.unit j with h | h <;> simp [inner_self_eq_norm_sq_to_K, h]
    · intro i _ hij
      simp [he.orth i j hij]
    · simp
  | zero => simp
  | add x y _ _ hx hy => simp only [inner_add_right, add_smul, sum_add_distrib, hx, hy]
  | smul a x _ hx => simp only [inner_smul_right, mul_smul, ← smul_sum, hx]

private theorem energy_aux (x : H) :
    ‖x - ∑ i, ⟪e i, x⟫_ℂ • e i‖ ^ 2 = ‖x‖ ^ 2 - ∑ i, ‖⟪e i, x⟫_ℂ‖ ^ 2 := by
  let y := ∑ i, ⟪e i, x⟫_ℂ • e i
  have cy (j : Fin m) : ⟪e j, y⟫_ℂ = ⟪e j, x⟫_ℂ := by
    unfold y
    rw [inner_sum, sum_eq_single j]
    · rcases he.unit j with h | h <;> simp [inner_smul_right, inner_self_eq_norm_sq_to_K, h]
    · intro i _ hij
      simp [inner_smul_right, he.orth j i hij.symm]
    · simp
  have eq (z : H) (hz : ∀ i, ⟪e i, z⟫_ℂ = ⟪e i, x⟫_ℂ) :
      ⟪z, y⟫_ℂ = ((∑ i, ‖⟪e i, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    unfold y
    rw [inner_sum, Complex.ofReal_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_right, ← inner_conj_symm z (e i), hz, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
  have yy := eq y cy
  rw [inner_self_eq_norm_sq_to_K] at yy
  have yy' : ‖y‖ ^ 2 = ∑ i, ‖⟪e i, x⟫_ℂ‖ ^ 2 := by
    apply Complex.ofReal_injective
    simpa using yy
  change ‖x - y‖ ^ 2 = _
  rw [norm_sub_sq (𝕜 := ℂ), eq x (fun _ ↦ rfl), yy']
  simp only [RCLike.re_to_complex, Complex.ofReal_re]
  ring

private theorem parseval {x : H} (hx : x ∈ span ℂ (Set.range e)) :
    ∑ i, ‖⟪e i, x⟫_ℂ‖ ^ 2 = ‖x‖ ^ 2 := by
  have h := he.energy_aux x
  rw [he.expand hx, sub_self, norm_zero] at h
  linarith

private theorem bessel (x : H) : ∑ i, ‖⟪e i, x⟫_ℂ‖ ^ 2 ≤ ‖x‖ ^ 2 :=
  sub_nonneg.mp ((he.energy_aux x) ▸ sq_nonneg _)

end Frame

/-- The identities for a family of waves, their derivative images and the images under
the ambient formal adjoint. No independence or frequency separation is required. -/
public structure WaveData (u v : Fin m → H) (z : Fin m → ℂ) (s : ℝ) : Prop where
  adj : ∀ i j, ⟪v i, u j⟫_ℂ = ⟪u i, z j • u j⟫_ℂ
  gram : ∀ i j, ⟪v i, v j⟫_ℂ =
    ⟪z i • u i, z j • u j⟫_ℂ + 2 * (s : ℂ) ^ 2 * ⟪u i, u j⟫_ℂ

variable {u v : Fin m → H} {z : Fin m → ℂ} {s : ℝ}

namespace WaveData

variable (h : WaveData u v z s)

include h

public theorem norm_adjoint (c : Fin m → ℂ) :
    ‖∑ i, c i • v i‖ ^ 2 =
      ‖∑ i, c i • z i • u i‖ ^ 2 + 2 * s ^ 2 * ‖∑ i, c i • u i‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  have cv (x : H) : (‖x‖ : ℂ) ^ 2 = ⟪x, x⟫_ℂ :=
    (inner_self_eq_norm_sq_to_K x).symm
  simp only [cv, sum_inner, inner_sum, inner_smul_left, inner_smul_right, h.gram,
    mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  ring

/-- Synthesize the derivative operator using matrix coefficients. Only its restriction
to the span matters. This avoids assuming distinct eigenvalues or a basis of waves. -/
private theorem operator : ∃ T : H →ₗ[ℂ] H, ∀ j, T (u j) = z j • u j := by
  let e := gramSchmidtNormed ℂ u
  have he : Frame e := gs_frame u
  have hs : span ℂ (Set.range e) = span ℂ (Set.range u) := by
    rw [span_gramSchmidtNormed_range, span_gramSchmidt]
  have hc (i : Fin m) : ∃ c : Fin m → ℂ, ∑ k, c k • u k = e i := by
    rw [← Submodule.mem_span_range_iff_exists_fun, ← hs]
    exact subset_span (Set.mem_range_self i)
  choose c hc using hc
  let r (i : Fin m) := ∑ k, c i k • v k
  have hr (i j : Fin m) : ⟪r i, u j⟫_ℂ = ⟪e i, z j • u j⟫_ℂ := by
    rw [← hc i]
    simp only [r, sum_inner, inner_smul_left, h.adj]
  let T : H →ₗ[ℂ] H := ∑ i, (innerₛₗ ℂ (r i)).smulRight (e i)
  refine ⟨T, fun j ↦ ?_⟩
  have hj : z j • u j ∈ span ℂ (Set.range e) :=
    hs.symm ▸ smul_mem _ _ (subset_span (Set.mem_range_self j))
  simp only [T, LinearMap.sum_apply, LinearMap.smulRight_apply]
  change ∑ i, ⟪r i, u j⟫_ℂ • e i = _
  simp only [hr, he.expand hj]

/-- On the span, the row of the derivative matrix is represented by an ambient vector. -/
private theorem adjoint (T : H →ₗ[ℂ] H) (hT : ∀ j, T (u j) = z j • u j)
    {x : H} (hx : x ∈ span ℂ (Set.range u)) :
    ∃ r : H, ‖r‖ ^ 2 = ‖T x‖ ^ 2 + 2 * s ^ 2 * ‖x‖ ^ 2 ∧
      ∀ y ∈ span ℂ (Set.range u), ⟪r, y⟫_ℂ = ⟪x, T y⟫_ℂ := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hx
  refine ⟨∑ i, c i • v i, ?_, ?_⟩
  · simpa only [map_sum, map_smul, hT] using h.norm_adjoint c
  · intro y hy
    obtain ⟨d, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hy
    simp only [map_sum, map_smul, hT, inner_sum, sum_inner, inner_smul_left, inner_smul_right,
      h.adj, mul_sum]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
    ring

end WaveData

private theorem gs_triangular (u : Fin m → H) (z : Fin m → ℂ) (T : H →ₗ[ℂ] H)
    (hT : ∀ j, T (u j) = z j • u j) (i j : Fin m) (hij : j ≤ i) :
    ⟪gramSchmidtNormed ℂ u i, T (gramSchmidtNormed ℂ u j) -
      z j • gramSchmidtNormed ℂ u j⟫_ℂ = 0 := by
  have hj : gramSchmidtNormed ℂ u j ∈ span ℂ (u '' Set.Iic j) :=
    smul_mem _ _ (gramSchmidt_mem_span ℂ u le_rfl)
  generalize gramSchmidtNormed ℂ u j = x at hj ⊢
  induction hj using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, hk, rfl⟩ := hx
    rw [hT]
    rcases (show k ≤ j from hk).eq_or_lt with hkj | hkj
    · simp [hkj]
    · have hki := gramSchmidt_inv_triangular ℂ u (hkj.trans_le hij)
      simp [gramSchmidtNormed, hki]
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add, smul_add, add_sub_add_comm, inner_add_right, hx, hy, add_zero]
  | smul a x _ hx =>
    rw [map_smul, smul_comm (z j) a, ← smul_sub, inner_smul_right, hx, mul_zero]

namespace WaveData

variable (h : WaveData u v z s)

include h

/-- The strictly upper part in the orthogonalized wave family has a dimension-only
Hilbert–Schmidt bound. Multiplicities are allowed in the original family. -/
public theorem off_diagonal (T : H →ₗ[ℂ] H) (hT : ∀ j, T (u j) = z j • u j) :
    let e := gramSchmidtNormed ℂ u
    ∑ j, ‖T (e j) - z j • e j‖ ^ 2 ≤ (m : ℝ) * (m - 1) * s ^ 2 := by
  let e := gramSchmidtNormed ℂ u
  let a (i j : Fin m) := ‖⟪e i, T (e j)⟫_ℂ‖ ^ 2
  have he : Frame e := gs_frame u
  have hs : span ℂ (Set.range e) = span ℂ (Set.range u) := by
    rw [span_gramSchmidtNormed_range, span_gramSchmidt]
  have hu (j : Fin m) : e j ∈ span ℂ (Set.range u) :=
    hs ▸ subset_span (Set.mem_range_self j)
  have heT (j : Fin m) : T (e j) ∈ span ℂ (Set.range e) := by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (hu j)
    rw [hs, ← hc, map_sum]
    exact Submodule.sum_mem _ fun k _ ↦ by
      rw [map_smul, hT]
      exact smul_mem _ _ (smul_mem _ _ (subset_span (Set.mem_range_self k)))
  have ht (i j : Fin m) (hij : j < i) : a i j = 0 := by
    have hij' : ⟪e i, T (e j) - z j • e j⟫_ℂ = 0 := gs_triangular u z T hT i j hij.le
    rw [inner_sub_right, inner_smul_right, he.orth i j hij.ne', mul_zero, sub_zero] at hij'
    simp [a, hij']
  have hc (i : Fin m) : ∑ j, a i j ≤ ∑ j, a j i + 2 * s ^ 2 := by
    obtain ⟨r, hr, hrow⟩ := h.adjoint T hT (hu i)
    calc
      _ = ∑ j, ‖⟪e j, r⟫_ℂ‖ ^ 2 := by
        refine sum_congr rfl fun j _ ↦ ?_
        rw [norm_inner_symm (e j) r, hrow (e j) (hu j)]
      _ ≤ ‖r‖ ^ 2 := he.bessel r
      _ ≤ _ := by
        rw [hr, ← he.parseval (heT i)]
        exact add_le_add le_rfl (mul_le_of_le_one_right (by positivity)
          (pow_le_one₀ (norm_nonneg _) (he.length i)))
  have hbound := triangular_energy (a := a) (fun _ _ ↦ sq_nonneg _) ht hc
  rw [sum_comm] at hbound
  apply le_trans (le_of_eq _) hbound
  refine sum_congr rfl fun j _ ↦ ?_
  have hmem : T (e j) - z j • e j ∈ span ℂ (Set.range e) :=
    sub_mem (heT j) (smul_mem _ _ (subset_span (Set.mem_range_self j)))
  rw [← he.parseval hmem]
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases hij : i = j
  · subst i
    have hzero : ⟪e j, T (e j) - z j • e j⟫_ℂ = 0 := gs_triangular u z T hT j j le_rfl
    simp [hzero]
  · simp [a, he.orth i j hij, hij]

end WaveData

namespace Frame

private theorem diagonal {e : Fin m → H} (he : Frame e) {L : ℝ} (hL : 0 ≤ L)
    (hz : ∀ i, ‖z i‖ ≤ L) {x : H} (hx : x ∈ span ℂ (Set.range e)) :
    ‖∑ i, ⟪e i, x⟫_ℂ • z i • e i‖ ≤ L * ‖x‖ := by
  let y := ∑ i, ⟪e i, x⟫_ℂ • z i • e i
  have hy : y ∈ span ℂ (Set.range e) :=
    Submodule.sum_mem _ fun i _ ↦ smul_mem _ _ (smul_mem _ _ (subset_span (Set.mem_range_self i)))
  have cy (j : Fin m) : ⟪e j, y⟫_ℂ = z j * ⟪e j, x⟫_ℂ := by
    unfold y
    rw [inner_sum, sum_eq_single j]
    · rcases he.unit j with h | h <;>
        simp only [inner_smul_right, inner_self_eq_norm_sq_to_K, h] <;> simp [mul_comm]
    · intro i _ hij
      simp only [inner_smul_right, he.orth j i hij.symm, mul_zero]
    · simp
  change ‖y‖ ≤ _
  apply le_of_sq_le_sq _ (by positivity)
  rw [← he.parseval hy, mul_pow, ← he.parseval hx, mul_sum]
  exact sum_le_sum fun i _ ↦ by
    rw [cy, norm_mul, mul_pow]
    gcongr
    exact hz i

private theorem remainder {e : Fin m → H} (he : Frame e) (n : Fin m → H)
    {x : H} (hx : x ∈ span ℂ (Set.range e)) :
    ‖∑ i, ⟪e i, x⟫_ℂ • n i‖ ≤ Real.sqrt (∑ i, ‖n i‖ ^ 2) * ‖x‖ := by
  calc
    _ ≤ ∑ i, ‖⟪e i, x⟫_ℂ • n i‖ := norm_sum_le _ _
    _ = ∑ i, ‖n i‖ * ‖⟪e i, x⟫_ℂ‖ := sum_congr rfl fun i _ ↦ by rw [norm_smul, mul_comm]
    _ ≤ _ := by
      simpa only [he.parseval hx, Real.sqrt_sq (norm_nonneg x)] using
        Real.sum_mul_le_sqrt_mul_sqrt univ (fun i ↦ ‖n i‖) (fun i ↦ ‖⟪e i, x⟫_ℂ‖)

end Frame

/-- Bernstein estimate for any family satisfying the two formal adjoint identities. -/
public theorem WaveData.bernstein (h : WaveData u v z s) {L : ℝ} (hL : 0 ≤ L)
    (hz : ∀ i, ‖z i‖ ≤ L) (hs : 0 ≤ s) (c : Fin m → ℂ) :
    ‖∑ i, c i • z i • u i‖ ≤
      (L + Real.sqrt ((m : ℝ) * (m - 1)) * s) * ‖∑ i, c i • u i‖ := by
  obtain ⟨T, hT⟩ := h.operator
  let e := gramSchmidtNormed ℂ u
  let x := ∑ i, c i • u i
  have he : Frame e := gs_frame u
  have hx : x ∈ span ℂ (Set.range e) := by
    rw [span_gramSchmidtNormed_range, span_gramSchmidt]
    exact (Submodule.mem_span_range_iff_exists_fun ℂ).mpr ⟨c, rfl⟩
  let n (j : Fin m) := T (e j) - z j • e j
  have hsplit : T x = (∑ i, ⟪e i, x⟫_ℂ • z i • e i) + ∑ i, ⟪e i, x⟫_ℂ • n i := by
    calc
      _ = T (∑ i, ⟪e i, x⟫_ℂ • e i) := congrArg T (he.expand hx).symm
      _ = _ := by
        rw [map_sum, ← sum_add_distrib]
        exact sum_congr rfl fun i _ ↦ by rw [map_smul, ← smul_add, show
          z i • e i + n i = T (e i) by simp [n]]
  have hnorm : Real.sqrt (∑ i, ‖n i‖ ^ 2) ≤ Real.sqrt ((m : ℝ) * (m - 1)) * s := by
    have hsq : ∑ i, ‖n i‖ ^ 2 ≤ (m : ℝ) * (m - 1) * s ^ 2 := h.off_diagonal T hT
    simpa only [Real.sqrt_mul' _ (sq_nonneg s), Real.sqrt_sq hs] using Real.sqrt_le_sqrt hsq
  have hxT : T x = ∑ i, c i • z i • u i := by simp only [x, map_sum, map_smul, hT]
  rw [← hxT, hsplit, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (he.diagonal hL hz hx)
    ((he.remainder n hx).trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg x))))

/-- The skew part gives the derivative of the Gaussian-weighted sum itself. -/
public theorem WaveData.skew (h : WaveData u v z s) {L : ℝ} (hL : 0 ≤ L)
    (hz : ∀ i, ‖z i‖ ≤ L) (hs : 0 ≤ s) (c : Fin m → ℂ) :
    ‖∑ i, c i • z i • u i - ∑ i, c i • v i‖ ≤
      2 * ((L + ((m : ℝ) + 1) * s) * ‖∑ i, c i • u i‖) := by
  let x := ‖∑ i, c i • u i‖
  let y := ‖∑ i, c i • z i • u i‖
  let w := ‖∑ i, c i • v i‖
  have hx : 0 ≤ x := norm_nonneg _
  have hy : 0 ≤ y := norm_nonneg _
  have hm : Real.sqrt ((m : ℝ) * (m - 1)) ≤ m := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith [(Nat.cast_nonneg (α := ℝ) m)]
  have hyb : y ≤ (L + (m : ℝ) * s) * x :=
    (h.bernstein hL hz hs c).trans (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hm hs)) hx)
  have heq : w ^ 2 = y ^ 2 + 2 * s ^ 2 * x ^ 2 := h.norm_adjoint c
  have hw : w ≤ y + 2 * s * x := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith [mul_nonneg hy (mul_nonneg hs hx), sq_nonneg (s * x)]
  apply (norm_sub_le _ _).trans
  change y + w ≤ 2 * ((L + ((m : ℝ) + 1) * s) * x)
  linarith

/-- Evaluation from a family of shifted first derivative estimates. The parameter t can
be chosen after measuring the size of the finite family. The evaluation is allowed to be
given directly on coefficients, even when the map from coefficients to waves has a kernel. -/
public theorem WaveData.evaluation (h : WaveData u v z s) {t : ℝ} (ht : 0 < t)
    (F : (Fin m → ℂ) →ₗ[ℂ] ℂ)
    (hF : ∀ (i : Fin m) (d : Fin m → ℂ), t * ‖F d‖ ^ 2 ≤
      (t ^ 2 + s ^ 2) * ‖∑ j, d j • u j‖ ^ 2 +
        ‖(∑ j, d j • z j • u j) - z i • (∑ j, d j • u j)‖ ^ 2)
    (c : Fin m → ℂ) :
    t * ‖F c‖ ^ 2 ≤ ((m : ℝ) * t ^ 2 + m ^ 2 * s ^ 2) * ‖∑ j, c j • u j‖ ^ 2 := by
  by_cases hm : m = 0
  · subst m
    have hc : c = 0 := Subsingleton.elim _ _
    rw [hc, map_zero]
    simp
  obtain ⟨T, hT⟩ := h.operator
  let A := Fintype.linearCombination ℂ u
  have hA (i : Fin m) (d : Fin m → ℂ) :
      t * ‖F d‖ ^ 2 ≤ (t ^ 2 + s ^ 2) * ‖A d‖ ^ 2 + ‖T (A d) - z i • A d‖ ^ 2 := by
    simpa only [A, Fintype.linearCombination_apply, map_sum, map_smul, hT] using hF i d
  have hker (d : Fin m → ℂ) (hd : A d = 0) : F d = 0 := by
    have h0 := hA ⟨0, Nat.pos_of_ne_zero hm⟩ d
    simp only [hd, map_zero, smul_zero, sub_zero, norm_zero, zero_pow (by decide : 2 ≠ 0),
      mul_zero, add_zero] at h0
    by_contra hn
    exact (mul_pos ht (sq_pos_of_pos (norm_pos_iff.mpr hn))).not_ge h0
  let e := gramSchmidtNormed ℂ u
  have he : Frame e := gs_frame u
  have hs : span ℂ (Set.range e) = LinearMap.range A := by
    rw [span_gramSchmidtNormed_range, span_gramSchmidt, Fintype.range_linearCombination]
  have hc : A c ∈ span ℂ (Set.range e) := hs.symm ▸ LinearMap.mem_range_self A c
  have hp (i : Fin m) : ∃ d, A d = e i := by
    rw [← LinearMap.mem_range, ← hs]
    exact subset_span (Set.mem_range_self i)
  choose p hp using hp
  let b (i : Fin m) := ⟪e i, A c⟫_ℂ
  have hre : F c = ∑ i, b i * F (p i) := by
    have hk : A (c - ∑ i, b i • p i) = 0 := by
      rw [map_sub, map_sum]
      simp only [map_smul, hp, b, he.expand hc, sub_self]
    have hz := hker _ hk
    simpa only [map_sub, map_sum, map_smul, smul_eq_mul, sub_eq_zero] using hz
  have hsum : t * ∑ i, ‖F (p i)‖ ^ 2 ≤ (m : ℝ) * t ^ 2 + m ^ 2 * s ^ 2 := by
    rw [mul_sum]
    calc
      _ ≤ ∑ i, ((t ^ 2 + s ^ 2) + ‖T (e i) - z i • e i‖ ^ 2) := by
        refine sum_le_sum fun i _ ↦ (hA i (p i)).trans ?_
        rw [hp]
        exact add_le_add (mul_le_of_le_one_right (by positivity)
          (pow_le_one₀ (norm_nonneg _) (he.length i))) le_rfl
      _ ≤ _ := by
        rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hN : ∑ i, ‖T (e i) - z i • e i‖ ^ 2 ≤ (m : ℝ) * (m - 1) * s ^ 2 :=
          h.off_diagonal T hT
        linarith
  have hcs : ‖F c‖ ≤ Real.sqrt (∑ i, ‖F (p i)‖ ^ 2) * ‖A c‖ := by
    rw [hre]
    apply (norm_sum_le _ _).trans
    simp only [norm_mul]
    simpa only [b, he.parseval hc, Real.sqrt_sq (norm_nonneg (A c)), mul_comm] using
      Real.sum_mul_le_sqrt_mul_sqrt univ (fun i ↦ ‖b i‖) (fun i ↦ ‖F (p i)‖)
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hcs 2) ht.le).trans
  rw [mul_pow, Real.sq_sqrt (by positivity), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hsum (sq_nonneg _)

end P256.Bernstein
