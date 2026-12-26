module

public import P256.Selection.Centre
public import P256.Selection.Coefficients
public import P256.ClaimI.SpectralCut

@[expose] public section

/-!
# Tangent data on the support of the eigenfunction

Use the same finite indexing for the chart, the two Gaussian estimates and the
spectral cut. The frame origin can be chosen after the projected directions.
-/

noncomputable section

open Complex Set P256.Assembly P256.Bernstein P256.ClaimI.SpectralCut

namespace P256.Selection

variable {γ : ℝ → E2} {ℓ κ lam : ℝ} {a : ℤ × ℤ → ℂ}
  [DecidablePred (fun p ↦ a p ≠ 0)]

/-- A nonzero eigenfunction has at least one active frequency. -/
theorem active_card_bounds (hne : ∃ x, eigenfn lam a x ≠ 0) :
    let S := (freqs lam).filter (fun p ↦ a p ≠ 0)
    1 ≤ S.card ∧ S.card ≤ (freqs lam).card := by
  intro S
  refine ⟨Finset.card_pos.mpr ?_, Finset.card_filter_le _ _⟩
  by_contra hn
  obtain ⟨x, hx⟩ := hne
  apply hx
  unfold eigenfn
  rw [Finset.sum_eq_zero, Complex.zero_re]
  intro p hp
  have ha : a p = 0 := by
    by_contra h
    exact hn ⟨p, Finset.mem_filter.mpr ⟨hp, h⟩⟩
  rw [ha, zero_mul]

/-- Joint choice for (B) and (D). The coefficient estimates hold for any translation. -/
theorem exists_active_centre (h : IsRegularArc γ ℓ κ) (hlam : 0 < lam)
    (hne : ∃ x, eigenfn lam a x ≠ 0) :
    let S := (freqs lam).filter (fun p ↦ a p ≠ 0)
    let δ := κ * ℓ / (16 * (S.card : ℝ) ^ 2)
    ∃ (e : Fin S.card ≃ S) (s φ : ℝ),
      s ∈ Icc (ℓ / 4) (3 * ℓ / 4) ∧
      Real.cos φ = deriv γ s 0 ∧ Real.sin φ = -deriv γ s 1 ∧
      let α := fun j ↦ omX lam φ (e j).1
      let β := fun j ↦ omY lam φ 1 (e j).1
      (∀ j, α j ^ 2 + β j ^ 2 = 1) ∧
      (∀ i j, i ≠ j →
        δ * Real.sqrt ((α i - α j) ^ 2 + (β i - β j) ^ 2) ≤ |α i - α j|) ∧
      ∀ X₀ Y₀ σ : ℝ, 0 < σ → (S.card : ℝ) ≤ σ →
        let b := fun j ↦ a (e j).1 * cexp (I * ((α j * X₀ + β j * Y₀ : ℝ) : ℂ))
        let B₀ := l2 (fun x ↦ waves α b x * gaussian σ x)
        0 < B₀ ∧ ∑ j, ‖b j‖ ≤ coeffCost S.card (lam / δ) * B₀ / Real.sqrt σ := by
  intro S δ
  have hm : 1 ≤ S.card := (active_card_bounds hne).1
  let e := S.equivFin.symm
  let p := fun j ↦ (e j).1
  have hp : Function.Injective p := Subtype.val_injective.comp e.injective
  have hmem (j) : p j ∈ freqs lam ∧ a (p j) ≠ 0 := Finset.mem_filter.mp (e j).2
  obtain ⟨s, φ, hs, hc, hsin, hsep⟩ := exists_projected_centre h hm hlam p hp
  refine ⟨e, s, φ, hs, hc, hsin, ?_⟩
  intro α β
  refine ⟨fun j ↦ omX_sq_add_omY_sq hlam (Or.inl rfl) (hmem j).1,
    fun i j hij ↦ (hsep i j hij).1, ?_⟩
  intro X₀ Y₀ σ hσ hmσ b B₀
  have hα : ∀ j, |α j| ≤ 1 :=
    fun j ↦ abs_omX_le_one (sg := 1) hlam (Or.inl rfl) (hmem j).1
  have hℓ := h.2.1
  have hκ : 0 < κ := by
    have hb := h.2.2.2.2.1 0 ⟨le_rfl, hℓ.le⟩
    linarith [hb.1, hb.2]
  have hmpos : 0 < S.card := hm
  have hD : 0 < lam / δ := by unfold δ; positivity
  have hdist : ∀ i j, i ≠ j → 1 / (lam / δ) ≤ |α i - α j| :=
    fun i j hij ↦ (hsep i j hij).2
  have hb : ∃ j, b j ≠ 0 :=
    ⟨⟨0, hmpos⟩, mul_ne_zero (hmem ⟨0, hmpos⟩).2 (Complex.exp_ne_zero _)⟩
  exact ⟨l2_pos hσ hmσ α b hα hD hdist hb, sum_norm_le hσ hmσ α b hα hD hdist⟩

end P256.Selection
