module

public import P256.AssemblyAux
public import P256.GraphCurv

@[expose] public section

/-!
# The top of the DAG: Claim I + Claim II + Cilleruelo–Granville ⇒ Conjecture 1

The proof combines the two claims with the Cilleruelo–Granville estimate.
In the argument, the packet of Claim I has its frequencies in a cap of length
`≤ λ^{1-ε/256}`, so by Cilleruelo–Granville it has at most `B` waves; Claim II
then bounds its trace from below by `λ^{-C(B)}`, against the upper bound
`exp(-T^{1/3})` of Claim I. Hence `W < λ^ε`, and `w(C) ≤ κℓ²/2 = W/(4πλ)`.
-/

noncomputable section

open Real Set Complex Filter Topology

namespace P256.Assembly

/-- First coordinate of the direction `ω = Q p / λ` of the lattice point `p` in
the frame rotated by `φ` (and reflected if `sg = -1`). -/
def omX (lam φ : ℝ) (p : ℤ × ℤ) : ℝ := (Real.cos φ * p.1 - Real.sin φ * p.2) / lam

/-- Second coordinate of `ω = Q p / λ`. -/
def omY (lam φ sg : ℝ) (p : ℤ × ℤ) : ℝ := sg * (Real.sin φ * p.1 + Real.cos φ * p.2) / lam

/-- A packet `U(z, w) = ∑_{p ∈ J} c_p e^{i(ω_X z + ω_Y w)}` in frame coordinates. -/
def packet (lam φ sg : ℝ) (J : Finset (ℤ × ℤ)) (c : ℤ × ℤ → ℂ) (z w : ℂ) : ℂ :=
  ∑ p ∈ J, c p * cexp (I * ((omX lam φ p : ℂ) * z + (omY lam φ sg p : ℂ) * w))

/-- **Claim I**. With `W = κ̃L² = 2πλκℓ²`
(`κ̃ = κ/(2πλ)`, `L = 2πλℓ`), `T = λ^{ε/32}` (`c = λ^{-ε/16}`, `T = c^{-1/2}`):
if `W ≥ λ^ε`, then in some tangent frame the arc contains a graph `(x, H x)`,
`|x| ≤ 3T`, with `H` holomorphic and `|H| ≤ 1` on `|z| < 4T`, real on the real
axis; and some nonempty set `J` of active frequencies in the cap
`ω_X ≥ 1 - 2T^{-1/2}` has a packet, translated to the frame origin and divided
by its coefficient `ℓ¹` norm, of size `≤ exp(-T^{1/3})` on `|z| ≤ 2` along `H`. -/
def ClaimI : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 / 10 → ∃ lam₀ : ℝ, ∀ lam : ℝ, lam₀ ≤ lam →
    ∀ a : ℤ × ℤ → ℂ, IsEigenCoeff lam a → (∃ x, eigenfn lam a x ≠ 0) →
    ∀ (γ : ℝ → E2) (ℓ κ : ℝ), IsRegularArc γ ℓ κ →
      (∀ s ∈ Icc 0 ℓ, γ s ∈ nodalSet lam a) →
      lam ^ ε ≤ 2 * π * lam * κ * ℓ ^ 2 →
      ∃ (φ sg X₀ Y₀ : ℝ), (sg = 1 ∨ sg = -1) ∧
      ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (Metric.ball 0 (4 * lam ^ (ε / 32))) ∧
        (∀ z ∈ Metric.ball (0 : ℂ) (4 * lam ^ (ε / 32)), ‖H z‖ ≤ 1) ∧
        (∀ x : ℝ, |x| < 4 * lam ^ (ε / 32) → (H x).im = 0) ∧
      ∃ σ : ℝ → ℝ, ContDiff ℝ 2 σ ∧
        StrictMonoOn σ (Icc (-3 * lam ^ (ε / 32)) (3 * lam ^ (ε / 32))) ∧
        (∀ x ∈ Icc (-3 * lam ^ (ε / 32)) (3 * lam ^ (ε / 32)), σ x ∈ Icc 0 ℓ) ∧
        (∀ x ∈ Icc (-3 * lam ^ (ε / 32)) (3 * lam ^ (ε / 32)),
          frame lam φ sg X₀ Y₀ (γ (σ x)) = (x, (H x).re)) ∧
      ∃ J : Finset (ℤ × ℤ), J.Nonempty ∧ (∀ p ∈ J, p ∈ freqs lam ∧ a p ≠ 0) ∧
        (∀ p ∈ J, 1 - 2 * (lam ^ (ε / 32)) ^ (-(1 / 2) : ℝ) ≤ omX lam φ p) ∧
        ∀ z : ℂ, ‖z‖ ≤ 2 →
          ‖packet lam φ sg J
              (fun p => a p * cexp (I * ((omX lam φ p * X₀ + omY lam φ sg p * Y₀ : ℝ) : ℂ)) /
                (∑ q ∈ J, ‖a q‖ : ℝ)) z (H z)‖ ≤
            Real.exp (-((lam ^ (ε / 32)) ^ (1 / 3 : ℝ)))

/-- **Claim II**. For a packet of at most `k`
distinct directions of a rotated `λ^{-1}ℤ² ∩ S¹` with `ω_X ≥ 1/2`, coefficient
`ℓ¹` norm one, and `H` holomorphic on `|z| < 3`, `|H| ≤ 1`, real on the real axis,
`H'' ≥ λ^{-3}` on `[-1,1]`: `sup_{|z| ≤ 2} |U(z, H z)| ≥ λ^{-C(k)}` for large `λ`. -/
def ClaimII : Prop :=
  ∀ k : ℕ, ∃ C : ℝ, ∃ lam₀ : ℝ, ∀ lam : ℝ, lam₀ ≤ lam →
    ∀ (φ sg : ℝ), (sg = 1 ∨ sg = -1) →
    ∀ J : Finset (ℤ × ℤ), J.card ≤ k → (∀ p ∈ J, p ∈ freqs lam) →
    (∀ p ∈ J, 1 / 2 ≤ omX lam φ p) →
    ∀ c : ℤ × ℤ → ℂ, ∑ p ∈ J, ‖c p‖ = 1 →
    ∀ H : ℂ → ℂ, DifferentiableOn ℂ H (Metric.ball 0 3) →
      (∀ z ∈ Metric.ball (0 : ℂ) 3, ‖H z‖ ≤ 1) →
      (∀ x : ℝ, |x| < 3 → (H x).im = 0) →
      (∀ x ∈ Icc (-1 : ℝ) 1, lam ^ (-3 : ℝ) ≤ (deriv (deriv H) x).re) →
      ∃ z : ℂ, ‖z‖ ≤ 2 ∧ lam ^ (-C) ≤ ‖packet lam φ sg J c z (H z)‖

/-! ## The assembly -/

theorem assembly : CGBound → ClaimI → ClaimII → Conjecture1 := by
  intro hCG hI hII ε hε
  set ε' := min ε (1 / 20) with hε'
  have hε'0 : 0 < ε' := lt_min hε (by norm_num)
  have hε'1 : ε' < 1 / 10 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hε'ε : ε' ≤ ε := min_le_left _ _
  obtain ⟨lam₀, hlam₀⟩ := hI ε' hε'0 hε'1
  obtain ⟨B, lam₁, hcap⟩ := cap_card hCG ε' hε'0
  obtain ⟨C, lam₂, hC⟩ := hII B
  obtain ⟨lam₃, hdec⟩ := decay ε' C hε'0
  -- thresholds: T ≥ 16 (so 1 - 2T^{-1/2} ≥ 1/2), λ ≥ 4π² (curvature ≥ λ^{-3})
  obtain ⟨lam₄, -, hlam₄⟩ := rpow_large (ε' / 32) 16 (by positivity)
  set Λ := max (max (max lam₀ lam₁) (max lam₂ lam₃)) (max lam₄ (4 * π ^ 2)) with hΛ
  have hΛ0 : lam₀ ≤ Λ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
  have hΛ1 : lam₁ ≤ Λ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)
  have hΛ2 : lam₂ ≤ Λ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)
  have hΛ3 : lam₃ ≤ Λ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)
  have hΛ4 : lam₄ ≤ Λ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hΛ5 : 4 * π ^ 2 ≤ Λ := le_trans (le_max_right _ _) (le_max_right _ _)
  have hΛpos : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ5
  refine ⟨Λ / 4 + 1, ?_⟩
  intro lam hlam a ha hne γ ℓ κ hreg hnod
  have hlam1 : 1 ≤ lam := one_le_lam hlam hne
  obtain ⟨hw0, hwle⟩ := width_bounds hreg
  obtain ⟨hC2, hℓ0, hℓ1, hunit, hcurv, hκℓ⟩ := hreg
  have hκ : 0 < κ := by
    have := hcurv 0 ⟨le_refl 0, hℓ0.le⟩; linarith
  rcases lt_or_ge lam Λ with hsmall | hbig
  · -- small λ: width < 1/4 ≤ (Λ/4 + 1) λ^{-1+ε}
    have hw : width γ ℓ < 1 / 4 := by
      have h1 : κ * ℓ * ℓ < κ * ℓ * 1 := mul_lt_mul_of_pos_left hℓ1 (mul_pos hκ hℓ0)
      have : κ * ℓ ^ 2 / 2 < 1 / 4 := by nlinarith
      linarith
    have hp : 1 / Λ ≤ lam ^ (-1 + ε) := by
      have h1 : lam ^ (-1 + ε) = lam ^ ε / lam := by
        rw [Real.rpow_add hlam, Real.rpow_neg_one]; ring
      rw [h1]
      have h2 : 1 ≤ lam ^ ε := Real.one_le_rpow hlam1 hε.le
      rw [div_le_div_iff₀ hΛpos hlam]
      nlinarith
    have : 1 / 4 ≤ (Λ / 4 + 1) * lam ^ (-1 + ε) := by
      have h3 : (Λ / 4) * (1 / Λ) = 1 / 4 := by field_simp
      have h4 : 0 ≤ lam ^ (-1 + ε) := Real.rpow_nonneg hlam.le _
      nlinarith
    linarith
  · -- large λ: W < λ^{ε'} by Claims I, II and C-G
    have hW : 2 * π * lam * κ * ℓ ^ 2 < lam ^ ε' := by
      by_contra hcon
      push Not at hcon
      set T := lam ^ (ε' / 32) with hT
      have hT16 : 16 ≤ T := hlam₄ lam (le_trans hΛ4 hbig)
      have hreg' : IsRegularArc γ ℓ κ := ⟨hC2, hℓ0, hℓ1, hunit, hcurv, hκℓ⟩
      obtain ⟨φ, sg, X₀, Y₀, hsg, H, hHd, hHb, hHr, σ, hσ, hmono, hσI, hgraph, J, hJne, hJ,
        hJcap, hU⟩ := hlam₀ lam (le_trans hΛ0 hbig) a ha hne γ ℓ κ hreg' hnod hcon
      -- the curvature of the graph
      have hcurvH := graph_curv hreg' hlam hsg (by linarith : (1:ℝ) ≤ T) hHd hσ hmono hσI hgraph
      -- κ/(2πλ) ≥ λ^{-3}
      have hkl : lam ^ (-3 : ℝ) ≤ κ / (2 * π * lam) :=
        kappa_bound (le_trans hΛ5 hbig) hlam1 hℓ0 hℓ1 hκ hε'0.le hcon
      -- the card bound
      have hcard : J.card ≤ B :=
        hcap lam (le_trans hΛ1 hbig) φ J (fun p hp => (hJ p hp).1) (fun p hp => hJcap p hp)
      -- ω_X ≥ 1/2
      have hhalf : ∀ p ∈ J, 1 / 2 ≤ omX lam φ p := by
        intro p hp
        have h1 := hJcap p hp
        have h2 : T ^ (-(1 / 2) : ℝ) ≤ 1 / 4 := Tpow_le hT16
        linarith
      -- normalized coefficients
      set N : ℝ := ∑ q ∈ J, ‖a q‖ with hN
      have hNpos : 0 < N := by
        obtain ⟨p, hp⟩ := hJne
        exact lt_of_lt_of_le (norm_pos_iff.mpr (hJ p hp).2)
          (Finset.single_le_sum (f := fun q => ‖a q‖) (fun q _ => norm_nonneg _) hp)
      set c : ℤ × ℤ → ℂ := fun p =>
        a p * cexp (I * ((omX lam φ p * X₀ + omY lam φ sg p * Y₀ : ℝ) : ℂ)) / (N : ℂ) with hc
      have hc1 : ∑ p ∈ J, ‖c p‖ = 1 := by
        have : ∀ p, ‖c p‖ = ‖a p‖ / N := by
          intro p
          rw [hc, norm_div, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos hNpos]
        simp only [this, ← Finset.sum_div]
        exact div_self hNpos.ne'
      -- restrict H to |z| < 3
      have hball : Metric.ball (0 : ℂ) 3 ⊆ Metric.ball 0 (4 * T) :=
        Metric.ball_subset_ball (by linarith)
      have hUle : ∀ z : ℂ, ‖z‖ ≤ 2 → ‖packet lam φ sg J c z (H z)‖ ≤
          Real.exp (-(T ^ (1 / 3 : ℝ))) := hU
      have hdecay := hdec lam (le_trans hΛ3 hbig)
      rcases hcurvH with hpos | hneg
      · obtain ⟨z, hz, hzb⟩ := hC lam (le_trans hΛ2 hbig) φ sg hsg J hcard
          (fun p hp => (hJ p hp).1) hhalf c hc1 H (hHd.mono hball)
          (fun z hz => hHb z (hball hz))
          (fun x hx => hHr x (by linarith)) (fun x hx => le_trans hkl (hpos x hx))
        have := hUle z hz
        linarith
      · -- reflect: (sg, H) ↦ (-sg, -H)
        have hsg' : -sg = 1 ∨ -sg = -1 := by rcases hsg with h | h <;> [right; left] <;> linarith
        have hdd : ∀ x : ℝ, x ∈ Icc (-1 : ℝ) 1 →
            deriv (deriv (fun z => -H z)) x = -deriv (deriv H) x := by
          intro x hx
          have e1 : deriv (fun z => -H z) = fun z => -deriv H z := by
            funext z; exact deriv.fun_neg
          rw [e1]
          exact deriv.fun_neg
        obtain ⟨z, hz, hzb⟩ := hC lam (le_trans hΛ2 hbig) φ (-sg) hsg' J hcard
          (fun p hp => (hJ p hp).1) hhalf c hc1 (fun z => -H z) (hHd.mono hball).neg
          (fun z hz => by rw [norm_neg]; exact hHb z (hball hz))
          (fun x hx => by simp [hHr x (by linarith)])
          (fun x hx => by rw [hdd x hx, Complex.neg_re]; exact le_trans hkl (hneg x hx))
        have hpk : packet lam φ (-sg) J c z (-H z) = packet lam φ sg J c z (H z) := by
          unfold packet omY
          refine Finset.sum_congr rfl fun p _ => ?_
          congr 3
          push_cast; ring
        rw [hpk] at hzb
        have := hUle z hz
        linarith
    -- width ≤ κℓ²/2 = W/(4πλ) < λ^{ε'-1}/(4π) ≤ λ^{-1+ε}
    have h1 : width γ ℓ < lam ^ ε' / (4 * π * lam) := by
      have : κ * ℓ ^ 2 / 2 = (2 * π * lam * κ * ℓ ^ 2) / (4 * π * lam) := by
        field_simp; ring
      rw [this] at hwle
      exact lt_of_le_of_lt hwle (div_lt_div_of_pos_right hW (by positivity))
    have h2 : lam ^ ε' / (4 * π * lam) ≤ lam ^ (-1 + ε) := by
      have e : lam ^ (-1 + ε) = lam ^ ε / lam := by
        rw [Real.rpow_add hlam, Real.rpow_neg_one]; ring
      rw [e, div_le_div_iff₀ (by positivity) hlam]
      have h3 : lam ^ ε' ≤ lam ^ ε := Real.rpow_le_rpow_of_exponent_le hlam1 hε'ε
      have h4 : 0 ≤ lam ^ ε' := Real.rpow_nonneg hlam.le _
      have hpi : 1 ≤ 4 * π := by linarith [Real.pi_gt_three]
      calc lam ^ ε' * lam ≤ lam ^ ε * lam := mul_le_mul_of_nonneg_right h3 hlam.le
        _ ≤ lam ^ ε * (4 * π * lam) :=
            mul_le_mul_of_nonneg_left (by nlinarith) (Real.rpow_nonneg hlam.le _)
    have h5 : 0 ≤ lam ^ (-1 + ε) := Real.rpow_nonneg hlam.le _
    have h6 : lam ^ (-1 + ε) ≤ (Λ / 4 + 1) * lam ^ (-1 + ε) :=
      le_mul_of_one_le_left h5 (by linarith)
    linarith

end P256.Assembly
