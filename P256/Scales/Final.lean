module

public import P256.Scales.Errors
public import P256.Scales.Window
public import P256.ClaimI.DivisorBound

@[expose] public section

/-!
# Uniform scale estimates for the direct Gaussian proof of Claim I

One threshold in `lam` works for every admissible arc and every positive
number of active frequencies. The geometry uses the full arc. The divisor
bound controls both the cost of moment inversion and the error in (J).
-/

noncomputable section

open Real Filter
open P256.Selection

namespace P256.Scales

/-- All estimates use the same scales. The field `hcost` gives (E) and (H),
and `hρ` has the precise coefficient in the product comparison. -/
structure Bounds (m : ℕ) (lam T κ L δ D c σ R u : ℝ) : Prop
    extends Geometry m lam T κ L δ D σ R, Window m T κ δ c σ R, Errors T c u where
  hlam : 1 ≤ lam
  hT : 4 ≤ T
  hm : 1 ≤ m
  hmT : (m : ℝ) ≤ T ^ (1 / 6 : ℝ)
  hgraph : 4 * κ * R ^ 2 = u
  hcost : (2 * π) ^ (1 / 4 : ℝ) * coeffCost m D * exp (-T / 16) ≤ exp (-T / 32) ∧
    √π * coeffCost m D ^ 2 * exp (-T ^ 2 / 4) ≤ 1
  hρ : 4 * √2 * (m : ℝ) * T ^ (1 / 4 : ℝ) *
    (20 * T * (33 * c) + 40 * (4 * u) + 320 * (33 * c)) *
      exp (((m : ℝ) / σ) * (10 * T)) ≤ 1 / 100000

lemma bounds_of_geometry {m : ℕ} {lam T κ L δ D c σ R u : ℝ}
    (g : Geometry m lam T κ L δ D σ R)
    (hlam : 128 ≤ lam) (hT : 512 ≤ T) (hlarge : 30000000000 ≤ √T)
    (hm : 1 ≤ m) (hml : (m : ℝ) ≤ lam) (hmT : (m : ℝ) ≤ T ^ (1 / 6 : ℝ))
    (hbudget : (m : ℝ) * log lam ≤ T / 1024) (hc : c = 1 / T ^ 2) (hu : u = 4 / T ^ 7) :
    Bounds m lam T κ L δ D c σ R u := by
  have ht : 1 ≤ T := by linarith
  have hmt : (m : ℝ) ≤ T :=
    hmT.trans ((Real.rpow_le_rpow_of_exponent_le ht (by norm_num : (1 / 6 : ℝ) ≤ 1)).trans
      (Real.rpow_one T).le)
  have he := errors hT hc hu
  have hw := window g hT hm hmt hc he.hc2
  have hd := g.hD
  have hk : 0 ≤ coeffCost m D := by unfold coeffCost; positivity
  have hk' := coeffCost_le_exp (by linarith : 2 ≤ lam) hm hml hd g.hDle hbudget
  refine ⟨g, hw, he, by linarith, by linarith, hm, hmT, ?_, gaussian_cost_bounds hT hk hk',
    product_error hT hlarge hmT hc hw.hmdiv he⟩
  rw [mul_assoc, g.hκR, hu]
  ring

/-- Apply this with `m` the cardinality of the support of the coefficients.
The only lower bound on the width parameter is the hypothesis of Claim I. -/
theorem bounds_eventually {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 10) :
    ∀ᶠ lam : ℝ in atTop, ∀ {γ : ℝ → E2} {ℓ κ₀ : ℝ} {m : ℕ},
      IsRegularArc γ ℓ κ₀ → lam ^ ε ≤ 2 * π * lam * κ₀ * ℓ ^ 2 →
      1 ≤ m → m ≤ (freqs lam).card →
      let T := lam ^ (ε / 32)
      let κ := κ₀ / (2 * π * lam)
      let L := 2 * π * lam * ℓ
      let δ := κ₀ * ℓ / (16 * (m : ℝ) ^ 2)
      let D := lam / δ
      let c := 1 / T ^ 2
      let σ := 1 / (T ^ 4 * √κ)
      let R := √T * σ
      let u := 4 / T ^ 7
      Bounds m lam T κ L δ D c σ R u := by
  obtain ⟨l₀, hl₀⟩ := ClaimI.DivisorBound.freqs_card_le_rpow_eventually
    (η := ε / 192) (by positivity)
  have hlim := tendsto_rpow_atTop (show 0 < ε / 32 by positivity)
  filter_upwards [eventually_ge_atTop l₀, eventually_ge_atTop (128 : ℝ),
    hlim.eventually (eventually_ge_atTop 512),
    hlim.eventually (eventually_ge_atTop (30000000000 ^ 2)),
    moment_budget_eventually hε] with lam hl hlam hT hlarge hb
  intro γ ℓ κ₀ m hγ hW hm hmcard T κ L δ D c σ R u
  have hl' : 0 < lam := by linarith
  have hℓ := hγ.2.1
  have hκ₀ : 0 < κ₀ := by
    have hh := hγ.2.2.2.2.1 0 ⟨le_rfl, hℓ.le⟩
    linarith [hh.1, hh.2]
  have hκ : 0 < κ := by unfold κ; positivity
  have hL : 0 < L := by unfold L; positivity
  have hLl : L ≤ 2 * π * lam := mul_le_of_le_one_right (by positivity) hγ.2.2.1.le
  have hκL : κ * L = κ₀ * ℓ := by unfold κ L; field_simp
  have hturn : 2 * κ * L < 1 := by rw [mul_assoc, hκL, ← mul_assoc]; exact hγ.2.2.2.2.2
  have hw : T ^ 32 ≤ κ * L ^ 2 := by
    rw [sq L, ← mul_assoc, hκL]
    have he : T ^ 32 = lam ^ ε := by
      unfold T
      rw [← Real.rpow_natCast _ 32, ← Real.rpow_mul hl'.le]
      congr 1
      push_cast
      ring
    rw [he]
    convert hW using 1
    unfold L
    ring
  have hmb : (m : ℝ) ≤ lam ^ (ε / 192) :=
    (Nat.cast_le.mpr hmcard).trans (hl₀ lam hl)
  have hml : (m : ℝ) ≤ lam :=
    hmb.trans ((Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ lam)
      (by linarith : ε / 192 ≤ 1)).trans (Real.rpow_one lam).le)
  have hmT : (m : ℝ) ≤ T ^ (1 / 6 : ℝ) := by
    unfold T
    rw [← Real.rpow_mul hl'.le, show ε / 32 * (1 / 6) = ε / 192 by ring]
    exact hmb
  have hd : δ = κ * L / (16 * (m : ℝ) ^ 2) := by rw [hκL]
  have g : Geometry m lam T κ L δ D σ R :=
    geometry hlam hT hm hml hκ hL hLl hw hturn hd rfl rfl rfl
  exact bounds_of_geometry g hlam hT (Real.le_sqrt_of_sq_le hlarge) hm hml hmT
    (hb m hmb) rfl rfl

end P256.Scales
