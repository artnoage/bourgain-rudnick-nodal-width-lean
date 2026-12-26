module

public import Mathlib

@[expose] public section

/-!
# P256: Definitions for the short-arc and nodal width estimates

Conventions.
* The plane is `EuclideanSpace ℝ (Fin 2)`, so `‖·‖` is the Euclidean norm
  (`ℝ × ℝ` would carry the sup norm).
* The torus `ℝ²/ℤ²` is modelled through `ℤ²`-periodic functions on `ℝ²`
  and lifts of arcs to `ℝ²` (an arc of length `< 1` lifts, and width is a
  statement about a lift).
* `lam` stands for `λ` (a reserved word in Lean).
-/

noncomputable section

open Real Set Complex

namespace P256

/-- The Euclidean plane `ℝ²`. -/
abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The finite set `ℰ_λ = ℤ² ∩ {|ξ| = λ}`, written as a filter of the box
`[-⌈λ⌉, ⌈λ⌉]²` (which contains every such point; see `P256.mem_freqs`). -/
def freqs (lam : ℝ) : Finset (ℤ × ℤ) :=
  haveI := Classical.decPred (fun ξ : ℤ × ℤ => ((ξ.1 : ℝ) ^ 2 + (ξ.2 : ℝ) ^ 2 = lam ^ 2))
  ((Finset.Icc (-⌈lam⌉) ⌈lam⌉) ×ˢ (Finset.Icc (-⌈lam⌉) ⌈lam⌉)).filter
    (fun ξ => (ξ.1 : ℝ) ^ 2 + (ξ.2 : ℝ) ^ 2 = lam ^ 2)

/-- Coefficients of a real trigonometric polynomial with spectrum in `ℰ_λ`:
the reality condition `a_{-ξ} = conj a_ξ` of `eq:eigen`. -/
def IsEigenCoeff (lam : ℝ) (a : ℤ × ℤ → ℂ) : Prop :=
  ∀ ξ ∈ freqs lam, a (-ξ) = (starRingEnd ℂ) (a ξ)

/-- The eigenfunction of `eq:eigen`,
`φ(x) = ∑_{ξ ∈ ℰ_λ} a_ξ e(ξ · x)`, `e(t) = exp(2π i t)`.
Under `IsEigenCoeff` the sum is real; we take its real part to get a
real-valued function. It is `ℤ²`-periodic, i.e. a function on `𝕋² = ℝ²/ℤ²`. -/
def eigenfn (lam : ℝ) (a : ℤ × ℤ → ℂ) (x : E2) : ℝ :=
  (∑ ξ ∈ freqs lam,
      a ξ * Complex.exp (2 * π * Complex.I * (((ξ.1 : ℝ) * x 0 + (ξ.2 : ℝ) * x 1 : ℝ) : ℂ))).re

/-- The nodal set `{φ = 0}` (in the plane; it is `ℤ²`-periodic). -/
def nodalSet (lam : ℝ) (a : ℤ × ℤ → ℂ) : Set E2 := {x | eigenfn lam a x = 0}

/-- A regular arc with parameters `ℓ, κ` (`eq:regular`, after
Bourgain–Rudnick, Definition 1, (1.4)–(1.5)):
a `C²` curve parametrised by arc length on `[0, ℓ]`, `0 < ℓ < 1`, with
`κ < |γ''(s)| < 2κ` for `0 ≤ s ≤ ℓ`, and `2κℓ < 1`.
The `C²` condition is imposed on all of `ℝ` (any `C²` map on `[0, ℓ]` extends);
only the values on `[0, ℓ]` enter every other condition. -/
def IsRegularArc (γ : ℝ → E2) (ℓ κ : ℝ) : Prop :=
  ContDiff ℝ 2 γ ∧ 0 < ℓ ∧ ℓ < 1 ∧
  (∀ s ∈ Icc 0 ℓ, ‖deriv γ s‖ = 1) ∧
  (∀ s ∈ Icc 0 ℓ, κ < ‖deriv (deriv γ) s‖ ∧ ‖deriv (deriv γ) s‖ < 2 * κ) ∧
  2 * κ * ℓ < 1

/-- The widths `d` of the closed strips between two parallel lines
`{⟪x,u⟫ = c}` and `{⟪x,u⟫ = c + d}` (`u` a unit vector) that enclose
`γ([0, ℓ])`. -/
def stripWidths (γ : ℝ → E2) (ℓ : ℝ) : Set ℝ :=
  {d | ∃ u : E2, ‖u‖ = 1 ∧ ∃ c : ℝ, ∀ s ∈ Icc 0 ℓ,
      c ≤ inner ℝ (γ s) u ∧ inner ℝ (γ s) u ≤ c + d}

/-- The width `w(C)`: the smallest distance between two parallel lines that
enclose `C = γ([0, ℓ])`. -/
def width (γ : ℝ → E2) (ℓ : ℝ) : ℝ := sInf (stripWidths γ ℓ)

/-- **Bourgain–Rudnick Conjecture 1.** For every `ε > 0` there is `c_ε` such
that, if `φ ≢ 0` is an eigenfunction of `𝕋²` with eigenvalue `4π²λ²` and `C` is
a regular arc contained in `{φ = 0}`, then `w(C) < c_ε λ^{-1+ε}`. -/
def Conjecture1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, ∀ lam : ℝ, 0 < lam →
    ∀ a : ℤ × ℤ → ℂ, IsEigenCoeff lam a → (∃ x, eigenfn lam a x ≠ 0) →
    ∀ (γ : ℝ → E2) (ℓ κ : ℝ), IsRegularArc γ ℓ κ →
      (∀ s ∈ Icc 0 ℓ, γ s ∈ nodalSet lam a) →
      width γ ℓ < c * lam ^ (-1 + ε)

/-- **Cilleruelo–Granville bound** (`thm:cg`), verbatim in the form of
`ShortArc.conjecture_12_1`: for every `ε > 0` there is `B` such that for every
radius `R > 0`, every `a` and every `0 ≤ L ≤ R^{1-ε}`, the lattice points
`(R cos t, R sin t)` with `t ∈ [a, a + L/R]` form a finite set of at most `B`
elements. -/
def CGBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ B : ℕ, ∀ R : ℝ, 0 < R →
    ∀ a L : ℝ, 0 ≤ L → L ≤ R ^ (1 - ε) →
      let T : Set (ℤ × ℤ) := {p | ∃ t ∈ Set.Icc a (a + L / R),
        (p.1 : ℝ) = R * Real.cos t ∧ (p.2 : ℝ) = R * Real.sin t}
      T.Finite ∧ T.ncard ≤ B

end P256

namespace P256

/-- The Cilleruelo–Granville bound implies the nodal width estimate. -/
theorem cg_implies_conjecture1 : CGBound → Conjecture1 := by
  sorry

/-- The nodal width estimate for regular arcs of nonzero real toral eigenfunctions. -/
theorem conjecture1 : Conjecture1 := by
  sorry

end P256
