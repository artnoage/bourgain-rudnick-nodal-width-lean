-- Pruned for the nodal width proof. See PRUNING.md for provenance and the source ranges.
module

public import Mathlib.Order.Filter.FilterProduct
public import OAI.NumberTheory.Transcendence.Arith.Place.Defs
public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Defs
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Boundary
open OAI.NumberTheory.Transcendence.Arith
open Filter

/-- Charge for a chart at a finite place on ℚ: log p once if some chosen coordinate
is not a unit. No charge at ∞. -/
def charge {I : Type} (v : Place ℚ) (y : I → ℚ) : ℝ := by
  classical
  exact match v with
  | .inf _ => 0
  | .fin v => if ∀ i, v.abv (y i) = 1 then 0 else Real.log (v.resPrime.val : ℝ)

/-!
Consider a purely transcendental field E with representatives of its elements
in a rational ultraproduct; think of these as evaluations at a sequence of
generic points. Assume bounded height relative to some scale H tending to infinity.
Given a basis of the Kähler module, finitely many systems of rational coordinates
y with nonvanishing dlog Jacobian j relative to that basis.
Choose any system ("chart") at each rational place separately.
Bound the sum of log sizes of the evaluated j in the chosen charts,
minus the truncated charges, by o(H) in the ultralimit.
Choice of basis harmless by product formula.
-/


end OAI.NumberTheory.Vojta.Geometry.Boundary
