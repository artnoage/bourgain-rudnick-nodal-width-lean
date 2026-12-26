-- Pruned for the nodal width proof. See PRUNING.md for provenance and the source ranges.
module

public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import OAI.NumberTheory.Transcendence.Shared.PolyAction.Defs
public import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Hasse
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Fintype.Option
public import OAI.NumberTheory.ABC.Rational.ProbesDigits
import Mathlib.Tactic.LinearCombination
import OAI.NumberTheory.Transcendence.Shared.PolyAction.Defs
import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Hasse
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fintype.Sigma
import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Norm
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import OAI.NumberTheory.Transcendence.Shared.PolyAction.Coords

/-!
# Probe dimensions

Monomials of bounded total degree on the axes index the rows in
one block, and similarly the columns. This gives a polynomial growth
bound in T, and (using a ratio of binomial coefficients) an aspect
bound independent of T. Blocks have a uniform bound on degree / T
over all the codes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ABC.Rational.Probes

open OAI.NumberTheory.Transcendence.PolyAction
open Fintype (card)

private lemma ascFactorial_bound {a b k : ℕ} (hk : 0 < k)
    (h : a ≤ k * b) (n : ℕ) :
    a.ascFactorial n ≤ k ^ n * b.ascFactorial n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.ascFactorial_succ, pow_succ', Nat.ascFactorial_succ, mul_mul_mul_comm k]
    refine Nat.mul_le_mul ?_ ih
    rw [mul_add]
    exact Nat.add_le_add h (Nat.le_mul_of_pos_left _ hk)

/-- Compare dimensions by a ratio of (degree + 1), via termwise
comparison in the binomial coefficient formulas. -/
lemma compare_card (σ : Type*) [Fintype σ] {a b k : ℕ}
    (hk : 0 < k) (h : a + 1 ≤ k * (b + 1)) :
    card (Mon σ a) ≤ k ^ card σ * card (Mon σ b) := by
  refine Nat.le_of_mul_le_mul_left ?_ (card σ).factorial_pos
  rw [Mon.card, Mon.card,
    ← Nat.ascFactorial_eq_factorial_mul_choose, mul_left_comm,
    ← Nat.ascFactorial_eq_factorial_mul_choose]
  exact ascFactorial_bound hk h _

end OAI.NumberTheory.ABC.Rational.Probes
