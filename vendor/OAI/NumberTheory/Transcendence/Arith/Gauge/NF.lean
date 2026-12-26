-- Pruned for the nodal width proof. See PRUNING.md for provenance and the source ranges.
module

public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import OAI.NumberTheory.Transcendence.Arith.Gauge.Defs
public import OAI.NumberTheory.Transcendence.Arith.Place.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Gauges over number fields

* `Place K` as a Gauge system.
* Interface (`MinkowskiLaws`) for adelic minima and counts.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Gauge

open Real
open Module (Basis finrank)
open scoped Classical

universe u v

variable {K : Type u} [Field K] [NumberField K]

instance : System (Place K) K where
  abv := Place.abv
  IsArch := Place.IsInf
  nonarch := Place.isNonarchimedean
  mean f := ∑ᶠ v, v.weight * f v
  light := Function.HasFiniteSupport

@[simp] theorem abv_place (w : Place K) : abv w = w.abv := rfl

@[simp] theorem isArch_place (w : Place K) : IsArch w ↔ w.IsInf := Iff.rfl

theorem mean_place (f : Place K → ℝ) :
    mean f = ∑ᶠ w, w.weight * f w := rfl

variable {V : Type v}

variable [AddCommGroup V] [Module K V]

variable (K)

variable {K}

end OAI.NumberTheory.Transcendence.Arith.Gauge
