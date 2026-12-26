-- Pruned for the nodal width proof. See PRUNING.md for provenance and the source ranges.
module

public import OAI.NumberTheory.Transcendence.Fields.Core
public import Mathlib.RingTheory.Kaehler.Basic

import Mathlib.LinearAlgebra.Dual.Lemmas
import OAI.NumberTheory.Transcendence.Shared.FieldDerivation

/-! # Differentials realize the algebraic matroid in characteristic zero

Small API for algebraic independence, algebraicity, closure, change of base
and transcendence degrees via differentials.
-/

@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.Transcendence.Fields

open IntermediateField Set KaehlerDifferential Module

variable {F : Type*} {E : Type u} [Field F] [Field E] {ι : Type*}

section Dual

variable {V W : Type*} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {x : ι → V}

theorem exists_linearMap (h : LinearIndependent F x) (y : ι → W) :
    ∃ f : V →ₗ[F] W, ∀ i, f (x i) = y i := by
  obtain ⟨f, hf⟩ := ((Basis.span h).constr F y).exists_extend
  refine ⟨f, fun i => ?_⟩
  have e := (DFunLike.congr_fun hf (Basis.span h i)).trans ((Basis.span h).constr_basis F y i)
  rw [Basis.span_apply] at e
  exact e

theorem li_iff_dual :
    LinearIndependent F x ↔ ∀ y : ι → F, ∃ f : V →ₗ[F] F, ∀ i, f (x i) = y i := by
  classical
  refine ⟨exists_linearMap, fun h => ?_⟩
  choose f hf using fun i => h (fun j => if i = j then 1 else 0)
  exact .of_pairwise_dual_eq_zero_one x f (fun i j hij => (hf i j).trans (ite_eq_right hij))
    (fun i => (hf i i).trans (ite_eq_left rfl))

end Dual

variable [Algebra F E]
  {s t : Set E} {x : E} {a : ι → E} {K L M : IntermediateField F E}

section

variable (F s t a)

end

variable [CharZero E]

open FieldDerivation in
theorem ai_iff_li_differential :
    AlgebraicIndependent F a ↔ LinearIndependent E (D F E ∘ a) := by
  rw [algebraicIndependent_iff_deriv, li_iff_dual]
  refine forall_congr' fun y => ⟨fun ⟨d, h⟩ => ?_, fun ⟨f, h⟩ => ?_⟩
  · exact ⟨d.liftKaehlerDifferential,
      fun i => (d.liftKaehlerDifferential_comp_D (a i)).trans (h i)⟩
  exact ⟨f.compDer (D F E), h⟩

section

variable (F s K L)

end

/-! ## Change of base -/

section
omit [CharZero E]

variable (K)

end

/-! ## Derivations -/

variable {V : Type*} [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V]

theorem exists_derivation (ha : AlgebraicIndependent F a) (y : ι → V) :
    ∃ d : Derivation F E V, ∀ i, d (a i) = y i := by
  obtain ⟨g, hg⟩ := exists_linearMap (ai_iff_li_differential.mp ha) y
  exact ⟨g.compDer (D F E), hg⟩

end OAI.NumberTheory.Transcendence.Fields
