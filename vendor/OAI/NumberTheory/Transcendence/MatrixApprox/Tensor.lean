-- Pruned for the nodal width proof. See PRUNING.md for provenance and the source ranges.
module

public import OAI.NumberTheory.Transcendence.MatrixApprox.PiKronecker
public import OAI.NumberTheory.Transcendence.MatrixApprox.Factor
public import OAI.NumberTheory.Transcendence.MatrixApprox.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.RingTheory.Flat.Basic

public import Mathlib.Analysis.Normed.Group.Ultra

/-!
# Tensor products of approximations

* Exact rank multiplicativity.
* First-order estimates via telescoping. For both binary and finite tensor
  products, relative rank costs (normed by width) add. In the presence of
  small unrestricted-rank errors, require size bounds on one side only.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.MatrixApprox

open Matrix
open Real (exp log)
open scoped Kronecker

variable {K : Type*}

section binary

variable {m n p q : Type*}
  {A A' : Matrix m n K} {B B' : Matrix p q K}
  {r s a b e f : ℝ}

variable [Fintype m] [Fintype n] [Fintype p] [Fintype q]

namespace LowRank

variable [Field K]

end LowRank

namespace Near

variable [NormedField K]

end Near
end binary

section pi

variable {ι : Type*} [Fintype ι] {m n : ι → Type*}
variable {A B : ∀ i, Matrix (m i) (n i) K} {r a : ι → ℝ}

section rank

variable [Field K] [DecidableEq ι] [∀ i, Fintype (m i)] [∀ i, Fintype (n i)]

theorem rank_piKronecker (A : ∀ i, Matrix (m i) (n i) K) :
    (piKronecker A).rank = ∏ i, (A i).rank := by
  calc
    _ = Fintype.card (∀ i, Fin (A i).rank) := ?_
    _ = _ := by simp only [Fintype.card_pi, Fintype.card_fin]
  apply le_antisymm
  · choose X Y e using (fun i => factor_rank (A i))
    exact (rank_le_iff_factor _).mpr
      ⟨_, _, (piKronecker_mul X Y).symm.trans (congrArg _ (funext e))⟩
  · choose L R e using (fun i => op_to_rank (A i))
    refine (le_rank_iff_op _).mpr ⟨piKronecker L, piKronecker R, ?_⟩
    rw [← piKronecker_mul, ← piKronecker_mul, ← piKronecker_one]
    exact congrArg _ (funext e)

theorem LowRank.piKronecker (h : ∀ i, LowRank (r i) (A i)) :
    LowRank (∏ i, r i) (piKronecker A) := by
  rw [LowRank, rank_piKronecker, Nat.cast_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => h i)

open Finset

end rank

open Finset

section small

variable [NormedField K]

variable {c : ℝ}

variable [DecidableEq ι] [∀ i, Fintype (m i)] [∀ i, Fintype (n i)]

end small

namespace Coord

variable [DecidableEq ι] {p q : ι → Type*}
variable [∀ i, Fintype (m i)] [∀ i, Fintype (n i)]
variable [∀ i, Fintype (p i)] [∀ i, Fintype (q i)]

section

variable [CommSemiring K]

end

end Coord

end pi

/-! ## Supplement: lossless ultrametric estimates -/

variable [NormedField K] [IsUltrametricDist K]
  {m n p ι : Type*} {A B : Matrix m n K} {a b : ℝ}

namespace MatSmall

end MatSmall

namespace Near

variable [Fintype n] {r s : ℝ} {C : Matrix m n K}

end Near

end OAI.NumberTheory.Transcendence.MatrixApprox
