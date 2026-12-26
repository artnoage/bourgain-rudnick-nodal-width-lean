-- Pruned for the nodal width proof. See PRUNING.md for provenance and the source ranges.
module

public import OAI.NumberTheory.ABC.Split.Rect
public import OAI.NumberTheory.ABC.Certificate
public import OAI.NumberTheory.Transcendence.Shared.PolyAction.Defs
import OAI.NumberTheory.Transcendence.Shared.PolyAction.Coords

/-!
# The coefficient pairing identity

See Section 4.4. Pair an ordinary polynomial, via its coefficients, with
probe rows; the result consists of coefficients after translation and
multiplication. We include simultaneous families for convenience.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ABC.Split

open MvPolynomial OAI.NumberTheory.ABC.Witt OAI.NumberTheory.Transcendence.PolyAction

section

variable {σ τ A : Type*} [Finite σ] [Fintype τ] [CommSemiring A]

/-- The combinatorial identity in the coefficient pairing. -/
theorem pairing_coeff {L : τ → ℕ} (z : σ → A) (R B : τ → MvPolynomial σ A)
    (hB : ∀ t, (B t).totalDegree ≤ L t)
    (J : σ →₀ ℕ)
    (S : (Σ t, Mon σ (L t)) → A)
    (hS : ∀ t I, S ⟨t, I⟩ = (R t * translate z (monomial I.val 1)).coeff J) :
    ∑ r : Σ t, Mon σ (L t), (B r.1).coeff r.2.val * S r =
      (∑ t, R t * translate z (B t)).coeff J := by
  rw [Fintype.sum_sigma, coeff_sum_apply]
  refine Finset.sum_congr rfl fun t _ => ?_
  conv_rhs => rw [← fromCoeffs_coeffVec (hB t), fromCoeffs_apply, map_sum,
    Finset.mul_sum, coeff_sum_apply]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [hS, ← coeff_C_mul_apply, mul_left_comm, ← translate_C z, ← map_mul,
    C_mul_monomial, mul_one]
  rfl

end

variable {σ K : Type*} [Field K] {p s : ℕ} [Fact p.Prime]
variable {J : ℕ} {d : ℝ}

variable {ι Alt τ : Type*} [Finite σ] [DecidableEq σ] [Fintype τ]

end OAI.NumberTheory.ABC.Split
