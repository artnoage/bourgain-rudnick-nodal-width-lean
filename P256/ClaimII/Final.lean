module

public import P256.ClaimII.Certificate
public import P256.ClaimII.Differential
public import P256.ClaimII.PlanePacket

@[expose] public section

/-!
# Claim II for packets in a semicircle

The exact obstruction is first proved over any field of characteristic zero.
After passage to the fraction field this also covers the integral domains used
in the specialization argument. The uniform estimate then follows from the
analytic reduction and transfer.
-/

noncomputable section

namespace P256.ClaimII

namespace Algebraic

/-- A nonzero target would give a common factor through (1,1) of the shifted
packets. Opposite arcs force that factor onto a line, contradicting curvature. -/
theorem exact_field {q : ℕ} {p : Param q → ℤ} (hp : Admissible p)
    {K : Type} [Field K] [CharZero K] (v : Var q → K)
    (he : ∀ i, equation (fun j ↦ (p j : K)) v i = 0) :
    target (fun j ↦ (p j : K)) v = 0 := by
  by_contra hn
  unfold target at hn
  obtain ⟨hd, hk⟩ := mul_ne_zero_iff.mp hn
  obtain ⟨m, hm⟩ := exists_cover p
  let A : Shifted K := {
    M := atomPoly p v m
    dx := euler (v (.inl 0)) (v (.inl 1))
    dy := euler (v (.inl 2)) (v (.inl 3))
    x := (v (.inl 0) + v (.inl 1)) * m
    y := (v (.inl 2) + v (.inl 3)) * m
    hx := x_atomPoly hm v
    hy := y_atomPoly hm v }
  have hv : pairing v = 1 := sub_eq_zero.mp (he .pair)
  have ha := eval_atomPoly p v m
  obtain ⟨r, hr, hf, hg⟩ := A.factor ha (he .start) (fun j ↦ he (.test j)) hk
  have hl := packet_line hp hm hv (A.positive_ne_zero ha hk) hf hg
  exact hk (line_curvature (v (.inl 0)) (v (.inl 1)) (v (.inl 2)) (v (.inl 3)) hd
    (A.M true) A.x A.y (A.hx true) (A.hy true) hl hf hr _ (ha true))

/-- The specialization argument can produce a domain that is not a field. -/
theorem exact_obstruction : ExactObstruction := by
  intro q p hp R _ _ _ v he
  let f := algebraMap R (FractionRing R)
  have hf : f ∘ (fun j ↦ (p j : R)) = fun j ↦ (p j : FractionRing R) := by
    funext j
    exact map_intCast f _
  apply IsFractionRing.injective R (FractionRing R)
  rw [map_target, hf, map_zero]
  apply exact_field hp
  intro i
  rw [← hf, ← map_equation, he, map_zero]

end Algebraic

/-- The packet lower bound of Claim II, uniform over the allowed lattice sets,
coefficients, frames and holomorphic graphs. -/
theorem claimII : Assembly.ClaimII := claimII_of_exact Algebraic.exact_obstruction

end P256.ClaimII
