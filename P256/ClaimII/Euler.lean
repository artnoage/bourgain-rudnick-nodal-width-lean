module

public import P256.ClaimII.Semicircle
public import P256.ClaimII.Equations

@[expose] public section

/-!
# The obstruction from a factor supported on a line

An integral line equation makes the factor an eigenvector of an Euler derivation.
The ideal it generates is invariant under that derivation. The first and second
directional derivatives therefore vanish at (1,1), which kills the curvature.
-/

noncomputable section

open MvPolynomial
open P256.ClaimII.Algebraic

namespace P256.ClaimII

variable {K : Type} [Field K]

abbrev Operator (K : Type) [Field K] := Derivation K (Plane K) (Plane K)

def euler (x y : K) : Operator K :=
  (C x : Plane K) • ((X true : Plane K) • (pderiv true : Operator K)) +
    (C y : Plane K) • ((X false : Plane K) • (pderiv false : Operator K))

lemma euler_apply (x y : K) (f : Plane K) :
    euler x y f = C x * (X true * pderiv true f) + C y * (X false * pderiv false f) :=
  rfl

lemma euler_monomial (x y c : K) (i : Exponent) :
    euler x y (monomial i c) = C (x * i true + y * i false) * monomial i c := by
  rw [euler_apply, X_mul_pderiv_monomial, X_mul_pderiv_monomial,
    nsmul_eq_mul, nsmul_eq_mul, map_add, map_mul, map_mul, map_natCast, map_natCast]
  ring

lemma euler_eigen (r : Plane K) {a b c : K}
    (h : ∀ i ∈ r.support, a * i true + b * i false = c) : euler a b r = C c * r := by
  conv_lhs => rw [r.as_sum]
  conv_rhs => rw [r.as_sum]
  rw [map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi ↦ by rw [euler_monomial, h i hi]

lemma stable_factor {r f : Plane K} {D : Operator K} (h : r ∣ D r) (hf : r ∣ f) :
    r ∣ D f := by
  obtain ⟨g, rfl⟩ := hf
  rw [D.leibniz, smul_eq_mul, smul_eq_mul]
  exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right h _)

lemma euler_combine (a b c d u v : K) (f : Plane K) :
    ((C u : Plane K) • euler a b + (C v : Plane K) • euler c d : Operator K) f =
      euler (u * a + v * c) (u * b + v * d) f := by
  rw [Derivation.add_apply, Derivation.smul_apply, Derivation.smul_apply, smul_eq_mul,
    smul_eq_mul, euler_apply, euler_apply, euler_apply]
  simp only [map_add, map_mul]
  ring

/-- Pull a nonzero normal of the line through an invertible frame. -/
lemma invariant_direction [CharZero K] (a b c d : K) (hd : a * d - b * c ≠ 0)
    {r : Plane K} (h : Chord.Line r.support) :
    ∃ u v : K, (u ≠ 0 ∨ v ≠ 0) ∧
      r ∣ ((C u : Plane K) • euler a b + (C v : Plane K) • euler c d : Operator K) r := by
  obtain ⟨A, B, L, hn, hl⟩ := h
  let u := (A : K) * d - B * c
  let v := (B : K) * a - A * b
  have hx : u * a + v * c = (a * d - b * c) * A := by unfold u v; ring
  have hy : u * b + v * d = (a * d - b * c) * B := by unfold u v; ring
  refine ⟨u, v, ?_, ?_⟩
  · by_contra! hz
    rw [hz.1, hz.2] at hx hy
    have hA := (mul_eq_zero.mp (show (a * d - b * c) * (A : K) = 0 by simpa using hx.symm))
      |>.resolve_left hd
    have hB := (mul_eq_zero.mp (show (a * d - b * c) * (B : K) = 0 by simpa using hy.symm))
      |>.resolve_left hd
    exact hn.elim (fun h ↦ h (by exact_mod_cast hA)) (fun h ↦ h (by exact_mod_cast hB))
  · rw [euler_combine, hx, hy, euler_eigen r (c := (a * d - b * c) * L)]
    · exact dvd_mul_left _ _
    · intro i hi
      have hh : (A : K) * i true + (B : K) * i false = (L : K) := by exact_mod_cast hl i hi
      linear_combination (a * d - b * c) * hh

lemma curvature_of_direction (x y xx xy yy u v : K) (hne : u ≠ 0 ∨ v ≠ 0)
    (h1 : u * x + v * y = 0)
    (h2 : u * (u * xx + v * xy) + v * (u * xy + v * yy) = 0) :
    xx * y ^ 2 - 2 * xy * x * y + yy * x ^ 2 = 0 := by
  rcases hne with hu | hv
  · apply mul_left_cancel₀ (pow_ne_zero 2 hu)
    linear_combination y ^ 2 * h2 + (yy * (u * x - v * y) - 2 * xy * u * y) * h1
  · apply mul_left_cancel₀ (pow_ne_zero 2 hv)
    linear_combination x ^ 2 * h2 + (xx * (v * y - u * x) - 2 * xy * v * x) * h1

/-- The factor remains a divisor after removing the monomial shift from the
directional derivative. -/
lemma shift_stable (D : Operator K) {r : Plane K} (hr : r ∣ D r)
    (u v t : K) (F : ℕ → ℕ → Plane K)
    (hd : ∀ i j, D (F i j) = C u * F (i + 1) j + C v * F i (j + 1) + C t * F i j)
    (hf : r ∣ F 0 0) :
    r ∣ C u * F 1 0 + C v * F 0 1 ∧
    r ∣ C u * (C u * F 2 0 + C v * F 1 1) + C v * (C u * F 1 1 + C v * F 0 2) := by
  have h₁ := stable_factor hr hf
  rw [hd] at h₁
  have hj : r ∣ C u * F 1 0 + C v * F 0 1 :=
    (dvd_add_left (dvd_mul_of_dvd_right hf (C t))).mp h₁
  refine ⟨hj, ?_⟩
  have h₂ := stable_factor hr hj
  have hzero (c : K) : D (C c) = 0 := D.map_algebraMap c
  rw [map_add, D.leibniz, D.leibniz, hzero, hzero, hd, hd] at h₂
  simp only [smul_eq_mul, mul_zero, add_zero, Nat.reduceAdd] at h₂
  apply (dvd_add_left (dvd_mul_of_dvd_right hj (C t))).mp
  convert h₂ using 1
  ring

/-- A line divisor through (1,1) forces zero curvature, in any nonsingular frame. -/
theorem line_curvature [CharZero K] (a b c d : K) (hdet : a * d - b * c ≠ 0)
    (F : ℕ → ℕ → Plane K) (x y : K)
    (hx : ∀ i j, euler a b (F i j) = F (i + 1) j + C x * F i j)
    (hy : ∀ i j, euler c d (F i j) = F i (j + 1) + C y * F i j)
    {r : Plane K} (hr : Chord.Line r.support) (hf : r ∣ F 0 0)
    (he : eval (fun _ ↦ 1) r = 0) (m : Bool → ℕ → ℕ → K)
    (hm : ∀ i j, eval (fun _ ↦ 1) (F i j) = m true i j) : curvature m = 0 := by
  obtain ⟨u, v, hn, hD⟩ := invariant_direction a b c d hdet hr
  let D : Operator K := (C u : Plane K) • euler a b + (C v : Plane K) • euler c d
  have hd : ∀ i j, D (F i j) =
      C u * F (i + 1) j + C v * F i (j + 1) + C (u * x + v * y) * F i j := by
    intro i j
    unfold D
    rw [Derivation.add_apply, Derivation.smul_apply, Derivation.smul_apply,
      smul_eq_mul, smul_eq_mul, hx, hy, map_add, map_mul, map_mul]
    ring
  obtain ⟨h₁, h₂⟩ := shift_stable D hD u v _ F hd hf
  have hz : ∀ g, r ∣ g → eval (fun _ ↦ 1) g = 0 := by
    rintro g ⟨p, rfl⟩
    rw [map_mul, he, zero_mul]
  apply curvature_of_direction _ _ _ _ _ u v hn
  · simpa only [map_add, map_mul, eval_C, hm] using hz _ h₁
  · simpa only [map_add, map_mul, eval_C, hm] using hz _ h₂

end P256.ClaimII
