module

public import P256.ClaimII.Euler

@[expose] public section

/-!
# Translating the two lattice packets into ordinary polynomials

The same shift (m,m) clears every negative exponent. Its contribution to each
Euler derivative is a scalar, independent of the moment and the sign.
-/

noncomputable section

open MvPolynomial

namespace P256.ClaimII.Algebraic

variable {q : ℕ} {p : Param q → ℤ} {m : ℕ} {K : Type} [Field K]

def Covers (p : Param q → ℤ) (m : ℕ) : Prop := ∀ j, |p j| ≤ (m : ℤ)

lemma exists_cover (p : Param q → ℤ) : ∃ m, Covers p m := by
  refine ⟨∑ j, (p j).natAbs, fun j ↦ ?_⟩
  have h := Finset.single_le_sum (f := fun i ↦ (p i).natAbs)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  rw [← Int.natCast_natAbs]
  exact_mod_cast h

def lifted (p : Param q → ℤ) (m : ℕ) (e : Bool) (j : Fin q) : Exponent :=
  Finsupp.equivFunOnFinite.symm fun b ↦
    ((m : ℤ) + if e then p (j, b) else -p (j, b)).toNat

lemma lifted_int (hm : Covers p m) (e : Bool) (j : Fin q) (b : Bool) :
    (lifted p m e j b : ℤ) = m + if e then p (j, b) else -p (j, b) := by
  have h := abs_le.mp (hm (j, b))
  apply Int.toNat_of_nonneg
  split <;> omega

lemma lifted_cast (hm : Covers p m) (e : Bool) (j : Fin q) (b : Bool) :
    (lifted p m e j b : K) = m + if e then (p (j, b) : K) else -p (j, b) := by
  simpa using congrArg (Int.cast : ℤ → K) (lifted_int hm e j b)

lemma lifted_inj (hp : Admissible p) (hm : Covers p m) (e : Bool) :
    Function.Injective (lifted p m e) := by
  intro i j h
  have hh (b : Bool) : p (i, b) = p (j, b) := by
    have hh := congrArg (fun x : Exponent ↦ (x b : ℤ)) h
    cases e <;> simpa [lifted_int hm] using hh
  exact hp.1 (Prod.ext (hh true) (hh false))

def atomPoly (p : Param q → ℤ) (v : Var q → K) (m : ℕ) (e : Bool) (r s : ℕ) : Plane K :=
  ∑ j : Fin q, monomial (lifted p m e j) (coeff v e j *
    ((if e then Xdir (fun i ↦ (p i : K)) v j else -Xdir (fun i ↦ (p i : K)) v j) ^ r *
      (if e then Ydir (fun i ↦ (p i : K)) v j else -Ydir (fun i ↦ (p i : K)) v j) ^ s))

lemma eval_atomPoly (p : Param q → ℤ) (v : Var q → K) (m : ℕ) (e : Bool) (r s : ℕ) :
    eval (fun _ ↦ 1) (atomPoly p v m e r s) = moments (fun i ↦ (p i : K)) v e r s := by
  simp [atomPoly, moments, map_sum, eval_monomial, Finsupp.prod]

lemma mem_atomPoly {v : Var q → K} {e : Bool} {i : Exponent}
    (hi : i ∈ (atomPoly p v m e 0 0).support) : ∃ j, lifted p m e j = i := by
  by_contra! h
  apply mem_support_iff.mp hi
  rw [atomPoly, coeff_sum]
  exact Finset.sum_eq_zero fun j _ ↦ by rw [coeff_monomial, ite_eq_right (h j)]

lemma negative_ne_zero (hp : Admissible p) (hm : Covers p m) {v : Var q → K}
    (hv : pairing v = 1) : atomPoly p v m false 0 0 ≠ 0 := by
  intro hz
  have hzero (j : Fin q) : v (.inr (j, 1)) = 0 := by
    have h := congrArg (fun f : Plane K ↦ f.coeff (lifted p m false j)) hz
    simpa [atomPoly, coeff_sum, coeff_monomial, (lifted_inj hp hm false).eq_iff,
      coeff] using h
  simp [pairing, hzero] at hv

lemma packet_line (hp : Admissible p) (hm : Covers p m) {v : Var q → K}
    (hv : pairing v = 1) (hf : atomPoly p v m true 0 0 ≠ 0) {r : Plane K}
    (hr : r ∣ atomPoly p v m true 0 0) (hs : r ∣ atomPoly p v m false 0 0) :
    Chord.Line r.support := by
  obtain ⟨l, u, w, _, h⟩ := hp.2
  apply Chord.common_line hf (negative_ne_zero hp hm hv) hr hs
    (a := m) (b := m) (u := u) (v := w) (r := l ^ 2)
  · intro i hi
    obtain ⟨j, rfl⟩ := mem_atomPoly hi
    simpa [lifted_cast hm] using And.intro (h j).2 (h j).1
  · intro i hi
    obtain ⟨j, rfl⟩ := mem_atomPoly hi
    simpa [lifted_cast hm] using And.intro (h j).2 (h j).1

lemma x_atomPoly (hm : Covers p m) (v : Var q → K) (e : Bool) (r s : ℕ) :
    euler (v (.inl 0)) (v (.inl 1)) (atomPoly p v m e r s) =
      atomPoly p v m e (r + 1) s +
        C ((v (.inl 0) + v (.inl 1)) * m) * atomPoly p v m e r s := by
  unfold atomPoly
  rw [map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [euler_monomial, lifted_cast hm, lifted_cast hm, C_mul_monomial, C_mul_monomial,
    ← map_add]
  congr 1
  cases e <;> simp only [Xdir, Bool.false_eq_true, ite_false, ite_true, pow_succ] <;> ring

lemma y_atomPoly (hm : Covers p m) (v : Var q → K) (e : Bool) (r s : ℕ) :
    euler (v (.inl 2)) (v (.inl 3)) (atomPoly p v m e r s) =
      atomPoly p v m e r (s + 1) +
        C ((v (.inl 2) + v (.inl 3)) * m) * atomPoly p v m e r s := by
  unfold atomPoly
  rw [map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [euler_monomial, lifted_cast hm, lifted_cast hm, C_mul_monomial, C_mul_monomial,
    ← map_add]
  congr 1
  cases e <;> simp only [Ydir, Bool.false_eq_true, ite_false, ite_true, pow_succ] <;> ring

end P256.ClaimII.Algebraic
