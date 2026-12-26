module

public import P256.ClaimII.Specialization
public import P256.ClaimII.Iterates

@[expose] public section

/-!
# The polynomial system for Claim II

Only lattice coordinates are parameters. All four entries of the change of frame,
including the normalization by λ, are polynomial variables. A nonzero determinant
is included in the target. An auxiliary row pairs with the negative coefficients
to one, excluding the identically zero negative packet.
-/

noncomputable section

open Filter Topology MvPolynomial

namespace P256.ClaimII

namespace Algebraic

abbrev Param (q : ℕ) := Fin q × Bool
abbrev Var (q : ℕ) := Fin 4 ⊕ Fin q × Fin 3

/-- Injective lattice tuple on a circle in an open semicircle. -/
def Admissible {q : ℕ} (p : Param q → ℤ) : Prop :=
  Function.Injective (fun j ↦ (p (j, true), p (j, false))) ∧
  ∃ l u v : ℝ, 0 < l ∧ ∀ j,
    (p (j, true) : ℝ) ^ 2 + (p (j, false) : ℝ) ^ 2 = l ^ 2 ∧
    0 < u * p (j, true) + v * p (j, false)

variable {q : ℕ} {R S : Type} [CommRing R] [CommRing S]

def det (v : Var q → R) : R :=
  v (.inl 0) * v (.inl 3) - v (.inl 1) * v (.inl 2)

def Xdir (p : Param q → R) (v : Var q → R) (j : Fin q) : R :=
  v (.inl 0) * p (j, true) + v (.inl 1) * p (j, false)

def Ydir (p : Param q → R) (v : Var q → R) (j : Fin q) : R :=
  v (.inl 2) * p (j, true) + v (.inl 3) * p (j, false)

def coeff (v : Var q → R) (e : Bool) (j : Fin q) : R :=
  if e then v (.inr (j, 0)) else v (.inr (j, 1))

def pairing (v : Var q → R) : R := ∑ j : Fin q, v (.inr (j, 2)) * v (.inr (j, 1))

def moments (p : Param q → R) (v : Var q → R) (e : Bool) (r s : ℕ) : R :=
  ∑ j : Fin q, coeff v e j *
    ((if e then Xdir p v j else -Xdir p v j) ^ r *
      (if e then Ydir p v j else -Ydir p v j) ^ s)

def curvature (m : Bool → ℕ → ℕ → R) : R :=
  m true 2 0 * m true 0 1 ^ 2 - 2 * m true 1 1 * m true 1 0 * m true 0 1 +
    m true 0 2 * m true 1 0 ^ 2

/-- One index for the positive trace, one for normalization, and one per iterate. -/
inductive Index
  | start
  | pair
  | test (j : ℕ)

def equation (p : Param q → R) (v : Var q → R) : Index → R
  | .start => Expr.F.eval (moments p v)
  | .pair => pairing v - 1
  | .test j => (Expr.test j).eval (moments p v)

def target (p : Param q → R) (v : Var q → R) :=
  det v * curvature (moments p v)

/-- Exact algebraic obstruction still needed from §6.1. No estimates or limits occur. -/
def ExactObstruction : Prop :=
  ∀ (q : ℕ) (p : Param q → ℤ), Admissible p →
  ∀ (R : Type) [CommRing R] [IsDomain R] [CharZero R] (v : Var q → R),
    (∀ i, equation (fun j ↦ (p j : R)) v i = 0) →
      target (fun j ↦ (p j : R)) v = 0

lemma map_moments (f : R →+* S) (p : Param q → R) (v : Var q → R)
    (e : Bool) (r s : ℕ) :
    f (moments p v e r s) = moments (f ∘ p) (f ∘ v) e r s := by
  cases e <;> simp [moments, coeff, Xdir, Ydir, map_sum]

lemma map_eval (f : R →+* S) (p : Param q → R) (v : Var q → R) (a : Expr) :
    f (a.eval (moments p v)) = a.eval (moments (f ∘ p) (f ∘ v)) := by
  induction a with
  | atom e r s => exact map_moments f p v e r s
  | add a b ha hb => simp only [Expr.eval, map_add, ha, hb]
  | sub a b ha hb => simp only [Expr.eval, map_sub, ha, hb]
  | mul a b ha hb => simp only [Expr.eval, map_mul, ha, hb]

lemma map_equation (f : R →+* S) (p : Param q → R) (v : Var q → R) (i : Index) :
    f (equation p v i) = equation (f ∘ p) (f ∘ v) i := by
  cases i with
  | start => exact map_eval f p v _
  | pair => simp [equation, pairing, map_sum]
  | test j => exact map_eval f p v _

lemma map_target (f : R →+* S) (p : Param q → R) (v : Var q → R) :
    f (target p v) = target (f ∘ p) (f ∘ v) := by
  simp only [target, det, curvature, map_sub, map_mul, map_add, map_pow, map_moments,
    map_ofNat, Function.comp_apply]

abbrev RingOf (q : ℕ) := Scale.SystemRing (Param q) (Var q)

def par (q : ℕ) (j : Param q) : RingOf q := C (X j)
def vars (q : ℕ) (j : Var q) : RingOf q := X j

/-- All analytic estimates on the actual evaluations enter through hp, hv and ha. -/
theorem target_small (h : ExactObstruction) (s : Scale) (p : ℕ → Param q → ℤ)
    (v : ℕ → Var q → ℂ) (had : ∀ n, Admissible (p n))
    (hp : ∀ j, s.Moderate (fun n ↦ (p n j : ℂ)))
    (hv : ∀ j, s.Moderate (fun n ↦ v n j))
    (ha : ∀ i, s.Small (fun n ↦ equation (fun j ↦ (p n j : ℂ)) (v n) i)) :
    s.Small (fun n ↦ target (fun j ↦ (p n j : ℂ)) (v n)) := by
  have he : ∀ n, Scale.specialize (p n) (v n) ∘ par q = fun j ↦ (p n j : ℂ) := by
    intro n
    funext j
    simp [par]
  have hx : ∀ n, Scale.specialize (p n) (v n) ∘ vars q = v n := by
    intro n
    funext j
    simp [vars]
  let A := Set.range (equation (par q) (vars q))
  have hs : ∀ r ∈ A, s.Small (fun n ↦ Scale.specialize (p n) (v n) r) := by
    rintro _ ⟨i, rfl⟩
    simp_rw [map_equation, he, hx]
    exact ha i
  have htarget := s.integral_transfer p v hp hv A (target (par q) (vars q)) hs
  have hu : s.Small (fun n ↦ Scale.specialize (p n) (v n) (target (par q) (vars q))) := by
    apply htarget
    intro n T _ _ _ e hpar hz
    have hpe : e ∘ par q = fun j ↦ (p n j : T) := funext hpar
    rw [map_target, hpe]
    apply h q (p n) (had n) T (e ∘ vars q)
    intro i
    have hh := hz _ (Set.mem_range_self i)
    rwa [map_equation, hpe] at hh
  simp_rw [map_target, he, hx] at hu
  exact hu

end Algebraic
end P256.ClaimII
