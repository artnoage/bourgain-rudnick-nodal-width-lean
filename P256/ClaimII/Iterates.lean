module

public import P256.ClaimII.Reduction

@[expose] public section

/-!
# Tangential iterates on the graph (§6.2)

A polynomial expression in Cartesian moments simultaneously describes an actual trace
and a formal polynomial in amplitudes. Both spatial differentiations omit their factor i.
Thus the j-th iterate here is (-1)^j times the normalized tangential iterate in §6.1.
-/

noncomputable section

open Complex Filter Topology Metric
open scoped ComplexConjugate

namespace P256.ClaimII

/-- A signed moment of bidegree (r,s) or a polynomial in such moments.
The positive sign is `true`. -/
inductive Expr
  | atom (pos : Bool) (r s : ℕ)
  | add (a b : Expr)
  | sub (a b : Expr)
  | mul (a b : Expr)

namespace Expr

variable {R : Type*} [CommRing R]

/-- Supply the two tables of signed moments over an arbitrary coefficient ring. -/
def eval (m : Bool → ℕ → ℕ → R) : Expr → R
  | atom e r s => m e r s
  | add a b => eval m a + eval m b
  | sub a b => eval m a - eval m b
  | mul a b => eval m a * eval m b

/-- Formal spatial differentiation, true for the first coordinate, false for the second. -/
def diff (x : Bool) : Expr → Expr
  | atom e r s => if x then atom e (r + 1) s else atom e r (s + 1)
  | add a b => add (diff x a) (diff x b)
  | sub a b => sub (diff x a) (diff x b)
  | mul a b => add (mul (diff x a) b) (mul a (diff x b))

def F := atom true 0 0
def G := atom false 0 0

def D (a : Expr) := sub (mul (diff false F) (diff true a)) (mul (diff true F) (diff false a))

/-- The j-th test polynomial. -/
def test : ℕ → Expr
  | 0 => G
  | j + 1 => D (test j)

end Expr

/-- The negative packet uses the opposite frequencies and conjugate amplitudes.
This is holomorphic, and agrees with complex conjugation on the real axis. -/
def signed (e : Bool) (z : ℂ) : ℂ := if e then z else -z

namespace Data

variable (a : Data)

def amplitude (e : Bool) (p : Point) := if e then a.c p else conj (a.c p)

def term (e : Bool) (p : Point) (z : ℂ) :=
  a.amplitude e p * exp (I * (signed e (a.α p) * z + signed e (a.β p) * a.H z))

def table (z : ℂ) (e : Bool) (r s : ℕ) :=
  ∑ p ∈ a.J, a.term e p z * (signed e (a.α p) ^ r * signed e (a.β p) ^ s)

def tr (v : Expr) (z : ℂ) := v.eval (a.table z)

lemma tr_F (z : ℂ) : a.tr Expr.F z = a.moment 0 z := by
  simp [tr, Expr.F, Expr.eval, table, term, amplitude, signed, moment, mode, wave]

lemma tr_G {x : ℝ} (hx : |x| < 3) : a.tr Expr.G x = conj (a.moment 0 x) := by
  have hh : conj (a.H x) = a.H x := by
    apply Complex.ext <;> simp [a.real x hx]
  simp [tr, Expr.G, Expr.eval, table, term, amplitude, signed, moment, mode, wave,
    ← exp_conj, hh]
  exact Finset.sum_congr rfl fun p _ ↦ by simp only [← neg_add, mul_neg]

lemma tr_dF_X (z : ℂ) : a.tr (Expr.diff true Expr.F) z = a.X z := by
  simp [tr, Expr.F, Expr.diff, Expr.eval, table, term, amplitude, signed, X, mode, wave]

lemma tr_dF_Y (z : ℂ) : a.tr (Expr.diff false Expr.F) z = a.Y z := by
  simp [tr, Expr.F, Expr.diff, Expr.eval, table, term, amplitude, signed, Y, mode, wave]

lemma term_deriv (e : Bool) (p : Point) {z : ℂ} (hz : ‖z‖ < 3) :
    HasDerivAt (a.term e p)
      (a.term e p z * (I * (signed e (a.α p) + signed e (a.β p) * deriv a.H z))) z := by
  have hd := (((((hasDerivAt_id' z).const_mul (signed e (a.α p))).add
    ((a.hol_at hz).hasDerivAt.const_mul (signed e (a.β p)))).const_mul I).cexp).const_mul
      (a.amplitude e p)
  unfold term
  simpa only [Pi.add_def, mul_one, mul_assoc] using hd

lemma table_deriv (e : Bool) (r s : ℕ) {z : ℂ} (hz : ‖z‖ < 3) :
    HasDerivAt (fun w ↦ a.table w e r s)
      (I * (a.table z e (r + 1) s + deriv a.H z * a.table z e r (s + 1))) z := by
  unfold table
  have hd := HasDerivAt.fun_sum (u := a.J) fun p _ ↦
    (a.term_deriv e p hz).mul_const (signed e (a.α p) ^ r * signed e (a.β p) ^ s)
  convert hd using 1
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by ring

/-- The formal Leibniz rule computes the derivative of every graph trace. -/
lemma tr_deriv (v : Expr) {z : ℂ} (hz : ‖z‖ < 3) :
    HasDerivAt (a.tr v)
      (I * (a.tr (v.diff true) z + deriv a.H z * a.tr (v.diff false) z)) z := by
  induction v with
  | atom e r s => exact a.table_deriv e r s hz
  | add v w hv hw =>
    convert hv.add hw using 1 <;> try rfl
    simp only [Expr.diff, tr, Expr.eval]
    ring
  | sub v w hv hw =>
    convert hv.sub hw using 1 <;> try rfl
    simp only [Expr.diff, tr, Expr.eval]
    ring
  | mul v w hv hw =>
    convert hv.mul hw using 1 <;> try rfl
    simp only [Expr.diff, tr, Expr.eval]
    ring

/-- The tangent combination cancels the slope of the graph. -/
lemma tr_D (v : Expr) {z : ℂ} (hz : ‖z‖ < 3) :
    a.tr v.D z =
      -I * (a.Y z * deriv (a.tr v) z - deriv (a.moment 0) z * a.tr (v.diff false) z) := by
  rw [(a.tr_deriv v hz).deriv, a.first_deriv hz]
  change a.tr (Expr.diff false Expr.F) z * a.tr (v.diff true) z -
    a.tr (Expr.diff true Expr.F) z * a.tr (v.diff false) z = _
  rw [a.tr_dF_Y, a.tr_dF_X]
  linear_combination
    (a.Y z * a.tr (v.diff true) z - a.X z * a.tr (v.diff false) z) * I_sq

lemma norm_signed (e : Bool) (z : ℂ) : ‖signed e z‖ = ‖z‖ := by cases e <;> simp [signed]

lemma term_bound (e : Bool) {p : Point} (hp : p ∈ a.J) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖a.term e p z‖ ≤ ‖a.c p‖ * Real.exp 2 := by
  have hh := a.bound z (mem_ball_zero_iff.mpr (by linarith))
  have he : ‖a.amplitude e p‖ = ‖a.c p‖ := by cases e <;> simp [amplitude]
  rw [term, norm_mul, he, norm_exp]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply Real.exp_le_exp.mpr
  refine (re_le_norm _).trans ?_
  rw [norm_mul, norm_I, one_mul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_signed, norm_signed, norm_real, norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]
  exact (add_le_add ((mul_le_of_le_one_left (norm_nonneg _) (a.abs_α hp)).trans hz.le)
    ((mul_le_of_le_one_left (norm_nonneg _) (a.abs_β hp)).trans hh)).trans (by norm_num)

lemma table_controlled (b : ℕ → Data) (e : Bool) (r s : ℕ) :
    Controlled (fun n z ↦ (b n).table z e r s) := by
  refine ⟨1, Real.exp 2, zero_lt_one, (Real.exp_pos _).le, ?_⟩
  intro n z hz
  refine ⟨((b n).table_deriv e r s (by linarith : ‖z‖ < 3)).differentiableAt, ?_⟩
  unfold table
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ p ∈ (b n).J, ‖(b n).c p‖ * Real.exp 2 := by
      refine Finset.sum_le_sum fun p hp ↦ ?_
      rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_signed, norm_signed, norm_real,
        norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      have h₁ := pow_le_one₀ (abs_nonneg _) ((b n).abs_α hp) (n := r)
      have h₂ := pow_le_one₀ (abs_nonneg _) ((b n).abs_β hp) (n := s)
      exact (mul_le_of_le_one_right (norm_nonneg _)
        ((mul_le_of_le_one_left (by positivity) h₁).trans h₂)).trans
        ((b n).term_bound e hp hz)
    _ = _ := by rw [← Finset.sum_mul, (b n).normalized, one_mul]

lemma tr_controlled (b : ℕ → Data) (v : Expr) : Controlled (fun n ↦ (b n).tr v) := by
  induction v with
  | atom e r s => exact table_controlled b e r s
  | add v w hv hw => exact hv.add hw
  | sub v w hv hw => exact hv.sub hw
  | mul v w hv hw => exact hv.mul hw

end Data

namespace Family

variable {k : ℕ} (b : Family k)

lemma conjugate_flat (h : b.scale.Flat (b.M 0)) :
    b.scale.Flat (fun n ↦ (b.a n).tr Expr.G) := by
  intro x hx
  refine (h x hx).mono ?_
  filter_upwards [hx.eventually (ball_mem_nhds _ (by norm_num : (0 : ℝ) < 3))] with n hn
  have hu : |x n| < 3 := by simpa using mem_ball_zero_iff.mp hn
  rw [(b.a n).tr_G hu, norm_conj]
  exact le_rfl

lemma tangent_flat (h : b.scale.Flat (b.M 0)) (v : Expr)
    (hv : b.scale.Flat (fun n ↦ (b.a n).tr v)) :
    b.scale.Flat (fun n ↦ (b.a n).tr v.D) := by
  have h₁ := (hv.deriv (Data.tr_controlled b.a v)).mul_left (Data.Y_controlled b.a)
  have h₂ := (h.deriv (Data.moment_controlled b.a 0)).mul_right
    (Data.tr_controlled b.a (v.diff false))
  intro x hx
  refine (((h₁.sub h₂).mul_left (Controlled.const (-I))) x hx).congr ?_
  filter_upwards [hx.eventually (ball_mem_nhds _ (by norm_num : (0 : ℝ) < 3))] with n hn
  exact ((b.a n).tr_D v (by simpa using mem_ball_zero_iff.mp hn)).symm

/-- All fixed tangential iterates of the negative packet decay superpolynomially. -/
theorem tests_flat (h : b.scale.Flat (b.M 0)) (j : ℕ) :
    b.scale.Flat (fun n ↦ (b.a n).tr (Expr.test j)) := by
  induction j with
  | zero => exact b.conjugate_flat h
  | succ j ih => exact b.tangent_flat h _ ih

end Family
end P256.ClaimII
