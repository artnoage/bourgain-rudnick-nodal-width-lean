module

public import P256.Assembly
public import P256.TwoWave
public import P256.ClaimII.Small

@[expose] public section

/-!
# Lattice packets on a holomorphic graph

The hypotheses here are exactly the pointwise hypotheses in `Assembly.ClaimII`, with
the large-frequency threshold at least one. Both signs of the second axis are allowed.
-/

noncomputable section

open Complex Metric Filter Topology
open P256.Assembly

namespace P256.ClaimII

abbrev Point := ℤ × ℤ

/-- One packet together with its graph in the frame used by Claim II. -/
structure Data where
  lam : ℝ
  large : 1 ≤ lam
  φ : ℝ
  sg : ℝ
  sign : sg = 1 ∨ sg = -1
  J : Finset Point
  lattice : ∀ p ∈ J, p ∈ freqs lam
  cap : ∀ p ∈ J, 1 / 2 ≤ omX lam φ p
  c : Point → ℂ
  normalized : ∑ p ∈ J, ‖c p‖ = 1
  H : ℂ → ℂ
  hol : DifferentiableOn ℂ H (ball 0 3)
  bound : ∀ z ∈ ball (0 : ℂ) 3, ‖H z‖ ≤ 1
  real : ∀ x : ℝ, |x| < 3 → (H x).im = 0
  curve : ∀ x ∈ Set.Icc (-1 : ℝ) 1, lam ^ (-3 : ℝ) ≤ (deriv (deriv H) x).re

namespace Data

variable (a : Data)

def α (p : Point) := omX a.lam a.φ p
def β (p : Point) := omY a.lam a.φ a.sg p
def node (p : Point) : ℂ := a.α p + I * a.β p

def wave (p : Point) (z : ℂ) : ℂ :=
  a.c p * exp (I * (a.α p * z + a.β p * a.H z))

/-- The trace with a multiplier on the frequency set. -/
def mode (b : Point → ℂ) (z : ℂ) : ℂ :=
  ∑ p ∈ a.J, a.wave p z * b p

def moment (j : ℕ) := a.mode (fun p ↦ a.node p ^ j)

lemma pos : 0 < a.lam := zero_lt_one.trans_le a.large

lemma unit {p : Point} (hp : p ∈ a.J) : a.α p ^ 2 + a.β p ^ 2 = 1 := by
  have he := (mem_freqs a.pos.le p).mp (a.lattice p hp)
  have hsg : a.sg ^ 2 = 1 := by rcases a.sign with h | h <;> norm_num [h]
  unfold α β omX omY
  rw [div_pow, div_pow, mul_pow a.sg, hsg, one_mul, ← add_div,
    div_eq_one_iff_eq (pow_ne_zero _ a.pos.ne'), ← he]
  linear_combination ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) * Real.sin_sq_add_cos_sq a.φ

lemma abs_α {p : Point} (hp : p ∈ a.J) : |a.α p| ≤ 1 :=
  TwoWave.abs_le_one_of_sq ((add_comm _ _).trans (a.unit hp))

lemma abs_β {p : Point} (hp : p ∈ a.J) : |a.β p| ≤ 1 :=
  TwoWave.abs_le_one_of_sq (a.unit hp)

lemma norm_node {p : Point} (hp : p ∈ a.J) : ‖a.node p‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← normSq_eq_norm_sq, normSq_apply]
  simpa [node, sq] using a.unit hp

lemma node_sep {p q : Point} (hpq : p ≠ q) :
    1 / a.lam ≤ ‖a.node p - a.node q‖ := by
  have hl := a.pos
  have hsg : a.sg ^ 2 = 1 := by rcases a.sign with h | h <;> norm_num [h]
  have hdist : (a.α p - a.α q) ^ 2 + (a.β p - a.β q) ^ 2 =
      (((p.1 : ℝ) - q.1) ^ 2 + ((p.2 : ℝ) - q.2) ^ 2) / a.lam ^ 2 := by
    unfold α β omX omY
    rw [← sub_div, ← sub_div, ← mul_sub, div_pow, div_pow, mul_pow a.sg, hsg, one_mul,
      ← add_div]
    congr 1
    linear_combination
      (((p.1 : ℝ) - q.1) ^ 2 + ((p.2 : ℝ) - q.2) ^ 2) * Real.sin_sq_add_cos_sq a.φ
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ (0 : ℕ)) (norm_nonneg _)
  rw [← normSq_eq_norm_sq, normSq_apply, ← sq, ← sq, sub_re, sub_im]
  have hn : ∀ u, (a.node u).re = a.α u ∧ (a.node u).im = a.β u := by simp [node]
  rw [(hn p).1, (hn q).1, (hn p).2, (hn q).2, hdist, div_pow, one_pow]
  exact div_le_div_of_nonneg_right (TwoWave.int_sep hpq) (sq_nonneg _)

lemma moment_zero (z : ℂ) :
    a.moment 0 z = packet a.lam a.φ a.sg a.J a.c z (a.H z) := by
  simp [moment, mode, wave, packet, α, β]

lemma norm_wave_real (p : Point) {x : ℝ} (hx : |x| < 3) : ‖a.wave p x‖ = ‖a.c p‖ := by
  simp [wave, norm_exp, a.real x hx]

lemma hol_at {z : ℂ} (hz : ‖z‖ < 3) : DifferentiableAt ℂ a.H z :=
  a.hol.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz))

lemma slope_bound {z : ℂ} (hz : ‖z‖ < 1) : ‖deriv a.H z‖ ≤ 2 / 3 := by
  have hs : closedBall z (3 / 2) ⊆ ball (0 : ℂ) 3 := by
    intro w hw
    have := dist_triangle w z 0
    rw [dist_zero_right, dist_zero_right] at this
    exact mem_ball_zero_iff.mpr (by linarith [mem_closedBall.mp hw])
  rw [show (2 : ℝ) / 3 = 1 / (3 / 2) by norm_num]
  exact norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num)
    (a.hol.diffContOnCl_ball hs) fun w hw ↦ a.bound w (hs (sphere_subset_closedBall hw))

lemma wave_deriv (p : Point) {z : ℂ} (hz : ‖z‖ < 3) :
    HasDerivAt (a.wave p)
      (a.wave p z * (I * (a.α p + a.β p * deriv a.H z))) z := by
  have he := (((((hasDerivAt_id' z).const_mul (a.α p : ℂ)).add
    ((a.hol_at hz).hasDerivAt.const_mul (a.β p : ℂ))).const_mul I).cexp).const_mul (a.c p)
  unfold wave
  simpa only [Pi.add_def, mul_one, mul_assoc] using he

lemma mode_deriv (b : Point → ℂ) {z : ℂ} (hz : ‖z‖ < 3) :
    HasDerivAt (a.mode b)
      (∑ p ∈ a.J, a.wave p z * (I * (a.α p + a.β p * deriv a.H z)) * b p) z :=
  HasDerivAt.fun_sum fun p _ ↦ (a.wave_deriv p hz).mul_const (b p)

lemma norm_wave_le {p : Point} (hp : p ∈ a.J) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖a.wave p z‖ ≤ ‖a.c p‖ * Real.exp 2 := by
  have hh := a.bound z (mem_ball_zero_iff.mpr (by linarith))
  rw [wave, norm_mul, norm_exp]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply Real.exp_le_exp.mpr
  refine (re_le_norm _).trans ?_
  rw [norm_mul, norm_I, one_mul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  exact (add_le_add ((mul_le_of_le_one_left (norm_nonneg _) (a.abs_α hp)).trans hz.le)
    ((mul_le_of_le_one_left (norm_nonneg _) (a.abs_β hp)).trans hh)).trans (by norm_num)

lemma mode_controlled (b : ℕ → Data) (v : ℕ → Point → ℂ)
    (hv : ∀ n p, p ∈ (b n).J → ‖v n p‖ ≤ 1) :
    Controlled (fun n ↦ (b n).mode (v n)) := by
  refine ⟨1, Real.exp 2, zero_lt_one, (Real.exp_pos _).le, ?_⟩
  intro n z hz
  refine ⟨((b n).mode_deriv (v n) (by linarith : ‖z‖ < 3)).differentiableAt, ?_⟩
  unfold mode
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ p ∈ (b n).J, ‖(b n).c p‖ * Real.exp 2 := by
      refine Finset.sum_le_sum fun p hp ↦ ?_
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hv n p hp)).trans
        ((b n).norm_wave_le hp hz)
    _ = _ := by rw [← Finset.sum_mul, (b n).normalized, one_mul]

lemma moment_controlled (b : ℕ → Data) (j : ℕ) :
    Controlled (fun n ↦ (b n).moment j) :=
  mode_controlled b (fun n p ↦ (b n).node p ^ j) fun n p hp ↦ by
    rw [norm_pow, (b n).norm_node hp, one_pow]

lemma graph_controlled (b : ℕ → Data) : Controlled (fun n ↦ (b n).H) :=
  ⟨3, 1, by norm_num, zero_le_one, fun n z hz ↦
    ⟨(b n).hol_at hz, (b n).bound z (mem_ball_zero_iff.mpr hz)⟩⟩

end Data
end P256.ClaimII
