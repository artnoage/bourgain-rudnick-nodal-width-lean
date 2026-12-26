module

public import P256.ClaimII.Recovery

@[expose] public section

/-!
# Curvature forces a small normal derivative

In Claim II the graph is holomorphic. Two differentiations of the trace are available,
so one can use the exact chain rule instead of the integration step in §6.3.
-/

noncomputable section

open Complex Filter Topology Metric

namespace P256.ClaimII

namespace Data

variable (a : Data)

def X := a.mode (fun p ↦ (a.α p : ℂ))
def XX := a.mode (fun p ↦ (a.α p : ℂ) * a.α p)
def XY := a.mode (fun p ↦ (a.α p : ℂ) * a.β p)
def YY := a.mode (fun p ↦ (a.β p : ℂ) * a.β p)

/-- The polynomial K of §6.1 in the rotated, normalized coordinates.
The four factors of i in the spatial derivatives cancel. -/
def K (z : ℂ) : ℂ :=
  a.XX z * a.Y z ^ 2 - 2 * a.XY z * a.X z * a.Y z + a.YY z * a.X z ^ 2

def err (z : ℂ) : ℂ :=
  a.YY z * (a.X z - deriv a.H z * a.Y z) - 2 * a.XY z * a.Y z

lemma X_controlled (b : ℕ → Data) : Controlled (fun n ↦ (b n).X) :=
  mode_controlled b (fun n p ↦ ((b n).α p : ℂ)) fun n p hp ↦ by
    simpa using (b n).abs_α hp

lemma err_controlled (b : ℕ → Data) : Controlled (fun n ↦ (b n).err) := by
  have hv : Controlled (fun n ↦ (b n).YY) := by
    apply mode_controlled
    intro n p hp
    rw [norm_mul]
    have h : ‖((b n).β p : ℂ)‖ ≤ 1 := by simpa using (b n).abs_β hp
    exact (mul_le_of_le_one_left (norm_nonneg _) h).trans h
  have hu : Controlled (fun n ↦ (b n).XY) := by
    apply mode_controlled
    intro n p hp
    rw [norm_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (abs_nonneg _) ((b n).abs_α hp)).trans ((b n).abs_β hp)
  exact (hv.mul ((X_controlled b).sub ((graph_controlled b).deriv.mul (Y_controlled b)))).sub
    (((Controlled.const 2).mul hu).mul (Y_controlled b))

lemma first_deriv {z : ℂ} (hz : ‖z‖ < 3) :
    deriv (a.moment 0) z = I * (a.X z + deriv a.H z * a.Y z) := by
  unfold moment X Y
  rw [(a.mode_deriv _ hz).deriv]
  unfold mode
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [pow_zero]
  ring

lemma deriv_X {z : ℂ} (hz : ‖z‖ < 3) :
    HasDerivAt a.X (I * (a.XX z + deriv a.H z * a.XY z)) z := by
  unfold X XX XY
  convert a.mode_deriv (fun p ↦ (a.α p : ℂ)) hz using 1
  unfold mode
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by ring

lemma deriv_Y {z : ℂ} (hz : ‖z‖ < 3) :
    HasDerivAt a.Y (I * (a.XY z + deriv a.H z * a.YY z)) z := by
  unfold Y XY YY
  convert a.mode_deriv (fun p ↦ (a.β p : ℂ)) hz using 1
  unfold mode
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by ring

lemma second_deriv {z : ℂ} (hz : ‖z‖ < 3) :
    deriv (deriv (a.moment 0)) z =
      -(a.XX z + 2 * deriv a.H z * a.XY z + deriv a.H z ^ 2 * a.YY z) +
        I * deriv (deriv a.H) z * a.Y z := by
  have hd := (a.hol.deriv isOpen_ball).differentiableAt
    (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz))
  have he : deriv (a.moment 0) =ᶠ[𝓝 z] fun w ↦ I * (a.X w + deriv a.H w * a.Y w) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz)] with w hw
    exact a.first_deriv (mem_ball_zero_iff.mp hw)
  have he' := ((a.deriv_X hz).add (hd.hasDerivAt.mul (a.deriv_Y hz))).const_mul I
  rw [(he'.congr_of_eventuallyEq he).deriv]
  linear_combination (a.XX z + 2 * deriv a.H z * a.XY z + deriv a.H z ^ 2 * a.YY z) * I_sq

/-- Eliminate both tangent derivatives from the polynomial K. -/
theorem curvature_identity {z : ℂ} (hz : ‖z‖ < 3) :
    I * deriv (deriv a.H) z * a.Y z ^ 3 =
      a.K z + a.Y z * a.Y z * deriv (deriv (a.moment 0)) z +
      I * a.err z * deriv (a.moment 0) z := by
  rw [a.second_deriv hz, a.first_deriv hz]
  unfold K err
  linear_combination
    -((a.YY z * (a.X z - deriv a.H z * a.Y z) - 2 * a.XY z * a.Y z) *
      (a.X z + deriv a.H z * a.Y z)) * I_sq

lemma curv_ge {x : ℝ} (hx : |x| < 1) :
    (1 / a.lam) ^ 3 ≤ ‖I * deriv (deriv a.H) x‖ := by
  have h := a.curve x (abs_le.mp hx.le)
  rw [Real.rpow_neg a.pos.le, Real.rpow_ofNat] at h
  rw [norm_mul, norm_I, one_mul, one_div, inv_pow]
  exact h.trans (re_le_norm _)

end Data

namespace Family

variable {k : ℕ} (b : Family k)

/-- Curvature converts smallness of K into smallness of the normal derivative. -/
theorem normal_flat (h : b.scale.Flat (b.M 0)) (hk : b.scale.Flat (fun n ↦ (b.a n).K)) :
    b.scale.Flat (fun n ↦ (b.a n).Y) := by
  have hm := Data.moment_controlled b.a 0
  have hd := h.deriv hm
  have hdd := hd.deriv hm.deriv
  have hy := Data.Y_controlled b.a
  have he := (Controlled.const I).mul (Data.err_controlled b.a)
  have ht := (hk.add (hdd.mul_left (hy.mul hy))).add (hd.mul_left he)
  intro x hx
  have hx1 := hx.eventually (ball_mem_nhds _ (zero_lt_one : (0 : ℝ) < 1))
  have hc : b.scale.Small (fun n ↦
      I * deriv (deriv (b.a n).H) (x n) * (b.a n).Y (x n) ^ 3) := by
    refine (ht x hx).congr ?_
    filter_upwards [hx1] with n hn
    have hz : ‖(x n : ℂ)‖ < 1 := by simpa using mem_ball_zero_iff.mp hn
    exact ((b.a n).curvature_identity (by linarith : ‖(x n : ℂ)‖ < 3)).symm
  apply Scale.Small.of_pow (by decide : (3 : ℕ) ≠ 0)
  apply hc.cancel 3
  filter_upwards [hx1] with n hn
  exact (b.a n).curv_ge (by simpa using mem_ball_zero_iff.mp hn)

/-- End of §§6.3–6.4. No bounded-size normalized counterexample can have small K. -/
theorem obstruction (h : b.scale.Flat (b.M 0)) (hk : b.scale.Flat (fun n ↦ (b.a n).K)) :
    False :=
  b.recover h (b.normal_flat h hk)

end Family
end P256.ClaimII
