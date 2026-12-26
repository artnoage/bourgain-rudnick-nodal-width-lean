module

public import P256.ClaimII.Packet
public import P256.Moments

@[expose] public section

/-!
# Recovery of amplitudes by a two-step recurrence

Multiplying a unit direction by its conjugate gives one. Hence the derivative
of the j-th directional moment only involves its two neighbors. This implements
the trace argument in §6.4 without coordinates for symmetric tensors.
-/

noncomputable section

open Complex Filter Topology Metric

namespace P256.ClaimII

namespace Data

variable (a : Data)

/-- The normal partial derivative of the packet, divided by i. -/
def Y := a.mode (fun p ↦ (a.β p : ℂ))

lemma Y_controlled (b : ℕ → Data) : Controlled (fun n ↦ (b n).Y) :=
  mode_controlled b (fun n p ↦ ((b n).β p : ℂ)) fun n p hp ↦ by
    simpa using (b n).abs_β hp

lemma moment_one {z : ℂ} (hz : ‖z‖ < 3) :
    a.moment 1 z = -I * deriv (a.moment 0) z + (I - deriv a.H z) * a.Y z := by
  unfold moment Y
  rw [(a.mode_deriv _ hz).deriv]
  unfold mode
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  unfold node
  simp only [pow_one, pow_zero]
  linear_combination a.wave p z * (a.α p + a.β p * deriv a.H z) * I_sq

lemma node_mul {p : Point} (hp : p ∈ a.J) :
    a.node p * ((a.α p : ℂ) - I * a.β p) = 1 := by
  unfold node
  rw [← sq_sub_sq, mul_pow, I_sq]
  have hu : (a.α p : ℂ) ^ 2 + (a.β p : ℂ) ^ 2 = 1 := by exact_mod_cast a.unit hp
  simpa using hu

/-- The factor on the left has modulus at least 1/3 on the unit disc. -/
theorem moment_step (j : ℕ) {z : ℂ} (hz : ‖z‖ < 3) :
    (I + deriv a.H z) * a.moment (j + 2) z =
      2 * deriv (a.moment (j + 1)) z - (I - deriv a.H z) * a.moment j z := by
  unfold moment
  rw [(a.mode_deriv _ hz).deriv]
  unfold mode
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have h := a.node_mul hp
  have he : 2 * (I * (a.α p + a.β p * deriv a.H z)) =
      (I + deriv a.H z) * a.node p + (I - deriv a.H z) * (a.α p - I * a.β p) := by
    unfold node
    ring
  linear_combination
    -(a.wave p z * a.node p ^ (j + 1)) * he -
      ((I - deriv a.H z) * a.wave p z * a.node p ^ j) * h

lemma slope_factor {z : ℂ} (hz : ‖z‖ < 1) : 1 / 3 ≤ ‖I + deriv a.H z‖ := by
  have h := norm_sub_le (I + deriv a.H z) (deriv a.H z)
  rw [add_sub_cancel_right, norm_I] at h
  linarith [a.slope_bound hz]

end Data

/-- All the parameters may vary along the counterexample sequence except the wave bound. -/
structure Family (k : ℕ) where
  a : ℕ → Data
  card : ∀ n, (a n).J.card ≤ k
  growth : Tendsto (fun n ↦ (a n).lam) atTop atTop

namespace Family

variable {k : ℕ} (b : Family k)

def scale : Scale where
  t n := 1 / (b.a n).lam
  pos n := one_div_pos.mpr (b.a n).pos
  lim := by simpa only [one_div, Pi.inv_def] using b.growth.inv_tendsto_atTop

def M (j : ℕ) (n : ℕ) := (b.a n).moment j

lemma first (h : b.scale.Flat (b.M 0)) (hy : b.scale.Flat (fun n ↦ (b.a n).Y)) :
    b.scale.Flat (b.M 1) := by
  have hd := (h.deriv (Data.moment_controlled b.a 0)).mul_left (Controlled.const (-I))
  have hs := (Controlled.const I).sub (Data.graph_controlled b.a).deriv
  intro x hx
  refine ((hd.add (hy.mul_left hs)) x hx).congr ?_
  filter_upwards [hx.eventually (ball_mem_nhds _ (by norm_num : (0 : ℝ) < 3))] with n hn
  exact ((b.a n).moment_one (by simpa using mem_ball_zero_iff.mp hn)).symm

lemma step (j : ℕ) (h : b.scale.Flat (b.M j)) (h' : b.scale.Flat (b.M (j + 1))) :
    b.scale.Flat (b.M (j + 2)) := by
  have hd := (h'.deriv (Data.moment_controlled b.a (j + 1))).mul_left (Controlled.const 2)
  have hs := (Controlled.const I).sub (Data.graph_controlled b.a).deriv
  intro x hx
  have he := hx.eventually (ball_mem_nhds _ (zero_lt_one : (0 : ℝ) < 1))
  have hsmall : b.scale.Small (fun n ↦
      (I + deriv (b.a n).H (x n)) * b.M (j + 2) n (x n)) := by
    refine ((hd.sub (h.mul_left hs)) x hx).congr ?_
    filter_upwards [he] with n hn
    have hz : ‖(x n : ℂ)‖ < 1 := by simpa using mem_ball_zero_iff.mp hn
    exact ((b.a n).moment_step j (by linarith : ‖(x n : ℂ)‖ < 3)).symm
  apply hsmall.cancel 1
  filter_upwards [he, b.scale.lim.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3))]
    with n hn ht
  rw [pow_one]
  exact ht.trans ((b.a n).slope_factor (by simpa using mem_ball_zero_iff.mp hn))

theorem moments_flat (h : b.scale.Flat (b.M 0)) (hy : b.scale.Flat (fun n ↦ (b.a n).Y)) :
    ∀ j, b.scale.Flat (b.M j) := by
  have pair : ∀ j, b.scale.Flat (b.M j) ∧ b.scale.Flat (b.M (j + 1)) := by
    intro j
    induction j with
    | zero => exact ⟨h, b.first h hy⟩
    | succ j ih => exact ⟨ih.2, b.step j ih.1 ih.2⟩
  exact fun j ↦ (pair j).1

/-- The Lagrange estimate forces a non-negligible moment even if the cardinality changes. -/
theorem not_all_small (h : ∀ j < k, b.scale.Small (fun n ↦ b.M j n 0)) : False := by
  have he : ∀ᶠ n in atTop, ∀ j ∈ Finset.range k, ‖b.M j n 0‖ ≤ b.scale.t n ^ (k + 1) :=
    (eventually_all_finset _).mpr fun j hj ↦ h j (Finset.mem_range.mp hj) (k + 1)
  have ht := b.scale.lim.const_mul ((k : ℝ) * 2 ^ k)
  rw [mul_zero] at ht
  obtain ⟨n, hm, hn⟩ := (he.and (ht.eventually (gt_mem_nhds zero_lt_one))).exists
  let a := b.a n
  let t := b.scale.t n
  have hc : a.J.card ≤ k := b.card n
  have hp : 0 < t := b.scale.pos n
  have ht1 : t ≤ 1 := by
    change 1 / a.lam ≤ 1
    exact (div_le_one a.pos).mpr a.large
  have hbound : ∀ p ∈ a.J, ‖a.c p‖ ≤ 2 ^ k * t := by
    intro p hpJ
    have hw : ‖a.wave p 0‖ = ‖a.c p‖ := by
      simpa using a.norm_wave_real p (x := 0) (by norm_num)
    have hcoeff := Moments.coeff_bound a.J (fun q ↦ a.wave q 0) a.node t (t ^ (k + 1))
      (fun q hq ↦ (a.norm_node hq).le) (fun _ _ _ _ hne ↦ a.node_sep hne) hp.le
      (fun j hj ↦ hm j (Finset.mem_range.mpr (hj.trans_le hc))) hpJ
    rw [hw] at hcoeff
    have hcard : a.J.card - 1 ≤ k := by omega
    apply le_of_mul_le_mul_right _ (pow_pos hp k)
    calc
      ‖a.c p‖ * t ^ k ≤ ‖a.c p‖ * t ^ (a.J.card - 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp.le ht1 hcard) (norm_nonneg _)
      _ ≤ 2 ^ (a.J.card - 1) * t ^ (k + 1) := hcoeff
      _ ≤ 2 ^ k * t ^ (k + 1) := by gcongr; norm_num
      _ = 2 ^ k * t * t ^ k := by ring
  have hsum := Finset.sum_le_sum hbound
  rw [a.normalized, Finset.sum_const, nsmul_eq_mul] at hsum
  apply hn.not_ge
  calc
    1 ≤ (a.J.card : ℝ) * (2 ^ k * t) := hsum
    _ ≤ (k : ℝ) * (2 ^ k * t) := by gcongr
    _ = _ := by change _ = _ * t; ring

/-- If the trace decays faster than any power, the normal component cannot do so. -/
theorem recover (h : b.scale.Flat (b.M 0)) (hy : b.scale.Flat (fun n ↦ (b.a n).Y)) :
    False :=
  b.not_all_small fun j _ ↦ (b.moments_flat h hy j).zero

end Family
end P256.ClaimII
