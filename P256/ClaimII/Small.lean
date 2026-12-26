module

public import Mathlib

@[expose] public section

/-!
# Small traces in the proof of Claim II

Along a hypothetical sequence of counterexamples, the scale is the reciprocal radius.
We only test traces along real sequences tending to zero. This permits finite differences
of any fixed polynomially small step without keeping track of nested intervals.
-/

noncomputable section

open Filter Topology Metric Complex

namespace P256.ClaimII

/-- A positive scale tending to zero, usually the reciprocal frequency. -/
structure Scale where
  t : ℕ → ℝ
  pos : ∀ n, 0 < t n
  lim : Tendsto t atTop (𝓝 0)

/-- Holomorphic and uniformly bounded on a common neighborhood of zero. -/
def Controlled (f : ℕ → ℂ → ℂ) : Prop :=
  ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ n z, ‖z‖ < r → DifferentiableAt ℂ (f n) z ∧ ‖f n z‖ ≤ C

namespace Scale

variable {s : Scale} {f g : ℕ → ℂ} {F G : ℕ → ℂ → ℂ}

/-- Decay faster than every power of the scale. -/
def Small (s : Scale) (f : ℕ → ℂ) : Prop :=
  ∀ d : ℕ, ∀ᶠ n in atTop, ‖f n‖ ≤ s.t n ^ d

/-- Test the restriction of the trace to the real axis near zero. -/
def Flat (s : Scale) (F : ℕ → ℂ → ℂ) : Prop :=
  ∀ x : ℕ → ℝ, Tendsto x atTop (𝓝 0) → s.Small (fun n ↦ F n (x n))

lemma absorb (s : Scale) (C : ℝ) : ∀ᶠ n in atTop, C * s.t n ≤ 1 :=
  (show Tendsto (fun n ↦ C * s.t n) atTop (𝓝 0) by
    simpa using s.lim.const_mul C).eventually (ge_mem_nhds zero_lt_one)

lemma Small.mono (hf : s.Small f) (h : ∀ᶠ n in atTop, ‖g n‖ ≤ ‖f n‖) : s.Small g := by
  intro d
  filter_upwards [hf d, h] with n hn hgn using hgn.trans hn

lemma Small.congr (hf : s.Small f) (h : ∀ᶠ n in atTop, f n = g n) : s.Small g :=
  hf.mono (h.mono fun _ he ↦ le_of_eq (congrArg norm he.symm))

lemma Small.sub (hf : s.Small f) (hg : s.Small g) : s.Small (fun n ↦ f n - g n) := by
  intro d
  filter_upwards [hf (d + 1), hg (d + 1), s.absorb 2] with n h₁ h₂ h₃
  have ht := s.pos n
  calc
    ‖f n - g n‖ ≤ ‖f n‖ + ‖g n‖ := norm_sub_le _ _
    _ ≤ s.t n ^ (d + 1) + s.t n ^ (d + 1) := add_le_add h₁ h₂
    _ = 2 * s.t n * s.t n ^ d := by ring
    _ ≤ 1 * s.t n ^ d := by gcongr
    _ = _ := one_mul _

lemma Small.mul_left (hf : s.Small f) {C : ℝ} (hg : ∀ᶠ n in atTop, ‖g n‖ ≤ C) :
    s.Small (fun n ↦ g n * f n) := by
  intro d
  filter_upwards [hf (d + 1), hg, s.absorb C] with n h₁ h₂ h₃
  have ht := s.pos n
  calc
    ‖g n * f n‖ = ‖g n‖ * ‖f n‖ := norm_mul _ _
    _ ≤ C * s.t n ^ (d + 1) := mul_le_mul h₂ h₁ (norm_nonneg _) ((norm_nonneg _).trans h₂)
    _ = C * s.t n * s.t n ^ d := by ring
    _ ≤ 1 * s.t n ^ d := by gcongr
    _ = _ := one_mul _

lemma Small.cancel (hf : s.Small (fun n ↦ g n * f n)) (k : ℕ)
    (hg : ∀ᶠ n in atTop, s.t n ^ k ≤ ‖g n‖) : s.Small f := by
  intro d
  filter_upwards [hf (k + d), hg] with n hn hgn
  rw [norm_mul, pow_add] at hn
  exact le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_right hgn (norm_nonneg _)).trans hn)
    (pow_pos (s.pos n) k)

lemma Small.of_pow {k : ℕ} (hk : k ≠ 0) (hf : s.Small (fun n ↦ f n ^ k)) : s.Small f := by
  intro d
  filter_upwards [hf (d * k)] with n hn
  rw [norm_pow, pow_mul] at hn
  exact le_of_pow_le_pow_left₀ hk (pow_nonneg (s.pos n).le d) hn

lemma Flat.zero (h : s.Flat F) : s.Small (fun n ↦ F n 0) := by
  simpa using h _ (tendsto_const_nhds (x := (0 : ℝ)))

lemma Flat.sub (h : s.Flat F) (hg : s.Flat G) : s.Flat (fun n z ↦ F n z - G n z) :=
  fun x hx ↦ (h x hx).sub (hg x hx)

end Scale

variable {F G : ℕ → ℂ → ℂ}

lemma Controlled.deriv (h : Controlled F) : Controlled (fun n ↦ deriv (F n)) := by
  obtain ⟨r, C, hr, hC, hF⟩ := h
  refine ⟨r / 2, C / (r / 2), by positivity, by positivity, ?_⟩
  intro n z hz
  have hd : DifferentiableOn ℂ (F n) (ball 0 r) :=
    fun w hw ↦ (hF n w (mem_ball_zero_iff.mp hw)).1.differentiableWithinAt
  have hs : closedBall z (r / 2) ⊆ ball (0 : ℂ) r := by
    intro w hw
    have := dist_triangle w z 0
    rw [dist_zero_right, dist_zero_right] at this
    exact mem_ball_zero_iff.mpr (by linarith [mem_closedBall.mp hw])
  refine ⟨(hd.deriv isOpen_ball).differentiableAt
    (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (by linarith))), ?_⟩
  exact norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos hr) (hd.diffContOnCl_ball hs)
    fun w hw ↦ (hF n w (mem_ball_zero_iff.mp (hs (sphere_subset_closedBall hw)))).2

lemma Controlled.along (h : Controlled F) {x : ℕ → ℝ} (hx : Tendsto x atTop (𝓝 0)) :
    ∃ C : ℝ, ∀ᶠ n in atTop, ‖F n (x n)‖ ≤ C := by
  obtain ⟨r, C, hr, _, hF⟩ := h
  refine ⟨C, ?_⟩
  filter_upwards [hx.eventually (ball_mem_nhds _ hr)] with n hn
  exact (hF n _ (by simpa using mem_ball_zero_iff.mp hn)).2

lemma Scale.Flat.mul_left {s : Scale} (h : s.Flat F) (hg : Controlled G) :
    s.Flat (fun n z ↦ G n z * F n z) := by
  intro x hx
  obtain ⟨_, hb⟩ := hg.along hx
  exact (h x hx).mul_left hb

/-- A first difference with a quadratic error, using two applications of the mean
value inequality on the same closed ball. -/
lemma slope_estimate {f : ℂ → ℂ} {z w : ℂ} {C h : ℝ} (hh : 0 < h) (hw : ‖w - z‖ = h)
    (hd : ∀ u ∈ closedBall z h, DifferentiableAt ℂ f u)
    (hd' : ∀ u ∈ closedBall z h, DifferentiableAt ℂ (deriv f) u)
    (hC : 0 ≤ C) (hb : ∀ u ∈ closedBall z h, ‖deriv (deriv f) u‖ ≤ C)
    (hz : ‖f z‖ ≤ h ^ 2) (hw' : ‖f w‖ ≤ h ^ 2) : ‖deriv f z‖ ≤ (2 + C) * h := by
  have hc := convex_closedBall z h
  have hz' := mem_closedBall_self (x := z) hh.le
  have hwm : w ∈ closedBall z h := mem_closedBall.mpr (by rw [dist_eq_norm, hw])
  have hu : ∀ u ∈ closedBall z h, ‖deriv f u - deriv f z‖ ≤ C * h := by
    intro u hmem
    refine (hc.norm_image_sub_le_of_norm_deriv_le hd' hb hz' hmem).trans ?_
    exact mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using mem_closedBall.mp hmem) hC
  have herr := hc.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u ↦ f u - u * deriv f z) (f' := fun u ↦ deriv f u - deriv f z)
    (fun u hm ↦ by
      simpa only [one_mul, Pi.sub_def] using ((hd u hm).hasDerivAt.sub
        ((hasDerivAt_id' u).mul_const (deriv f z))).hasDerivWithinAt)
    hu hz' hwm
  rw [hw] at herr
  apply le_of_mul_le_mul_right _ hh
  calc
    ‖deriv f z‖ * h = ‖(f w - f z) - ((f w - w * deriv f z) - (f z - z * deriv f z))‖ := by
      rw [show f w - f z - (f w - w * deriv f z - (f z - z * deriv f z)) =
        deriv f z * (w - z) by ring, norm_mul, hw]
    _ ≤ ‖f w - f z‖ + ‖(f w - w * deriv f z) - (f z - z * deriv f z)‖ := norm_sub_le _ _
    _ ≤ (2 + C) * h * h := by linarith [norm_sub_le (f w) (f z)]

/-- Differentiation preserves rapid decay of a controlled family on the real axis. -/
theorem Scale.Flat.deriv {s : Scale} (h : s.Flat F) (hF : Controlled F) :
    s.Flat (fun n ↦ deriv (F n)) := by
  have hF' := hF.deriv
  have hF'' := hF'.deriv
  obtain ⟨r, _, hr, _, h₀⟩ := hF
  obtain ⟨r', _, hr', _, h₁⟩ := hF'
  obtain ⟨r'', C, hr'', hC, h₂⟩ := hF''
  intro x hx d
  let a := fun n ↦ s.t n ^ (d + 1)
  have ha : Tendsto a atTop (𝓝 0) := by simpa [a] using s.lim.pow (d + 1)
  have hx' : Tendsto (fun n ↦ x n + a n) atTop (𝓝 0) := by simpa using hx.add ha
  have hl : Tendsto (fun n ↦ a n + |x n|) atTop (𝓝 0) := by simpa using ha.add hx.abs
  filter_upwards [h x hx ((d + 1) * 2), h _ hx' ((d + 1) * 2),
    hl.eventually (gt_mem_nhds hr), hl.eventually (gt_mem_nhds hr'),
    hl.eventually (gt_mem_nhds hr''), s.absorb (2 + C)] with n h₃ h₄ hb hb' hb'' hc
  rw [pow_mul] at h₃ h₄
  have hu : ∀ u ∈ closedBall (x n : ℂ) (a n), ‖u‖ ≤ a n + |x n| := by
    intro u hm
    have := dist_triangle u (x n : ℂ) 0
    rw [dist_zero_right, dist_zero_right, norm_real, Real.norm_eq_abs] at this
    exact this.trans (add_le_add_left (mem_closedBall.mp hm) _)
  have hp := pow_pos (s.pos n) (d + 1)
  have hstep : ‖((x n + a n : ℝ) : ℂ) - (x n : ℂ)‖ = a n := by
    simp [abs_of_pos (show 0 < a n from hp)]
  have he := slope_estimate (f := F n) hp hstep
    (fun u hm ↦ (h₀ n u ((hu u hm).trans_lt hb)).1)
    (fun u hm ↦ (h₁ n u ((hu u hm).trans_lt hb')).1) hC
    (fun u hm ↦ (h₂ n u ((hu u hm).trans_lt hb'')).2) h₃ h₄
  refine he.trans ?_
  rw [pow_succ, mul_left_comm, mul_comm]
  exact mul_le_of_le_one_left (pow_nonneg (s.pos n).le _) hc

lemma Controlled.const (a : ℂ) : Controlled (fun _ _ ↦ a) :=
  ⟨1, ‖a‖, zero_lt_one, norm_nonneg _, fun _ _ _ ↦ ⟨differentiableAt_const _, le_rfl⟩⟩

lemma Controlled.mul (h : Controlled F) (hg : Controlled G) :
    Controlled (fun n z ↦ F n z * G n z) := by
  obtain ⟨r, A, hr, hA, hf⟩ := h
  obtain ⟨s, B, hs, hB, hg⟩ := hg
  refine ⟨min r s, A * B, lt_min hr hs, by positivity, ?_⟩
  intro n z hz
  obtain ⟨hd, ha⟩ := hf n z (lt_min_iff.mp hz).1
  obtain ⟨hd', hb⟩ := hg n z (lt_min_iff.mp hz).2
  exact ⟨hd.mul hd', by rw [norm_mul]; gcongr⟩

lemma Controlled.sub (h : Controlled F) (hg : Controlled G) :
    Controlled (fun n z ↦ F n z - G n z) := by
  obtain ⟨r, A, hr, hA, hf⟩ := h
  obtain ⟨s, B, hs, hB, hg⟩ := hg
  refine ⟨min r s, A + B, lt_min hr hs, by positivity, ?_⟩
  intro n z hz
  obtain ⟨hd, ha⟩ := hf n z (lt_min_iff.mp hz).1
  obtain ⟨hd', hb⟩ := hg n z (lt_min_iff.mp hz).2
  exact ⟨hd.sub hd', (norm_sub_le _ _).trans (add_le_add ha hb)⟩

lemma Controlled.add (h : Controlled F) (hg : Controlled G) :
    Controlled (fun n z ↦ F n z + G n z) := by
  simpa only [zero_sub, sub_neg_eq_add] using h.sub ((Controlled.const 0).sub hg)

lemma Scale.Small.add {s : Scale} {f g : ℕ → ℂ} (h : s.Small f) (hg : s.Small g) :
    s.Small (fun n ↦ f n + g n) := by
  have hn : s.Small (fun n ↦ -g n) := hg.mono (Eventually.of_forall fun n ↦ (norm_neg _).le)
  simpa only [sub_neg_eq_add] using h.sub hn

lemma Scale.Flat.add {s : Scale} (h : s.Flat F) (hg : s.Flat G) :
    s.Flat (fun n z ↦ F n z + G n z) :=
  fun x hx ↦ (h x hx).add (hg x hx)

lemma Scale.Flat.mul_right {s : Scale} (h : s.Flat F) (hg : Controlled G) :
    s.Flat (fun n z ↦ F n z * G n z) := by
  simpa only [mul_comm] using h.mul_left hg

end P256.ClaimII
