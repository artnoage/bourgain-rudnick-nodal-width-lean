module

public import P256.ClaimII.Curvature

@[expose] public section

/-!
# Reduction of the original uniform Claim II to the curvature polynomial

Failure of the exact quantifiers in `Assembly.ClaimII` provides a sequence with radii
at least n+1 and traces bounded by λ⁻ⁿ. No compactness or choice of a limiting frame
is required. The remaining task is to propagate flatness to the polynomial K.
-/

noncomputable section

open Complex Filter Topology Metric

namespace P256.ClaimII

theorem bad_family (h : ¬ Assembly.ClaimII) :
    ∃ k : ℕ, ∃ b : Family k, b.scale.Flat (b.M 0) := by
  unfold Assembly.ClaimII at h
  push Not at h
  obtain ⟨k, hk⟩ := h
  have pick : ∀ n : ℕ, ∃ a : Data, (n : ℝ) ≤ a.lam ∧ a.J.card ≤ k ∧
      ∀ z : ℂ, ‖z‖ ≤ 2 → ‖a.moment 0 z‖ ≤ (1 / a.lam) ^ n := by
    intro n
    obtain ⟨l, hl, φ, sg, hs, J, hJ, hp, hc, c, hn, H, hh, hb, hr, hq, ht⟩ :=
      hk n (n + 1)
    let a : Data := ⟨l, by linarith, φ, sg, hs, J, hp, hc, c, hn, H, hh, hb, hr, hq⟩
    refine ⟨a, show (n : ℝ) ≤ l by linarith, hJ, ?_⟩
    intro z hz
    rw [a.moment_zero, one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg a.pos.le]
    exact (ht z hz).le
  choose a hl hcard htrace using pick
  let b : Family k := ⟨a, hcard, tendsto_atTop_mono hl tendsto_natCast_atTop_atTop⟩
  refine ⟨k, b, ?_⟩
  intro x hx d
  filter_upwards [eventually_ge_atTop d,
    hx.eventually (ball_mem_nhds _ (by norm_num : (0 : ℝ) < 2))] with n hn hx'
  have hz : ‖(x n : ℂ)‖ < 2 := by simpa using mem_ball_zero_iff.mp hx'
  have ht := (div_le_one (a n).pos).mpr (a n).large
  exact (htrace n _ hz.le).trans (pow_le_pow_of_le_one (b.scale.pos n).le ht hn)

/-- Apply the exact curvature obstruction to the full statement of Claim II. -/
theorem claimII_of_curvature (h : ∀ {k : ℕ} (b : Family k), b.scale.Flat (b.M 0) →
    b.scale.Flat (fun n ↦ (b.a n).K)) : Assembly.ClaimII := by
  by_contra hf
  obtain ⟨_, b, ht⟩ := bad_family hf
  exact b.obstruction ht (h b ht)

end P256.ClaimII
