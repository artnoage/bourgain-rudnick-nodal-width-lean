module

public import P256.Challenge
public import P256.Sanity

@[expose] public section

/-!
# Auxiliary lemmas for `Assembly.lean` (sorry-free)

Elementary facts used by the assembly `CG + Claim I + Claim II ⇒ Conjecture 1`:
`λ ≥ 1` for a nonzero eigenfunction, exponential decay against powers,
thresholds in `λ`, and the angle bound `cos x ≥ 1 - δ ⇒ |x| ≤ π √(δ/2)`.
-/

noncomputable section

open Real Set Complex Filter Topology

namespace P256.Assembly

/-- A nonzero eigenfunction forces `λ ≥ 1`. -/
lemma one_le_lam {lam : ℝ} (hlam : 0 < lam) {a : ℤ × ℤ → ℂ}
    (hne : ∃ x, eigenfn lam a x ≠ 0) : 1 ≤ lam := by
  obtain ⟨x, hx⟩ := hne
  have hne' : (freqs lam).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hx; simp [eigenfn, h]
  obtain ⟨ξ, hξ⟩ := hne'
  have h := (mem_freqs hlam.le ξ).mp hξ
  have hint : (1:ℤ) ≤ ξ.1 ^ 2 + ξ.2 ^ 2 := by
    by_contra hc
    push Not at hc
    have h1 : ξ.1 ^ 2 + ξ.2 ^ 2 = 0 := by nlinarith [sq_nonneg ξ.1, sq_nonneg ξ.2]
    have h2 : (ξ.1 : ℝ) ^ 2 + (ξ.2 : ℝ) ^ 2 = 0 := by exact_mod_cast h1
    rw [h] at h2
    nlinarith
  have : (1:ℝ) ≤ lam ^ 2 := by rw [← h]; exact_mod_cast hint
  nlinarith

/-- `λ^r` exceeds any constant for large `λ` (`r > 0`). -/
lemma rpow_large (r M : ℝ) (hr : 0 < r) : ∃ lam₀ : ℝ, 1 ≤ lam₀ ∧ ∀ lam, lam₀ ≤ lam → M ≤ lam ^ r := by
  refine ⟨max 1 ((max M 1) ^ (1 / r)), le_max_left _ _, fun lam hlam => ?_⟩
  have h1 : (max M 1) ^ (1 / r) ≤ lam := le_trans (le_max_right _ _) hlam
  have h0 : 0 ≤ (max M 1) ^ (1 / r) := Real.rpow_nonneg (by positivity) _
  calc M ≤ max M 1 := le_max_left _ _
    _ = ((max M 1) ^ (1 / r)) ^ r := by
        rw [← Real.rpow_mul (by positivity), one_div, inv_mul_cancel₀ hr.ne', Real.rpow_one]
    _ ≤ lam ^ r := Real.rpow_le_rpow h0 h1 hr.le

/-- Exponential decay beats every power. -/
lemma decay (ε C : ℝ) (hε : 0 < ε) : ∃ lam₀ : ℝ, ∀ lam : ℝ, lam₀ ≤ lam →
    Real.exp (-((lam ^ (ε / 32)) ^ (1 / 3 : ℝ))) < lam ^ (-C) := by
  have hr : (0:ℝ) < ε / 96 := by positivity
  have hlo := (isLittleO_log_rpow_atTop hr).bound (c := 1 / (|C| + 1)) (by positivity)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hlo
  refine ⟨max N 1, fun lam hlam => ?_⟩
  have hlam1 : 1 ≤ lam := le_trans (le_max_right _ _) hlam
  have hlam0 : 0 < lam := by linarith
  have hb := hN lam (le_trans (le_max_left _ _) hlam)
  have e1 : (lam ^ (ε / 32)) ^ (1 / 3 : ℝ) = lam ^ (ε / 96) := by
    rw [← Real.rpow_mul hlam0.le]; congr 1; ring
  rw [e1, show lam ^ (-C) = Real.exp (Real.log lam * (-C)) from Real.rpow_def_of_pos hlam0 _,
    Real.exp_lt_exp]
  have hpos : 0 < lam ^ (ε / 96) := Real.rpow_pos_of_pos hlam0 _
  have hlog : 0 ≤ Real.log lam := Real.log_nonneg hlam1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlog, abs_of_pos hpos] at hb
  have hC : C * Real.log lam ≤ |C| * Real.log lam :=
    mul_le_mul_of_nonneg_right (le_abs_self C) hlog
  have h2 : |C| * Real.log lam ≤ |C| / (|C| + 1) * lam ^ (ε / 96) := by
    have := mul_le_mul_of_nonneg_left hb (abs_nonneg C)
    calc |C| * Real.log lam ≤ |C| * (1 / (|C| + 1) * lam ^ (ε / 96)) := this
      _ = |C| / (|C| + 1) * lam ^ (ε / 96) := by ring
  have h3 : |C| / (|C| + 1) * lam ^ (ε / 96) < lam ^ (ε / 96) := by
    have : |C| / (|C| + 1) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    nlinarith
  linarith

/-- If `|x| ≤ π` and `cos x ≥ 1 - δ` then `x² ≤ π² δ / 2`. -/
lemma sq_le_of_cos_ge {x δ : ℝ} (hx : |x| ≤ π) (h : 1 - δ ≤ Real.cos x) :
    x ^ 2 ≤ π ^ 2 * δ / 2 := by
  have hc : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
    have h1 := Real.cos_sq (x / 2)
    have h2 := Real.sin_sq_add_cos_sq (x / 2)
    rw [show 2 * (x / 2) = x by ring] at h1
    linarith
  have hx2 : |x / 2| ≤ π / 2 := by rw [abs_div, abs_two]; linarith
  have key : 2 / π * |x / 2| ≤ |Real.sin (x / 2)| := by
    rcases le_total 0 (x / 2) with h0 | h0
    · rw [abs_of_nonneg h0] at hx2 ⊢
      exact (Real.mul_le_sin h0 hx2).trans (le_abs_self _)
    · rw [abs_of_nonpos h0] at hx2 ⊢
      have h' : 0 ≤ -(x / 2) := by linarith
      have := Real.mul_le_sin h' hx2
      rw [Real.sin_neg] at this
      exact this.trans (neg_le_abs _)
  have hpi := Real.pi_pos
  have k2 : (2 / π * |x / 2|) ^ 2 ≤ Real.sin (x / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (x / 2))]
    exact pow_le_pow_left₀ (by positivity) key 2
  have e : (2 / π * |x / 2|) ^ 2 = x ^ 2 / π ^ 2 := by
    rw [mul_pow, sq_abs]; field_simp
  rw [e] at k2
  have : x ^ 2 / π ^ 2 ≤ δ / 2 := by nlinarith
  rw [div_le_iff₀ (by positivity)] at this
  linarith

/-- On a wide arc, `κ/(2πλ) ≥ λ^{-3}` once `λ ≥ 4π²`. -/
lemma kappa_bound {lam κ ℓ ε : ℝ} (hlam : 4 * π ^ 2 ≤ lam) (hlam1 : 1 ≤ lam) (hℓ0 : 0 < ℓ)
    (hℓ1 : ℓ < 1) (hκ : 0 < κ) (hε : 0 ≤ ε) (hW : lam ^ ε ≤ 2 * π * lam * κ * ℓ ^ 2) :
    lam ^ (-3 : ℝ) ≤ κ / (2 * π * lam) := by
  have hlam0 : 0 < lam := by linarith
  have hpi := Real.pi_pos
  have h1 : 1 ≤ lam ^ ε := Real.one_le_rpow hlam1 hε
  have hA : 1 ≤ 2 * π * lam * κ := by
    have : 2 * π * lam * κ * ℓ ^ 2 ≤ 2 * π * lam * κ := by
      have : ℓ ^ 2 ≤ 1 := by nlinarith
      have h0 : 0 ≤ 2 * π * lam * κ := by positivity
      nlinarith
    linarith
  rw [Real.rpow_neg hlam0.le, show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast,
    ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have h2 : 2 * π * lam * (2 * π) ≤ lam ^ 2 := by nlinarith
  have h3 : κ * lam ^ 3 * (2 * π) = (2 * π * lam * κ) * lam ^ 2 := by ring
  nlinarith

/-- `T^{-1/2} ≤ 1/4` for `T ≥ 16`. -/
lemma Tpow_le {T : ℝ} (hT : 16 ≤ T) : T ^ (-(1 / 2) : ℝ) ≤ 1 / 4 := by
  have hT0 : 0 < T := by linarith
  rw [Real.rpow_neg hT0.le, ← Real.sqrt_eq_rpow]
  have h4 : (4:ℝ) ≤ Real.sqrt T := by
    rw [show (4:ℝ) = Real.sqrt 16 by
      rw [show (16:ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hT
  rw [inv_le_comm₀ (by linarith) (by norm_num)]
  norm_num; linarith

/-- The cap `ω_X ≥ 1 - 2T^{-1/2}`, `T = λ^{ε/32}`, holds at most `B` lattice
points of the circle, by the Cilleruelo–Granville bound at exponent `ε/256`. -/
lemma cap_card (hCG : CGBound) (ε : ℝ) (hε : 0 < ε) : ∃ B : ℕ, ∃ lam₀ : ℝ, ∀ lam : ℝ,
    lam₀ ≤ lam → ∀ (φ : ℝ) (J : Finset (ℤ × ℤ)), (∀ p ∈ J, p ∈ freqs lam) →
    (∀ p ∈ J, 1 - 2 * (lam ^ (ε / 32)) ^ (-(1 / 2) : ℝ) ≤
      (Real.cos φ * p.1 - Real.sin φ * p.2) / lam) → J.card ≤ B := by
  obtain ⟨B, hB⟩ := hCG (ε / 256) (by positivity)
  obtain ⟨lam₀, hlam₀1, hlam₀⟩ := rpow_large (ε / 256) (2 * π) (by positivity)
  refine ⟨B, lam₀, fun lam hlam φ J hJ hcap => ?_⟩
  have hlam1 : 1 ≤ lam := le_trans hlam₀1 hlam
  have hlam0 : 0 < lam := by linarith
  have hpi := Real.pi_pos
  set ψ₀ : ℝ := π * lam ^ (-(ε / 128)) with hψ₀
  have hψ₀0 : 0 ≤ ψ₀ := by positivity
  have hδ : 2 * (lam ^ (ε / 32)) ^ (-(1 / 2) : ℝ) = 2 * lam ^ (-(ε / 64)) := by
    rw [← Real.rpow_mul hlam0.le]; congr 2; ring
  have hψ₀sq : ψ₀ ^ 2 = π ^ 2 * lam ^ (-(ε / 64)) := by
    rw [hψ₀, mul_pow]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul hlam0.le]
    congr 1; push_cast; ring
  set a := -φ - ψ₀ with ha
  set L := 2 * ψ₀ * lam with hL
  have hL0 : 0 ≤ L := by positivity
  have hLle : L ≤ lam ^ (1 - ε / 256) := by
    have e : (1 - ε / 256) = ε / 256 + (1 + -(ε / 128)) := by ring
    rw [e, Real.rpow_add hlam0, Real.rpow_add hlam0, Real.rpow_one]
    have h2 := hlam₀ lam hlam
    have h3 : 0 ≤ lam * lam ^ (-(ε / 128)) := by positivity
    have : L = 2 * π * (lam * lam ^ (-(ε / 128))) := by rw [hL, hψ₀]; ring
    rw [this]
    exact mul_le_mul_of_nonneg_right h2 h3
  obtain ⟨hfin, hcd⟩ := hB lam hlam0 a L hL0 hLle
  have hsub : (↑J : Set (ℤ × ℤ)) ⊆ {p : ℤ × ℤ | ∃ t ∈ Set.Icc a (a + L / lam),
      (p.1 : ℝ) = lam * Real.cos t ∧ (p.2 : ℝ) = lam * Real.sin t} := by
    intro p hp
    have hpJ : p ∈ J := hp
    have hpc := (mem_freqs hlam0.le p).mp (hJ p hpJ)
    set z : ℂ := ⟨(p.1 : ℝ), (p.2 : ℝ)⟩ with hz
    have hz2 : ‖z‖ ^ 2 = lam ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [hz]
      nlinarith [hpc]
    have hzn : ‖z‖ = lam := (pow_left_inj₀ (norm_nonneg _) hlam0.le (by norm_num)).mp hz2
    set t₀ := Complex.arg z with ht₀
    have hc : lam * Real.cos t₀ = p.1 := by rw [← hzn]; exact Complex.norm_mul_cos_arg z
    have hs : lam * Real.sin t₀ = p.2 := by rw [← hzn]; exact Complex.norm_mul_sin_arg z
    have hcos : 1 - 2 * lam ^ (-(ε / 64)) ≤ Real.cos (t₀ + φ) := by
      have h := hcap p hpJ
      rw [hδ, ← hc, ← hs] at h
      have e : (Real.cos φ * (lam * Real.cos t₀) - Real.sin φ * (lam * Real.sin t₀)) / lam =
          Real.cos (t₀ + φ) := by
        rw [Real.cos_add]; field_simp
      rw [e] at h; exact h
    set x := toIocMod Real.two_pi_pos (-π) (t₀ + φ) with hx
    set k := toIocDiv Real.two_pi_pos (-π) (t₀ + φ) with hk
    have hxk : x + k • (2 * π) = t₀ + φ := toIocMod_add_toIocDiv_zsmul _ _ _
    rw [zsmul_eq_mul] at hxk
    have hxI := toIocMod_mem_Ioc Real.two_pi_pos (-π) (t₀ + φ)
    rw [← hx] at hxI
    have hcx : Real.cos x = Real.cos (t₀ + φ) := by
      rw [← hxk, Real.cos_add_int_mul_two_pi]
    have hxabs : |x| ≤ π := abs_le.mpr ⟨by linarith [hxI.1], by linarith [hxI.2]⟩
    have hx2 := sq_le_of_cos_ge hxabs (hcx ▸ hcos)
    have hxle : |x| ≤ ψ₀ := by
      by_contra hcon
      push Not at hcon
      have : ψ₀ ^ 2 < x ^ 2 := by
        rw [← sq_abs x]; exact pow_lt_pow_left₀ hcon hψ₀0 (by norm_num)
      rw [hψ₀sq] at this
      linarith
    have hLl : L / lam = 2 * ψ₀ := by rw [hL]; field_simp
    refine ⟨x - φ, ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [ha]; linarith [(abs_le.mp hxle).1]
    · rw [hLl, ha]; linarith [(abs_le.mp hxle).2]
    · have e : x - φ = t₀ - (k : ℝ) * (2 * π) := by linarith
      rw [e, Real.cos_sub_int_mul_two_pi, hc]
    · have e : x - φ = t₀ - (k : ℝ) * (2 * π) := by linarith
      rw [e, Real.sin_sub_int_mul_two_pi, hs]
  calc J.card = (↑J : Set (ℤ × ℤ)).ncard := (Set.ncard_coe_finset J).symm
    _ ≤ _ := Set.ncard_le_ncard hsub hfin
    _ ≤ B := hcd

end P256.Assembly
