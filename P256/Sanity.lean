module

public import P256.Challenge

@[expose] public section

/-!
# Sanity checks on the definitions of `Challenge.lean` (sorry-free)

* `mem_freqs`: the box in `freqs` captures all of `ℰ_λ`.
* `width_le`: for a regular arc, a strip of width `κℓ²/2` encloses the arc
  by Taylor’s estimate, with no one-sidedness assumption on the arc;
  hence `stripWidths` is nonempty and bounded below, so `width` is a genuine
  infimum, `0 ≤ width ≤ κℓ²/2 < 1/4`.
-/

noncomputable section

open Real Set Complex

namespace P256

lemma mem_freqs {lam : ℝ} (hlam : 0 ≤ lam) (ξ : ℤ × ℤ) :
    ξ ∈ freqs lam ↔ (ξ.1 : ℝ) ^ 2 + (ξ.2 : ℝ) ^ 2 = lam ^ 2 := by
  classical
  simp only [freqs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    have hc : (lam : ℝ) ≤ (⌈lam⌉ : ℝ) := Int.le_ceil lam
    have b1 : |(ξ.1 : ℝ)| ≤ lam := by
      apply abs_le_of_sq_le_sq' _ hlam |>.elim (fun h1 h2 => abs_le.mpr ⟨h1, h2⟩)
      nlinarith [sq_nonneg (ξ.2 : ℝ)]
    have b2 : |(ξ.2 : ℝ)| ≤ lam := by
      apply abs_le_of_sq_le_sq' _ hlam |>.elim (fun h1 h2 => abs_le.mpr ⟨h1, h2⟩)
      nlinarith [sq_nonneg (ξ.1 : ℝ)]
    rw [abs_le] at b1 b2
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · have : ((-⌈lam⌉ : ℤ) : ℝ) ≤ ξ.1 := by push_cast; linarith
      exact_mod_cast this
    · have : (ξ.1 : ℝ) ≤ ((⌈lam⌉ : ℤ) : ℝ) := by linarith
      exact_mod_cast this
    · have : ((-⌈lam⌉ : ℤ) : ℝ) ≤ ξ.2 := by push_cast; linarith
      exact_mod_cast this
    · have : (ξ.2 : ℝ) ≤ ((⌈lam⌉ : ℤ) : ℝ) := by linarith
      exact_mod_cast this

/-- Tangent-line inequality for a function with nonnegative second derivative. -/
lemma tangent_le {F F' F'' : ℝ → ℝ} {a b m s : ℝ}
    (hF : ∀ x ∈ Icc a b, HasDerivAt F (F' x) x)
    (hF' : ∀ x ∈ Icc a b, HasDerivAt F' (F'' x) x)
    (hpos : ∀ x ∈ Icc a b, 0 ≤ F'' x) (hm : m ∈ Icc a b) (hs : s ∈ Icc a b) :
    F m + F' m * (s - m) ≤ F s := by
  have hconv : ConvexOn ℝ (Icc a b) F := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _) (f' := F') (f'' := F'')
    · intro x hx; exact (hF x hx).continuousAt.continuousWithinAt
    · intro x hx; exact (hF x (interior_subset hx)).hasDerivWithinAt
    · intro x hx; exact (hF' x (interior_subset hx)).hasDerivWithinAt
    · intro x hx; exact hpos x (interior_subset hx)
  rcases lt_trichotomy m s with h | h | h
  · have := hconv.le_slope_of_hasDerivAt hm hs h (hF m hm)
    rw [slope_def_field, le_div_iff₀ (by linarith)] at this
    linarith
  · subst h; simp
  · have := hconv.slope_le_of_hasDerivAt hs hm h (hF m hm)
    rw [slope_def_field, div_le_iff₀ (by linarith)] at this
    linarith

/-- The rotation of a vector of `ℝ²` by `π/2`. -/
def rot (t : E2) : E2 := !₂[-(t 1), t 0]

lemma norm_rot (t : E2) : ‖rot t‖ = ‖t‖ := by
  simp [rot, EuclideanSpace.norm_eq, Fin.sum_univ_two, add_comm]

lemma inner_rot (t : E2) : inner ℝ t (rot t) = 0 := by
  simp [rot, PiLp.inner_apply, Fin.sum_univ_two]
  ring

/-- For a regular arc, the strip of width `κℓ²/2` around the tangent line at the
midpoint encloses the arc. -/
theorem width_mem {γ : ℝ → E2} {ℓ κ : ℝ} (h : IsRegularArc γ ℓ κ) :
    κ * ℓ ^ 2 / 2 ∈ stripWidths γ ℓ := by
  obtain ⟨hC, hℓ0, _, hunit, hcurv, _⟩ := h
  have hd1 : ∀ σ, HasDerivAt γ (deriv γ σ) σ :=
    fun σ => ((hC.differentiable (by norm_num)) σ).hasDerivAt
  have hC1 : ContDiff ℝ 1 (deriv γ) := (contDiff_succ_iff_deriv.mp hC).2.2
  have hd2 : ∀ σ, HasDerivAt (deriv γ) (deriv (deriv γ) σ) σ :=
    fun σ => ((hC1.differentiable (by norm_num)) σ).hasDerivAt
  set m := ℓ / 2 with hm
  have hmI : m ∈ Icc 0 ℓ := ⟨by linarith, by linarith⟩
  set n₀ := rot (deriv γ m) with hn₀
  have hn₀1 : ‖n₀‖ = 1 := by rw [hn₀, norm_rot, hunit m hmI]
  have hκ : 0 < κ := by
    have := hcurv m hmI; linarith
  -- f(σ) = ⟪γ σ, n₀⟫ and its derivatives
  set f : ℝ → ℝ := fun σ => inner ℝ (γ σ) n₀ with hf
  have hfd : ∀ σ, HasDerivAt f (inner ℝ (deriv γ σ) n₀) σ := by
    intro σ
    have := (hd1 σ).inner ℝ (hasDerivAt_const σ n₀)
    simpa using this
  have hfd2 : ∀ σ, HasDerivAt (fun σ => inner ℝ (deriv γ σ) n₀)
      (inner ℝ (deriv (deriv γ) σ) n₀) σ := by
    intro σ
    have := (hd2 σ).inner ℝ (hasDerivAt_const σ n₀)
    simpa using this
  have hf''b : ∀ σ ∈ Icc 0 ℓ, |inner ℝ (deriv (deriv γ) σ) n₀| ≤ 2 * κ := by
    intro σ hσ
    have := abs_real_inner_le_norm (deriv (deriv γ) σ) n₀
    rw [hn₀1, mul_one] at this
    linarith [(hcurv σ hσ).2]
  have hf'm : inner ℝ (deriv γ m) n₀ = 0 := by rw [hn₀]; exact inner_rot _
  -- two-sided bound |f s - f m| ≤ κ (s - m)²
  have hsq : ∀ σ, HasDerivAt (fun σ => κ * (σ - m) ^ 2) (2 * κ * (σ - m)) σ := by
    intro σ
    have h0 : HasDerivAt (fun σ => σ - m) 1 σ := (hasDerivAt_id' σ).sub_const m
    have := (h0.pow 2).const_mul κ
    convert this using 1; push_cast; ring
  have hsq' : ∀ σ, HasDerivAt (fun σ => 2 * κ * (σ - m)) (2 * κ) σ := by
    intro σ
    have h0 : HasDerivAt (fun σ => σ - m) 1 σ := (hasDerivAt_id' σ).sub_const m
    have := h0.const_mul (2 * κ)
    convert this using 1; ring
  have lower : ∀ s ∈ Icc 0 ℓ, f m ≤ f s + κ * (s - m) ^ 2 := by
    intro s hs
    have := tangent_le (F := fun σ => f σ + κ * (σ - m) ^ 2)
      (F' := fun σ => inner ℝ (deriv γ σ) n₀ + 2 * κ * (σ - m))
      (F'' := fun σ => inner ℝ (deriv (deriv γ) σ) n₀ + 2 * κ)
      (fun x _ => (hfd x).add (hsq x)) (fun x _ => (hfd2 x).add (hsq' x))
      (fun x hx => by have := hf''b x hx; rw [abs_le] at this; linarith) hmI hs
    simp only [hf'm, sub_self] at this
    simpa using this
  have upper : ∀ s ∈ Icc 0 ℓ, f s ≤ f m + κ * (s - m) ^ 2 := by
    intro s hs
    have := tangent_le (F := fun σ => κ * (σ - m) ^ 2 - f σ)
      (F' := fun σ => 2 * κ * (σ - m) - inner ℝ (deriv γ σ) n₀)
      (F'' := fun σ => 2 * κ - inner ℝ (deriv (deriv γ) σ) n₀)
      (fun x _ => (hsq x).sub (hfd x)) (fun x _ => (hsq' x).sub (hfd2 x))
      (fun x hx => by have := hf''b x hx; rw [abs_le] at this; linarith) hmI hs
    simp only [hf'm, sub_self] at this
    simp at this
    linarith
  refine ⟨n₀, hn₀1, f m - κ * ℓ ^ 2 / 4, fun s hs => ?_⟩
  have hsm : (s - m) ^ 2 ≤ ℓ ^ 2 / 4 := by
    obtain ⟨h1, h2⟩ := hs
    nlinarith
  have l := lower s hs
  have u := upper s hs
  constructor
  · show f m - κ * ℓ ^ 2 / 4 ≤ f s
    nlinarith
  · show f s ≤ f m - κ * ℓ ^ 2 / 4 + κ * ℓ ^ 2 / 2
    nlinarith

/-- Every enclosing strip has nonnegative width (the arc is nonempty). -/
lemma stripWidths_nonneg {γ : ℝ → E2} {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    ∀ d ∈ stripWidths γ ℓ, 0 ≤ d := by
  rintro d ⟨u, -, c, hc⟩
  have := hc 0 ⟨le_refl 0, hℓ⟩
  linarith [this.1, this.2]

/-- `width` is a genuine infimum for regular arcs: `0 ≤ width ≤ κℓ²/2`. -/
theorem width_bounds {γ : ℝ → E2} {ℓ κ : ℝ} (h : IsRegularArc γ ℓ κ) :
    0 ≤ width γ ℓ ∧ width γ ℓ ≤ κ * ℓ ^ 2 / 2 := by
  have hmem := width_mem h
  have hℓ : 0 ≤ ℓ := h.2.1.le
  have hbdd : BddBelow (stripWidths γ ℓ) := ⟨0, stripWidths_nonneg hℓ⟩
  exact ⟨le_csInf ⟨_, hmem⟩ (stripWidths_nonneg hℓ), csInf_le hbdd hmem⟩

end P256
