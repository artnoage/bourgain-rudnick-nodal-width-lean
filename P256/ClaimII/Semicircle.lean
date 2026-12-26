module

public import P256.ClaimII.Chord

@[expose] public section

/-!
# Opposite semicircles force a line factor

The two supports may be different subsets of the lattice circle. Tilt the axes
slightly so that the heights of the common factor separate its support. The
positive arc gives a lower chord and the negative arc gives an upper chord.
-/

noncomputable section

open MvPolynomial Filter Topology

namespace P256.ClaimII.Chord

def axis (u v : ℝ) : Weight where
  toFun i := u * i true + v * i false
  map_zero' := by simp
  map_add' i j := by simp only [Finsupp.add_apply, Nat.cast_add]; ring

/-- On the right semicircle every point of intermediate height lies to the
right of the chord. The formula for the slope also handles equal heights. -/
lemma circle_chord (x y : Weight) (s : Finset Exponent) (hs : s.Nonempty)
    (u v r : ℝ) (hc : ∀ i ∈ s, u < x i ∧ (x i - u) ^ 2 + (y i - v) ^ 2 = r) :
    LowerChord x y s := by
  obtain ⟨a, ha, hlo⟩ := s.exists_min_image y hs
  obtain ⟨b, hb, hhi⟩ := s.exists_max_image y hs
  obtain ⟨ha', ea⟩ := hc a ha
  obtain ⟨hb', eb⟩ := hc b hb
  let m := (2 * v - y a - y b) / (x a + x b - 2 * u)
  have hp : 0 < x a + x b - 2 * u := by linarith
  have em : m * (x a + x b - 2 * u) = 2 * v - y a - y b := div_mul_cancel₀ _ hp.ne'
  have he : x a - m * y a = x b - m * y b := by
    apply mul_right_cancel₀ hp.ne'
    linear_combination ea - eb + (y b - y a) * em
  refine ⟨m, a, b, ha, hb, he, ?_⟩
  intro i hi
  have hl := hlo i hi
  have hh := hhi i hi
  obtain ⟨hi', ei⟩ := hc i hi
  refine ⟨hl, hh, ?_⟩
  have es : m ^ 2 * (y b - y a) + 2 * m * (x a - u) + y a + y b - 2 * v = 0 := by
    linear_combination em + m * he
  have eq : (x i - u) ^ 2 - (x a - u + m * (y i - y a)) ^ 2 =
      (y i - y a) * (y b - y i) * (1 + m ^ 2) := by
    linear_combination ei - ea - (y i - y a) * es
  have hnn := mul_nonneg (mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hh))
    (show (0 : ℝ) ≤ 1 + m ^ 2 by positivity)
  have ht := le_of_pow_le_pow_left₀ (by decide : 2 ≠ (0 : ℕ)) (sub_nonneg.mpr hi'.le)
    (show (x a - u + m * (y i - y a)) ^ 2 ≤ (x i - u) ^ 2 by linarith)
  linarith

/-- An arbitrarily small shear separates unequal projected heights on a finite set. -/
lemma separate (x y : Weight) (s : Finset Exponent) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i ∈ s, ∀ j ∈ s,
      y i + t * x i = y j + t * x j → x i = x j ∧ y i = y j := by
  refine (eventually_all_finset s).mpr fun i _ ↦ (eventually_all_finset s).mpr fun j _ ↦ ?_
  by_cases h : y i = y j
  · filter_upwards [self_mem_nhdsWithin] with t ht he
    rw [h] at he
    exact ⟨mul_left_cancel₀ (ne_of_gt (show 0 < t from ht)) (add_left_cancel he), h⟩
  have hl : Tendsto (fun t : ℝ ↦ y i + t * x i - (y j + t * x j)) (𝓝[>] 0) (𝓝 (y i - y j)) := by
    have h₀ : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using ((h₀.mul_const (x i)).const_add (y i)).sub ((h₀.mul_const (x j)).const_add (y j))
  filter_upwards [hl.eventually (isOpen_ne.mem_nhds (sub_ne_zero.mpr h))] with t ht he
  exact False.elim (ht (sub_eq_zero.mpr he))

/-- The nonzero real equation of a line containing integral points may be
replaced by one with integral coefficients. -/
def Line (s : Finset Exponent) : Prop :=
  ∃ A B C : ℤ, (A ≠ 0 ∨ B ≠ 0) ∧ ∀ i ∈ s, A * i true + B * i false = C

lemma integer_line {s : Finset Exponent} (hs : s.Nonempty)
    {a b c : ℝ} (hn : a ≠ 0 ∨ b ≠ 0)
    (h : ∀ i ∈ s, a * i true + b * i false = c) : Line s := by
  obtain ⟨j, hj⟩ := hs
  by_cases hx : ∀ i ∈ s, i true = j true
  · exact ⟨1, 0, j true, Or.inl one_ne_zero, fun i hi ↦ by simp [hx i hi]⟩
  push Not at hx
  obtain ⟨k, hk, hne⟩ := hx
  have hdx : (k true : ℝ) - j true ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
  have hb : b ≠ 0 := by
    intro he
    rw [he] at hn
    have ha := hn.resolve_right (not_not.mpr rfl)
    apply mul_ne_zero ha hdx
    have hj' := h j hj
    have hk' := h k hk
    rw [he] at hj' hk'
    linarith
  refine ⟨(k false : ℤ) - j false, (j true : ℤ) - k true,
    ((k false : ℤ) - j false) * j true + ((j true : ℤ) - k true) * j false,
    Or.inr (sub_ne_zero.mpr (by exact_mod_cast hne.symm)), ?_⟩
  intro i hi
  have eq : ((k false : ℝ) - j false) * i true + ((j true : ℝ) - k true) * i false =
      ((k false : ℝ) - j false) * j true + ((j true : ℝ) - k true) * j false := by
    apply mul_left_cancel₀ hb
    linear_combination ((i true : ℝ) - j true) * (h k hk) +
      ((j true : ℝ) - k true) * (h i hi) + ((k true : ℝ) - i true) * (h j hj)
  exact_mod_cast eq

/-- All points of one support lie on the open right semicircle about (a,b). -/
def Arc (a b u v r : ℝ) (s : Finset Exponent) : Prop :=
  ∀ i ∈ s, 0 < u * ((i true : ℝ) - a) + v * ((i false : ℝ) - b) ∧
    ((i true : ℝ) - a) ^ 2 + ((i false : ℝ) - b) ^ 2 = r

lemma tilt {a b u v r : ℝ} {s : Finset Exponent} (h : Arc a b u v r s) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, Arc a b (u + t * v) (v - t * u) r s := by
  unfold Arc
  refine (eventually_all_finset s).mpr fun i hi ↦ ?_
  have hd : Continuous (fun t : ℝ ↦ (u + t * v) * ((i true : ℝ) - a) +
      (v - t * u) * ((i false : ℝ) - b)) := by fun_prop
  have hp := hd.continuousWithinAt (x := 0) (s := Set.Ioi 0)
  filter_upwards [hp.eventually (lt_mem_nhds (by simpa using (h i hi).1))] with t ht
  exact ⟨ht, (h i hi).2⟩

lemma arc_chord {a b u v r : ℝ} {s : Finset Exponent} (hs : s.Nonempty)
    (h : Arc a b u v r s) : LowerChord (axis u v) (axis (-v) u) s := by
  apply circle_chord _ _ _ hs (u * a + v * b) (-v * a + u * b) ((u ^ 2 + v ^ 2) * r)
  intro i hi
  obtain ⟨hp, he⟩ := h i hi
  simp only [axis, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  exact ⟨by linarith, by linear_combination (u ^ 2 + v ^ 2) * he⟩

lemma arc_chord_neg {a b u v r : ℝ} {s : Finset Exponent} (hs : s.Nonempty)
    (h : Arc a b (-u) (-v) r s) : LowerChord (-(axis u v)) (axis (-v) u) s := by
  apply circle_chord _ _ _ hs (-(u * a + v * b)) (-v * a + u * b) ((u ^ 2 + v ^ 2) * r)
  intro i hi
  obtain ⟨hp, he⟩ := h i hi
  simp only [axis, AddMonoidHom.neg_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  exact ⟨by linarith, by linear_combination (u ^ 2 + v ^ 2) * he⟩

/-- The common factor of two polynomials supported on opposite open semicircles
has all its exponents on a single integral line. -/
theorem common_line {K : Type} [Field K] {f g h : Plane K}
    (hf : f ≠ 0) (hg : g ≠ 0) (hd : h ∣ f) (hd' : h ∣ g) {a b u v r : ℝ}
    (hp : Arc a b u v r f.support) (hn : Arc a b (-u) (-v) r g.support) : Line h.support := by
  have hs := support_nonempty.mpr (ne_zero_of_dvd_ne_zero hf hd)
  obtain ⟨t, h₁, h₂, h₃⟩ :=
    ((tilt hp).and ((tilt hn).and (separate (axis u v) (axis (-v) u) h.support))).exists
  let U := u + t * v
  let V := v - t * u
  have hn' : Arc a b (-U) (-V) r g.support := by
    convert h₂ using 1 <;> simp only [U, V] <;> ring
  have hsep : ∀ i ∈ h.support, ∀ j ∈ h.support, axis (-V) U i = axis (-V) U j →
      axis U V i = axis U V j := by
    intro i hi j hj he
    specialize h₃ i hi j hj
    simp only [axis, U, V, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at he h₃ ⊢
    obtain ⟨hx, hy⟩ := h₃ (by linarith)
    linear_combination hx - t * hy
  obtain ⟨i, hi⟩ := support_nonempty.mpr hf
  have hne : U ≠ 0 ∨ V ≠ 0 := by
    by_contra! hzero
    have ht : 0 < U * ((i true : ℝ) - a) + V * ((i false : ℝ) - b) := (h₁ i hi).1
    simp [hzero] at ht
  have hL : LowerChord (axis U V) (axis (-V) U) h.support := by
    obtain ⟨d, rfl⟩ := hd
    exact inherited (arc_chord (support_nonempty.mpr hf) h₁)
  have hR : LowerChord (-(axis U V)) (axis (-V) U) h.support := by
    obtain ⟨d, rfl⟩ := hd'
    exact inherited (arc_chord_neg (support_nonempty.mpr hg) hn')
  obtain ⟨m, c, hm⟩ := two_chords hL hR hsep
  apply integer_line hs (a := U + m * V) (b := V - m * U) (c := c)
  · by_contra! hzero
    have hsq : U ^ 2 + V ^ 2 = 0 := by linear_combination U * hzero.1 + V * hzero.2
    exact hne.elim (fun h ↦ by nlinarith [sq_pos_of_ne_zero h, sq_nonneg V])
      (fun h ↦ by nlinarith [sq_pos_of_ne_zero h, sq_nonneg U])
  · intro j hj
    have := hm j hj
    simp only [axis, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at this
    linarith

end P256.ClaimII.Chord
