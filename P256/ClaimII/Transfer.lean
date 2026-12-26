module

public import P256.ClaimII.Small

@[expose] public section

/-!
# Uniform specialization for integer parameters

A substitute for effective degree bounds in §6.1. Suppose a target vanishes on the
exact zero set of a fixed polynomial system at each admissible integer parameter.
Chevalley's theorem gives a finite union of locally closed pieces describing the
parameters with this property. On each piece, radical membership gives a certificate
with one parameter denominator. At an integral point the nonzero denominator has
modulus at least one. Thus rapid decay of the equations forces rapid decay of the
target, provided the variables grow at most polynomially.
-/

noncomputable section

open Filter Topology PrimeSpectrum

namespace P256.ClaimII.Scale

variable {s : Scale} {f g : ℕ → ℂ}

/-- A polynomial growth bound at the specified scale. -/
def Moderate (s : Scale) (f : ℕ → ℂ) : Prop :=
  ∃ k : ℕ, ∀ᶠ n in atTop, ‖f n‖ * s.t n ^ k ≤ 1

lemma moderate_of_bound (s : Scale) {C : ℝ} (h : ∀ᶠ n in atTop, ‖f n‖ ≤ C) :
    s.Moderate f := by
  refine ⟨1, ?_⟩
  filter_upwards [h, s.absorb C] with n hn hc
  rw [pow_one]
  exact (mul_le_mul_of_nonneg_right hn (s.pos n).le).trans hc

lemma Moderate.mul (hf : s.Moderate f) (hg : s.Moderate g) :
    s.Moderate (fun n ↦ f n * g n) := by
  obtain ⟨k, hk⟩ := hf
  obtain ⟨l, hl⟩ := hg
  refine ⟨k + l, ?_⟩
  filter_upwards [hk, hl] with n hn hm
  rw [norm_mul, pow_add, mul_mul_mul_comm]
  exact (mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (pow_nonneg (s.pos n).le _)) hn).trans hm

lemma Moderate.add (hf : s.Moderate f) (hg : s.Moderate g) :
    s.Moderate (fun n ↦ f n + g n) := by
  obtain ⟨k, hk⟩ := hf
  obtain ⟨l, hl⟩ := hg
  refine ⟨max k l + 1, ?_⟩
  filter_upwards [hk, hl, s.absorb 2] with n hn hm ht
  have hp := s.pos n
  have ht' : s.t n ≤ 1 := by linarith
  have hu : ‖f n‖ * s.t n ^ max k l ≤ 1 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp.le ht' (le_max_left k l))
      (norm_nonneg _)).trans hn
  have hv : ‖g n‖ * s.t n ^ max k l ≤ 1 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp.le ht' (le_max_right k l))
      (norm_nonneg _)).trans hm
  rw [pow_succ, ← mul_assoc]
  refine (mul_le_mul_of_nonneg_right ?_ hp.le).trans ht
  refine (mul_le_mul_of_nonneg_right (norm_add_le _ _) (pow_nonneg hp.le _)).trans ?_
  rw [add_mul]
  linarith

variable {S : Type*} [CommRing S]

/-- The ideal of expressions rapidly decreasing whenever the n-th parameter
belongs to the chosen constructible piece. -/
def smallIdeal (s : Scale) (ev : ℕ → S →+* ℂ) (hb : ∀ a, s.Moderate (fun n ↦ ev n a))
    (P : ℕ → Prop) : Ideal S where
  carrier := {a | ∀ d : ℕ, ∀ᶠ n in atTop, P n → ‖ev n a‖ ≤ s.t n ^ d}
  zero_mem' := by
    intro d
    exact Eventually.of_forall fun n _ ↦ by
      rw [map_zero, norm_zero]
      exact pow_nonneg (s.pos n).le _
  add_mem' := by
    intro a b ha hb' d
    filter_upwards [ha (d + 1), hb' (d + 1), s.absorb 2] with n h₁ h₂ h₃ hP
    rw [map_add]
    refine (norm_add_le _ _).trans ((add_le_add (h₁ hP) (h₂ hP)).trans ?_)
    rw [pow_succ, ← add_mul, ← two_mul, mul_right_comm]
    exact mul_le_of_le_one_left (pow_nonneg (s.pos n).le _) h₃
  smul_mem' := by
    intro a b h d
    obtain ⟨k, hk⟩ := hb a
    filter_upwards [hk, h (k + d)] with n ha hn hP
    rw [smul_eq_mul, map_mul, norm_mul]
    refine (mul_le_mul_of_nonneg_left (hn hP) (norm_nonneg _)).trans ?_
    rw [pow_add, ← mul_assoc]
    exact mul_le_of_le_one_left (pow_nonneg (s.pos n).le _) ha

lemma smallIdeal_radical (s : Scale) (ev : ℕ → S →+* ℂ)
    (hb : ∀ a, s.Moderate (fun n ↦ ev n a)) (P : ℕ → Prop) {a : S}
    (h : a ∈ (s.smallIdeal ev hb P).radical) : a ∈ s.smallIdeal ev hb P := by
  obtain ⟨k, hk⟩ := Ideal.mem_radical_iff.mp h
  have h' : a ^ (k + 1) ∈ s.smallIdeal ev hb P := by
    rw [pow_succ']
    exact Ideal.mul_mem_left _ _ hk
  intro d
  filter_upwards [h' (d * (k + 1))] with n hn hP
  specialize hn hP
  rw [map_pow, norm_pow, pow_mul] at hn
  exact le_of_pow_le_pow_left₀ (Nat.succ_ne_zero _) (pow_nonneg (s.pos n).le d) hn

variable {R : Type*} [CommRing R]

/-- The exact locus of parameters where every solution of the equations in A
annihilates the target w. We allow residue fields of arbitrary characteristic. -/
def good (i : R →+* S) (A : Set S) (w : S) : Set (PrimeSpectrum R) :=
  (comap i '' (zeroLocus A ∩ (basicOpen w : Set (PrimeSpectrum S))))ᶜ

lemma good_constructible [IsNoetherianRing S] {i : R →+* S} (hi : i.FinitePresentation)
    (A : Set S) (w : S) : IsConstructible (good i A w) := by
  have hz : IsConstructible (zeroLocus A) := by
    rw [← zeroLocus_span]
    have hc := isRetrocompact_zeroLocus_compl_of_fg (IsNoetherian.noetherian (Ideal.span A))
    exact (hc.isConstructible (isClosed_zeroLocus _).isOpen_compl).of_compl
  exact (isConstructible_comap_image hi (hz.inter isConstructible_basicOpen)).compl

/-- On one constructible piece the numerator obtained by multiplying by the
distinguished nonvanishing coefficient lies in the radical of the small ideal. -/
lemma on_piece (s : Scale) (i : R →+* S) (ev : ℕ → S →+* ℂ)
    (hb : ∀ a, s.Moderate (fun n ↦ ev n a)) (pt : ℕ → PrimeSpectrum R)
    (hz : ∀ n r, r ∈ (pt n).asIdeal → ev n (i r) = 0)
    (hu : ∀ n r, r ∉ (pt n).asIdeal → 1 ≤ ‖ev n (i r)‖)
    (A : Set S) (ha : ∀ a ∈ A, s.Small (fun n ↦ ev n a)) (w : S)
    (c : BasicConstructibleSetData R) (hc : c.toSet ⊆ good i A w) (d : ℕ) :
    ∀ᶠ n in atTop, pt n ∈ c.toSet → ‖ev n w‖ ≤ s.t n ^ d := by
  let P := fun n ↦ pt n ∈ c.toSet
  let M := s.smallIdeal ev hb P
  have hA : A ⊆ M := by
    intro a h d
    exact (ha a h d).mono fun _ hn _ ↦ hn
  have hg : ∀ j, i (c.g j) ∈ M := by
    intro j d
    refine Eventually.of_forall fun n hn ↦ ?_
    rw [hz n _ (hn.1 (Set.mem_range_self j)), norm_zero]
    exact pow_nonneg (s.pos n).le _
  have hr : i c.f * w ∈ M.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical, mem_vanishingIdeal]
    intro q hq
    by_contra hn
    have hf : i c.f ∉ q.asIdeal := fun h ↦ hn (Ideal.mul_mem_right _ _ h)
    have hw : w ∉ q.asIdeal := fun h ↦ hn (Ideal.mul_mem_left _ _ h)
    have he : comap i q ∈ c.toSet := by
      refine ⟨?_, ?_⟩
      · rintro _ ⟨j, rfl⟩
        exact hq (hg j)
      · intro hh
        exact hf (hh (Set.mem_singleton _))
    exact hc he ⟨q, ⟨Set.Subset.trans hA hq, (mem_basicOpen _ _).mpr hw⟩, rfl⟩
  have hm := s.smallIdeal_radical ev hb P hr
  filter_upwards [hm d] with n hn hP
  have hf : c.f ∉ (pt n).asIdeal := fun h ↦ hP.2 (Set.singleton_subset_iff.mpr h)
  specialize hn hP
  rw [map_mul, norm_mul] at hn
  exact (le_mul_of_one_le_left (norm_nonneg _) (hu n c.f hf)).trans hn

/-- Uniform qualitative certificate, using only the integral gap for the parameters.
The equation list A can be infinite. No bound on a Gröbner basis is needed. -/
theorem transfer [IsNoetherianRing S] (s : Scale) (i : R →+* S)
    (hi : i.FinitePresentation) (ev : ℕ → S →+* ℂ)
    (hb : ∀ a, s.Moderate (fun n ↦ ev n a)) (pt : ℕ → PrimeSpectrum R)
    (hz : ∀ n r, r ∈ (pt n).asIdeal → ev n (i r) = 0)
    (hu : ∀ n r, r ∉ (pt n).asIdeal → 1 ≤ ‖ev n (i r)‖)
    (A : Set S) (ha : ∀ a ∈ A, s.Small (fun n ↦ ev n a)) (w : S)
    (h : ∀ n, pt n ∈ good i A w) : s.Small (fun n ↦ ev n w) := by
  obtain ⟨T, hT⟩ := exists_constructibleSetData_iff.mpr (good_constructible hi A w)
  intro d
  have he : ∀ᶠ n in atTop, ∀ c ∈ T, pt n ∈ c.toSet → ‖ev n w‖ ≤ s.t n ^ d := by
    apply (eventually_all_finset T).mpr
    intro c hc
    apply s.on_piece i ev hb pt hz hu A ha w c _ d
    rw [← hT]
    exact fun _ hp ↦ Set.mem_iUnion₂.mpr ⟨c, hc, hp⟩
  filter_upwards [he] with n hn
  have hp := h n
  rw [← hT, ConstructibleSetData.toSet] at hp
  obtain ⟨c, hc, hh⟩ := Set.mem_iUnion₂.mp hp
  exact hn c hc hh

end P256.ClaimII.Scale
