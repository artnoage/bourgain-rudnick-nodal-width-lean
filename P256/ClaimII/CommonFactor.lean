module

public import Mathlib

@[expose] public section

/-!
# Common factors from a nonzero tangent field

A differential ideal vanishing at a point avoids all products u^m v where u
vanishes simply in the tangent direction and v is nonzero at the point. A prime
disjoint from this multiplicative set lies strictly below the point ideal.
For two polynomial variables it therefore has height at most one.
-/

noncomputable section

open MvPolynomial

namespace P256.ClaimII

abbrev Plane (K : Type) [CommRing K] := MvPolynomial Bool K
abbrev Exponent := Bool →₀ ℕ

namespace Tangent

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]

/-- Stability may be checked on generators. -/
lemma stable_span (D : Derivation K A A) (s : Set A)
    (h : ∀ a ∈ s, D a ∈ Ideal.span s) {a : A} (ha : a ∈ Ideal.span s) :
    D a ∈ Ideal.span s := by
  induction ha using Submodule.span_induction with
  | mem a ha => exact h a ha
  | zero => rw [map_zero]; exact (Ideal.span s).zero_mem
  | add a b _ _ ha hb => rw [map_add]; exact (Ideal.span s).add_mem ha hb
  | smul a b hb ih =>
    rw [smul_eq_mul, D.leibniz, smul_eq_mul, smul_eq_mul]
    exact (Ideal.span s).add_mem (Ideal.mul_mem_left _ _ ih) (Ideal.mul_mem_right _ _ hb)

variable [CharZero K]

lemma no_power (D : Derivation K A A) (e : A →+* K) (I : Ideal A)
    (hs : ∀ a ∈ I, D a ∈ I) (he : ∀ a ∈ I, e a = 0)
    {u : A} (hu : e u = 0) (hd : e (D u) ≠ 0) (n : ℕ) {v : A} (hv : e v ≠ 0) :
    u ^ n * v ∉ I := by
  induction n generalizing v with
  | zero => simpa using fun h ↦ hv (he v h)
  | succ n ih =>
    intro h
    have hh := hs _ h
    have eq : D (u ^ (n + 1) * v) =
        u ^ n * (u * D v + v * ((n + 1 : ℕ) : A) * D u) := by
      rw [D.leibniz, D.leibniz_pow, Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul,
        smul_eq_mul, smul_eq_mul, pow_succ]
      ring
    rw [eq] at hh
    apply ih _ hh
    simp only [map_add, map_mul, map_natCast, hu, zero_mul, zero_add]
    exact mul_ne_zero (mul_ne_zero hv (by exact_mod_cast Nat.succ_ne_zero n)) hd

lemma prime_below (D : Derivation K A A) (e : A →+* K) (I : Ideal A)
    (hs : ∀ a ∈ I, D a ∈ I) (he : ∀ a ∈ I, e a = 0)
    {u : A} (hu : e u = 0) (hd : e (D u) ≠ 0) :
    ∃ P : Ideal A, P.IsPrime ∧ I ≤ P ∧ P < RingHom.ker e := by
  let S : Submonoid A := {
    carrier := {a | ∃ (n : ℕ) (v : A), e v ≠ 0 ∧ a = u ^ n * v}
    one_mem' := ⟨0, 1, by simp, by simp⟩
    mul_mem' := by
      rintro _ _ ⟨n, x, hx, rfl⟩ ⟨m, y, hy, rfl⟩
      exact ⟨n + m, x * y, by rw [map_mul]; exact mul_ne_zero hx hy,
        by rw [pow_add]; ring⟩ }
  have hdis : Disjoint (I : Set A) S := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ha ⟨n, v, hv, rfl⟩
    exact no_power D e I hs he hu hd n hv ha
  obtain ⟨P, hp, hi, hP⟩ := Ideal.exists_le_prime_disjoint I S hdis
  refine ⟨P, hp, hi, lt_of_le_not_ge ?_ ?_⟩
  · intro a ha
    by_contra hn
    exact Set.disjoint_left.mp hP ha ⟨0, a, hn, by simp⟩
  · intro hn
    exact Set.disjoint_left.mp hP (hn (show u ∈ RingHom.ker e from hu))
      ⟨1, 1, by simp, by simp⟩

omit [CharZero K] in
lemma principal_below {P M : Ideal (Plane K)} [P.IsPrime] [M.IsPrime]
    (hp : P ≠ ⊥) (hlt : P < M) : P.IsPrincipal := by
  have hd : ringKrullDim (Plane K) = 2 := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_field]
    norm_num [Nat.card_eq_fintype_card]
  have hm : M.height ≤ (1 : ℕ∞) + 1 := by
    apply WithBot.coe_le_coe.mp
    exact M.height_le_ringKrullDim_of_isPrime.trans (by rw [hd]; norm_num)
  have hu : P.height ≤ 1 := (ENat.add_le_add_iff_right (by simp : (1 : ℕ∞) ≠ ⊤)).mp
    ((Ideal.height_add_one_le_of_lt_of_isPrime hlt).trans hm)
  exact UniqueFactorizationMonoid.isPrincipal_of_height_eq_one
    (le_antisymm hu (Order.one_le_iff_ne_zero.mpr (Ideal.height_eq_zero_iff_eq_bot.not.mpr hp)))

/-- A nonzero polynomial and all other members of the differential ideal have
a common divisor through the specified point. -/
theorem common_factor (D : Derivation K (Plane K) (Plane K)) (e : Plane K →+* K)
    (I : Ideal (Plane K)) (hs : ∀ a ∈ I, D a ∈ I) (he : ∀ a ∈ I, e a = 0)
    {u : Plane K} (hu : e u = 0) (hd : e (D u) ≠ 0)
    {f g : Plane K} (hf : f ∈ I) (hg : g ∈ I) (hne : f ≠ 0) :
    ∃ r : Plane K, e r = 0 ∧ r ∣ f ∧ r ∣ g := by
  obtain ⟨P, hp, hi, hlt⟩ := prime_below D e I hs he hu hd
  have hn : P ≠ ⊥ := fun h ↦ hne (Ideal.mem_bot.mp (h ▸ hi hf))
  have hker := RingHom.ker_isPrime e
  have hpr := principal_below hn hlt
  open Submodule.IsPrincipal in
    exact ⟨generator P, hlt.le (generator_mem P),
      (mem_iff_generator_dvd P).mp (hi hf), (mem_iff_generator_dvd P).mp (hi hg)⟩

end Tangent
end P256.ClaimII
