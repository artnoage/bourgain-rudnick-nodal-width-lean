module

public import P256.ClaimII.Transfer

@[expose] public section

/-!
# Integral polynomial families

The parameters specialize to integers. Other variables, such as a frame matrix or
complex amplitudes, may have arbitrary polynomial growth. A uniform power estimate
reduces to a purely algebraic obstruction over characteristic-zero domains.
-/

noncomputable section

open Filter Topology PrimeSpectrum MvPolynomial

namespace P256.ClaimII.Scale

variable {σ τ : Type} {S : Type} [CommRing S]

lemma moderate_eval (s : Scale) (f : ℕ → S →+* ℂ) (v : ℕ → σ → ℂ)
    (hf : ∀ a, s.Moderate (fun n ↦ f n a)) (hv : ∀ j, s.Moderate (fun n ↦ v n j))
    (p : MvPolynomial σ S) : s.Moderate (fun n ↦ eval₂Hom (f n) (v n) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa only [eval₂Hom_C] using hf a
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p j hp => simpa only [map_mul, eval₂Hom_X'] using hp.mul (hv j)

/-- Polynomial variables over the ring of integral parameter polynomials. -/
abbrev SystemRing (σ τ : Type) := MvPolynomial τ (MvPolynomial σ ℤ)

def specialize (p : σ → ℤ) (v : τ → ℂ) : SystemRing σ τ →+* ℂ :=
  eval₂Hom ((Int.castRingHom ℂ).comp (MvPolynomial.eval p)) v

@[simp] lemma specialize_C (p : σ → ℤ) (v : τ → ℂ) (r : MvPolynomial σ ℤ) :
    specialize p v (C r) = (MvPolynomial.eval p r : ℤ) := by
  simp [specialize]

@[simp] lemma specialize_X (p : σ → ℤ) (v : τ → ℂ) (j : τ) :
    specialize p v (X j) = v j :=
  eval₂Hom_X' _ _ _

lemma moderate_specialize (s : Scale) (p : ℕ → σ → ℤ) (v : ℕ → τ → ℂ)
    (hp : ∀ j, s.Moderate (fun n ↦ (p n j : ℂ))) (hv : ∀ j, s.Moderate (fun n ↦ v n j))
    (r : SystemRing σ τ) : s.Moderate (fun n ↦ specialize (p n) (v n) r) := by
  apply s.moderate_eval _ _ _ hv
  intro a
  have hc : ∀ i, s.Moderate (fun _ ↦ Int.castRingHom ℂ i) :=
    fun i ↦ s.moderate_of_bound (Eventually.of_forall fun _ ↦ le_rfl)
  have he := s.moderate_eval (fun _ ↦ Int.castRingHom ℂ) (fun n j ↦ (p n j : ℂ)) hc hp a
  have eq : ∀ n, (Int.castRingHom ℂ).comp (MvPolynomial.eval (p n)) =
      eval₂Hom (Int.castRingHom ℂ) (fun j ↦ (p n j : ℂ)) := by
    intro n
    ext <;> simp
  simp_rw [eq]
  exact he

def paramPrime (p : σ → ℤ) : PrimeSpectrum (MvPolynomial σ ℤ) :=
  ⟨RingHom.ker (MvPolynomial.eval p), RingHom.ker_isPrime _⟩

lemma prime_fiber (p : σ → ℤ) (q : PrimeSpectrum (SystemRing σ τ))
    (hq : comap C q = paramPrime p) (r : MvPolynomial σ ℤ) :
    C r ∈ q.asIdeal ↔ MvPolynomial.eval p r = 0 := by
  change r ∈ (comap C q).asIdeal ↔ _
  rw [hq]
  exact RingHom.mem_ker

/-- At each integral specialization, the exact implication need only be proved in
characteristic zero. The statement allows an arbitrary set of equations. -/
theorem integral_transfer [Finite σ] [Finite τ] (s : Scale)
    (p : ℕ → σ → ℤ) (v : ℕ → τ → ℂ)
    (hp : ∀ j, s.Moderate (fun n ↦ (p n j : ℂ))) (hv : ∀ j, s.Moderate (fun n ↦ v n j))
    (A : Set (SystemRing σ τ)) (w : SystemRing σ τ)
    (ha : ∀ r ∈ A, s.Small (fun n ↦ specialize (p n) (v n) r))
    (hex : ∀ n (T : Type) [CommRing T] [IsDomain T] [CharZero T] (e : SystemRing σ τ →+* T),
      (∀ j, e (C (X j)) = (p n j : T)) → (∀ r ∈ A, e r = 0) → e w = 0) :
    s.Small (fun n ↦ specialize (p n) (v n) w) := by
  have hfp : (C : MvPolynomial σ ℤ →+* SystemRing σ τ).FinitePresentation :=
    RingHom.finitePresentation_algebraMap.mpr (by infer_instance)
  refine s.transfer C hfp _ (s.moderate_specialize p v hp hv) (fun n ↦ paramPrime (p n))
    ?_ ?_ A ha w ?_
  · intro n r hr
    change MvPolynomial.eval (p n) r = 0 at hr
    rw [specialize_C, hr, Int.cast_zero]
  · intro n r hr
    change MvPolynomial.eval (p n) r ≠ 0 at hr
    rw [specialize_C, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hr
  · intro n
    rintro ⟨q, ⟨hA, hw⟩, hq⟩
    let e := Ideal.Quotient.mk q.asIdeal
    have hc : CharZero (SystemRing σ τ ⧸ q.asIdeal) := by
      apply charZero_of_inj_zero
      intro m hm
      have hm' : (C (m : MvPolynomial σ ℤ) : SystemRing σ τ) ∈ q.asIdeal := by
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        simpa using hm
      simpa using (prime_fiber (p n) q hq _).mp hm'
    have hX : ∀ j, e (C (X j)) = (p n j : SystemRing σ τ ⧸ q.asIdeal) := by
      intro j
      have hu := (prime_fiber (p n) q hq (X j - (p n j : MvPolynomial σ ℤ))).mpr (by simp)
      rw [← Ideal.Quotient.eq_zero_iff_mem] at hu
      simpa [e, sub_eq_zero] using hu
    exact (mem_basicOpen _ _).mp hw (Ideal.Quotient.eq_zero_iff_mem.mp
      (hex n _ e hX (fun _ hr ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (hA hr))))

end P256.ClaimII.Scale
