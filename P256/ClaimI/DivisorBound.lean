module

public import P256.Challenge
public import P256.Sanity

@[expose] public section

/-!
# Elementary divisor bound and circle lattice point count (Claim I, §2.1)

This module proves, sorry-free, the elementary divisor bound and the resulting
sub-polynomial bound on the number of lattice points on a circle of radius `λ`:

* `divisors_card_le_const_mul_rpow`: for every `η > 0`, there is `C > 0` such
  that `d(N) ≤ C N^η` for all integers `N ≥ 1`.
* `freqs_card_le_four_mul_divisors_sq`: for `λ² = N ≥ 1`,
  `#ℰ_λ ≤ 4 d(N)²`, proved via unique factorization in `ℤ[i]`.
* `freqs_card_le_const_mul_rpow` and `freqs_card_le_rpow_eventually`: for every
  `η > 0`, `#ℰ_λ ≤ C λ^η` for `λ ≥ 1` and `#ℰ_λ ≤ λ^η` for all sufficiently
  large `λ`.
-/

noncomputable section

open Real Finset

namespace P256.ClaimI.DivisorBound

/-! ### Part 1: Elementary divisor bound `d(N) ≤ C N^η` -/

/-- Elementary divisor bound: for every `η > 0`, there exists `C > 0` such that
`d(N) ≤ C N^η` for every integer `N ≥ 1`. -/
theorem divisors_card_le_const_mul_rpow {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → (N.divisors.card : ℝ) ≤ C * (N : ℝ) ^ η := by
  set δ : ℝ := (2 : ℝ) ^ η - 1 with hδ_def
  have hδ : 0 < δ := by
    have h1 : (1 : ℝ) < (2 : ℝ) ^ η := Real.one_lt_rpow (by norm_num) hη
    linarith
  set P₀ : ℕ := Nat.ceil ((2 : ℝ) ^ (1 / η)) with hP₀_def
  set B : ℝ := 1 + 1 / δ with hB_def
  have hB1 : 1 ≤ B := by
    have : 0 < 1 / δ := one_div_pos.mpr hδ
    linarith
  have hBpos : 0 < B := by linarith
  refine ⟨B ^ P₀, pow_pos hBpos P₀, fun N hN => ?_⟩
  have hN0 : N ≠ 0 := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNrpow_pos : 0 < (N : ℝ) ^ η := Real.rpow_pos_of_pos hNpos η
  -- Express `d(N)` and `N^η` as products over `N.primeFactors`.
  have hd_prod : (N.divisors.card : ℝ) =
      ∏ p ∈ N.primeFactors, ((N.factorization p + 1 : ℕ) : ℝ) := by
    rw [Nat.card_divisors hN0, Nat.cast_prod]
  have hN_eq : N = ∏ p ∈ N.primeFactors, p ^ (N.factorization p) := by
    have h1 := Nat.prod_factorization_pow_eq_self hN0
    rw [Finsupp.prod, Nat.support_factorization] at h1
    exact h1.symm
  have hNrpow_prod : (N : ℝ) ^ η =
      ∏ p ∈ N.primeFactors, ((p : ℝ) ^ η) ^ (N.factorization p) := by
    conv_lhs => rw [hN_eq]
    rw [Nat.cast_prod, ← Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [Nat.cast_pow, ← Real.rpow_natCast (p : ℝ), ← Real.rpow_mul (Nat.cast_nonneg p),
      mul_comm, Real.rpow_mul (Nat.cast_nonneg p), Real.rpow_natCast]
  -- Bound the ratio factor by factor.
  rw [← div_le_iff₀ hNrpow_pos, hd_prod, hNrpow_prod, ← Finset.prod_div_distrib]
  set g : ℕ → ℝ := fun p => ((N.factorization p + 1 : ℕ) : ℝ) / ((p : ℝ) ^ η) ^ (N.factorization p)
  have hg_nonneg : ∀ p ∈ N.primeFactors, 0 ≤ g p := fun p _ => by
    dsimp only [g]
    positivity
  -- Large primes (`p ≥ P₀`) contribute at most `1`.
  have hlarge : ∀ p ∈ N.primeFactors, ¬ p < P₀ → g p ≤ 1 := by
    intro p hp hge
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
    have hP₀p : (2 : ℝ) ^ (1 / η) ≤ (p : ℝ) := by
      have h1 : (2 : ℝ) ^ (1 / η) ≤ (P₀ : ℝ) := Nat.le_ceil _
      have h2 : (P₀ : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr (not_lt.mp hge)
      linarith
    have h2_le_pη : (2 : ℝ) ≤ (p : ℝ) ^ η := by
      calc (2 : ℝ) = ((2 : ℝ) ^ (1 / η)) ^ η := by
            rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div, inv_mul_cancel₀ hη.ne',
              Real.rpow_one]
        _ ≤ (p : ℝ) ^ η := Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) hP₀p hη.le
    have ha : ((N.factorization p + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (N.factorization p) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := N.factorization p))
    have hpow : (2 : ℝ) ^ (N.factorization p) ≤ ((p : ℝ) ^ η) ^ (N.factorization p) :=
      pow_le_pow_left₀ (by norm_num) h2_le_pη _
    have hden_pos : 0 < ((p : ℝ) ^ η) ^ (N.factorization p) :=
      pow_pos (Real.rpow_pos_of_pos hp_pos η) _
    exact (div_le_one hden_pos).mpr (ha.trans hpow)
  -- Small primes (`p < P₀`) contribute at most `B = 1 + 1 / δ`.
  have hsmall : ∀ p ∈ N.primeFactors, p < P₀ → g p ≤ B := by
    intro p hp _
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hp_prime.two_le
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have h1δ_le : 1 + δ ≤ (p : ℝ) ^ η := by
      rw [hδ_def, add_sub_cancel]
      exact Real.rpow_le_rpow (by norm_num) hp2 hη.le
    have hbern : 1 + (N.factorization p : ℝ) * δ ≤ (1 + δ) ^ (N.factorization p) :=
      one_add_mul_le_pow (by linarith) (N.factorization p)
    have hpow : (1 + δ) ^ (N.factorization p) ≤ ((p : ℝ) ^ η) ^ (N.factorization p) :=
      pow_le_pow_left₀ (by linarith) h1δ_le _
    have hnum : ((N.factorization p + 1 : ℕ) : ℝ) ≤ B * (1 + (N.factorization p : ℝ) * δ) := by
      push_cast
      rw [hB_def]
      have h1 : (1 + 1 / δ) * (1 + (N.factorization p : ℝ) * δ) =
          ((N.factorization p : ℝ) + 1) + ((N.factorization p : ℝ) * δ + 1 / δ) := by
        field_simp [hδ.ne']
        ring
      have h2 : 0 ≤ (N.factorization p : ℝ) * δ + 1 / δ := by positivity
      linarith
    have hden_pos : 0 < ((p : ℝ) ^ η) ^ (N.factorization p) :=
      pow_pos (Real.rpow_pos_of_pos hp_pos η) _
    rw [div_le_iff₀ hden_pos]
    calc ((N.factorization p + 1 : ℕ) : ℝ)
        ≤ B * (1 + (N.factorization p : ℝ) * δ) := hnum
      _ ≤ B * ((p : ℝ) ^ η) ^ (N.factorization p) :=
          mul_le_mul_of_nonneg_left (hbern.trans hpow) hBpos.le
  -- Split the product into `p < P₀` and `p ≥ P₀`.
  rw [← Finset.prod_filter_mul_prod_filter_not N.primeFactors (fun p => p < P₀)]
  have hprod_large : ∏ p ∈ N.primeFactors.filter (fun p => ¬ p < P₀), g p ≤ 1 :=
    Finset.prod_le_one₀ (fun p hp => hg_nonneg p (Finset.mem_filter.mp hp).1)
      (fun p hp => hlarge p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2)
  have hprod_small : ∏ p ∈ N.primeFactors.filter (fun p => p < P₀), g p ≤ B ^ P₀ := by
    have h1 : ∏ p ∈ N.primeFactors.filter (fun p => p < P₀), g p ≤
        ∏ _p ∈ N.primeFactors.filter (fun p => p < P₀), B :=
      Finset.prod_le_prod₀ (fun p hp => hg_nonneg p (Finset.mem_filter.mp hp).1)
        (fun p hp => hsmall p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2)
    rw [Finset.prod_const] at h1
    have hcard : (N.primeFactors.filter (fun p => p < P₀)).card ≤ P₀ := by
      have hsub : N.primeFactors.filter (fun p => p < P₀) ⊆ Finset.range P₀ := by
        intro p hp
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
      exact (Finset.card_le_card hsub).trans_eq (Finset.card_range P₀)
    exact h1.trans (pow_le_pow_right₀ hB1 hcard)
  have hprod_small_nonneg : 0 ≤ ∏ p ∈ N.primeFactors.filter (fun p => p < P₀), g p :=
    Finset.prod_nonneg (fun p hp => hg_nonneg p (Finset.mem_filter.mp hp).1)
  calc (∏ p ∈ N.primeFactors.filter (fun p => p < P₀), g p) *
        (∏ p ∈ N.primeFactors.filter (fun p => ¬ p < P₀), g p)
      ≤ (∏ p ∈ N.primeFactors.filter (fun p => p < P₀), g p) * 1 :=
        mul_le_mul_of_nonneg_left hprod_large hprod_small_nonneg
    _ = ∏ p ∈ N.primeFactors.filter (fun p => p < P₀), g p := mul_one _
    _ ≤ B ^ P₀ := hprod_small

/-! ### Part 2: Submultiset counting and `ℤ[i]` factorization bound -/

section Submultisets

private def submultisets {α : Type*} [DecidableEq α] (m : Multiset α) : Finset (Multiset α) :=
  m.powerset.toFinset

private lemma mem_submultisets {α : Type*} [DecidableEq α] {m t : Multiset α} :
    t ∈ submultisets m ↔ t ≤ m := by
  simp [submultisets, Multiset.mem_powerset]

private lemma card_submultisets_zero {α : Type*} [DecidableEq α] :
    (submultisets (0 : Multiset α)).card = 1 := by
  have h : submultisets (0 : Multiset α) = {0} := by
    ext t
    simp [mem_submultisets]
  rw [h, Finset.card_singleton]

private lemma card_submultisets_add {α : Type*} [DecidableEq α] (a b : Multiset α) :
    (submultisets (a + b)).card ≤ (submultisets a).card * (submultisets b).card := by
  have hsub : submultisets (a + b) ⊆
      (submultisets a ×ˢ submultisets b).image (fun p => p.1 + p.2) := by
    intro t ht
    rw [mem_submultisets] at ht
    refine Finset.mem_image.mpr ⟨(t ∩ a, t - (t ∩ a)), ?_, ?_⟩
    · refine Finset.mem_product.mpr ⟨?_, ?_⟩
      · rw [mem_submultisets, Multiset.le_iff_count]
        intro x
        rw [Multiset.count_inter]
        exact min_le_right _ _
      · rw [mem_submultisets, Multiset.le_iff_count]
        intro x
        rw [Multiset.count_sub, Multiset.count_inter]
        have hle := (Multiset.le_iff_count.mp ht) x
        rw [Multiset.count_add] at hle
        omega
    · ext x
      rw [Multiset.count_add, Multiset.count_sub, Multiset.count_inter]
      omega
  calc (submultisets (a + b)).card
      ≤ ((submultisets a ×ˢ submultisets b).image (fun p => p.1 + p.2)).card :=
        Finset.card_le_card hsub
    _ ≤ (submultisets a ×ˢ submultisets b).card := Finset.card_image_le
    _ = (submultisets a).card * (submultisets b).card := Finset.card_product _ _

private lemma card_submultisets_sum {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (s : Finset ι) (f : ι → Multiset α) :
    (submultisets (∑ i ∈ s, f i)).card ≤ ∏ i ∈ s, (submultisets (f i)).card := by
  induction s using Finset.induction_on with
  | empty => simp [card_submultisets_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact (card_submultisets_add _ _).trans (Nat.mul_le_mul_left _ ih)

private lemma card_submultisets_nsmul_singleton {α : Type*} [DecidableEq α] (a : ℕ) (x : α) :
    (submultisets (a • ({x} : Multiset α))).card ≤ a + 1 := by
  have hsub : submultisets (a • ({x} : Multiset α)) ⊆
      (Finset.range (a + 1)).image (fun k => k • ({x} : Multiset α)) := by
    intro t ht
    rw [mem_submultisets] at ht
    refine Finset.mem_image.mpr ⟨t.count x, ?_, ?_⟩
    · rw [Finset.mem_range, Nat.lt_succ_iff]
      have hle := (Multiset.le_iff_count.mp ht) x
      simpa [Multiset.count_nsmul] using hle
    · ext y
      by_cases hy : y = x
      · subst hy
        simp [Multiset.count_nsmul]
      · have hle := (Multiset.le_iff_count.mp ht) y
        simp only [Multiset.count_nsmul, Multiset.count_singleton, hy, ↓reduceIte,
          mul_zero] at hle ⊢
        omega
  calc (submultisets (a • ({x} : Multiset α))).card
      ≤ ((Finset.range (a + 1)).image (fun k => k • ({x} : Multiset α))).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.range (a + 1)).card := Finset.card_image_le
    _ = a + 1 := Finset.card_range _

private lemma card_submultisets_nsmul_of_card_le_two {α : Type*} [DecidableEq α]
    {m : Multiset α} (hm : m.card ≤ 2) (a : ℕ) :
    (submultisets (a • m)).card ≤ (a + 1) ^ 2 := by
  refine Quot.inductionOn m (fun l hl => ?_) hm
  change l.length ≤ 2 at hl
  match l with
  | [] =>
    change (submultisets (a • (0 : Multiset α))).card ≤ (a + 1) ^ 2
    rw [smul_zero, card_submultisets_zero]
    exact Nat.one_le_pow 2 (a + 1) (Nat.succ_pos a)
  | [x] =>
    change (submultisets (a • ({x} : Multiset α))).card ≤ (a + 1) ^ 2
    exact (card_submultisets_nsmul_singleton a x).trans (Nat.le_self_pow two_ne_zero _)
  | [x, y] =>
    have heq : (↑([x, y] : List α) : Multiset α) = {x} + {y} := rfl
    change (submultisets (a • (↑([x, y] : List α) : Multiset α))).card ≤ (a + 1) ^ 2
    rw [heq, smul_add]
    calc (submultisets (a • ({x} : Multiset α) + a • ({y} : Multiset α))).card
        ≤ (submultisets (a • ({x} : Multiset α))).card *
          (submultisets (a • ({y} : Multiset α))).card := card_submultisets_add _ _
      _ ≤ (a + 1) * (a + 1) :=
          Nat.mul_le_mul (card_submultisets_nsmul_singleton a x)
            (card_submultisets_nsmul_singleton a y)
      _ = (a + 1) ^ 2 := (sq _).symm
  | _ :: _ :: _ :: _ =>
    simp at hl

end Submultisets

section GaussianFactorization

private def gaussianUnits : Finset GaussianInt :=
  {1, -1, ⟨0, 1⟩, ⟨0, -1⟩}

private lemma card_gaussianUnits_le_four : gaussianUnits.card ≤ 4 := by
  unfold gaussianUnits
  exact (Finset.card_insert_le _ _).trans <| Nat.succ_le_succ <|
    (Finset.card_insert_le _ _).trans <| Nat.succ_le_succ <|
    (Finset.card_insert_le _ _).trans <| by simp

private lemma mem_gaussianUnits_of_isUnit {u : GaussianInt} (hu : IsUnit u) :
    u ∈ gaussianUnits := by
  have hnorm : u.norm = 1 := (Zsqrtd.norm_eq_one_iff' (by norm_num) u).mpr hu
  have hsq : u.re * u.re + u.im * u.im = 1 := by
    simpa [Zsqrtd.norm_def] using hnorm
  have hre_ge : -1 ≤ u.re := by nlinarith [mul_self_nonneg u.im, mul_self_nonneg (u.re + 1)]
  have hre_le : u.re ≤ 1 := by nlinarith [mul_self_nonneg u.im, mul_self_nonneg (u.re - 1)]
  have him_ge : -1 ≤ u.im := by nlinarith [mul_self_nonneg u.re, mul_self_nonneg (u.im + 1)]
  have him_le : u.im ≤ 1 := by nlinarith [mul_self_nonneg u.re, mul_self_nonneg (u.im - 1)]
  unfold gaussianUnits
  interval_cases h1 : u.re <;> interval_cases h2 : u.im
  all_goals try omega
  · have : u = -1 := Zsqrtd.ext h1 h2
    simp [this]
  · have : u = ⟨0, -1⟩ := Zsqrtd.ext h1 h2
    simp [this]
  · have : u = ⟨0, 1⟩ := Zsqrtd.ext h1 h2
    simp [this]
  · have : u = 1 := Zsqrtd.ext h1 h2
    simp [this]

private lemma card_associated_filter_le_four (S : Finset GaussianInt) (z₀ : GaussianInt)
    [DecidablePred (fun z => Associated z₀ z)] :
    (S.filter (fun z => Associated z₀ z)).card ≤ 4 := by
  classical
  have hsub : S.filter (fun z => Associated z₀ z) ⊆
      gaussianUnits.image (fun u => z₀ * u) := by
    intro z hz
    obtain ⟨u, rfl⟩ := (Finset.mem_filter.mp hz).2
    exact Finset.mem_image.mpr ⟨(u : GaussianInt), mem_gaussianUnits_of_isUnit u.isUnit, rfl⟩
  exact (Finset.card_le_card hsub).trans <| Finset.card_image_le.trans card_gaussianUnits_le_four

private lemma natAbs_norm_multiset_prod (s : Multiset GaussianInt) :
    s.prod.norm.natAbs = (s.map (fun x : GaussianInt => x.norm.natAbs)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
      Zsqrtd.norm_mul, Int.natAbs_mul, ih]

private lemma pow_card_le_multiset_prod {p : ℕ} (s : Multiset ℕ) (hs : ∀ d ∈ s, p ≤ d) :
    p ^ s.card ≤ s.prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.card_cons, Multiset.prod_cons, pow_succ']
    exact Nat.mul_le_mul (hs a (Multiset.mem_cons_self a s))
      (ih fun d hd => hs d (Multiset.mem_cons_of_mem hd))

private lemma card_factors'_natPrime_le_two {p : ℕ} (hp : p.Prime) :
    (Associates.factors' (p : GaussianInt)).card ≤ 2 := by
  have hcard : (Associates.factors' (p : GaussianInt)).card =
      (UniqueFactorizationMonoid.factors (p : GaussianInt)).card := by
    simp [Associates.factors']
  rw [hcard]
  set F := UniqueFactorizationMonoid.factors (p : GaussianInt)
  have hp0 : (p : GaussianInt) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hassoc : Associated F.prod (p : GaussianInt) :=
    UniqueFactorizationMonoid.factors_prod hp0
  have hnorm_eq : F.prod.norm = (p : GaussianInt).norm :=
    Zsqrtd.norm_eq_of_associated (by norm_num) hassoc
  have hprod_eq : (F.map (fun x : GaussianInt => x.norm.natAbs)).prod = p ^ 2 := by
    rw [← natAbs_norm_multiset_prod, hnorm_eq, Zsqrtd.norm_natCast]
    norm_cast
    exact (sq p).symm
  have hge : ∀ d ∈ F.map (fun x : GaussianInt => x.norm.natAbs), p ≤ d := by
    intro d hd
    obtain ⟨x, hxF, rfl⟩ := Multiset.mem_map.mp hd
    have hx_irred : Irreducible x := UniqueFactorizationMonoid.irreducible_of_factor x hxF
    have hne1 : x.norm.natAbs ≠ 1 := fun h1 =>
      hx_irred.not_isUnit (Zsqrtd.norm_eq_one_iff.mp h1)
    have hdvd : x.norm.natAbs ∣ p ^ 2 := by
      rw [← hprod_eq]
      exact Multiset.dvd_prod (Multiset.mem_map_of_mem _ hxF)
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp hdvd
    have hk0 : k ≠ 0 := by
      intro h0
      rw [h0, pow_zero] at hk
      exact hne1 hk
    rw [hk]
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos (Nat.one_le_iff_ne_zero.mpr hk0)
  have hpow : p ^ F.card ≤ p ^ 2 := by
    have hlen : F.card = (F.map (fun x : GaussianInt => x.norm.natAbs)).card :=
      (Multiset.card_map _ F).symm
    rw [hlen, ← hprod_eq]
    exact pow_card_le_multiset_prod _ hge
  exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hpow

private lemma factors'_one : Associates.factors' (1 : GaussianInt) = 0 := by
  have h : (Associates.factors' (1 : GaussianInt) : Associates.FactorSet GaussianInt) =
      WithTop.some (0 : Multiset { a : Associates GaussianInt // Irreducible a }) := by
    rw [← Associates.factors_mk (1 : GaussianInt) one_ne_zero, Associates.mk_one,
      Associates.factors_one]
    rfl
  exact WithTop.coe_inj.mp h

private lemma factors'_mul {a b : GaussianInt} (ha : a ≠ 0) (hb : b ≠ 0) :
    Associates.factors' (a * b) = Associates.factors' a + Associates.factors' b := by
  have h : (Associates.factors' (a * b) : Associates.FactorSet GaussianInt) =
      ((Associates.factors' a + Associates.factors' b : Multiset _) :
        Associates.FactorSet GaussianInt) := by
    rw [← Associates.factors_mk (a * b) (mul_ne_zero ha hb), ← Associates.mk_mul_mk,
      Associates.factors_mul, Associates.factors_mk a ha, Associates.factors_mk b hb,
      Associates.FactorSet.coe_add]
  exact WithTop.coe_inj.mp h

private lemma factors'_pow {a : GaussianInt} (ha : a ≠ 0) (k : ℕ) :
    Associates.factors' (a ^ k) = k • Associates.factors' a := by
  induction k with
  | zero => simp [factors'_one]
  | succ k ih =>
    rw [pow_succ, factors'_mul (pow_ne_zero k ha) ha, ih, add_smul, one_smul]

private lemma factors'_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → GaussianInt)
    (hf : ∀ i ∈ s, f i ≠ 0) :
    Associates.factors' (∏ i ∈ s, f i) = ∑ i ∈ s, Associates.factors' (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [factors'_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ha0 : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hs0 : ∏ i ∈ s, f i ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [factors'_mul ha0 hs0, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private lemma factors'_nat_eq_sum {N : ℕ} (hN : N ≠ 0) :
    Associates.factors' (N : GaussianInt) =
      ∑ p ∈ N.primeFactors, (N.factorization p) • Associates.factors' (p : GaussianInt) := by
  have hN_eq : N = ∏ p ∈ N.primeFactors, p ^ (N.factorization p) := by
    have h1 := Nat.prod_factorization_pow_eq_self hN
    rw [Finsupp.prod, Nat.support_factorization] at h1
    exact h1.symm
  conv_lhs => rw [hN_eq]
  rw [Nat.cast_prod, factors'_prod]
  · refine Finset.sum_congr rfl fun p hp => ?_
    have hp0 : (p : GaussianInt) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
    rw [Nat.cast_pow, factors'_pow hp0]
  · intro p hp
    rw [Nat.cast_pow]
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)

end GaussianFactorization

/-- Two-squares lattice point count: if `λ² = N` for a positive integer `N`,
then `#ℰ_λ ≤ 4 d(N)²`. -/
theorem freqs_card_le_four_mul_divisors_sq {lam : ℝ} {N : ℕ}
    (hN : lam ^ 2 = (N : ℝ)) (hNpos : 1 ≤ N) :
    (freqs lam).card ≤ 4 * N.divisors.card ^ 2 := by
  classical
  have hN0 : N ≠ 0 := by omega
  have hN_gi0 : (N : GaussianInt) ≠ 0 := Nat.cast_ne_zero.mpr hN0
  -- Embed `freqs lam` injectively into `ℤ[i]`.
  let embed : ℤ × ℤ → GaussianInt := fun p => ⟨p.1, p.2⟩
  have hembed_inj : Function.Injective embed := by
    intro p q hpq
    exact Prod.ext (congrArg Zsqrtd.re hpq) (congrArg Zsqrtd.im hpq)
  set S : Finset GaussianInt := (freqs lam).image embed
  have hS_card : (freqs lam).card = S.card := (Finset.card_image_of_injective _ hembed_inj).symm
  -- Every `z ∈ S` has norm `N`, hence is nonzero and divides `(N : ℤ[i])`.
  have hS_norm : ∀ z ∈ S, z.norm = (N : ℤ) := by
    intro z hz
    obtain ⟨ξ, hξ, rfl⟩ := Finset.mem_image.mp hz
    have hξ_eq : (ξ.1 : ℝ) ^ 2 + (ξ.2 : ℝ) ^ 2 = (N : ℝ) := by
      have h1 : (ξ.1 : ℝ) ^ 2 + (ξ.2 : ℝ) ^ 2 = lam ^ 2 := by
        simpa [freqs] using (Finset.mem_filter.mp hξ).2
      linarith
    have hξ_int : ξ.1 * ξ.1 + ξ.2 * ξ.2 = (N : ℤ) := by
      have : ((ξ.1 * ξ.1 + ξ.2 * ξ.2 : ℤ) : ℝ) = ((N : ℤ) : ℝ) := by
        push_cast
        linarith
      exact_mod_cast this
    simpa [embed, Zsqrtd.norm_def] using hξ_int
  have hS_ne0 : ∀ z ∈ S, z ≠ 0 := by
    intro z hz h0
    have hn := hS_norm z hz
    rw [h0, Zsqrtd.norm_zero] at hn
    omega
  have hS_dvd : ∀ z ∈ S, z ∣ (N : GaussianInt) := by
    intro z hz
    refine ⟨star z, ?_⟩
    have hmul := Zsqrtd.norm_eq_mul_conj z
    rw [hS_norm z hz] at hmul
    simpa using hmul
  -- Map `S` into `submultisets (Associates.factors' (N : ℤ[i]))` with fibers of size `≤ 4`.
  set F_img := S.image (Associates.factors' (α := GaussianInt))
  have hfiber_card : ∀ m ∈ F_img,
      (S.filter (fun z => Associates.factors' z = m)).card ≤ 4 := by
    intro m hm
    obtain ⟨z₀, hz₀S, rfl⟩ := Finset.mem_image.mp hm
    have hsub : S.filter (fun z => Associates.factors' z = Associates.factors' z₀) ⊆
        S.filter (fun z => Associated z₀ z) := by
      intro z hz
      obtain ⟨hzS, hfeq⟩ := Finset.mem_filter.mp hz
      refine Finset.mem_filter.mpr ⟨hzS, ?_⟩
      have hmk_eq : Associates.mk z = Associates.mk z₀ := by
        apply Associates.eq_of_factors_eq_factors
        rw [Associates.factors_mk z (hS_ne0 z hzS), Associates.factors_mk z₀ (hS_ne0 z₀ hz₀S),
          hfeq]
      exact (Associates.mk_eq_mk_iff_associated.mp hmk_eq).symm
    exact (Finset.card_le_card hsub).trans (card_associated_filter_le_four S z₀)
  have hS_le_four : S.card ≤ 4 * F_img.card := by
    have hsum : S.card = ∑ m ∈ F_img, (S.filter (fun z => Associates.factors' z = m)).card :=
      Finset.card_eq_sum_card_fiberwise (fun z hz => Finset.mem_image_of_mem _ hz)
    rw [hsum, mul_comm]
    exact Finset.sum_le_card_nsmul F_img _ 4 hfiber_card
  have hF_sub : F_img ⊆ submultisets (Associates.factors' (N : GaussianInt)) := by
    intro m hm
    obtain ⟨z, hzS, rfl⟩ := Finset.mem_image.mp hm
    rw [mem_submultisets]
    have hle : (Associates.mk z).factors ≤ (Associates.mk (N : GaussianInt)).factors :=
      Associates.factors_mono (Associates.mk_le_mk_iff_dvd.mpr (hS_dvd z hzS))
    rw [Associates.factors_mk z (hS_ne0 z hzS), Associates.factors_mk (N : GaussianInt) hN_gi0]
      at hle
    exact WithTop.coe_le_coe.mp hle
  -- Bound `#submultisets(factors' N) ≤ d(N)²`.
  have hsubm_bound : (submultisets (Associates.factors' (N : GaussianInt))).card ≤
      N.divisors.card ^ 2 := by
    rw [factors'_nat_eq_sum hN0]
    calc (submultisets (∑ p ∈ N.primeFactors,
            (N.factorization p) • Associates.factors' (p : GaussianInt))).card
        ≤ ∏ p ∈ N.primeFactors,
            (submultisets ((N.factorization p) • Associates.factors' (p : GaussianInt))).card :=
          card_submultisets_sum _ _
      _ ≤ ∏ p ∈ N.primeFactors, (N.factorization p + 1) ^ 2 :=
          Finset.prod_le_prod fun p hp =>
            card_submultisets_nsmul_of_card_le_two
              (card_factors'_natPrime_le_two (Nat.prime_of_mem_primeFactors hp)) _
      _ = (∏ p ∈ N.primeFactors, (N.factorization p + 1)) ^ 2 := by
          rw [Finset.prod_pow]
      _ = N.divisors.card ^ 2 := by rw [Nat.card_divisors hN0]
  calc (freqs lam).card = S.card := hS_card
    _ ≤ 4 * F_img.card := hS_le_four
    _ ≤ 4 * (submultisets (Associates.factors' (N : GaussianInt))).card :=
        Nat.mul_le_mul_left 4 (Finset.card_le_card hF_sub)
    _ ≤ 4 * N.divisors.card ^ 2 := Nat.mul_le_mul_left 4 hsubm_bound

/-! ### Part 3: Claim I ready sub-polynomial bounds on `#ℰ_λ` -/

/-- For every `η > 0`, there is `C > 0` such that `#ℰ_λ ≤ C λ^η` for all `λ ≥ 1`. -/
theorem freqs_card_le_const_mul_rpow {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ lam : ℝ, 1 ≤ lam → ((freqs lam).card : ℝ) ≤ C * lam ^ η := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := divisors_card_le_const_mul_rpow (η := η / 4) (by positivity)
  refine ⟨4 * C₀ ^ 2, by positivity, fun lam hlam => ?_⟩
  have hlam0 : 0 < lam := by linarith
  by_cases hne : (freqs lam).Nonempty
  · obtain ⟨ξ, hξ⟩ := hne
    have hξ_eq : (ξ.1 : ℝ) ^ 2 + (ξ.2 : ℝ) ^ 2 = lam ^ 2 :=
      (mem_freqs hlam0.le ξ).mp hξ
    set N : ℕ := ξ.1.natAbs ^ 2 + ξ.2.natAbs ^ 2
    have hN : lam ^ 2 = (N : ℝ) := by
      have h1 : (N : ℝ) = (ξ.1 : ℝ) ^ 2 + (ξ.2 : ℝ) ^ 2 := by
        simp [N]
      linarith
    have hNpos : 1 ≤ N := by
      have : (1 : ℝ) ≤ (N : ℝ) := by nlinarith
      exact_mod_cast this
    have hcard : ((freqs lam).card : ℝ) ≤ 4 * (N.divisors.card : ℝ) ^ 2 := by
      exact_mod_cast freqs_card_le_four_mul_divisors_sq hN hNpos
    have hdiv : (N.divisors.card : ℝ) ≤ C₀ * (N : ℝ) ^ (η / 4) := hC₀ N hNpos
    have hdiv_sq : (N.divisors.card : ℝ) ^ 2 ≤ (C₀ * (N : ℝ) ^ (η / 4)) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hdiv 2
    have hrpow : ((N : ℝ) ^ (η / 4)) ^ 2 = lam ^ η := by
      rw [← hN, ← Real.rpow_natCast lam 2, ← Real.rpow_mul hlam0.le,
        ← Real.rpow_natCast _ 2, ← Real.rpow_mul hlam0.le]
      congr 1
      push_cast
      ring
    calc ((freqs lam).card : ℝ)
        ≤ 4 * (N.divisors.card : ℝ) ^ 2 := hcard
      _ ≤ 4 * (C₀ * (N : ℝ) ^ (η / 4)) ^ 2 := by linarith
      _ = 4 * C₀ ^ 2 * ((N : ℝ) ^ (η / 4)) ^ 2 := by ring
      _ = 4 * C₀ ^ 2 * lam ^ η := by rw [hrpow]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity

/-- For every `η > 0`, `#ℰ_λ ≤ λ^η` for all sufficiently large `λ`. -/
theorem freqs_card_le_rpow_eventually {η : ℝ} (hη : 0 < η) :
    ∃ lam₀ : ℝ, ∀ lam : ℝ, lam₀ ≤ lam → ((freqs lam).card : ℝ) ≤ lam ^ η := by
  obtain ⟨C, hC_pos, hC⟩ := freqs_card_le_const_mul_rpow (η := η / 2) (by positivity)
  set M : ℝ := max C 1
  have hM1 : 1 ≤ M := le_max_right C 1
  have hCM : C ≤ M := le_max_left C 1
  refine ⟨max 1 (M ^ (2 / η)), fun lam hlam => ?_⟩
  have hlam1 : 1 ≤ lam := (le_max_left _ _).trans hlam
  have hlam0 : 0 < lam := by linarith
  have hMpow_le : M ^ (2 / η) ≤ lam := (le_max_right _ _).trans hlam
  have hC_le : C ≤ lam ^ (η / 2) := by
    calc C ≤ M := hCM
      _ = (M ^ (2 / η)) ^ (η / 2) := by
          rw [← Real.rpow_mul (by linarith), show (2 / η) * (η / 2) = 1 by field_simp,
            Real.rpow_one]
      _ ≤ lam ^ (η / 2) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) hMpow_le (by positivity)
  calc ((freqs lam).card : ℝ)
      ≤ C * lam ^ (η / 2) := hC lam hlam1
    _ ≤ lam ^ (η / 2) * lam ^ (η / 2) :=
        mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg hlam0.le _)
    _ = lam ^ (η / 2 + η / 2) := (Real.rpow_add hlam0 _ _).symm
    _ = lam ^ η := by congr 1; ring

end P256.ClaimI.DivisorBound
