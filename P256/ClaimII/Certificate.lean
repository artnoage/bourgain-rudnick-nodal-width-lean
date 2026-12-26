module

public import P256.ClaimII.Evaluation

@[expose] public section

/-!
# From an exact algebraic obstruction to Claim II

This is the uniformity step of §6.1 and the application in §6.2. First restrict to
a subsequence of fixed cardinality. A polynomial system of fixed arity now suffices.
-/

noncomputable section

open Filter Topology Metric
open P256.ClaimII.Algebraic

namespace P256.ClaimII

namespace Family

variable {k q : ℕ} (b : Family k) (ns : ℕ → ℕ) (ht : Tendsto ns atTop atTop)

def along (b : Family k) (ns : ℕ → ℕ) (ht : Tendsto ns atTop atTop) : Scale where
  t n := b.scale.t (ns n)
  pos n := b.scale.pos (ns n)
  lim := b.scale.lim.comp ht

lemma small_along {f : ℕ → ℂ} (h : b.scale.Small f) :
    (b.along ns ht).Small (fun n ↦ f (ns n)) :=
  fun d ↦ ht.eventually (h d)

variable (u : ∀ n, Fin q ≃ ↥(b.a (ns n)).J) (x : ℕ → ℝ) (hx : Tendsto x atTop (𝓝 0))

include hx in
lemma equations_small (h : b.scale.Flat (b.M 0)) (i : Index) :
    (b.along ns ht).Small (fun n ↦
      equation (fun j ↦ ((b.a (ns n)).parameters (u n) j : ℂ))
        ((b.a (ns n)).values (u n) (x (ns n))) i) := by
  cases i with
  | start =>
    refine (b.small_along ns ht (h x hx)).congr (Eventually.of_forall fun n ↦ ?_)
    rw [equation, Data.moments_eval]
    exact ((b.a (ns n)).tr_F _).symm
  | pair =>
    intro d
    filter_upwards [ht.eventually (hx.eventually
      (ball_mem_nhds _ (by norm_num : (0 : ℝ) < 3)))] with n hn
    have hu : |x (ns n)| < 3 := by simpa using mem_ball_zero_iff.mp hn
    rw [equation, Data.pairing_values _ _ hu, sub_self, norm_zero]
    exact pow_nonneg ((b.along ns ht).pos n).le _
  | test j =>
    refine (b.small_along ns ht (b.tests_flat h j x hx)).congr
      (Eventually.of_forall fun n ↦ ?_)
    rw [equation, Data.moments_eval]
    rfl

include hx u in
lemma K_along (he : ExactObstruction) (h : b.scale.Flat (b.M 0)) :
    (b.along ns ht).Small (fun n ↦ (b.a (ns n)).K (x (ns n))) := by
  let s := b.along ns ht
  let p := fun n ↦ (b.a (ns n)).parameters (u n)
  let v := fun n ↦ (b.a (ns n)).values (u n) (x (ns n))
  have hp : ∀ j, s.Moderate (fun n ↦ (p n j : ℂ)) := by
    intro j
    refine ⟨1, Eventually.of_forall fun n ↦ ?_⟩
    rw [pow_one]
    have hl := (b.a (ns n)).pos
    exact (mul_le_mul_of_nonneg_right ((b.a (ns n)).parameters_bound (u n) j)
      (s.pos n).le).trans (by change _ * (1 / (b.a (ns n)).lam) ≤ 1; field_simp; exact le_rfl)
  have hv : ∀ j, s.Moderate (fun n ↦ v n j) := by
    intro j
    apply s.moderate_of_bound (C := 1)
    filter_upwards [ht.eventually (hx.eventually
      (ball_mem_nhds _ (by norm_num : (0 : ℝ) < 3)))] with n hn
    exact (b.a (ns n)).values_bound (u n) j (by simpa using mem_ball_zero_iff.mp hn)
  have hw := target_small he s p v (fun n ↦ (b.a (ns n)).admissible (u n)) hp hv
    (b.equations_small ns ht u x hx h)
  have hm : s.Small (fun n ↦ det (v n) * (b.a (ns n)).K (x (ns n))) :=
    hw.congr (Eventually.of_forall fun _ ↦ Data.target_eval _ _ _)
  exact hm.cancel 2 (Eventually.of_forall fun n ↦ ((b.a (ns n)).det_values (u n) _).ge)

include hx in
lemma K_path (he : ExactObstruction) (h : b.scale.Flat (b.M 0)) :
    b.scale.Small (fun n ↦ (b.a n).K (x n)) := by
  intro d
  by_contra hn
  have hf : ∃ᶠ n in atTop, ∃ q ∈ Finset.range (k + 1),
      (b.a n).J.card = q ∧ ¬ ‖(b.a n).K (x n)‖ ≤ b.scale.t n ^ d := by
    refine (show ∃ᶠ n in atTop, ¬ ‖(b.a n).K (x n)‖ ≤ b.scale.t n ^ d from
      not_eventually.mp hn).mono ?_
    intro n hne
    exact ⟨_, Finset.mem_range.mpr (Nat.lt_succ_of_le (b.card n)), rfl, hne⟩
  obtain ⟨q, _, hq⟩ := (frequently_exists_finset _).mp hf
  obtain ⟨ns, ht, hu⟩ := exists_seq_forall_of_frequently hq
  let u : ∀ n, Fin q ≃ ↥(b.a (ns n)).J := fun n ↦
    (Fintype.equivFinOfCardEq (by simpa using (hu n).1)).symm
  obtain ⟨n, hb⟩ := (b.K_along ns ht u x hx he h d).exists
  exact (hu n).2 hb

end Family

/-- Only the exact algebraic common-component obstruction of §6.1 remains. -/
theorem claimII_of_exact (he : ExactObstruction) : Assembly.ClaimII :=
  claimII_of_curvature fun b h x hx ↦ b.K_path x hx he h

end P256.ClaimII
