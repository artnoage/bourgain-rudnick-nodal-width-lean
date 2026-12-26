module

public import Mathlib

@[expose] public section

/-!
# Moment inversion with separated nodes (leaf lemma, sorry-free)

Statement: nodes `z_j` with `|z_j| ≤ 1`, pairwise `δ`-separated, weights `b_j`,
`|∑_j b_j z_j^h| ≤ ε` for `h < #S`. Then every `|b_k| δ^{#S-1} ≤ 2^{#S-1} ε`.

The proof avoids polynomials: multiplying the weights by `(z_j - w)` turns the
moment sequence `μ_h` into `μ_{h+1} - w μ_h`; doing this for all nodes but `z_k`
kills every weight except the `k`-th.
-/

open Finset

namespace P256.Moments

variable {ι : Type*} [DecidableEq ι]

omit [DecidableEq ι] in
/-- One step: multiplying the weights by `(z_j - w)` costs a factor `2` and one moment. -/
lemma step (S : Finset ι) (b z : ι → ℂ) (w : ℂ) (hw : ‖w‖ ≤ 1) (ε : ℝ) (h : ℕ)
    (h0 : ‖∑ j ∈ S, b j * z j ^ h‖ ≤ ε) (h1 : ‖∑ j ∈ S, b j * z j ^ (h + 1)‖ ≤ ε) :
    ‖∑ j ∈ S, (b j * (z j - w)) * z j ^ h‖ ≤ 2 * ε := by
  have e : ∑ j ∈ S, (b j * (z j - w)) * z j ^ h =
      ∑ j ∈ S, b j * z j ^ (h + 1) - w * ∑ j ∈ S, b j * z j ^ h := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [e]
  calc ‖∑ j ∈ S, b j * z j ^ (h + 1) - w * ∑ j ∈ S, b j * z j ^ h‖
      ≤ ‖∑ j ∈ S, b j * z j ^ (h + 1)‖ + ‖w‖ * ‖∑ j ∈ S, b j * z j ^ h‖ := by
        rw [← norm_mul]; exact norm_sub_le _ _
    _ ≤ ε + 1 * ε := by
        gcongr
    _ = 2 * ε := by ring

/-- Iterating `step` over a set `T` of nodes. -/
lemma iterate (S : Finset ι) (b z : ι → ℂ) (ε : ℝ) (n : ℕ)
    (hmom : ∀ h < n, ‖∑ j ∈ S, b j * z j ^ h‖ ≤ ε) (T : Finset ι)
    (hT : ∀ l ∈ T, ‖z l‖ ≤ 1) :
    ∀ h, h + T.card < n →
      ‖∑ j ∈ S, (b j * ∏ l ∈ T, (z j - z l)) * z j ^ h‖ ≤ 2 ^ T.card * ε := by
  induction T using Finset.induction_on with
  | empty =>
    intro h hh
    simpa using hmom h (by simpa using hh)
  | insert a T haT ih =>
    intro h hh
    rw [Finset.card_insert_of_notMem haT] at hh ⊢
    have ih' := ih (fun l hl => hT l (Finset.mem_insert_of_mem hl))
    have hza : ‖z a‖ ≤ 1 := hT a (Finset.mem_insert_self a T)
    have e : ∀ j, b j * ∏ l ∈ insert a T, (z j - z l) =
        (b j * ∏ l ∈ T, (z j - z l)) * (z j - z a) := by
      intro j; rw [Finset.prod_insert haT]; ring
    simp only [e]
    have := step S (fun j => b j * ∏ l ∈ T, (z j - z l)) z (z a) hza (2 ^ T.card * ε) h
      (ih' h (by omega)) (ih' (h + 1) (by omega))
    rw [pow_succ]
    linarith

/-- **Moment inversion.** -/
theorem coeff_bound (S : Finset ι) (b z : ι → ℂ) (δ ε : ℝ)
    (hz : ∀ j ∈ S, ‖z j‖ ≤ 1) (hsep : ∀ j ∈ S, ∀ l ∈ S, j ≠ l → δ ≤ ‖z j - z l‖)
    (hδ : 0 ≤ δ) (hmom : ∀ h < S.card, ‖∑ j ∈ S, b j * z j ^ h‖ ≤ ε)
    {k : ι} (hk : k ∈ S) :
    ‖b k‖ * δ ^ (S.card - 1) ≤ 2 ^ (S.card - 1) * ε := by
  have hcard : (S.erase k).card = S.card - 1 := Finset.card_erase_of_mem hk
  have hpos : 0 < S.card := Finset.card_pos.mpr ⟨k, hk⟩
  have key := iterate S b z ε S.card hmom (S.erase k)
    (fun l hl => hz l (Finset.mem_of_mem_erase hl)) 0 (by omega)
  rw [hcard] at key
  -- only the `k`-th term survives
  have hsum : ∑ j ∈ S, (b j * ∏ l ∈ S.erase k, (z j - z l)) * z j ^ 0 =
      b k * ∏ l ∈ S.erase k, (z k - z l) := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro j hj hjk
      have : ∏ l ∈ S.erase k, (z j - z l) = 0 :=
        Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hjk, hj⟩) (sub_self _)
      simp [this]
    · intro h; exact absurd hk h
  rw [hsum, norm_mul, norm_prod] at key
  have hprod : δ ^ (S.card - 1) ≤ ∏ l ∈ S.erase k, ‖z k - z l‖ := by
    rw [← hcard, ← Finset.prod_const]
    apply Finset.prod_le_prod₀ (fun _ _ => hδ)
    intro l hl
    exact hsep k hk l (Finset.mem_of_mem_erase hl) (Finset.ne_of_mem_erase hl).symm
  calc ‖b k‖ * δ ^ (S.card - 1) ≤ ‖b k‖ * ∏ l ∈ S.erase k, ‖z k - z l‖ :=
        mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
    _ ≤ _ := key

/-- The form used for lattice directions: nodes on the unit circle, separated
by `1/λ`, give `|b_k| ≤ (2λ)^{#S-1} ε`. -/
theorem coeff_bound_lattice (S : Finset ι) (b z : ι → ℂ) (lam ε : ℝ) (hlam : 0 < lam)
    (hz : ∀ j ∈ S, ‖z j‖ ≤ 1) (hsep : ∀ j ∈ S, ∀ l ∈ S, j ≠ l → 1 / lam ≤ ‖z j - z l‖)
    (hmom : ∀ h < S.card, ‖∑ j ∈ S, b j * z j ^ h‖ ≤ ε) {k : ι} (hk : k ∈ S) :
    ‖b k‖ ≤ (2 * lam) ^ (S.card - 1) * ε := by
  have := coeff_bound S b z (1 / lam) ε hz hsep (by positivity) hmom hk
  have hp : 0 < (1 / lam) ^ (S.card - 1) := by positivity
  rw [mul_pow]
  calc ‖b k‖ = ‖b k‖ * (1 / lam) ^ (S.card - 1) * lam ^ (S.card - 1) := by
        rw [mul_assoc, ← mul_pow, one_div, inv_mul_cancel₀ hlam.ne', one_pow, mul_one]
    _ ≤ 2 ^ (S.card - 1) * ε * lam ^ (S.card - 1) := by gcongr
    _ = 2 ^ (S.card - 1) * lam ^ (S.card - 1) * ε := by ring

end P256.Moments
