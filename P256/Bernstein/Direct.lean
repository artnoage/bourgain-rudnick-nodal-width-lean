module

public import P256.Bernstein.Groups
public import P256.Submean

@[expose] public section

/-!
# The four frequency groups of the direct Gaussian argument

This file proves (G) and (I) of the direct Gaussian argument §4. The amplitudes are
always indexed by Fin m. Empty groups and zero amplitudes are allowed.
-/

open Complex Finset

noncomputable section

namespace P256.Bernstein

variable {m : ℕ} {σ T δ c K : ℝ}

private def tag (q a b : ℝ) : Fin 4 :=
  if |a| < q then (if 0 ≤ b then 0 else 1) else (if 0 ≤ a then 2 else 3)

private theorem unit_bounds {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) : |a| ≤ 1 ∧ |b| ≤ 1 := by
  constructor
  · rw [abs_le]
    constructor <;> nlinarith [sq_nonneg b]
  · rw [abs_le]
    constructor <;> nlinarith [sq_nonneg a]

private theorem far_normal {a b q : ℝ} (hc : 0 < c) (hu : a ^ 2 + b ^ 2 = 1)
    (hq : q ≤ 1 - c) (ha : |a| < q) : c ≤ |b| := by
  have hh : |a| ^ 2 ≤ (1 - c) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (ha.le.trans hq) _
  rw [sq_abs] at hh
  have hh' : c ≤ 1 := by linarith [abs_nonneg a]
  apply le_of_sq_le_sq _ (abs_nonneg _)
  rw [sq_abs]
  nlinarith

private theorem different_signs {a b r : ℝ} (ha : r ≤ |a|) (hb : r ≤ |b|)
    (h : ¬ (0 ≤ a ↔ 0 ≤ b)) : 2 * r ≤ |a - b| := by
  rcases le_or_gt 0 a with ha' | ha'
  · have hb' : b < 0 := lt_of_not_ge fun hn ↦ h (iff_of_true ha' hn)
    rw [abs_of_nonneg ha'] at ha
    rw [abs_of_neg hb'] at hb
    linarith [le_abs_self (a - b)]
  · have hb' : 0 ≤ b := le_of_not_gt fun hn ↦
      h (iff_of_false (not_le.mpr ha') (not_le.mpr hn))
    rw [abs_of_neg ha'] at ha
    rw [abs_of_nonneg hb'] at hb
    linarith [neg_le_abs (a - b)]

private theorem cut (α : Fin m → ℝ) (hc : 0 < c) :
    ∃ q ∈ Set.Icc (1 - 2 * c) (1 - c),
      ∀ i, c / (2 * ((m : ℝ) + 1)) ≤ abs (|α i| - q) := by
  let S := univ.image fun i ↦ |α i|
  obtain ⟨q, hq, hg⟩ := P256.Submean.exists_gap S (u := 1 - 2 * c) hc
  refine ⟨q, ⟨hq.1, by linarith [hq.2]⟩, fun i ↦ ?_⟩
  apply le_trans _ (hg |α i| (mem_image_of_mem _ (mem_univ i)))
  have hs : S.card ≤ m := card_image_le.trans (by simp)
  gcongr

private theorem mixed_gap {q a b d : ℝ} (ha : |a| < q) (hb : ¬ |b| < q)
    (ha' : d ≤ abs (|a| - q)) (hb' : d ≤ abs (|b| - q)) : 2 * d ≤ |a - b| := by
  rw [abs_of_neg (sub_neg.mpr ha)] at ha'
  rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt hb))] at hb'
  have h := abs_abs_sub_abs_le_abs_sub b a
  rw [abs_sub_comm b a] at h
  linarith [le_abs_self (|b| - |a|)]

/-- Separation between different groups, equation (G). -/
private theorem separated (α β : Fin m → ℝ) (hσ : 0 < σ) (hδ : 0 ≤ δ)
    (hc : 0 < c) (hc2 : c ≤ 2 / 9)
    (hgap : T ≤ σ * (c / ((m : ℝ) + 1))) (hfar : T ≤ σ * (δ * c))
    (hunit : ∀ i, α i ^ 2 + β i ^ 2 = 1)
    (hsep : ∀ i j, i ≠ j →
      δ * Real.sqrt ((α i - α j) ^ 2 + (β i - β j) ^ 2) ≤ |α i - α j|)
    {q : ℝ} (hq : q ∈ Set.Icc (1 - 2 * c) (1 - c))
    (hcut : ∀ i, c / (2 * ((m : ℝ) + 1)) ≤ abs (|α i| - q))
    (i j : Fin m) (hg : tag q (α i) (β i) ≠ tag q (α j) (β j)) :
    T ≤ σ * |α i - α j| := by
  have hmixed (k l : Fin m) (h : |α k| < q) (h' : ¬ |α l| < q) :
      T ≤ σ * |α k - α l| := by
    refine hgap.trans (mul_le_mul_of_nonneg_left ?_ hσ.le)
    have hkl := mixed_gap h h' (hcut k) (hcut l)
    rw [show c / ((m : ℝ) + 1) = 2 * (c / (2 * ((m : ℝ) + 1))) by field_simp]
    exact hkl
  by_cases hi : |α i| < q
  · by_cases hj : |α j| < q
    · have hne : i ≠ j := by rintro rfl; exact hg rfl
      have hd : ¬ (0 ≤ β i ↔ 0 ≤ β j) := by
        intro he
        exact hg (by simp [tag, hi, hj, he])
      have hb := different_signs (far_normal hc (hunit i) hq.2 hi)
        (far_normal hc (hunit j) hq.2 hj) hd
      refine hfar.trans (mul_le_mul_of_nonneg_left
        (le_trans (mul_le_mul_of_nonneg_left ?_ hδ) (hsep i j hne)) hσ.le)
      calc
        c ≤ |β i - β j| := by linarith
        _ = Real.sqrt ((β i - β j) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ _ := Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
    · exact hmixed i j hi hj
  · by_cases hj : |α j| < q
    · rw [abs_sub_comm]
      exact hmixed j i hj hi
    · have hd : ¬ (0 ≤ α i ↔ 0 ≤ α j) := by
        intro he
        exact hg (by simp [tag, hi, hj, he])
      have ha := different_signs (le_of_not_gt hi) (le_of_not_gt hj) hd
      apply hgap.trans
      refine mul_le_mul_of_nonneg_left ?_ hσ.le
      exact (div_le_self hc.le (by simp : (1 : ℝ) ≤ m + 1)).trans (by linarith [hq.1])

/-- The two far groups have a common normal sign and stay in the contracted window. -/
private theorem far_tag {q x y : ℝ} (hy : x ^ 2 + y ^ 2 = 1) (hq : q ≤ 1 - c)
    {k : Fin 4} {b : ℝ} (hk : k = 0 ∧ b = 1 ∨ k = 1 ∧ b = -1)
    (h : tag q x y = k) : |x| ≤ 1 - c ∧ y = b * Real.sqrt (1 - x ^ 2) := by
  have hr : Real.sqrt (1 - x ^ 2) = |y| := by
    rw [show 1 - x ^ 2 = y ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  rw [hr]
  rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · unfold tag at h
    split_ifs at h with hx hy' <;> try contradiction
    exact ⟨hx.le.trans hq, by simp [abs_of_nonneg hy']⟩
  · unfold tag at h
    split_ifs at h with hx hy' <;> try contradiction
    exact ⟨hx.le.trans hq, by simp [abs_of_neg (lt_of_not_ge hy')]⟩

private theorem near_tag {q x y : ℝ} (hx : |x| ≤ 1) (hq : 1 - 2 * c ≤ q)
    {k : Fin 4} {b : ℝ} (hk : k = 2 ∧ b = 1 ∨ k = 3 ∧ b = -1)
    (h : tag q x y = k) : |x - b| ≤ 2 * c := by
  rw [abs_le]
  rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · unfold tag at h
    split_ifs at h <;> try contradiction
    rename_i hq' hx'
    rw [abs_of_nonneg hx'] at hx hq'
    constructor <;> linarith
  · unfold tag at h
    split_ifs at h <;> try contradiction
    rename_i hq' hx'
    rw [abs_of_neg (lt_of_not_ge hx')] at hx hq'
    constructor <;> linarith

private theorem mask_support {g : Fin m → Fin 4} {k : Fin 4} {a : Fin m → ℂ}
    {i : Fin m} (h : mask g k a i ≠ 0) : g i = k := by
  by_contra hn
  exact h (by simp [mask, hn])

private theorem mask_mul (g : Fin m → Fin 4) (k : Fin 4) (d a : Fin m → ℂ) :
    mask g k (fun i ↦ d i * a i) = fun i ↦ d i * mask g k a i := by
  funext i
  by_cases h : g i = k <;> simp [mask, h]

/-- Equation (I), with exactly the coefficient and Gaussian cost bounds from (D).
The caller may then use (F) to absorb the term 24 B₀. -/
theorem direct_gaussian_I (α β : Fin m → ℝ) (a : Fin m → ℂ)
    (hσ : 0 < σ) (hT : 0 ≤ T) (hδ : 0 ≤ δ) (hc : 0 < c) (hc2 : c ≤ 2 / 9)
    (hm : (m : ℝ) / σ ≤ c) (hgap : T ≤ σ * (c / ((m : ℝ) + 1)))
    (hfar : T ≤ σ * (δ * c))
    (hunit : ∀ i, α i ^ 2 + β i ^ 2 = 1)
    (hsep : ∀ i j, i ≠ j →
      δ * Real.sqrt ((α i - α j) ^ 2 + (β i - β j) ^ 2) ≤ |α i - α j|)
    (hsum : ∑ i, ‖a i‖ ≤ K * l2 (fun r ↦ waves α a r * gaussian σ r) / Real.sqrt σ)
    (hcost : Real.sqrt Real.pi * K ^ 2 * Real.exp (-T ^ 2 / 4) ≤ 1)
    (h01 : l2 (fun r ↦ waves α a r * gaussian σ r) ≤
      l2 (fun r ↦ waves α (fun i ↦ I * β i * a i) r * gaussian σ r)) :
    l2 (fun r ↦ waves α (fun i ↦ (1 - (α i : ℂ) ^ 2) * (I * β i * a i)) r * gaussian σ r) ≤
      24 * l2 (fun r ↦ waves α a r * gaussian σ r) +
        32 * c * l2 (fun r ↦ waves α (fun i ↦ I * β i * a i) r * gaussian σ r) := by
  obtain ⟨q, hq, hcut⟩ := cut α hc
  let g (i : Fin m) := tag q (α i) (β i)
  let d (i : Fin m) := I * β i * a i
  let e (i : Fin m) := (1 - (α i : ℂ) ^ 2) * d i
  let B₀ := ‖synth hσ α a‖
  let B₁ := ‖synth hσ α d‖
  have hg : ∀ i j, g i ≠ g j → T ≤ σ * |α i - α j| :=
    separated α β hσ hδ hc hc2 hgap hfar hunit hsep hq hcut
  rw [← norm_synth hσ] at hsum
  rw [← norm_synth hσ, ← norm_synth hσ] at h01
  have hs : ∑ i, ‖d i‖ ≤ K * B₀ / Real.sqrt σ := by
    refine le_trans (sum_le_sum fun i _ ↦ ?_) hsum
    rw [show d i = I * β i * a i by rfl, norm_mul, norm_mul, norm_I,
      one_mul, norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (unit_bounds (hunit i)).2
  have h0 := group_le_two hσ hT α a g hg (norm_nonneg _) le_rfl hsum hcost
  have h1 := group_le_two hσ hT α d g hg (norm_nonneg _) h01 hs hcost
  have hf (k : Fin 4) (b : ℝ) (hk : k = 0 ∧ b = 1 ∨ k = 1 ∧ b = -1) :
      ‖synth hσ α (mask g k e)‖ ≤ 12 * B₀ := by
    have hb : |b| = 1 := by rcases hk with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> norm_num
    have htag (i : Fin m) (hi : mask g k a i ≠ 0) :=
      far_tag (hunit i) hq.2 hk (mask_support (g := g) hi)
    have h := far_bound hσ (show 0 ≤ 1 - c by linarith) (by linarith) α β (mask g k a)
      b hb (fun i hi ↦ (htag i hi).1) (fun i hi ↦ (htag i hi).2)
    unfold e d
    rw [mask_mul g k (fun i ↦ 1 - (α i : ℂ) ^ 2), mask_mul g k (fun i ↦ I * β i)]
    apply h.trans
    unfold B₀
    linarith only [h0 k, norm_nonneg (synth hσ α a)]
  have hn (k : Fin 4) (b : ℝ) (hk : k = 2 ∧ b = 1 ∨ k = 3 ∧ b = -1) :
      ‖synth hσ α (mask g k e)‖ ≤ 16 * c * B₁ := by
    have hb : |b| = 1 := by rcases hk with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> norm_num
    have h := near_bound hσ hc hc2 hm α (mask g k d) b hb fun i hi ↦
      near_tag (y := β i) (unit_bounds (hunit i)).1 hq.1 hk (mask_support (g := g) hi)
    unfold e
    rw [mask_mul g k (fun i ↦ 1 - (α i : ℂ) ^ 2)]
    apply h.trans
    calc
      _ ≤ 8 * c * (2 * B₁) := mul_le_mul_of_nonneg_left (h1 k) (by positivity)
      _ = _ := by ring
  rw [← norm_synth hσ, ← norm_synth hσ, ← norm_synth hσ]
  change ‖synth hσ α e‖ ≤ 24 * B₀ + 32 * c * B₁
  calc
    _ = ‖∑ k, synth hσ α (mask g k e)‖ := by rw [← map_sum, sum_mask]
    _ ≤ ∑ k, ‖synth hσ α (mask g k e)‖ := norm_sum_le _ _
    _ ≤ _ := by
      rw [Fin.sum_univ_four]
      linarith only [hf 0 1 (.inl ⟨rfl, rfl⟩), hf 1 (-1) (.inr ⟨rfl, rfl⟩),
        hn 2 1 (.inl ⟨rfl, rfl⟩), hn 3 (-1) (.inr ⟨rfl, rfl⟩)]

end P256.Bernstein
