module

public import P256.Assembly
public import P256.Bernstein.Direct
public import P256.Scales.Final
public import P256.Selection.Active
public import P256.ClaimI.CauchyData
public import P256.ClaimI.GraphFrame
public import P256.ClaimI.ProductComparison
public import P256.ClaimI.CrossingDiscs
public import P256.ClaimI.SpectralCut

@[expose] public section

/-!
# Final Assembly of Claim I (`P256/ClaimI/Final.lean`)

Wires together the uniform scales (`P256.Scales.Final`), active tangent selection
(`P256.Selection.Active`), tangent-frame graph and eigenfunction bridge
(`P256.ClaimI.GraphFrame`), Cauchy-data / Gaussian tail / Helmholtz estimates
(`P256.ClaimI.CauchyData`), direct Gaussian estimate (`P256.Bernstein.Direct`),
product comparison (`P256.ClaimI.ProductComparison`), crossing-discs continuation
(`P256.ClaimI.CrossingDiscs`), and the spectral cut (`P256.ClaimI.SpectralCut`),
yielding the unconditional proof `P256.ClaimI.claimI : P256.Assembly.ClaimI`.
-/

noncomputable section

open Real Set Complex Filter Topology MeasureTheory
open P256.Assembly P256.Bernstein P256.Scales P256.Selection
open P256.ClaimI.CauchyData P256.ClaimI.GraphFrame P256.ClaimI.ProductComparison
open P256.ClaimI.CrossingDiscs P256.ClaimI.SpectralCut

namespace P256.ClaimI

/-! ### Direct Gaussian `(G)–(I)` Interface -/

/-- Exact signature of the direct Gaussian estimate `(G)–(I)` (`P256.Bernstein.direct_gaussian_I`):
under unit-circle directions `(α, β)`, relative frequency separation `(B)`, scale assumptions `(A)`,
moment-inversion coefficient bound `(D)` with Gaussian cost bound `(H)`, and `B₀ ≤ B₁` from `(F)`,
the Helmholtz-applied normal derivative `A f₁` satisfies `N(A f₁) ≤ 24 B₀ + 32 c B₁`. -/
def DirectGaussianI : Prop :=
  ∀ {m : ℕ} {σ T δ c K : ℝ} (α β : Fin m → ℝ) (a : Fin m → ℂ),
    0 < σ →
    0 ≤ T →
    0 ≤ δ →
    0 < c →
    c ≤ 2 / 9 →
    (m : ℝ) / σ ≤ c →
    T ≤ σ * (c / ((m : ℝ) + 1)) →
    T ≤ σ * (δ * c) →
    (∀ j, α j ^ 2 + β j ^ 2 = 1) →
    (∀ i j, i ≠ j →
      δ * Real.sqrt ((α i - α j) ^ 2 + (β i - β j) ^ 2) ≤ |α i - α j|) →
    ∑ j, ‖a j‖ ≤
      K * l2 (fun x => waves α a x * gaussian σ x) / Real.sqrt σ →
    Real.sqrt π * K ^ 2 * Real.exp (-T ^ 2 / 4) ≤ 1 →
    l2 (fun x => waves α a x * gaussian σ x) ≤
      l2 (fun x => waves α (fun j => I * (β j : ℂ) * a j) x * gaussian σ x) →
    l2 (fun x => waves α (fun i => (1 - (α i : ℂ) ^ 2) * (I * (β i : ℂ) * a i)) x *
        gaussian σ x) ≤
      24 * l2 (fun x => waves α a x * gaussian σ x) +
        32 * c * l2 (fun x => waves α (fun j => I * (β j : ℂ) * a j) x * gaussian σ x)

/-! ### Auxiliary Wiring Lemmas -/

private lemma cauchyData_zero_eq_waves {m : ℕ} (α β : Fin m → ℝ) (c : Fin m → ℂ) :
    cauchyData α β c 0 = waves α c := by
  ext x
  simp [cauchyData, waves]

private lemma cauchyData_one_eq_waves {m : ℕ} (α β : Fin m → ℝ) (c : Fin m → ℂ) :
    cauchyData α β c 1 = waves α (fun j => I * (β j : ℂ) * c j) := by
  ext x
  simp [cauchyData, waves]

private lemma cauchyData_two_mul_add_three {m : ℕ} (α β : Fin m → ℝ) (c : Fin m → ℂ)
    (hunit : ∀ i, α i ^ 2 + β i ^ 2 = 1) (r : ℕ) :
    cauchyData α β c (2 * r + 3) =
      fun X => (-1 : ℂ) ^ (r + 1) *
        (helmA^[r]
          (waves α (fun i => (1 - (α i : ℂ) ^ 2) * (I * (β i : ℂ) * c i)))) X := by
  ext X
  unfold cauchyData
  rw [iter_helmA_waves]
  simp only [waves, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hβ2 : (I * (β i : ℂ)) ^ 2 = -(1 - (α i : ℂ) ^ 2) := by
    have hu : ((α i : ℂ) ^ 2 + (β i : ℂ) ^ 2) = 1 := by exact_mod_cast hunit i
    have hI : I ^ 2 = -1 := Complex.I_sq
    linear_combination (β i : ℂ) ^ 2 * hI - hu
  have hpow : (I * (β i : ℂ)) ^ (2 * r + 3) =
      (-1 : ℂ) ^ (r + 1) * (1 - (α i : ℂ) ^ 2) ^ (r + 1) * (I * (β i : ℂ)) := by
    rw [show 2 * r + 3 = 2 * (r + 1) + 1 by omega, pow_succ, pow_mul, hβ2,
      show -(1 - (α i : ℂ) ^ 2) = (-1 : ℂ) * (1 - (α i : ℂ) ^ 2) by ring, mul_pow]
  rw [hpow, pow_succ]
  ring

private lemma l2_cauchyData_two_mul_add_three_le {m : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (α β : Fin m → ℝ) (c : Fin m → ℂ) (hunit : ∀ i, α i ^ 2 + β i ^ 2 = 1)
    (h3 : 1 + bernB m σ ^ 2 ≤ 3) (r : ℕ) :
    l2 (fun x => cauchyData α β c (2 * r + 3) x * gaussian σ x) ≤
      (3 : ℝ) ^ r *
        l2 (fun x => waves α (fun i => (1 - (α i : ℂ) ^ 2) * (I * (β i : ℂ) * c i)) x *
          gaussian σ x) := by
  have hα : ∀ i, |α i| ≤ 1 := fun i => (abs_le_one_of_sq_add_sq_eq_one (hunit i)).1
  have hrew : (fun x => cauchyData α β c (2 * r + 3) x * gaussian σ x) =
      fun x => (-1 : ℂ) ^ (r + 1) *
        ((helmA^[r] (waves α (fun i => (1 - (α i : ℂ) ^ 2) * (I * (β i : ℂ) * c i)))) x *
          gaussian σ x) := by
    ext x
    rw [cauchyData_two_mul_add_three α β c hunit r]
    ring
  rw [hrew, l2_const_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  exact l2_iter_helmA_le_three_pow hσ α _ hα h3 r

private lemma packetYDerivAtZero_eq_cauchyData (lam φ sg : ℝ) (S : Finset (ℤ × ℤ))
    (c : ℤ × ℤ → ℂ) (e : Fin S.card ≃ S) (k : ℕ) (x : ℝ) :
    packetYDerivAtZero lam φ sg S c k (x : ℂ) =
      cauchyData (fun j => omX lam φ (e j).1) (fun j => omY lam φ sg (e j).1)
        (fun j => c (e j).1) k x := by
  unfold packetYDerivAtZero cauchyData waves
  rw [← Finset.sum_attach S]
  exact (Fintype.sum_equiv e _ _ fun _ => rfl).symm

private lemma packetYDerivAtZero_const_mul (lam φ sg : ℝ) (S : Finset (ℤ × ℤ))
    (c₀ : ℂ) (c : ℤ × ℤ → ℂ) (k : ℕ) (z : ℂ) :
    packetYDerivAtZero lam φ sg S (fun p => c₀ * c p) k z =
      c₀ * packetYDerivAtZero lam φ sg S c k z := by
  unfold packetYDerivAtZero
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  ring

private lemma packet_const_mul (lam φ sg : ℝ) (S : Finset (ℤ × ℤ))
    (c₀ : ℂ) (c : ℤ × ℤ → ℂ) (z w : ℂ) :
    packet lam φ sg S (fun p => c₀ * c p) z w =
      c₀ * packet lam φ sg S c z w := by
  unfold packet
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  ring

private lemma compl_Icc_subset_abs_ge {r : ℝ} :
    (Icc (-r) r)ᶜ ⊆ {x : ℝ | r ≤ |x|} := by
  intro x hx
  simp only [mem_compl_iff, mem_Icc, not_and_or, not_le] at hx
  rcases hx with hlt | hgt
  · exact le_trans (by linarith) (neg_le_abs x)
  · exact le_trans hgt.le (le_abs_self x)

private lemma integral_Icc_ge_of_tail {f : ℝ → ℂ} (hf : MemLp f 2 volume)
    {r M : ℝ} (htail : l2Set {x : ℝ | r ≤ |x|} f ≤ M) :
    l2 f ^ 2 - M ^ 2 ≤ ∫ x in Icc (-r) r, ‖f x‖ ^ 2 := by
  have hcompl_le : l2Set (Icc (-r) r)ᶜ f ≤ M :=
    (l2Set_mono_set compl_Icc_subset_abs_ge hf).trans htail
  have hcompl_sq : ∫ x in (Icc (-r) r)ᶜ, ‖f x‖ ^ 2 ≤ M ^ 2 := by
    rw [← l2Set_sq]
    exact pow_le_pow_left₀ (l2Set_nonneg _ _) hcompl_le 2
  have hsplit := MeasureTheory.integral_add_compl (s := Icc (-r) r) measurableSet_Icc
    (integrable_sq_norm_of_memLp hf)
  rw [← l2_sq f] at hsplit
  linarith

/-! ### Main Theorem: Direct Gaussian `(G)–(I)` ⇒ `P256.Assembly.ClaimI` -/

/-- **Main Claim I Assembly**: any proof of the direct Gaussian `(G)–(I)` estimate
`DirectGaussianI` implies `P256.Assembly.ClaimI`. -/
theorem claimI_of_direct_I (hDirect : DirectGaussianI) : P256.Assembly.ClaimI := by
  intro ε hε hε'
  obtain ⟨lam₁, hlam₁⟩ := Filter.eventually_atTop.mp (P256.Scales.bounds_eventually hε hε')
  obtain ⟨lam₂, hlam₂_ge1, hspec⟩ := P256.ClaimI.SpectralCut.spectralCut_eventually hε
  refine ⟨max lam₁ lam₂, fun lam hlam a ha hne γ ℓ κ₀ hreg hnod hW => ?_⟩
  classical
  have hlam1 : lam₁ ≤ lam := (le_max_left _ _).trans hlam
  have hlam2 : lam₂ ≤ lam := (le_max_right _ _).trans hlam
  have hlam_ge1 : 1 ≤ lam := hlam₂_ge1.trans hlam2
  have hlam_pos : 0 < lam := by linarith
  -- Step 1: Active spectrum `S` and uniform scales `b` from `P256.Scales.Final`.
  set S : Finset (ℤ × ℤ) := (freqs lam).filter (fun p => a p ≠ 0) with hS_def
  have hS_mem : ∀ p ∈ S, p ∈ freqs lam ∧ a p ≠ 0 := fun p hp => Finset.mem_filter.mp hp
  have hS_sub : ∀ p ∈ S, p ∈ freqs lam := fun p hp => (hS_mem p hp).1
  obtain ⟨hm, hmcard⟩ := P256.Selection.active_card_bounds hne
  set m : ℕ := S.card with hm_def
  set T : ℝ := lam ^ (ε / 32) with hT_def
  set κ : ℝ := κ₀ / (2 * π * lam) with hκ_def
  set L : ℝ := 2 * π * lam * ℓ with hL_def
  set δ : ℝ := κ₀ * ℓ / (16 * (m : ℝ) ^ 2) with hδ_def
  set D : ℝ := lam / δ with hD_def
  set c : ℝ := 1 / T ^ 2 with hc_def
  set σ : ℝ := 1 / (T ^ 4 * Real.sqrt κ) with hσ_def
  set R : ℝ := Real.sqrt T * σ with hR_def
  set u : ℝ := 4 / T ^ 7 with hu_def
  have b : P256.Scales.Bounds m lam T κ L δ D c σ R u := hlam₁ lam hlam1 hreg hW hm hmcard
  have hT_pos : 0 < T := by linarith [b.hT]
  have hT_nonneg : 0 ≤ T := hT_pos.le
  have hT_ge1 : 1 ≤ T := by linarith [b.hT]
  have hsqrtσ_pos : 0 < Real.sqrt σ := Real.sqrt_pos.mpr b.hσ
  -- Step 2: Projected centre `(s₀, φ)`, relative separation `(B)`, and coefficient bound `(D)`.
  obtain ⟨e, s₀, φ, hs₀, hcos, hsin, hunit, hsep, hcoeff⟩ :=
    P256.Selection.exists_active_centre hreg hlam_pos hne
  set X₀ : ℝ := (frame lam φ 1 0 0 (γ s₀)).1 with hX₀_def
  set Y₀ : ℝ := (frame lam φ 1 0 0 (γ s₀)).2 with hY₀_def
  set α : Fin m → ℝ := fun j => omX lam φ (e j).1 with hα_def
  set β : Fin m → ℝ := fun j => omY lam φ 1 (e j).1 with hβ_def
  set a_tr : ℤ × ℤ → ℂ := fun p =>
    a p * cexp (I * ((omX lam φ p * X₀ + omY lam φ 1 p * Y₀ : ℝ) : ℂ)) with ha_tr_def
  set a_fin : Fin m → ℂ := fun j => a_tr (e j).1 with ha_fin_def
  obtain ⟨hB₀_pos, hsum⟩ := hcoeff X₀ Y₀ σ b.hσ b.hmσ
  set B₀ : ℝ := l2 (fun x => waves α a_fin x * gaussian σ x) with hB₀_def
  set B₁ : ℝ := l2 (fun x => waves α (fun j => I * (β j : ℂ) * a_fin j) x * gaussian σ x)
    with hB₁_def
  -- Step 3: Tangent frame graph `(C)` on `[-L / 8, L / 8] ⊇ [-R, R]`.
  obtain ⟨s_inv, -, -, hs_mono, hs_mem, -, hs_C2_U, hL8_sub_U, -, -, hs_frame,
      hH₀_C2_U, hH₀_dbd, hH₀_bd⟩ :=
    tangent_frame_graph_on_eighth hreg hlam_pos hs₀ hcos hsin
  set H₀ : ℝ → ℝ := fun x => Ycoord lam φ X₀ Y₀ γ (s_inv x) with hH₀_def
  have hIoo_L8_sub_U : Ioo (-(L / 8)) (L / 8) ⊆
      Ioo (Xcoord lam φ X₀ Y₀ γ 0) (Xcoord lam φ X₀ Y₀ γ ℓ) :=
    Ioo_subset_Icc_self.trans hL8_sub_U
  have hs_C2_L8 : ContDiffOn ℝ 2 s_inv (Ioo (-(L / 8)) (L / 8)) :=
    hs_C2_U.mono hIoo_L8_sub_U
  have hH₀_C2_L8 : ContDiffOn ℝ 2 H₀ (Ioo (-(L / 8)) (L / 8)) :=
    hH₀_C2_U.mono hIoo_L8_sub_U
  have hR_sub_oo : Icc (-R) R ⊆ Ioo (-(L / 8)) (L / 8) := fun x hx =>
    ⟨by linarith [hx.1, b.hRL], by linarith [hx.2, b.hRL]⟩
  have hR_sub_L8 : Icc (-R) R ⊆ Icc (-(L / 8)) (L / 8) :=
    hR_sub_oo.trans Ioo_subset_Icc_self
  have hH₀_bd_R : ∀ x ∈ Icc (-R) R, |H₀ x| ≤ u := fun x hx => by
    have h1 : |H₀ x| ≤ 4 * κ * x ^ 2 := hH₀_bd x (hR_sub_L8 hx)
    have hxsq : x ^ 2 ≤ R ^ 2 := by
      rw [← sq_abs x, ← sq_abs R, abs_of_pos b.hR]
      exact pow_le_pow_left₀ (abs_nonneg x) (abs_le.mpr hx) 2
    calc |H₀ x| ≤ 4 * κ * x ^ 2 := h1
      _ ≤ 4 * κ * R ^ 2 := mul_le_mul_of_nonneg_left hxsq (mul_nonneg (by norm_num) b.hκ.le)
      _ = u := b.hgraph
  have hH₀_dbd_R : ∀ x ∈ Icc (-R) R, |deriv H₀ x| ≤ 1 / 4 := fun x hx => by
    have h1 : |deriv H₀ x| ≤ 8 * κ * |x| := hH₀_dbd x (hR_sub_L8 hx)
    have hxabs : |x| ≤ R := abs_le.mpr hx
    calc |deriv H₀ x| ≤ 8 * κ * |x| := h1
      _ ≤ 8 * κ * R := mul_le_mul_of_nonneg_left hxabs (mul_nonneg (by norm_num) b.hκ.le)
      _ ≤ 1 / 4 := b.hslope
  have hpacket_real_tr : ∀ x y : ℝ, (packet lam φ 1 S a_tr (x : ℂ) (y : ℂ)).im = 0 :=
    fun x y => packet_real_on_real_filter hlam_pos.le ha x y
  have hpacket_nod_R : ∀ x ∈ Icc (-R) R, packet lam φ 1 S a_tr (x : ℂ) (H₀ x : ℂ) = 0 := by
    intro x hx
    have hsx : s_inv x ∈ Icc 0 ℓ := Ioo_subset_Icc_self (hs_mem x (hR_sub_L8 hx))
    have hzero := packet_eq_zero_of_nodal (φ := φ) (sg := 1) (X₀ := X₀) (Y₀ := Y₀)
      hlam_pos (Or.inl rfl) ha (hnod (s_inv x) hsx)
    have hfr := hs_frame x (hR_sub_L8 hx)
    rw [hfr] at hzero
    exact hzero
  -- Step 4: Gaussian tail `(E)` and nodal Cauchy-data bound `(F)` (`B₀ ≤ 4 u B₁`).
  have hE : ∀ k : ℕ,
      l2Set {x : ℝ | R / 2 ≤ |x|} (fun x => cauchyData α β a_fin k x * gaussian σ x) ≤
        Real.exp (-T / 32) * B₀ := by
    intro k
    have htail := l2Set_cauchyData_tail_half_R b.hσ hT_nonneg α β a_fin hunit k
    have hset_eq : {x : ℝ | R / 2 ≤ |x|} = {x : ℝ | Real.sqrt T * σ / 2 ≤ |x|} := by
      rw [b.hReq]
    rw [hset_eq]
    calc l2Set {x : ℝ | Real.sqrt T * σ / 2 ≤ |x|}
          (fun x => cauchyData α β a_fin k x * gaussian σ x)
        ≤ (∑ j, ‖a_fin j‖) * (2 * π) ^ ((1 : ℝ) / 4) * Real.sqrt σ * Real.exp (-T / 16) := htail
      _ ≤ (coeffCost m D * B₀ / Real.sqrt σ) * (2 * π) ^ ((1 : ℝ) / 4) * Real.sqrt σ *
            Real.exp (-T / 16) := by
          have hfac : 0 ≤ (2 * π) ^ ((1 : ℝ) / 4) * Real.sqrt σ * Real.exp (-T / 16) := by
            positivity
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hsum hfac
      _ = ((2 * π) ^ (1 / 4 : ℝ) * coeffCost m D * Real.exp (-T / 16)) * B₀ := by
          field_simp [hsqrtσ_pos.ne']
      _ ≤ Real.exp (-T / 32) * B₀ :=
          mul_le_mul_of_nonneg_right b.hcost.1 hB₀_pos.le
  have htail_R0 : l2Set (Icc (-R) R)ᶜ (fun x => cauchyData α β a_fin 0 x * gaussian σ x) ≤
      Real.exp (-T / 32) * l2 (fun x => cauchyData α β a_fin 0 x * gaussian σ x) := by
    have hsub : (Icc (-R) R)ᶜ ⊆ {x : ℝ | R / 2 ≤ |x|} := fun x hx =>
      le_trans (show R / 2 ≤ R by linarith [b.hR]) (compl_Icc_subset_abs_ge hx)
    have hmem0 : MemLp (fun x => cauchyData α β a_fin 0 x * gaussian σ x) 2 volume :=
      memLp_waves_gaussian b.hσ α _
    calc l2Set (Icc (-R) R)ᶜ (fun x => cauchyData α β a_fin 0 x * gaussian σ x)
        ≤ l2Set {x : ℝ | R / 2 ≤ |x|} (fun x => cauchyData α β a_fin 0 x * gaussian σ x) :=
          l2Set_mono_set hsub hmem0
      _ ≤ Real.exp (-T / 32) * B₀ := hE 0
      _ = Real.exp (-T / 32) * l2 (fun x => cauchyData α β a_fin 0 x * gaussian σ x) := by
          rw [cauchyData_zero_eq_waves]
  set H₀_trunc : ℝ → ℝ := Set.indicator (Icc (-R) R) H₀ with hH₀_trunc_def
  have hH₀_trunc_meas : AEStronglyMeasurable H₀_trunc volume :=
    (aestronglyMeasurable_indicator_iff measurableSet_Icc).mpr
      ((hH₀_C2_L8.continuousOn.mono hR_sub_oo).aestronglyMeasurable measurableSet_Icc)
  have hF_raw := cauchy_B0_le_four_mul_u_B1 b.hσ b.hu.le (Real.exp_pos _).le α β a_fin hunit
    b.hbern b.hsmall3 H₀_trunc hH₀_trunc_meas
    (fun x hx => by simpa only [hH₀_trunc_def, Set.indicator_of_mem hx] using hH₀_bd_R x hx)
    (fun x hx => by
      simp only [hH₀_trunc_def, Set.indicator_of_mem hx]
      rw [← packet_eq_circleWave lam φ 1 S a_tr e x (H₀ x)]
      exact hpacket_nod_R x hx)
    htail_R0
  have hF : B₀ ≤ 4 * u * B₁ := by
    simpa only [cauchyData_zero_eq_waves, cauchyData_one_eq_waves] using hF_raw
  have hB₁_nonneg : 0 ≤ B₁ := l2_nonneg _
  have hB₀_le_B₁ : B₀ ≤ B₁ :=
    hF.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right b.hu4 hB₁_nonneg)
  have hB₁_pos : 0 < B₁ := lt_of_lt_of_le hB₀_pos hB₀_le_B₁
  -- Step 5: Invoke `DirectGaussianI` to obtain `(I)` (`N(A f₁) ≤ 33 c B₁`).
  have hI_raw := hDirect α β a_fin b.hσ hT_nonneg b.hδ.le b.hc b.hc2 b.hmdiv b.hgap b.hfar
    hunit hsep hsum b.hcost.2 hB₀_le_B₁
  have hI : l2 (fun x => waves α (fun i => (1 - (α i : ℂ) ^ 2) * (I * (β i : ℂ) * a_fin i)) x *
      gaussian σ x) ≤ 33 * c * B₁ := by
    calc l2 (fun x => waves α (fun i => (1 - (α i : ℂ) ^ 2) * (I * (β i : ℂ) * a_fin i)) x *
          gaussian σ x)
        ≤ 24 * B₀ + 32 * c * B₁ := hI_raw
      _ ≤ 24 * (4 * u * B₁) + 32 * c * B₁ := by linarith
      _ = (96 * u + 32 * c) * B₁ := by ring
      _ ≤ (c + 32 * c) * B₁ := mul_le_mul_of_nonneg_right (by linarith [b.hu96]) hB₁_nonneg
      _ = 33 * c * B₁ := by ring
  -- Step 6: Rescale by `s_norm = √σ / B₁` so `B₁_sc = √σ`, and verify `(J)` inputs.
  set s_norm : ℝ := Real.sqrt σ / B₁ with hs_norm_def
  have hs_norm_pos : 0 < s_norm := div_pos hsqrtσ_pos hB₁_pos
  have hs_norm_B₁ : s_norm * B₁ = Real.sqrt σ := div_mul_cancel₀ (Real.sqrt σ) hB₁_pos.ne'
  set a_sc : ℤ × ℤ → ℂ := fun p => (s_norm : ℂ) * a_tr p with ha_sc_def
  have hreal_sc : ∀ x y : ℝ, (packet lam φ 1 S a_sc (x : ℂ) (y : ℂ)).im = 0 := by
    intro x y
    rw [ha_sc_def, packet_const_mul, Complex.mul_im, Complex.ofReal_im, zero_mul, add_zero,
      hpacket_real_tr x y, mul_zero]
  have hYderiv_sc : ∀ (k : ℕ) (x : ℝ),
      packetYDerivAtZero lam φ 1 S a_sc k (x : ℂ) = (s_norm : ℂ) * cauchyData α β a_fin k x := by
    intro k x
    rw [ha_sc_def, packetYDerivAtZero_const_mul, packetYDerivAtZero_eq_cauchyData lam φ 1 S a_tr e]
  have hl2_sc : ∀ k : ℕ,
      l2 (fun x => packetYDerivAtZero lam φ 1 S a_sc k (x : ℂ) * gaussian σ x) =
        s_norm * l2 (fun x => cauchyData α β a_fin k x * gaussian σ x) := by
    intro k
    have hfun : (fun x : ℝ => packetYDerivAtZero lam φ 1 S a_sc k (x : ℂ) * gaussian σ x) =
        fun x : ℝ => (s_norm : ℂ) * (cauchyData α β a_fin k x * gaussian σ x) := by
      ext x
      rw [hYderiv_sc k x]
      ring
    rw [hfun, l2_const_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs_norm_pos]
  have hF_mass : σ / 2 ≤ ∫ x in Icc (-R / 2) (R / 2),
      ‖packetYDerivAtZero lam φ 1 S a_sc 1 (x : ℂ) * gaussian σ x‖ ^ 2 := by
    have hmem1 : MemLp (fun x => cauchyData α β a_fin 1 x * gaussian σ x) 2 volume :=
      memLp_waves_gaussian b.hσ α _
    have htail1 : l2Set {x : ℝ | R / 2 ≤ |x|} (fun x => cauchyData α β a_fin 1 x * gaussian σ x) ≤
        (4 * u * Real.exp (-T / 32)) * B₁ := by
      calc l2Set {x : ℝ | R / 2 ≤ |x|} (fun x => cauchyData α β a_fin 1 x * gaussian σ x)
          ≤ Real.exp (-T / 32) * B₀ := hE 1
        _ ≤ Real.exp (-T / 32) * (4 * u * B₁) :=
            mul_le_mul_of_nonneg_left hF (Real.exp_pos _).le
        _ = (4 * u * Real.exp (-T / 32)) * B₁ := by ring
    have hge1 := integral_Icc_ge_of_tail hmem1 htail1
    have hl2_1 : l2 (fun x => cauchyData α β a_fin 1 x * gaussian σ x) = B₁ := by
      rw [cauchyData_one_eq_waves]
    rw [hl2_1] at hge1
    have hmass_B₁ : B₁ ^ 2 / 2 ≤
        ∫ x in Icc (-(R / 2)) (R / 2), ‖cauchyData α β a_fin 1 x * gaussian σ x‖ ^ 2 := by
      have hsq : ((4 * u * Real.exp (-T / 32)) * B₁) ^ 2 ≤ (1 / 2) * B₁ ^ 2 := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right b.hmass (sq_nonneg B₁)
      linarith
    have hrew_int : ∫ x in Icc (-R / 2) (R / 2),
        ‖packetYDerivAtZero lam φ 1 S a_sc 1 (x : ℂ) * gaussian σ x‖ ^ 2 =
        s_norm ^ 2 *
          ∫ x in Icc (-(R / 2)) (R / 2), ‖cauchyData α β a_fin 1 x * gaussian σ x‖ ^ 2 := by
      rw [show -R / 2 = -(R / 2) by ring, ← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun x _ => ?_
      rw [hYderiv_sc 1 x, mul_assoc, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hs_norm_pos, mul_pow]
    rw [hrew_int]
    calc σ / 2 = s_norm ^ 2 * (B₁ ^ 2 / 2) := by
          rw [hs_norm_def, div_pow, Real.sq_sqrt b.hσ.le]
          field_simp [hB₁_pos.ne']
      _ ≤ s_norm ^ 2 *
            ∫ x in Icc (-(R / 2)) (R / 2), ‖cauchyData α β a_fin 1 x * gaussian σ x‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hmass_B₁ (sq_nonneg s_norm)
  have hL0 : ∀ r : ℕ,
      l2 (fun x => packetYDerivAtZero lam φ 1 S a_sc (2 * r) (x : ℂ) * gaussian σ x) ≤
        (4 * u) * 3 ^ r * Real.sqrt σ := by
    intro r
    rw [hl2_sc (2 * r)]
    have heven := l2_cauchyData_even_le b.hσ α β a_fin hunit r
    rw [cauchyData_zero_eq_waves] at heven
    have hpow3 : (1 + bernB m σ ^ 2) ^ r ≤ (3 : ℝ) ^ r :=
      pow_le_pow_left₀ (by positivity) b.hbern r
    have hbound : l2 (fun x => cauchyData α β a_fin (2 * r) x * gaussian σ x) ≤
        (3 : ℝ) ^ r * (4 * u * B₁) := by
      calc l2 (fun x => cauchyData α β a_fin (2 * r) x * gaussian σ x)
          ≤ (1 + bernB m σ ^ 2) ^ r * B₀ := heven
        _ ≤ (3 : ℝ) ^ r * (4 * u * B₁) :=
            mul_le_mul hpow3 hF hB₀_pos.le (by positivity)
    calc s_norm * l2 (fun x => cauchyData α β a_fin (2 * r) x * gaussian σ x)
        ≤ s_norm * ((3 : ℝ) ^ r * (4 * u * B₁)) :=
          mul_le_mul_of_nonneg_left hbound hs_norm_pos.le
      _ = (4 * u) * 3 ^ r * (s_norm * B₁) := by ring
      _ = (4 * u) * 3 ^ r * Real.sqrt σ := by rw [hs_norm_B₁]
  have hLA : ∀ r : ℕ,
      l2 (fun x => packetYDerivAtZero lam φ 1 S a_sc (2 * r + 3) (x : ℂ) * gaussian σ x) ≤
        (33 * c) * 3 ^ r * Real.sqrt σ := by
    intro r
    rw [hl2_sc (2 * r + 3)]
    have hodd := l2_cauchyData_two_mul_add_three_le b.hσ α β a_fin hunit b.hbern r
    have hbound : l2 (fun x => cauchyData α β a_fin (2 * r + 3) x * gaussian σ x) ≤
        (3 : ℝ) ^ r * (33 * c * B₁) :=
      hodd.trans (mul_le_mul_of_nonneg_left hI (by positivity))
    calc s_norm * l2 (fun x => cauchyData α β a_fin (2 * r + 3) x * gaussian σ x)
        ≤ s_norm * ((3 : ℝ) ^ r * (33 * c * B₁)) :=
          mul_le_mul_of_nonneg_left hbound hs_norm_pos.le
      _ = (33 * c) * 3 ^ r * (s_norm * B₁) := by ring
      _ = (33 * c) * 3 ^ r * Real.sqrt σ := by rw [hs_norm_B₁]
  -- Step 7: Product comparison `(J)` (`ProductComparison.product_approx_of_direct_gaussian`).
  obtain ⟨X_star, hX_mem, a_scale, ha_scale_pos, θ, -, hb_real, hshift_eq, hJ_raw⟩ :=
    product_approx_of_direct_gaussian hlam_pos (Or.inl rfl) hT_pos b.hσ b.hR b.hRT b.hgauss
      hS_sub hreal_sc hF_mass hL0 hLA
  set G_star : ℝ := Real.exp (-(X_star ^ 2) / (2 * σ ^ 2)) with hG_star_def
  set b_pkt : ℤ × ℤ → ℂ := fun p =>
    ((G_star / a_scale : ℝ) : ℂ) * a_sc p * cexp (I * (omX lam φ p : ℂ) * (X_star : ℂ))
    with hb_pkt_def
  set ρ : ℝ :=
    (4 * Real.sqrt 2 * (m : ℝ) * T ^ (1 / 4 : ℝ)) *
      (20 * T * (33 * c) + 40 * (4 * u) + 320 * (33 * c)) *
      Real.exp (((m : ℝ) / σ) * (10 * T)) with hρ_def
  have hρ_le : ρ ≤ 1 / 100000 := b.hρ
  -- Step 8: Crossing-discs holomorphic continuation `H` on `ball 0 (4 * T)`.
  set h₀ : ℝ → ℝ := fun x => H₀ (X_star + x) with hh₀_def
  have hshift_in_R : ∀ x ∈ Icc (-10 * T) (10 * T), X_star + x ∈ Icc (-R) R := fun x hx =>
    ⟨by linarith [hx.1, hX_mem.1, b.hwin], by linarith [hx.2, hX_mem.2, b.hwin]⟩
  have hh₀_diff : DifferentiableOn ℝ h₀ (Icc (-10 * T) (10 * T)) :=
    (hH₀_C2_L8.differentiableOn (by norm_num)).comp
      (differentiableOn_const X_star |>.add differentiableOn_id)
      (fun x hx => hR_sub_oo (hshift_in_R x hx))
  have hh₀_bound : ∀ x ∈ Icc (-10 * T) (10 * T), |h₀ x| ≤ 1 / 100 := fun x hx => by
    have hX := hshift_in_R x hx
    have h1 : |H₀ (X_star + x)| ≤ u := hH₀_bd_R (X_star + x) hX
    have hu_le : u ≤ 1 / 100 := by
      rw [← b.hgraph]
      exact b.hheight
    exact h1.trans hu_le
  have hh₀_deriv : ∀ x ∈ Icc (-10 * T) (10 * T), |deriv h₀ x| ≤ 1 / 4 := fun x hx => by
    have hX := hshift_in_R x hx
    have hH₀_diffAt : DifferentiableAt ℝ H₀ (X_star + x) :=
      (hH₀_C2_L8.differentiableOn (by norm_num)).differentiableAt
        (isOpen_Ioo.mem_nhds (hR_sub_oo hX))
    have hcomp : HasDerivAt h₀ (deriv H₀ (X_star + x) * 1) x :=
      hH₀_diffAt.hasDerivAt.comp x ((hasDerivAt_id x).const_add X_star)
    rw [hcomp.deriv, mul_one]
    exact hH₀_dbd_R (X_star + x) hX
  have hh₀_zero : ∀ x ∈ Icc (-10 * T) (10 * T),
      packet lam φ 1 S b_pkt (x : ℂ) (h₀ x : ℂ) = 0 := fun x hx => by
    rw [hshift_eq (x : ℂ) (h₀ x : ℂ), ← Complex.ofReal_add, ha_sc_def, packet_const_mul,
      hpacket_nod_R (X_star + x) (hshift_in_R x hx), mul_zero, mul_zero]
  obtain ⟨H, hH_diff, hH_bd, hH_zero, hH_real_eq⟩ :=
    crossing_discs_of_product_approx hT_ge1 hρ_le (fun x y _ _ => hb_real x y) hJ_raw
      hh₀_diff hh₀_bound hh₀_deriv hh₀_zero
  -- Step 9: Shifted global `C²` parametrization `σ_param` on `[-3 * T, 3 * T]`.
  have hwin_lo : -(2 * π * lam * ℓ / 8) < X_star - 3 * T := by
    linarith [hX_mem.1, b.hwin, b.hRL, hT_pos]
  have hwin_hi : X_star + 3 * T < 2 * π * lam * ℓ / 8 := by
    linarith [hX_mem.2, b.hwin, b.hRL, hT_pos]
  obtain ⟨σ_param, hσ_C2, hσ_mono, hσ_mem, hσ_frame⟩ :=
    shifted_graph_parametrization hT_pos hs_mono hs_mem hs_frame hs_C2_L8 hwin_lo hwin_hi
  -- Step 10: Spectral cut (`SpectralCut.spectralCut_eventually`) + positive scalar cancellation.
  have hdown := product_approx_to_downstream_inputs hT_ge1 hJ_raw
  obtain ⟨J, hJ_sub, hJ_ne, hJ_cap, hJ_bd⟩ :=
    hspec lam hlam2 φ 1 θ ρ (Or.inl rfl) (by linarith [hρ_le]) S hS_sub b_pkt
      hdown.2.1 hdown.2.2 H hH_diff hH_bd hH_zero
  -- Package all witnesses for `P256.Assembly.ClaimI`.
  refine ⟨φ, 1, X₀ + X_star, Y₀, Or.inl rfl,
    H, hH_diff, hH_bd, fun x hx => by rw [hH_real_eq x hx, Complex.ofReal_im],
    σ_param, hσ_C2, hσ_mono, hσ_mem, fun x hx => ?_,
    J, hJ_ne, fun p hp => hS_mem p (hJ_sub hp), hJ_cap, fun z hz => ?_⟩
  · have hx_lt : |x| < 4 * T := by
      rw [abs_lt]
      exact ⟨by linarith [hx.1, hT_pos], by linarith [hx.2, hT_pos]⟩
    rw [hH_real_eq x hx_lt, Complex.ofReal_re]
    exact hσ_frame x hx
  · set c_pos : ℝ := (G_star / a_scale) * s_norm with hc_pos_def
    have hc_pos : 0 < c_pos := mul_pos (div_pos (Real.exp_pos _) ha_scale_pos) hs_norm_pos
    set a_final : ℤ × ℤ → ℂ := fun p =>
      a p * cexp (I * ((omX lam φ p * (X₀ + X_star) + omY lam φ 1 p * Y₀ : ℝ) : ℂ))
      with ha_final_def
    have hb_eq : ∀ p, b_pkt p = (c_pos : ℂ) * a_final p := by
      intro p
      simp only [hb_pkt_def, ha_sc_def, ha_tr_def, hc_pos_def, ha_final_def]
      rw [Complex.ofReal_mul]
      have hexp :
          cexp (I * ((omX lam φ p * X₀ + omY lam φ 1 p * Y₀ : ℝ) : ℂ)) *
            cexp (I * (omX lam φ p : ℂ) * (X_star : ℂ)) =
          cexp (I * ((omX lam φ p * (X₀ + X_star) + omY lam φ 1 p * Y₀ : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      calc ((G_star / a_scale : ℝ) : ℂ) *
            ((s_norm : ℂ) * (a p * cexp (I * ((omX lam φ p * X₀ + omY lam φ 1 p * Y₀ : ℝ) : ℂ)))) *
            cexp (I * (omX lam φ p : ℂ) * (X_star : ℂ))
          = (((G_star / a_scale : ℝ) : ℂ) * (s_norm : ℂ)) *
              (a p * (cexp (I * ((omX lam φ p * X₀ + omY lam φ 1 p * Y₀ : ℝ) : ℂ)) *
                cexp (I * (omX lam φ p : ℂ) * (X_star : ℂ)))) := by ring
        _ = (((G_star / a_scale : ℝ) : ℂ) * (s_norm : ℂ)) *
              (a p * cexp (I * ((omX lam φ p * (X₀ + X_star) + omY lam φ 1 p * Y₀ : ℝ) : ℂ))) := by
            rw [hexp]
    have hnorm_final : ∀ q, ‖a_final q‖ = ‖a q‖ := fun q => by
      simp only [ha_final_def, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]
    have hpkt_eq :
        packet lam φ 1 J
          (fun p => a_final p / ((∑ q ∈ J, ‖a q‖ : ℝ) : ℂ)) z (H z) =
        packet lam φ 1 J
          (fun p => b_pkt p / ((∑ r ∈ J, ‖b_pkt r‖ : ℝ) : ℂ)) z (H z) := by
      have h1 : (fun p => b_pkt p / ((∑ r ∈ J, ‖b_pkt r‖ : ℝ) : ℂ)) =
          (fun p => ((c_pos : ℂ) * a_final p) / ((∑ r ∈ J, ‖(c_pos : ℂ) * a_final r‖ : ℝ) : ℂ)) := by
        ext p
        simp only [hb_eq]
      rw [h1, packet_normalize_pos_mul J a_final hc_pos z (H z)]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [hnorm_final]
    rw [hpkt_eq]
    exact hJ_bd z hz

/-- **Unconditional Claim I** (`P256.Assembly.ClaimI`): obtained by instantiating
`claimI_of_direct_I` with `P256.Bernstein.direct_gaussian_I`. -/
theorem claimI : P256.Assembly.ClaimI :=
  claimI_of_direct_I @P256.Bernstein.direct_gaussian_I

end P256.ClaimI
