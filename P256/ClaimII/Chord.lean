module

public import P256.ClaimII.CommonFactor

@[expose] public section

/-!
# Chord inequalities for factors of bivariate polynomials

For any real weight on the exponents we can break ties lexicographically.
The minimal monomials then multiply without cancellation. Thus a supporting
half-plane for the product contains every sum of exponents of its factors.
This gives the part of Newton polygon theory needed for the semicircle argument.
-/

noncomputable section

open MvPolynomial
open scoped Pointwise

namespace P256.ClaimII.Chord

abbrev Weight := Exponent →+ ℝ

variable {K : Type} [Field K]

def key (w : Weight) (m : Exponent) : ℝ ×ₗ (ℕ ×ₗ ℕ) :=
  toLex (w m, toLex (m true, m false))

lemma key_add (w : Weight) (a b : Exponent) : key w (a + b) = key w a + key w b := by
  simp only [key, map_add, Finsupp.add_apply]
  rfl

lemma key_inj (w : Weight) : Function.Injective (key w) := by
  intro a b h
  have he : (a true, a false) = (b true, b false) :=
    congrArg (fun t ↦ ofLex (ofLex t).2) h
  ext i
  cases i
  · exact congrArg Prod.snd he
  · exact congrArg Prod.fst he

lemma min_product {f g : Plane K} {a b : Exponent} (w : Weight)
    (ha : a ∈ f.support) (hb : b ∈ g.support)
    (hla : ∀ i ∈ f.support, key w a ≤ key w i)
    (hlb : ∀ i ∈ g.support, key w b ≤ key w i) :
    a + b ∈ (f * g).support := by
  rw [mem_support_iff, coeff_mul, Finset.sum_eq_single (a, b)]
  · exact mul_ne_zero (mem_support_iff.mp ha) (mem_support_iff.mp hb)
  · rintro ⟨i, j⟩ hij hne
    by_contra hn
    obtain ⟨hi, hj⟩ := mul_ne_zero_iff.mp hn
    have e : i + j = a + b := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    have h₁ := hla i (mem_support_iff.mpr hi)
    have h₂ := hlb j (mem_support_iff.mpr hj)
    have hia : i = a := by
      by_contra h
      have hlt : key w a + key w b < key w i + key w j :=
        add_lt_add_of_lt_of_le (lt_of_le_of_ne h₁ (fun e ↦ h (key_inj w e.symm))) h₂
      rw [← key_add, ← key_add, e] at hlt
      exact lt_irrefl _ hlt
    subst i
    exact hne (Prod.ext rfl (add_left_cancel e))
  · exact fun hn ↦ (hn (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl)).elim

/-- Linear lower bounds on the product hold for every pair of exponents. -/
lemma lower {f g : Plane K} (w : Weight) {c : ℝ}
    (h : ∀ i ∈ (f * g).support, c ≤ w i)
    {a b : Exponent} (ha : a ∈ f.support) (hb : b ∈ g.support) : c ≤ w a + w b := by
  obtain ⟨i, hi, hmin⟩ := f.support.exists_min_image (key w) ⟨a, ha⟩
  obtain ⟨j, hj, hmin'⟩ := g.support.exists_min_image (key w) ⟨b, hb⟩
  have hh := h _ (min_product w hi hj hmin hmin')
  rw [map_add] at hh
  exact hh.trans (add_le_add (show w i ≤ w a from Prod.Lex.monotone_fst _ _ (hmin _ ha))
    (show w j ≤ w b from Prod.Lex.monotone_fst _ _ (hmin' _ hb)))

/-- Both extreme heights minimize the same sheared horizontal coordinate. -/
def LowerChord (x y : Weight) (s : Finset Exponent) : Prop :=
  ∃ (m : ℝ) (l r : Exponent), l ∈ s ∧ r ∈ s ∧
    x l - m * y l = x r - m * y r ∧
    ∀ a ∈ s, y l ≤ y a ∧ y a ≤ y r ∧ x l - m * y l ≤ x a - m * y a

lemma inherited {x y : Weight} {f g : Plane K} (h : LowerChord x y (f * g).support) :
    LowerChord x y f.support := by
  obtain ⟨m, l, r, hl, hr, he, hh⟩ := h
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hl)
  obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hr)
  let w : Weight := x - m • y
  have mins : ∀ i ∈ (f * g).support, w (a + b) ≤ w i := fun i hi ↦ (hh i hi).2.2
  have eq : w (a + b) = w (u + v) := he
  have mn : ∀ i ∈ f.support, w a ≤ w i := by
    intro i hi
    have ht := lower w mins hi hb
    rw [map_add] at ht
    exact le_of_add_le_add_right ht
  have hm := lower w mins ha hv
  rw [eq, map_add] at hm
  refine ⟨m, a, u, ha, hu, le_antisymm (mn _ hu) (le_of_add_le_add_right hm), ?_⟩
  intro i hi
  have h₁ := lower y (fun j hj ↦ (hh j hj).1) hi hb
  have h₂ := lower (-y) (c := -y (u + v)) (fun j hj ↦ neg_le_neg (hh j hj).2.1) hi hv
  rw [map_add] at h₁
  simp only [map_add, AddMonoidHom.neg_apply] at h₂
  exact ⟨le_of_add_le_add_right h₁, by linarith, mn i hi⟩

/-- A lower and an upper chord force collinearity, when heights separate the points. -/
lemma two_chords {x y : Weight} {s : Finset Exponent}
    (h : LowerChord x y s) (h' : LowerChord (-x) y s)
    (hyx : ∀ i ∈ s, ∀ j ∈ s, y i = y j → x i = x j) :
    ∃ m c : ℝ, ∀ i ∈ s, x i - m * y i = c := by
  obtain ⟨m, a, b, ha, hb, he, hm⟩ := h
  obtain ⟨n, u, v, hu, hv, he', hn⟩ := h'
  simp only [AddMonoidHom.neg_apply] at he' hn
  have h₁ : y a = y u := le_antisymm (hm u hu).1 (hn a ha).1
  have h₂ : y b = y v := le_antisymm (hn b hb).2.1 (hm v hv).2.1
  have hx := hyx a ha u hu h₁
  have hx' := hyx b hb v hv h₂
  rw [← hx, ← h₁, ← hx', ← h₂] at he'
  refine ⟨m, x a - m * y a, ?_⟩
  intro i hi
  have ht := (hn i hi).2.2
  rw [← hx, ← h₁] at ht
  refine le_antisymm ?_ (hm i hi).2.2
  by_cases hy : y a = y b
  · have hy' := le_antisymm ((hm i hi).2.1.trans_eq hy.symm) (hm i hi).1
    rw [hy'] at ht ⊢
    linarith
  · have heq : (m + n) * (y a - y b) = 0 := by linarith
    have hn' := (mul_eq_zero.mp heq).resolve_right (sub_ne_zero.mpr hy)
    rw [show n = -m by linarith] at ht
    linarith

end P256.ClaimII.Chord
