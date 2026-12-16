module
public import P.SerreUniformityBounds.TorsionPointValuations.CorollariesCondition

@[expose] public section

namespace Corollaries

open MvPolynomial

theorem isEllipticSequenceInProof {R : Type*} [CommRing R] (W : ℤ → R)
    (h : ∀ k l : ℤ, W (k + l) * W (k - l) =
      W (k + 1) * W (k - 1) * W l ^ 2 - W (l + 1) * W (l - 1) * W k ^ 2) :
    IsEllipticSequence W := by
  intro p q r
  simp only [IsEllipticNet.rel, add_zero]
  linear_combination W r ^ 2 * h p q - W q ^ 2 * h p r + W p ^ 2 * h q r

section Induction

variable {R : Type*} [CommRing R]

private def CorollariesCondition_700 (W : ℤ → R) (k l : ℤ) : Prop :=
  W (k + l) * W (k - l) = W (k + 1) * W (k - 1) * W l ^ 2 - W (l + 1) * W (l - 1) * W k ^ 2

private def CorollariesCondition_628 (W : ℤ → R) (x y : ℤ) : Prop :=
  W 2 * (W (x + y + 1) * W (x - y)) =
    W (x + 2) * W (x - 1) * (W (y + 1) * W y) - W (x + 1) * W x * (W (y + 2) * W (y - 1))

private structure NegEvenOddNormEDSData (W : ℤ → R) : Prop where
  zero : W 0 = 0
  one : W 1 = 1
  neg : ∀ n, W (-n) = -W n
  even : ∀ m, W (2 * m) * W 2 =
    W (m - 1) ^ 2 * W m * W (m + 2) - W (m - 2) * W m * W (m + 1) ^ 2
  odd : ∀ m, W (2 * m + 1) = W (m + 2) * W m ^ 3 - W (m - 1) * W (m + 1) ^ 3

private lemma iffUnfoldNeg_2 {W : ℤ → R} (hW : NegEvenOddNormEDSData W) (k l : ℤ) :
    CorollariesCondition_700 W k (-l) ↔ CorollariesCondition_700 W k l := by
  unfold CorollariesCondition_700
  rw [show k + -l = k - l by ring, show k - -l = k + l by ring, show -l + 1 = -(l - 1) by ring,
    show -l - 1 = -(l + 1) by ring, hW.neg, hW.neg, hW.neg]
  constructor <;> intro h <;> linear_combination h

private lemma iffUnfoldNeg {W : ℤ → R} (hW : NegEvenOddNormEDSData W) (k l : ℤ) :
    CorollariesCondition_700 W l k ↔ CorollariesCondition_700 W k l := by
  unfold CorollariesCondition_700
  rw [show l + k = k + l by ring, show l - k = -(k - l) by ring, hW.neg]
  constructor <;> intro h <;> linear_combination -h

private lemma iffUnfoldNeg_3 {W : ℤ → R} (hW : NegEvenOddNormEDSData W) (x y : ℤ) :
    CorollariesCondition_628 W y x ↔ CorollariesCondition_628 W x y := by
  unfold CorollariesCondition_628
  rw [show y + x + 1 = x + y + 1 by ring, show y - x = -(x - y) by ring, hW.neg]
  constructor <;> intro h <;> linear_combination -h

private lemma subIff_90 {W : ℤ → R} (hW : NegEvenOddNormEDSData W) (x y : ℤ) :
    CorollariesCondition_628 W x (-1 - y) ↔ CorollariesCondition_628 W x y := by
  unfold CorollariesCondition_628
  rw [show x + (-1 - y) + 1 = x - y by ring, show x - (-1 - y) = x + y + 1 by ring,
    show -1 - y + 1 = -y by ring, show -1 - y + 2 = -(y - 1) by ring,
    show -1 - y - 1 = -(y + 2) by ring, show -1 - y = -(y + 1) by ring,
    hW.neg, hW.neg, hW.neg, hW.neg]
  constructor <;> intro h <;> linear_combination h

private lemma negUnfold [IsDomain R] {W : ℤ → R} (hW : NegEvenOddNormEDSData W) (hb : W 2 ≠ 0)
    (n : ℕ)
    (hAddStrictBound_5 : ∀ k l : ℤ, |k| + |l| < (n : ℤ) → CorollariesCondition_700 W k l)
    (hAddLtMul : ∀ x y : ℤ, |2 * x + 1| + |2 * y + 1| < 2 * (n : ℤ) → CorollariesCondition_628 W x y)
    (k l : ℤ) (hl : 0 ≤ l) (hlk : l ≤ k) (hn : k + l ≤ n) : CorollariesCondition_700 W k l := by
  have hm1 : W (-1) = -1 := by rw [hW.neg, hW.one]
  rcases (show l = 0 ∨ l = 1 ∨ k = l ∨ k = l + 1 ∨ k = l + 2 ∨
      (2 ≤ l ∧ l + 3 ≤ k) by omega) with
    h | h | h | h | h | ⟨h2, h3⟩
  · subst h; unfold CorollariesCondition_700
    ring_nf; simp only [hW.zero, hW.one, hm1, mul_one]; ring_nf
  · subst h; unfold CorollariesCondition_700
    ring_nf; simp only [hW.zero, hW.one, mul_zero, zero_mul]; ring_nf
  · subst h; unfold CorollariesCondition_700
    ring_nf; simp only [hW.zero, mul_zero]
  · subst h; unfold CorollariesCondition_700
    linear_combination (norm := ring_nf) hW.odd l + W (2 * l + 1) * hW.one
  · subst h; unfold CorollariesCondition_700
    linear_combination (norm := ring_nf) hW.even (l + 1)
  · rcases Int.even_or_odd (k + l) with ⟨j, hj⟩ | ⟨j, hj⟩
    · obtain ⟨m, n', rfl, rfl⟩ : ∃ m n' : ℤ, k = m + n' ∧ l = m - n' :=
        ⟨j, j - l, by omega, by omega⟩
      have g1 := hAddLtMul m n' (by
        rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega)
      have g2 := hAddLtMul (m - 1) (n' - 1) (by
        rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega)
      have continuousLinearMapInProof := hAddLtMul m (n' - 1) (by
        rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega)
      have subgroupInProof_2 := hAddLtMul (m - 1) n' (by
        rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega)
      unfold CorollariesCondition_628 at g1 g2 continuousLinearMapInProof subgroupInProof_2
      unfold CorollariesCondition_700
      apply mul_left_cancel₀ (pow_ne_zero 2 hb)
      linear_combination (norm := ring_nf) (W (2 * n') * W 2) * hW.even m +
        (W (m - 1) ^ 2 * W m * W (m + 2) - W (m - 2) * W m * W (m + 1) ^ 2) * hW.even n' -
        (W 2 * (W (m + n' - 1) * W (m - n'))) * g1 -
        (W (m + 2) * W (m - 1) * (W (n' + 1) * W n') -
          W (m + 1) * W m * (W (n' + 2) * W (n' - 1))) * g2 +
        (W 2 * (W (m + n') * W (m - n' - 1))) * continuousLinearMapInProof +
        (W (m + 2) * W (m - 1) * (W (n' - 1 + 1) * W (n' - 1)) -
          W (m + 1) * W m * (W (n' - 1 + 2) * W (n' - 1 - 1))) * subgroupInProof_2
    · obtain ⟨m, n', rfl, rfl⟩ : ∃ m n' : ℤ, k = m + n' + 1 ∧ l = m - n' :=
        ⟨j, j - l, by omega, by omega⟩
      have e1 := hAddStrictBound_5 (m + 1) (n' + 1) (by
        rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega)
      have e2 := hAddStrictBound_5 m n' (by
        rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega)
      have e3Impl := hAddStrictBound_5 (m + 1) n' (by
        rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega)
      have e4 := hAddStrictBound_5 m (n' + 1) (by
        rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega)
      unfold CorollariesCondition_700 at e1 e2 e3Impl e4 ⊢
      linear_combination (norm := ring_nf) W (2 * n' + 1) * hW.odd m +
        (W (m + 2) * W m ^ 3 - W (m - 1) * W (m + 1) ^ 3) * hW.odd n' -
        (W (m + n') * W (m - n')) * e1 -
        (W (m + 1 + 1) * W (m + 1 - 1) * W (n' + 1) ^ 2 -
          W (n' + 1 + 1) * W (n' + 1 - 1) * W (m + 1) ^ 2) * e2 +
        (W (m + n' + 1) * W (m - n' - 1)) * e3Impl +
        (W (m + 1 + 1) * W (m + 1 - 1) * W n' ^ 2 - W (n' + 1) * W (n' - 1) * W (m + 1) ^ 2) * e4

private lemma negUnfold_2 {W : ℤ → R} (hW : NegEvenOddNormEDSData W) (n : ℕ)
    (hAddStrictBound_5 : ∀ k l : ℤ, |k| + |l| < (n : ℤ) → CorollariesCondition_700 W k l)
    (x y : ℤ) (hy : 0 ≤ y) (hyx : y ≤ x) (hn : x + y < n) : CorollariesCondition_628 W x y := by
  have hm1 : W (-1) = -1 := by rw [hW.neg, hW.one]
  rcases (show y = 0 ∨ y = 1 ∨ x = y ∨ x = y + 1 ∨ (2 ≤ y ∧ y + 2 ≤ x) by omega) with
    h | h | h | h | ⟨h2, h3⟩
  · subst h; unfold CorollariesCondition_628
    ring_nf; simp only [hW.zero, hW.one, hm1, mul_zero, mul_one]; ring_nf
  · subst h; unfold CorollariesCondition_628
    ring_nf; simp only [hW.zero, hW.one, mul_zero, mul_one]; ring_nf
  · subst h; unfold CorollariesCondition_628
    ring_nf; simp only [hW.zero, mul_zero]
  · subst h; unfold CorollariesCondition_628
    linear_combination (norm := ring_nf) hW.even (y + 1) + W 2 * W (2 * y + 2) * hW.one
  · rcases Int.even_or_odd (x + y) with ⟨j, hj⟩ | ⟨j, hj⟩
    · obtain ⟨m, n', rfl, rfl⟩ : ∃ m n' : ℤ, x = m + n' ∧ y = m - n' :=
        ⟨j, j - y, by omega, by omega⟩
      have e1 := hAddStrictBound_5 (m + 1) (n' + 1) (by
        rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega)
      have e2 := hAddStrictBound_5 m (n' - 1) (by
        rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega)
      have e3Impl := hAddStrictBound_5 m (n' + 1) (by
        rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega)
      have e4 := hAddStrictBound_5 (m + 1) (n' - 1) (by
        rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega)
      unfold CorollariesCondition_700 at e1 e2 e3Impl e4
      unfold CorollariesCondition_628
      linear_combination (norm := ring_nf) (W 2 * W (2 * n')) * hW.odd m +
        (W (m + 2) * W m ^ 3 - W (m - 1) * W (m + 1) ^ 3) * hW.even n' -
        (W (m + n' - 1) * W (m - n' + 1)) * e1 -
        (W (m + 1 + 1) * W (m + 1 - 1) * W (n' + 1) ^ 2 -
          W (n' + 1 + 1) * W (n' + 1 - 1) * W (m + 1) ^ 2) * e2 +
        (W (m + n') * W (m - n' + 2)) * e3Impl +
        (W (m + 1) * W (m - 1) * W (n' + 1) ^ 2 - W (n' + 1 + 1) * W (n' + 1 - 1) * W m ^ 2) * e4
    · obtain ⟨m, n', rfl, rfl⟩ : ∃ m n' : ℤ, x = m + n' + 1 ∧ y = m - n' :=
        ⟨j, j - y, by omega, by omega⟩
      have e1 := hAddStrictBound_5 (m + 2) (n' + 1) (by
        rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega)
      have e2 := hAddStrictBound_5 m n' (by
        rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega)
      have e3Impl := hAddStrictBound_5 (m + 2) n' (by
        rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega)
      have e4 := hAddStrictBound_5 m (n' + 1) (by
        rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega)
      unfold CorollariesCondition_700 at e1 e2 e3Impl e4
      unfold CorollariesCondition_628
      linear_combination (norm := ring_nf) W (2 * n' + 1) * hW.even (m + 1) +
        (W (m + 1 - 1) ^ 2 * W (m + 1) * W (m + 1 + 2) -
          W (m + 1 - 2) * W (m + 1) * W (m + 1 + 1) ^ 2) * hW.odd n' -
        (W (m + n') * W (m - n')) * e1 -
        (W (m + 2 + 1) * W (m + 2 - 1) * W (n' + 1) ^ 2 -
          W (n' + 1 + 1) * W (n' + 1 - 1) * W (m + 2) ^ 2) * e2 +
        (W (m + n' + 1) * W (m - n' - 1)) * e3Impl +
        (W (m + 2 + 1) * W (m + 2 - 1) * W n' ^ 2 - W (n' + 1) * W (n' - 1) * W (m + 2) ^ 2) * e4

private lemma keyAbsNonneg [IsDomain R] {W : ℤ → R} (hW : NegEvenOddNormEDSData W) (hb : W 2 ≠ 0)
    (k l : ℤ) : CorollariesCondition_700 W k l := by
  have key : ∀ n : ℕ, (∀ k l : ℤ, |k| + |l| < (n : ℤ) → CorollariesCondition_700 W k l) ∧
      (∀ x y : ℤ, |2 * x + 1| + |2 * y + 1| < 2 * (n : ℤ) → CorollariesCondition_628 W x y) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun k l h ↦ ?_, fun x y h ↦ ?_⟩
      · have := abs_nonneg k; have := abs_nonneg l; push_cast at h; omega
      · have := abs_nonneg (2 * x + 1); have := abs_nonneg (2 * y + 1); push_cast at h; omega
    | succ n ih =>
      obtain ⟨hAddStrictBound_5, hAddLtMul⟩ := ih
      have hE : ∀ k l : ℤ, 0 ≤ l → l ≤ k → k + l ≤ (n : ℤ) → CorollariesCondition_700 W k l :=
        fun k l h1 h2 h3 ↦ negUnfold hW hb n hAddStrictBound_5 hAddLtMul k l h1 h2 h3
      have hO : ∀ x y : ℤ, 0 ≤ x → 0 ≤ y → x + y < (n : ℤ) → CorollariesCondition_628 W x y := by
        intro x y hx hy hs
        rcases le_total y x with h' | h'
        · exact negUnfold_2 hW n hAddStrictBound_5 x y hy h' hs
        · exact (iffUnfoldNeg_3 hW _ _).mpr (negUnfold_2 hW n hAddStrictBound_5 y x hx h' (by omega))
      refine ⟨fun k l h ↦ ?_, fun x y h ↦ ?_⟩
      · have habs : CorollariesCondition_700 W |k| |l| := by
          have := abs_nonneg k; have := abs_nonneg l
          rcases le_total |l| |k| with h' | h'
          · exact hE _ _ (abs_nonneg _) h' (by push_cast at h; omega)
          · exact (iffUnfoldNeg hW _ _).mpr (hE _ _ (abs_nonneg _) h' (by push_cast at h; omega))
        have hneg : ∀ a b, CorollariesCondition_700 W (-a) b ↔ CorollariesCondition_700 W a b := fun a b ↦ by
          rw [← iffUnfoldNeg hW, iffUnfoldNeg_2 hW, iffUnfoldNeg hW]
        rcases le_or_gt 0 k with hk | hk <;> rcases le_or_gt 0 l with hl | hl
        · rwa [abs_of_nonneg hk, abs_of_nonneg hl] at habs
        · rwa [abs_of_nonneg hk, abs_of_neg hl, iffUnfoldNeg_2 hW] at habs
        · rwa [abs_of_neg hk, abs_of_nonneg hl, hneg] at habs
        · rwa [abs_of_neg hk, abs_of_neg hl, hneg, iffUnfoldNeg_2 hW] at habs
      · push_cast at h
        rcases le_or_gt 0 x with hx | hx <;> rcases le_or_gt 0 y with hy | hy
        · rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)] at h
          exact hO x y hx hy (by omega)
        · rw [abs_of_nonneg (by omega), abs_of_neg (by omega)] at h
          have := (subIff_90 hW x (-1 - y)).mpr (hO x (-1 - y) hx (by omega) (by omega))
          rwa [show -1 - (-1 - y) = y by ring] at this
        · rw [abs_of_neg (by omega), abs_of_nonneg (by omega)] at h
          have := (subIff_90 hW y (-1 - x)).mpr (hO y (-1 - x) hy (by omega) (by omega))
          rw [show -1 - (-1 - x) = x by ring] at this
          exact (iffUnfoldNeg_3 hW _ _).mpr this
        · rw [abs_of_neg (by omega), abs_of_neg (by omega)] at h
          have := (subIff_90 hW (-1 - x) (-1 - y)).mpr
            (hO (-1 - x) (-1 - y) (by omega) (by omega) (by omega))
          rw [show -1 - (-1 - y) = y by ring] at this
          have := (subIff_90 hW y (-1 - x)).mpr ((iffUnfoldNeg_3 hW _ _).mpr this)
          rw [show -1 - (-1 - x) = x by ring] at this
          exact (iffUnfoldNeg_3 hW _ _).mpr this
  exact (key ((|k| + |l|).toNat + 1)).1 k l (by
    have := abs_nonneg k; have := abs_nonneg l; push_cast; omega)

end Induction

theorem normEDSIdentity_3 {R : Type*} [CommRing R] (b c d : R) (k l : ℤ) :
    normEDS b c d (k + l) * normEDS b c d (k - l) =
      normEDS b c d (k + 1) * normEDS b c d (k - 1) * normEDS b c d l ^ 2 -
        normEDS b c d (l + 1) * normEDS b c d (l - 1) * normEDS b c d k ^ 2 := by
  have hU := keyAbsNonneg (W := normEDS (X 0 : MvPolynomial (Fin 3) ℤ) (X 1) (X 2))
    ⟨by simp, by simp, fun n ↦ by simp,
      fun m ↦ by rw [normEDS_two]; exact normEDS_even _ _ _ m,
      fun m ↦ normEDS_odd _ _ _ m⟩ (by rw [normEDS_two]; exact X_ne_zero 0) k l
  unfold CorollariesCondition_700 at hU
  have := congrArg (aeval ![b, c, d]) hU
  simpa only [map_mul, map_sub, map_pow, map_normEDS, aeval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using this

theorem normEDSIdentity_4 {R : Type*} [CommRing R] (b c d : R) (m : ℤ) :
    normEDS b c d (m + 2) * normEDS b c d (m - 2) =
      b ^ 2 * normEDS b c d (m + 1) * normEDS b c d (m - 1) - c * normEDS b c d m ^ 2 := by
  have h := normEDSIdentity_3 b c d m 2
  rw [show (2 : ℤ) + 1 = 3 by norm_num, show (2 : ℤ) - 1 = 1 by norm_num, normEDS_two,
    normEDS_three, normEDS_one] at h
  linear_combination h

theorem normEDSIdentity_2 : IsEllipticSequenceNormEDSCondition :=
  fun _ _ b c d ↦ isEllipticSequenceInProof _ (normEDSIdentity_3 b c d)

end Corollaries
