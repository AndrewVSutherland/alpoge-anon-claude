module

public import P.Framework.TensorValuations.LiouvilleFlats.CosEqK

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework.ComputableIrreducibleCondition

variable {P : Type} (G : IccMaxData P)

def IooHasDerivAtCondition_2 : Prop :=
  ∀ (a b q : P) (r k : ℝ), r ∈ Set.Ioo (0 : ℝ) 1 → 0 < G.d a b → 0 < G.d q (G.aMemIntermediateField a b r) →
    HasDerivAt (fun s => G.d q (G.aMemIntermediateField a b s)) (-k * G.d a b) r → 1 ≤ |k|

variable {G}

private theorem IooHasDerivAtCondition_2.maxBound_31 (h : IooHasDerivAtCondition_2 G) (a b q : P) {r : ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hab : 0 < G.d a b)
    (hd : DifferentiableAt ℝ (fun s => G.d q (G.aMemIntermediateField a b s)) r) :
    G.d q (G.aMemIntermediateField a b r) ≤ max (G.d q a - r * G.d a b) (G.d q b - (1 - r) * G.d a b) := by
  by_cases h0 : G.d q (G.aMemIntermediateField a b r) = 0
  · have := (G.hIccEqMul a b r (Set.Ioo_subset_Icc_self hr)).1
    have := G.addBound_12 a q (G.aMemIntermediateField a b r)
    exact le_max_of_le_left (by linarith [G.orCommEq a q])
  obtain ⟨k, hk⟩ := valueNeZero_24 G hab hd
  have h1 := h a b q r k hr hab (lt_of_le_of_ne (G.valueNonneg_14 _ _) (Ne.symm h0)) hk
  obtain ⟨ha, hb⟩ := mvPolynomialBound_10 (G.convexOnGt_2 a b q) hr hk
  simp only [leftMemIccZeroLeOneEq, rightMemIccZeroLeOneEq] at ha hb
  rcases le_abs.1 h1 with h1 | h1
  · have := mul_le_mul_of_nonneg_left h1 (mul_nonneg hr.1.le hab.le)
    exact le_max_of_le_left (by linarith)
  · have := mul_le_mul_of_nonneg_left h1 (mul_nonneg (sub_nonneg.2 hr.2.le) hab.le)
    exact le_max_of_le_right (by linarith)

theorem IooHasDerivAtCondition_2.cardGt_2 (h : IooHasDerivAtCondition_2 G) (a b q : P) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    G.d q (G.aMemIntermediateField a b s) ≤ max (G.d q a - s * G.d a b) (G.d q b - (1 - s) * G.d a b) := by
  rcases (G.valueNonneg_14 a b).eq_or_lt with hab | hab
  · have := (G.hIccEqMul a b s hs).1
    have : s * G.d a b = 0 := by rw [← hab, mul_zero]
    exact le_max_of_le_left (by linarith [G.addBound_12 q a (G.aMemIntermediateField a b s)])
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨η, hValueNonneg_21, h4⟩ : ∃ η, 0 < η ∧ η * G.d a b = ε / 2 :=
    ⟨ε / (2 * G.d a b), by positivity, by field_simp⟩
  obtain ⟨r, hr, hd⟩ := G.differentiableAtGt a b q (r₁ := min 1 (s + η))
    (le_max_left 0 (s - η))
    (max_lt (lt_min one_pos (by linarith [hs.1])) (lt_min (by linarith [hs.2]) (by linarith)))
    (min_le_left _ _)
  simp only [Set.mem_Ioo, max_lt_iff, lt_min_iff] at hr
  obtain ⟨⟨hr0, hsr⟩, hr1, hrs⟩ := hr
  have hslImpl := h.maxBound_31 a b q ⟨hr0, hr1⟩ hab hd
  have ht := G.addBound_12 q (G.aMemIntermediateField a b r) (G.aMemIntermediateField a b s)
  rw [G.mulIdentity_52 a b ⟨hr0.le, hr1.le⟩ hs] at ht
  have h1 := mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩ : |r - s| ≤ η) hab.le
  have h2 := mul_le_mul_of_nonneg_right (by linarith : s - r ≤ η) hab.le
  have h3 := mul_le_mul_of_nonneg_right (by linarith : r - s ≤ η) hab.le
  rw [← sub_le_iff_le_add, le_max_iff]
  rcases le_max_iff.1 hslImpl with h5 | h5 <;> [left; right] <;> linarith

theorem IooHasDerivAtCondition_2.distBound_43 (h : IooHasDerivAtCondition_2 G) (a p b q : P) :
    G.d a b + G.d p q ≤ max (G.d a p + G.d b q) (G.d a q + G.d p b) := by
  have := G.orCommEq p a
  have := G.orCommEq q a
  have := G.orCommEq q b
  have := G.orCommEq b a
  rcases (G.valueNonneg_14 a b).eq_or_lt with hab | hab
  · exact le_max_of_le_right (by linarith [G.addBound_12 p a q, G.addBound_12 p b a])
  obtain ⟨s, hs1⟩ : ∃ s, s * G.d a b = (G.d a b + G.d p a - G.d p b) / 2 :=
    ⟨(G.d a b + G.d p a - G.d p b) / (2 * G.d a b), by field_simp⟩
  have hsIImpl : s ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(mul_nonneg_iff_of_pos_right hab).1 (by linarith [G.addBound_12 p a b]),
      le_of_mul_le_mul_right (by linarith [G.addBound_12 p b a] : s * G.d a b ≤ 1 * G.d a b) hab⟩
  have hp := (h.cardGt_2 a b p hsIImpl).trans (max_le le_rfl (by linarith))
  have hq := h.cardGt_2 a b q hsIImpl
  have := G.addBound_12 p (G.aMemIntermediateField a b s) q
  have := G.orCommEq (G.aMemIntermediateField a b s) q
  rcases le_max_iff.1 hq with h1 | h1
  · exact le_max_of_le_right (by linarith)
  · exact le_max_of_le_left (by linarith)

theorem notForallNotLe (h : ¬IooHasDerivAtCondition_2 G) {O : MemConstMaxMaxData} (hG : G.distLeAdd O) : FlatCondition_2 O := by
  unfold IooHasDerivAtCondition_2 at h
  push_neg at h
  obtain ⟨a, b, q, r, k, hr, hab, hq, hd, hk⟩ := h
  obtain ⟨θ, hθ, rfl⟩ := cosEqK hk
  obtain ⟨F, -, hF, -⟩ := G.distNonneg a b q r θ hr hθ hab hq hd _ _ _ !₂[0, 1] rfl rfl rfl (by simp)
  exact ⟨F, hF O hG⟩

end ArithmeticProofFramework.ComputableIrreducibleCondition
