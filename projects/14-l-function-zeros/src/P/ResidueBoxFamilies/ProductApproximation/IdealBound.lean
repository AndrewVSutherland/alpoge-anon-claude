module
public import P.ResidueBoxFamilies.ProductApproximation.KStrictBound
public import P.ResidueBoxFamilies.ProductApproximation.Matrix

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.PermCondition

open ZeroFreeHalfPlane ArtinLSeries.FilterExpCondition ArtinLSeries.CutOutInWeightImpl ArtinLSeries.CutOutInWeightImpl.LieSubNormalizerClsData

theorem rangeIff_23 {C : ℕ → Prop} [DecidablePred C] (hC : ∀ {m n : ℕ}, m ≤ n → C n → C m) {r : ℕ}
    (hr : ∀ n, C n → n < r) (ν : ℕ) : C ν ↔ ν < ((Finset.range r).filter C).card := by
  constructor
  · intro hν
    have hs : Finset.range (ν + 1) ⊆ (Finset.range r).filter C := by
      intro m hm
      simp only [Finset.mem_range] at hm
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨lt_of_le_of_lt (by omega) (hr ν hν), hC (by omega) hν⟩
    have := Finset.card_le_card hs
    simp only [Finset.card_range] at this
    omega
  · intro hlt
    by_contra hν
    have hs : (Finset.range r).filter C ⊆ Finset.range ν := by
      intro m hm
      simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢
      by_contra hCardEqFintypeCardLeFinrank_2
      exact hν (hC (by omega) hm.2)
    have := Finset.card_le_card hs
    simp only [Finset.card_range] at this
    omega

theorem idealIffRangeFilter {η β : ℝ} (hβ : β ≤ 4) {r h₀ : ℕ} (x : Fin (artinLSeriesCutOutInWeight β r + 1) × Fin (2 ^ h₀))
    (k : ℤ) (ν : ℕ) :
    (((x.2 : ℕ) : ℝ≥0) + 1 ≤ (2 : ℝ≥0) ^ h₀ * idealInProof_3 1 η β r (x.1 : ℕ) ν k) ↔ ν < rangeFilter_13 η β r h₀ x k := by
  unfold rangeFilter_13
  classical
  convert rangeIff_23 (C := fun ν => ((x.2 : ℕ) : ℝ≥0) + 1 ≤ (2 : ℝ≥0) ^ h₀ * idealInProof_3 1 η β r (x.1 : ℕ) ν k)
    ?_ ?_ ν
  · intro m n hmn hn
    exact hn.trans (mul_le_mul_of_nonneg_left (antitoneGtIdeal one_pos η β r (Nat.lt_succ_iff.mp x.1.isLt) k hmn) (by positivity))
  · intro n hn
    by_contra hnr
    rw [idealEqZero_3 one_pos η hβ r _ (not_lt.mp hnr), mul_zero] at hn
    exact absurd hn (not_le.mpr (by positivity))

theorem matrixInProof_568 {h η β : ℝ} {r h₀ : ℕ} {Φ : Type} (hh : 0 < h) (hβ : β ≤ 4) (φ : Φ)
    (i : Fin (r + 1)) (x : ArtinLSeriesCutOutInWeightCarrier_2 β r h₀) :
    matrixInProof_171 h₀ (matrixInProof_167 (Φ := Φ) (β := β) (r := r) h η) (((φ, i), x.1.1), x.1.2) =
      matrixInProof_106 r (rangeFilter_12 η β r h₀) (artinLSeriesCutOutInWeight_5 φ i x) := by
  funext j k
  simp only [matrixInProof_171, matrixInProof_167, matrixInProof_106, MatrixInProof.matrixInProof_42, artinLSeries_10, rangeFilter_12, artinLSeriesCutOutInWeight_5, idealIdentity_31 hh]
  have hi := i.isLt
  have key := idealIffRangeFilter (η := η) hβ x.1 k ((i : ℕ) + j)
  by_cases hc : ((x.1.2 : ℕ) : ℝ≥0) + 1 ≤ (2 : ℝ≥0) ^ h₀ * idealInProof_3 1 η β r (x.1.1 : ℕ) ((i : ℕ) + j) k
  · have hj : j < rangeFilter_13 η β r h₀ x.1 k + (r - i) - r := by have := key.1 hc; omega
    simp only [hc, hj, ↓reduceIte]
  · have hj : ¬j < rangeFilter_13 η β r h₀ x.1 k + (r - i) - r := by intro hj; exact hc (key.2 (by omega))
    simp only [hc, hj, ↓reduceIte]

theorem expCondition_8 {η β : ℝ} {r h₀ : ℕ} {x : Fin (artinLSeriesCutOutInWeight β r + 1) × Fin (2 ^ h₀)} {k : ℤ}
    (hNeInProof : rangeFilter_13 η β r h₀ x k ≠ 0) : ExpCondition_10 1 η β k := by
  unfold rangeFilter_13 at hNeInProof
  obtain ⟨ν, hν⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hNeInProof)
  rw [Finset.mem_filter] at hν
  refine idealReduceIte (r := r) (l := (x.1 : ℕ)) (ν := ν) fun h0 => ?_
  rw [h0, mul_zero] at hν
  exact absurd hν.2 (not_le.mpr (by positivity))

theorem mulIdentity_308 (r : ℕ) : artinLSeriesCutOutInWeight (1 / 20) r = 1200 * r := by
  unfold artinLSeriesCutOutInWeight
  rw [show 60 * (r : ℝ) / (1 / 20) = ((1200 * r : ℕ) : ℝ) by push_cast; ring]
  exact Nat.ceil_natCast _

theorem idealBound_19 {η : ℝ} (hη : 0 < η) {r l : ℕ} (hr : 1 ≤ r) (hl : (l : ℝ) ≤ 3 * r) {ν : ℕ}
    (hν : (ν : ℝ) < r / 500) {k : ℤ} (hk1Impl : 1.4 * (1 - 1 / 400) ≤ Real.exp (k * η))
    (hk2Impl : Real.exp ((k + 1) * η) ≤ 1.4 * (1 + 1 / 400)) :
    (1 : ℝ) / 1400 ≤ (idealInProof_3 1 η (1 / 20) r l ν k : ℝ) := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hkkImpl : Real.exp (k * η) ≤ Real.exp ((k + 1) * η) := Real.exp_le_exp.mpr (by nlinarith)
  have hIntegrableGt : ExpCondition_10 1 η (1 / 20) k := by
    unfold ExpCondition_10 artinLSeriesCutOutInWeight_3 measureUnitAddTorus
    constructor <;> norm_num at hk1Impl hk2Impl ⊢ <;> linarith
  have hMulEqNNReal : (ν : ℝ) / r < 1 / 500 := by
    rw [div_lt_iff₀ (by linarith)]; linarith
  have realInProof_32 : (0 : ℝ) ≤ (ν : ℝ) / r := div_nonneg (Nat.cast_nonneg _) (by linarith)
  have hb : max 0 (1 - (ν : ℝ) / r) = 1 - (ν : ℝ) / r := max_eq_right (by linarith)
  set b := 1 - (ν : ℝ) / r with hcposInProof_3
  have hb1 : 998 / 1000 ≤ b := by linarith
  have hb2 : b ≤ 1 := by linarith
  have hR : ((artinLSeriesCutOutInWeight (1 / 20) r : ℕ) : ℝ) = 1200 * r := by rw [mulIdentity_308]; push_cast; ring
  have hρ : ((artinLSeriesCutOutInWeight_2 (1 / 20) r : ℕ) : ℝ) = 1202 * r := by
    simp only [artinLSeriesCutOutInWeight_2, mulIdentity_308]; push_cast; ring
  have hθ : cexpInProof_2 (1 / 20) r = (2 - 1 / 20 / 2) * (1200 * r) / (3 * (1202 * r)) := by
    unfold cexpInProof_2; rw [hR, hρ]
  set μ := measureUnitAddTorus 1 η k with finrankExp_4
  have hμ1 : 13965 / 10000 ≤ μ := by simp only [finrankExp_4, measureUnitAddTorus]; norm_num at hk1Impl ⊢; linarith
  have coeffFinsupp_4 : μ ≤ 14035 / 10000 := by simp only [finrankExp_4, measureUnitAddTorus]; norm_num at hk2Impl ⊢; linarith
  have hG : 138 / 100 ≤ 6 * min (7 / 5 * 1 * b) μ - 3 * (7 / 5 * 1) * b - 2 * μ := by
    rcases min_cases (7 / 5 * 1 * b) μ with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> linarith
  have hG' : 138 / 100 ≤ max 0 (6 * min (7 / 5 * 1 * b) μ - 3 * (7 / 5 * 1) * b - 2 * μ) :=
    hG.trans (le_max_right _ _)
  have hCompletionIdentityEqUnfold : (0 : ℝ) < r := by linarith
  have hvalImpl : (1 : ℝ) / 1400 ≤ maxMin_4 1 (1 / 20) r b (r * b) l μ - cexpInProof_2 (1 / 20) r := by
    rw [hθ]
    unfold maxMin_4 artinLSeriesCutOutInWeight_3
    rw [hR, hρ]
    have differentiableAtInProof_33 := mul_le_mul_of_nonneg_right hG' (by linarith : (0 : ℝ) ≤ 1200 * r / 2 - l)
    have depGt_2 : 998 / 1000 * (r : ℝ) ≤ r * b := by nlinarith
    rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
    have e1 : (2 - 1 / 20 / 2) * (1200 * (r : ℝ)) / (3 * (1202 * r)) = 79 * 400 / (40 * 1202) := by
      field_simp; ring
    rw [e1]
    nlinarith
  unfold idealInProof_3
  simp only [hIntegrableGt, ↓reduceIte]
  rw [hb, Real.coe_toNNReal _ (by linarith)]
  exact hvalImpl

end ArtinLSeries.CutOutInWeightImpl.PermCondition
