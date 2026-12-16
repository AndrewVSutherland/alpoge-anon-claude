module

public import P.ResidueConePoints.GaloisConjugateShifts.Enter
public import P.ResidueConePoints.GaloisConjugateShifts.ExistsNeZeroMatrix
public import P.ResidueConePoints.GaloisConjugateShifts.MeasurableCondition
public import P.ResidueConePoints.GaloisConjugateShifts.MeasurableCondition2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section

namespace ArtinLSeries.GaloisConjugateShifts.SliceRevTheory.CardEqNatCardToNNRealLeIffLeCoeTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ArtinLSeries.GaloisConjugateShifts ArtinLSeries.GaloisConjugateShifts.MeasureTheoryBigOperatorsTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem matrixLeOne_3 (g : ℤ → ℕ) (h η : ℝ) (j : ℕ) (μ : ℝ) :
    MatrixInProof.of_applyInProof (MatrixInProof.matrixInProof_42 g) h η j μ ≤ 1 := by
  unfold MatrixInProof.of_applyInProof MatrixInProof.matrixInProof_42
  split_ifs <;> simp

theorem oneBound_315 {N k M : ℕ} (f : Fin N → ℤ → ℕ) (h η : ℝ) (β : Fin N × Fin k × Fin M) (j : ℕ) (μ : ℝ) :
    matrixOfApply f h η β j μ ≤ 1 := by
  rcases unfoldMatrixEq_2 f h η β j μ with h0 | h1
  · rw [h0]; exact zero_le_one
  · rw [h1]

theorem unfoldSumApply {N k : ℕ} (f : Fin N → ℤ → ℕ) (h η : ℝ) (t : Fin N) (j : ℕ) (μ : ℝ) :
    matrixOfApply_2 (n := k) f h η t j μ ≤ k := by
  unfold matrixOfApply_2
  simp only [Finset.sum_apply]
  calc ∑ c : Fin k, MatrixInProof.of_applyInProof (MatrixInProof.matrixInProof_42 fun x => f t x - (c : ℕ)) h η j μ
        ≤ ∑ _c : Fin k, (1 : ℝ≥0) := Finset.sum_le_sum fun c _ => matrixLeOne_3 _ _ _ _ _
    _ = k := by simp

theorem addBound_582 {N k M r G : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k) (hM : 1 ≤ M) (hG : 1 ≤ G) :
    r + k ≤ N * (k * M) * (r + 1) * G := by
  have h1 : k ≤ N * (k * M) := by
    calc k = 1 * (k * 1) := by ring
      _ ≤ N * (k * M) := by gcongr
  calc r + k ≤ k * (r + 1) := by nlinarith
    _ ≤ N * (k * M) * (r + 1) := by gcongr
    _ = N * (k * M) * (r + 1) * 1 := by ring
    _ ≤ N * (k * M) * (r + 1) * G := by gcongr

omit [IsGalois ℚ L] in
theorem addLeS_4 {N k M r : ℕ} {S : ℝ}
    (hcard : (Fintype.card (((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S)
    (β : Fin N × Fin k × Fin M) : (r : ℝ) + k ≤ S := by
  simp only [Fintype.card_prod, Fintype.card_fin] at hcard
  have hG : 1 ≤ Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos_iff.2 ⟨AlgEquiv.refl⟩
  have := addBound_582 (r := r) (Fin.pos β.1) (Fin.pos β.2.1) (Fin.pos β.2.2) hG
  calc (r : ℝ) + k = ((r + k : ℕ) : ℝ) := by push_cast; ring
    _ ≤ _ := by exact_mod_cast this
    _ ≤ S := hcard

theorem artinLSeriesBound {r : ℕ} {h μ : ℝ} (hh : 0 < h) (h1 : h ≤ μ) (h2 : μ ≤ 1.4 * h) (i : Fin (r + 1)) :
    ((r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * ArtinLSeries.ProjectiveLineCones.matrixZMod r i).toNNReal ≤ (r : ℝ≥0) := by
  have hx1 : 2 * μ / (3 * h) ≤ 1 := by
    rw [div_le_one (by positivity)]; norm_num at h2; linarith
  have hx0 : 0 ≤ 2 * μ / (3 * h) := div_nonneg (by linarith) (by positivity)
  have hi : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
  have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg _
  rw [Real.toNNReal_le_iff_le_coe, NNReal.coe_natCast]
  unfold ArtinLSeries.ProjectiveLineCones.matrixZMod
  nlinarith [mul_nonneg (sub_nonneg.2 hx1) hi, mul_nonneg hx0 hr]

theorem mulNonneg_14 (hW : ZeroFreeHalfPlane.IooCondition) {ω : TotalDegreeRegularCondition} {n k N M : ℕ} {f : Fin N → ℤ → ℕ} {β₀ h η : ℝ}
    (hw : AddMonoidAlgebraCondition ω n k f β₀ h η) {P : Nat.Primes} (hP : P ∈ ω.S) (β : Fin N × Fin k × Fin M) (j : ℕ) (μ : ℝ)
    (hNeInProof : matrixOfApply f h η β j μ ≠ 0) : 0 ≤ μ ∧ μ ≤ 2 * h := by
  obtain ⟨-, h1, h2⟩ := logPos_14 hW hw hP β j μ hNeInProof
  have hh : 0 < h := hw.1
  norm_num at h2
  constructor <;> linarith

theorem addGt_109 (w : PairMemDomUpperData L) {ω : TotalDegreeRegularCondition} {S : ℝ} {n N k M r : ℕ} (f : Fin N → ℤ → ℕ) (h η : ℝ)
    {c₀ : ℝ≥0} (hOneBound_55 : c₀ ≤ 1)
    (hcard : (Fintype.card (((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S)
    {β₀ : ℝ} (hIcoInclusion : AddMonoidAlgebraCondition ω n k f β₀ h η) (hnPImpl : ∀ P ∈ ω.S, (n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ S) :
    MeasurableConditionCardCondition ω S n fun _ (ν : (Fin N × Fin k × Fin M) × Fin (r + 1) × w.D) =>
      c₀ • artinLSeries (n := k) f h η r ν.1 ν.2.1 := by
  have hD : Fintype.card w.D = Fintype.card (L ≃ₐ[ℚ] L) := by
    rw [← Module.finrank_eq_card_basis w.b, Fintype.card_eq_nat_card (α := L ≃ₐ[ℚ] L),
      IsGalois.card_aut_eq_finrank]
  refine ⟨fun P _ => ⟨fun α => ?_, fun α m μ => ?_⟩, ?_, fun P hP => hnPImpl P hP⟩
  · exact measurableCondition_11 (measurableCondition_15 (measurableCondition_29 hIcoInclusion α.1) (measurableCondition_26 hIcoInclusion α.1.1) α.2.1) c₀
  · have hvImpl : (c₀ • artinLSeries (n := k) f h η r α.1 α.2.1) m μ ≤ (r : ℝ≥0) + k := by
      rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul]
      refine (mul_le_of_le_one_left zero_le hOneBound_55).trans ?_
      simp only [artinLSeries, artinLSeries_2]
      have hb := oneBound_315 f h η α.1 m μ
      have hs : ((r - (α.2.1 : ℕ) : ℕ) : ℝ≥0) ≤ r := by exact_mod_cast Nat.sub_le r _
      exact add_le_add ((mul_le_of_le_one_right zero_le hb).trans hs) (unfoldSumApply f h η α.1.1 m μ)
    calc ((c₀ • artinLSeries (n := k) f h η r α.1 α.2.1) m μ : ℝ) ≤ (((r : ℝ≥0) + k : ℝ≥0) : ℝ) := by
          exact_mod_cast hvImpl
      _ = (r : ℝ) + k := by push_cast; ring
      _ ≤ S := addLeS_4 hcard α.1
  · calc (Fintype.card ((Fin N × Fin k × Fin M) × Fin (r + 1) × w.D) : ℝ)
        = (Fintype.card (((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) : ℝ) := by
          simp only [Fintype.card_prod, Fintype.card_fin, hD]; push_cast; ring
      _ ≤ S := hcard

theorem addGt_68 (hW : ZeroFreeHalfPlane.IooCondition) {ω : TotalDegreeRegularCondition} {S : ℝ} {n N k M r : ℕ} (f : Fin N → ℤ → ℕ) (h η : ℝ)
    {c₀ : ℝ≥0} (hOneBound_55 : c₀ ≤ 1)
    (hcard : (Fintype.card (((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S)
    {β₀ : ℝ} (hIcoInclusion : AddMonoidAlgebraCondition ω n k f β₀ h η) (hnPImpl : ∀ P ∈ ω.S, (n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ S) :
    MeasurableConditionCardCondition ω S n fun _ (ν : ((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) =>
      c₀ • artinLSeries_7 (n := k) f h η r h ν.1.1 ν.1.2 := by
  have hh : 0 < h := hIcoInclusion.1
  refine ⟨fun P hP => ⟨fun α => ?_, fun α m μ => ?_⟩, hcard, fun P hP => hnPImpl P hP⟩
  · exact measurableCondition_11 (measurableCondition_36 hh (measurableCondition_29 hIcoInclusion α.1.1) (measurableCondition_26 hIcoInclusion α.1.1.1)
      (fun j μ hNeInProof => mulNonneg_14 hW hIcoInclusion hP α.1.1 j μ hNeInProof) α.1.2) c₀
  · have hvImpl : (c₀ • artinLSeries_7 (n := k) f h η r h α.1.1 α.1.2) m μ ≤ (r : ℝ≥0) + k := by
      rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul]
      refine (mul_le_of_le_one_left zero_le hOneBound_55).trans ?_
      simp only [artinLSeries_7, matrixZModToNNReal]
      rw [add_comm (r : ℝ≥0)]
      refine add_le_add (unfoldSumApply f h η α.1.1.1 m μ) ?_
      rcases unfoldMatrixEq_2 f h η α.1.1 m μ with h0 | h1
      · rw [h0, mul_zero]; exact zero_le
      · obtain ⟨-, hμ1, coeffFinsupp_4⟩ := logPos_14 hW hIcoInclusion hP α.1.1 m μ (by rw [h1]; exact one_ne_zero)
        rw [h1, mul_one]; exact artinLSeriesBound hh hμ1 coeffFinsupp_4 α.1.2
    calc ((c₀ • artinLSeries_7 (n := k) f h η r h α.1.1 α.1.2) m μ : ℝ) ≤ (((r : ℝ≥0) + k : ℝ≥0) : ℝ) := by
          exact_mod_cast hvImpl
      _ = (r : ℝ) + k := by push_cast; ring
      _ ≤ S := addLeS_4 hcard α.1.1

end ArtinLSeries.GaloisConjugateShifts.SliceRevTheory.CardEqNatCardToNNRealLeIffLeCoeTheory
