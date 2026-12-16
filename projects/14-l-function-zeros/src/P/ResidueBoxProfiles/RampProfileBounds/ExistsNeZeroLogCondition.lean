module
public import P.ResidueBoxProfiles.RampProfileBounds.DotProduct
public import P.ResidueBoxProfiles.SqrtDistanceBounds.LogBound
public import P.ResidueBoxProfiles.SqrtDistanceBounds.ExistsNeZeroLogCondition
public import P.ResidueBoxProfiles.RationalPointProperty.Chart
public import P.ResidueBoxFamilies.FamilyClosenessBounds.ProductSubmodules

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.matrixInProof_102

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ProjectiveLineCones ArtinLSeries.CutOutInWeightImpl

theorem logBound_118 : ∃ c : ℕ, ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U envInProof US zc : ℝ} {FixMemMvPolynomialSymplecticGroup : ℕ} [NeZero FixMemMvPolynomialSymplecticGroup],
    PowBoundAddBoundLamSqLeData h η β r k₀ → ParWidthFactorialBoundTestData c Θ w sc h η β r Φ k₀ z lo U envInProof US zc 0 0 0 0 0 →
    envInProof ≤ Real.log FixMemMvPolynomialSymplecticGroup → Real.log FixMemMvPolynomialSymplecticGroup ≤ US →
    ∀ J : ∀ x : SubringOrderExponentTestData Φ β r, w.AtTopMeasureCondition sc FixMemMvPolynomialSymplecticGroup ((matrixInProof_93 (β := β) h η k₀ x).of_applyInProof h η),
      ∃ labOfApply : ∀ x : SubringOrderExponentTestData Φ β r, w.AtTopMeasureCondition sc FixMemMvPolynomialSymplecticGroup (dotProductInProof h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ)),
        CondSuccCondition (FamImpl.smul (artinLSeriesCutOutInWeight_2 β r : ℝ≥0) (FamImpl.productSubmodules fun x => (J x).toNeZeroSubmoduleZModDigitsData.toFamImpl)) (ShiftedCoefficientFamilies.famZMod (2 * r : ℝ≥0) labOfApply)
          ((artinLSeriesCutOutInWeight_2 β r : ℝ) * ResidueFamilyEstimates.oneInProof sc 1 * Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r))) := by
  obtain ⟨c, hc⟩ := HcLeDsimpTheory.logBound_143
  exact ⟨c, fun hN hR hlo hupImpl J => hc hN hR hlo hupImpl J⟩

theorem matrixMulVec_3 {h η β : ℝ} {r : ℕ} {k₀ : ℤ} (hN : PowBoundAddBoundLamSqLeData h η β r k₀) (hr : 1 ≤ r) (i : ℕ) :
    ShiftedCoefficientFamilies.mulVecInProof (Φ := Unit) (r := artinLSeriesCutOutInWeight β r) (2 * r : ℝ≥0) (fun b => dotProductInProof h η β r k₀ i (b.2 : ℕ)) () =
        GaloisConjugateShifts.artinLSeries_2 (artinLSeriesCutOutInWeight β r) ((matrixInProof_86 h η β r k₀ (RampProfiles.logbPrimeSmul r η k₀ i)).of_applyInProof h η)
          ((countablePolynomial h η β r k₀ (RampProfiles.logbPrimeSmul r η k₀ i)).of_applyInProof h η) ∧
      GaloisConjugateShifts.artinLSeries_2 (artinLSeriesCutOutInWeight β r) ((matrixInProof_86 h η β r k₀ (RampProfiles.logbPrimeSmul r η k₀ i)).of_applyInProof h η)
          ((countablePolynomial h η β r k₀ (RampProfiles.logbPrimeSmul r η k₀ i)).of_applyInProof h η) =
        fun l : Fin (artinLSeriesCutOutInWeight β r + 1) => (artinLSeriesCutOutInWeight_2 β r : ℝ≥0) • (matrixInProof_102 h η β r k₀ (RampProfiles.logbPrimeSmul r η k₀ i) (l : ℕ)).of_applyInProof h η := by
  have hr' : (1 : ℝ≥0) ≤ r := by exact_mod_cast hr
  have hAddNeZero : (0 : ℝ≥0) < 2 * r := mul_pos two_pos (lt_of_lt_of_le one_pos hr')
  refine ⟨?_, ?_⟩
  · funext l j μ
    simp only [ShiftedCoefficientFamilies.mulVecInProof, dotProductInProof, matrixInProof_329, GaloisConjugateShifts.artinLSeries_2, Pi.smul_apply, smul_eq_mul, MatrixInProof.of_applyInProof]
    split_ifs with hμ
    · have hd : ((artinLSeriesCutOutInWeight β r - (l : ℕ) : ℕ) : ℝ≥0) + 2 * r ≠ 0 := (add_pos_of_nonneg_of_pos (by positivity) hAddNeZero).ne'
      rw [mul_div_cancel₀ _ hd]
    · simp
  · funext l j μ
    simp only [GaloisConjugateShifts.artinLSeries_2, matrixInProof_102, MatrixInProof.of_applyInProof, Pi.smul_apply, smul_eq_mul]
    split_ifs with hμ
    · have hρ : (artinLSeriesCutOutInWeight_2 β r : ℝ≥0) ≠ 0 := by
        unfold artinLSeriesCutOutInWeight_2
        exact_mod_cast (by omega : artinLSeriesCutOutInWeight β r + 2 * r ≠ 0)
      rw [mul_div_cancel₀ _ hρ]
    · simp

theorem existsNeZeroLogCondition_3 : ∃ c : ℕ, ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U envInProof US zc : ℝ} {FixMemMvPolynomialSymplecticGroup Q : ℕ} [NeZero FixMemMvPolynomialSymplecticGroup] [NeZero Q],
    PowBoundAddBoundLamSqLeData h η β r k₀ → ParWidthFactorialBoundTestData c Θ w sc h η β r Φ k₀ z lo U envInProof US zc 0 0 0 0 0 → LogCondition_3 β r sc envInProof US FixMemMvPolynomialSymplecticGroup Q →
    ∀ J : ∀ x : SubringOrderExponentTestData Φ β r, w.AtTopMeasureCondition sc FixMemMvPolynomialSymplecticGroup ((matrixInProof_93 (Φ := Φ) (β := β) (r := r) h η k₀ x).of_applyInProof h η),
      ∃ labOfApply : ∀ x : SubringOrderExponentTestData Φ β r, w.AtTopMeasureCondition sc FixMemMvPolynomialSymplecticGroup (dotProductInProof h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ)),
        CondSuccCondition (FamImpl.smul (artinLSeriesCutOutInWeight_2 β r : ℝ≥0) (FamImpl.productSubmodules fun x => (J x).toNeZeroSubmoduleZModDigitsData.toFamImpl)) (ShiftedCoefficientFamilies.famZMod (2 * r : ℝ≥0) labOfApply)
            ((artinLSeriesCutOutInWeight_2 β r : ℝ) * ResidueFamilyEstimates.oneInProof sc 1 * Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r))) ∧
          (∀ v : SpecAlgebraicClosureCarrier, CondSuccCondition (setoidInProof (Φ := Φ) (β := β) (r := r) v Q (FamImpl.productSubmodules fun x => (J x).toNeZeroSubmoduleZModDigitsData.toFamImpl))
            (FamImpl.smul ((artinLSeriesCutOutInWeight_2 β r : ℝ≥0)⁻¹)
              (ShiftedCoefficientFamilies.evalIdentity_2 (fun _ : SubringOrderExponentTestData Φ β r => Q) v (2 * r : ℝ≥0) (ShiftedCoefficientFamilies.famZMod (2 * r : ℝ≥0) labOfApply)))
            (ResidueFamilyEstimates.oneInProof sc 1 * Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r)))) ∧
          ∀ i : Fin 3, CoeffCondition_3 (setoidInProof (Φ := Φ) (β := β) (r := r) (some (onePointZMod_3 i)) Q
            (FamImpl.productSubmodules fun x => (J x).toNeZeroSubmoduleZModDigitsData.toFamImpl)) (sc.G ^ 2) (2 * ResidueFamilyEstimates.oneInProof sc 5) := by
  obtain ⟨c₁, hc₁⟩ := logBound_118
  obtain ⟨c₂, hc₂⟩ := EnvPowRpowInvNatCastTheory.existsNeZeroLogCondition_2
  refine ⟨max c₁ c₂, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U envInProof US zc FixMemMvPolynomialSymplecticGroup Q _ _ hN hR hS J
  obtain ⟨labOfApply, hMatrixConditionGt⟩ := hc₁ hN (ParWidthFactorialBoundTestData.mono (le_max_left _ _) hR) hS.2.1 hS.2.2.1 J
  refine ⟨labOfApply, hMatrixConditionGt, fun v => ?_, hc₂ hN (ParWidthFactorialBoundTestData.mono (le_max_right _ _) hR) hS J labOfApply hMatrixConditionGt⟩
  have hρ : ((artinLSeriesCutOutInWeight_2 β r : ℕ) : ℝ) ≠ 0 := by
    have : artinLSeriesCutOutInWeight_2 β r ≠ 0 := by
      unfold artinLSeriesCutOutInWeight_2
      have := hN.hOneLeR
      omega
    exact_mod_cast this
  have hn := CondSuccCondition.smul ((artinLSeriesCutOutInWeight_2 β r : ℝ≥0)⁻¹) (ShiftedCoefficientFamilies.evalIdentity_33 (q' := fun _ : SubringOrderExponentTestData Φ β r => Q) v (2 * r : ℝ≥0) hMatrixConditionGt)
  intro X hX
  refine (hn X hX).trans (le_of_eq ?_)
  push_cast
  field_simp

end ArtinLSeries.CutOutInWeightImpl.matrixInProof_102
