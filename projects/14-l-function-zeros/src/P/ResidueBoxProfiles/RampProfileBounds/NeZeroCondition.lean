module
public import P.ResidueBoxProfiles.RampProfileBounds.EnvRLe
public import P.ResidueBoxProfiles.RampProfileBounds.ExistsNeZeroLogCondition
public import P.ResidueBoxProfiles.RampProfileBounds.MatrixBound
public import P.ResidueBoxProfiles.RampProfileBounds.DistLeE
public import P.ResidueBoxFamilies.UniformVariables.ActGt
public import P.ResidueBoxProfiles.RampProfileBounds.FamGt

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.CardEqZeroIffEnvTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ProjectiveLineCones ArtinLSeries.CutOutInWeightImpl

def NeZeroCondition_6 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U envInProof US zc : ℝ} {FixMemMvPolynomialSymplecticGroup Q Q₂ : ℕ} [NeZero FixMemMvPolynomialSymplecticGroup] [NeZero Q] [NeZero Q₂] {R₀ : ℕ},
    PowBoundAddBoundLamSqLeData h η β r k₀ → ParWidthFactorialBoundTestData c Θ w sc h η β r Φ k₀ z lo U envInProof US zc 0 0 0 0 0 →
    4 ^ artinLSeriesCutOutInWeight β r * (artinLSeriesCutOutInWeight β r + 1) * sc.T ^ 10 * Q ≤ FixMemMvPolynomialSymplecticGroup → h * sc.T ^ 2 * Q₂ ≤ Q → envInProof ≤ Real.log FixMemMvPolynomialSymplecticGroup →
    Real.log FixMemMvPolynomialSymplecticGroup ≤ US → 2 * Real.log FixMemMvPolynomialSymplecticGroup ≤ sc.T ^ (1 / 1000 : ℝ) → zc ≤ Real.log Q₂ → envInProof ≤ Real.log Q₂ → Real.log Q₂ ≤ US →
    10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q₂ →
    artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r * sc.G ^ 2 + 2 ≤ R₀ → (R₀ : ℝ) ≤ sc.G ^ 4 →
    ∀ J : ∀ x : SubringOrderExponentTestData Φ β r, w.AtTopMeasureCondition sc FixMemMvPolynomialSymplecticGroup ((matrixInProof_93 (β := β) h η k₀ x).of_applyInProof h η),
    ∀ J₂ : ∀ x : SubringOrderExponentTestData Φ β r, w.AtTopMeasureCondition sc Q₂ ((matrixInProof_145 (β := β) h η k₀ x).of_applyInProof h η),
      Le zMod_2 (famBox_3 h Q R₀ (FamImpl.productSubmodules fun x => (J x).toNeZeroSubmoduleZModDigitsData.toFamImpl)) (FamImpl.productSubmodules fun x => (J₂ x).toNeZeroSubmoduleZModDigitsData.toFamImpl)
        ((C * ResidueFamilyEstimates.oneInProof sc 6 + C * η * Real.sqrt (r * Θ)) * Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r)))

theorem logBoundMax : NeZeroCondition_6 := by
  obtain ⟨c₁, hK1⟩ := matrixInProof_102.logBound_118
  obtain ⟨c₂, hK2⟩ := matrixInProof_102.matrixBound_112
  obtain ⟨diagonalInProof_6, C₅, hAnalyticAtEqFunProp⟩ := matrixInProof_102.distLeE
  refine ⟨max c₁ (max c₂ diagonalInProof_6), |C₅| + 2, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U envInProof US zc FixMemMvPolynomialSymplecticGroup Q Q₂ _ _ _ R₀ hN hR hOneLeMul_3 hQ hClog hLogEqLogLeLog_3 xleInProof hzcImpl sqrtInProof_28 sqrtInProof_27
    hY hR₁ hR₂ J J₂
  have hR1 := hR.mono (le_max_left c₁ (max c₂ diagonalInProof_6))
  have hR2Impl := hR.mono ((le_max_left c₂ diagonalInProof_6).trans (le_max_right c₁ (max c₂ diagonalInProof_6)))
  have ofComplexInProof_7 := hR.mono ((le_max_right c₂ diagonalInProof_6).trans (le_max_right c₁ (max c₂ diagonalInProof_6)))
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hValueNonneg_40 : 0 ≤ ResidueFamilyEstimates.oneInProof sc 6 := Real.rpow_nonneg (by linarith) _
  have hΘ : 0 ≤ Θ := le_trans (Nat.cast_nonneg _) hR.realInProof_8
  have realInProof_61 : 0 ≤ (r : ℝ) * Θ := mul_nonneg (Nat.cast_nonneg _) hΘ
  have hη : 0 ≤ η := hN.hValuePos_2.le
  by_cases hM0Impl : Fintype.card (SubringOrderExponentTestData Φ β r) = 0
  · haveI : IsEmpty (SubringOrderExponentTestData Φ β r) := Fintype.card_eq_zero_iff.mp hM0Impl
    refine ⟨fun _ => ⟨fun a b _ => Subsingleton.elim a b, fun b => ⟨b, Subsingleton.elim _ _⟩⟩, fun A X _ => ?_⟩
    rw [show (fun o => zMod_2 (A o) (X o)) = A from funext fun o => Subsingleton.elim _ _, dist_self]
    simp [hM0Impl]
  have hM1 : (1 : ℝ) ≤ Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r)) :=
    Real.sqrt_one.symm.le.trans (Real.sqrt_le_sqrt (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hM0Impl))
  have hh1Impl : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ coefficientNormInProof) hR.env.maxBound
  have hhT : (1 : ℝ) ≤ h * sc.T ^ 2 := one_le_mul_of_one_le_of_one_le hh1Impl (one_le_pow₀ coefficientNormInProof)
  have hLeTransIdentity_75 : (Q₂ : ℝ) ≤ Q := le_trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hhT) hQ
  have hMulLeAlgebraicNumbers : 10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q := hY.trans (mul_le_mul_of_nonneg_left hLeTransIdentity_75 sc.valuePos_2.le)
  have hS : matrixInProof_102.LogCondition_3 β r sc envInProof US FixMemMvPolynomialSymplecticGroup Q := ⟨hOneLeMul_3, hClog, hLogEqLogLeLog_3, xleInProof, hMulLeAlgebraicNumbers⟩
  obtain ⟨labOfApply, hMatrixConditionGt⟩ := hK1 hN hR1 hClog hLogEqLogLeLog_3 J
  have hB := hK2 hN hR2Impl hS hR₁ hR₂ J labOfApply hMatrixConditionGt
  have hL := fun α => hAnalyticAtEqFunProp hN ofComplexInProof_7 hS hQ hzcImpl sqrtInProof_28 sqrtInProof_27 hY labOfApply J₂ α
  have hc := FamilyOperations.actGt_3 (FamilyOperations.actGt (FamilyOperations.actGt_2 hL)
    (FamilyOperations.uniqueApplySymmApply (matrixInProof_102.boxInProof_5 β r Φ Q₂))) (matrixInProof_102.boxInProof_5 β r Φ Q)
  have hc' : Le zMod_2 (FamilyOperations.comapSubmodule (matrixInProof_102.boxInProof_5 β r Φ Q) (FamilyOperations.uniqueApplySymmApply (matrixInProof_102.boxInProof_5 β r Φ Q))
      (FamImpl.productSubmodules fun α => matrixInProof_102.detEqFromCols h η β r k₀ Q labOfApply α))
      (FamilyOperations.comapSubmodule (matrixInProof_102.boxInProof_5 β r Φ Q₂) (FamilyOperations.uniqueApplySymmApply (matrixInProof_102.boxInProof_5 β r Φ Q₂))
        (FamImpl.productSubmodules fun α => FamImpl.productSubmodules fun b : Unit × Fin (artinLSeriesCutOutInWeight β r + 1) => (J₂ (α, b.2)).toNeZeroSubmoduleZModDigitsData.toFamImpl)) _ := hc
  have hn1 : CondSuccCondition (FamilyOperations.comapSubmodule (matrixInProof_102.boxInProof_5 β r Φ Q) (FamilyOperations.uniqueApplySymmApply (matrixInProof_102.boxInProof_5 β r Φ Q))
      (FamImpl.productSubmodules fun α => matrixInProof_102.detEqFromCols h η β r k₀ Q labOfApply α))
      (famBox_3 h Q R₀ (FamImpl.productSubmodules fun x => (J x).toNeZeroSubmoduleZModDigitsData.toFamImpl)) (ResidueFamilyEstimates.oneInProof sc 6) := fun X hX => by
    rw [dist_comm]; exact hB X hX
  have hn2 : CondSuccCondition (FamilyOperations.comapSubmodule (matrixInProof_102.boxInProof_5 β r Φ Q₂) (FamilyOperations.uniqueApplySymmApply (matrixInProof_102.boxInProof_5 β r Φ Q₂))
      (FamImpl.productSubmodules fun α => FamImpl.productSubmodules fun b : Unit × Fin (artinLSeriesCutOutInWeight β r + 1) => (J₂ (α, b.2)).toNeZeroSubmoduleZModDigitsData.toFamImpl))
      (FamImpl.productSubmodules fun x => (J₂ x).toNeZeroSubmoduleZModDigitsData.toFamImpl) 0 := fun X hX => by
    rw [dist_comm]
    exact FullImpl.FoldrToListTheory.famGt_3 (q := fun _ : SubringOrderExponentTestData Φ β r => Q₂) (fun x => (J₂ x).toNeZeroSubmoduleZModDigitsData.toFamImpl) X hX
  have hfin := FamilyOperations.actInProof_2 (FamilyOperations.actInProof_3 hc' hn1) hn2
  refine FamilyOperations.actInProof hfin ?_
  set sqrtInProof_74 : ℝ := C₅ * ResidueFamilyEstimates.oneInProof sc 6 + C₅ * η * Real.sqrt (r * Θ * (artinLSeriesCutOutInWeight β r + 1)) with sqrtInProof_50
  set N : ℕ := Fintype.card (Φ × Fin (r + 1)) with hN'
  have hMN : (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) = (N : ℝ) * ((artinLSeriesCutOutInWeight β r : ℝ) + 1) := by
    simp only [hN', Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hsum : Real.sqrt (∑ _α : Φ × Fin (r + 1), sqrtInProof_74 ^ 2) = Real.sqrt N * |sqrtInProof_74| := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq_eq_abs]
  rw [hsum]
  have hu1 : (1 : ℝ) ≤ Real.sqrt ((artinLSeriesCutOutInWeight β r : ℝ) + 1) :=
    Real.sqrt_one.symm.le.trans (Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) (artinLSeriesCutOutInWeight β r)]))
  have hsq : Real.sqrt (r * Θ * (artinLSeriesCutOutInWeight β r + 1)) = Real.sqrt (r * Θ) * Real.sqrt ((artinLSeriesCutOutInWeight β r : ℝ) + 1) :=
    Real.sqrt_mul realInProof_61 _
  have hOneLeSM : Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r)) = Real.sqrt N * Real.sqrt ((artinLSeriesCutOutInWeight β r : ℝ) + 1) := by
    rw [hMN, Real.sqrt_mul (Nat.cast_nonneg _)]
  have hn0Impl : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
  have hNM : Real.sqrt N ≤ Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r)) := by
    rw [hOneLeSM]; exact le_mul_of_one_le_right hn0Impl hu1
  have ha0 : 0 ≤ Real.sqrt ((r : ℝ) * Θ) := Real.sqrt_nonneg _
  have habs : |sqrtInProof_74| ≤ |C₅| * ResidueFamilyEstimates.oneInProof sc 6 + |C₅| * (η * (Real.sqrt (r * Θ) * Real.sqrt ((artinLSeriesCutOutInWeight β r : ℝ) + 1))) := by
    have hpos : 0 ≤ ResidueFamilyEstimates.oneInProof sc 6 + η * (Real.sqrt (r * Θ) * Real.sqrt ((artinLSeriesCutOutInWeight β r : ℝ) + 1)) := by positivity
    have : sqrtInProof_74 = C₅ * (ResidueFamilyEstimates.oneInProof sc 6 + η * (Real.sqrt (r * Θ) * Real.sqrt ((artinLSeriesCutOutInWeight β r : ℝ) + 1))) := by
      rw [sqrtInProof_50, hsq]; ring
    rw [this, abs_mul, abs_of_nonneg hpos, mul_add]
  have f1 := mul_le_mul_of_nonneg_left habs hn0Impl
  have f2 : Real.sqrt N * (|C₅| * ResidueFamilyEstimates.oneInProof sc 6) ≤ Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r)) * (|C₅| * ResidueFamilyEstimates.oneInProof sc 6) :=
    mul_le_mul_of_nonneg_right hNM (mul_nonneg (abs_nonneg _) hValueNonneg_40)
  have f3Impl : Real.sqrt N * (|C₅| * (η * (Real.sqrt (r * Θ) * Real.sqrt ((artinLSeriesCutOutInWeight β r : ℝ) + 1)))) =
      |C₅| * η * Real.sqrt (r * Θ) * Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r)) := by
    rw [hOneLeSM]; ring
  have f4 : ResidueFamilyEstimates.oneInProof sc 6 ≤ ResidueFamilyEstimates.oneInProof sc 6 * Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r)) := le_mul_of_one_le_right hValueNonneg_40 hM1
  have f5 : 0 ≤ η * Real.sqrt (r * Θ) * Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r)) := by positivity
  have pairIdentity_2 : 0 ≤ ResidueFamilyEstimates.oneInProof sc 6 * Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r)) := by positivity
  nlinarith [f1, f2, f3Impl, f4, f5, pairIdentity_2, abs_nonneg C₅]

end ArtinLSeries.CutOutInWeightImpl.CardEqZeroIffEnvTheory
