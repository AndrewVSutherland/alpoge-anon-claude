module

public import P.ResidueBoxFamilies.RampProfiles.NeZeroMatrixSubringBoxData
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.BoxMap
public import P.ResidueBoxFamilies.OrderReduction.SqrtNeZero
public import P.ResidueBoxFamilies.BoxSideParameters.LeTransMaxBound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.SubringCondition_2

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates

structure MetricSpaceCountablePolynomialDep (ce c C₀ : ℕ) (B x carrierInProof_13 Θ : ℝ) (sc : UltrafilterTendstoAtTopRepData) (h η : ℝ) (M : ℕ) : Prop where
  isDedekindDomainNeIsIntegral : RpowLeRpowOfExponentLeRpowOneTheory.AddBoundThinThinData ce c B x sc h
  step : RampProfiles.PowLeNamesEtaBoxData c Θ sc h η M
  hLe_20 : 100 ≤ carrierInProof_13
  hLe_14 : carrierInProof_13 ≤ Θ
  hValuePos_2 : 0 < η
  hLe_3 : η ≤ carrierInProof_13 ^ (-(C₀ : ℝ))
  oneLeMulOfOneLeOfOneLe : sc.n * Real.log sc.Y ≤ carrierInProof_13
  hT : Real.log (h * sc.T) ≤ carrierInProof_13
  hLogBound_8 : c * Real.log (h * sc.T) ≤ sc.n

theorem MetricSpaceCountablePolynomialDep.mono {ce c c' C₀ C₀' : ℕ} {B x carrierInProof_13 Θ : ℝ} {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ} {M M' : ℕ} (hx : 1 ≤ x)
    (hc : c' ≤ c) (hC : C₀' ≤ C₀) (hM : M' ≤ M) (s : MetricSpaceCountablePolynomialDep ce c C₀ B x carrierInProof_13 Θ sc h η M) :
    MetricSpaceCountablePolynomialDep ce c' C₀' B x carrierInProof_13 Θ sc h η M' := by
  have hT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.tEqLeSelfPowLe
  have hh : (1 : ℝ) ≤ h := (one_le_pow₀ hT).trans s.isDedekindDomainNeIsIntegral.hPowLeH
  have hhT : 0 ≤ Real.log (h * sc.T) := Real.log_nonneg (by nlinarith)
  have hΘ : (1 : ℝ) ≤ Θ := le_trans (by norm_num) s.step.ge
  have cardInProof_129 : (1 : ℝ) ≤ carrierInProof_13 := le_trans (by norm_num) s.hLe_20
  refine ⟨PostCarrier.leTransMaxBound hx hc s.isDedekindDomainNeIsIntegral, { s.step with
      pow_le := (pow_le_pow_right₀ hΘ hc).trans s.step.pow_le
      names := (Nat.cast_le.mpr hM).trans s.step.names }, s.hLe_20, s.hLe_14, s.hValuePos_2, ?_, s.oneLeMulOfOneLeOfOneLe, s.hT, ?_⟩
  · refine s.hLe_3.trans (Real.rpow_le_rpow_of_exponent_le cardInProof_129 ?_)
    have : (C₀' : ℝ) ≤ C₀ := Nat.cast_le.mpr hC
    linarith
  · have : (c' : ℝ) ≤ c := Nat.cast_le.mpr hc
    nlinarith [s.hLogBound_8]

theorem MetricSpaceCountablePolynomialDep.pow {ce c C₀ j : ℕ} {B x carrierInProof_13 Θ : ℝ} {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ} {M M' : ℕ} (hx : 1 ≤ x) (hj : 1 ≤ j)
    (hM : (M' : ℝ) ≤ Θ ^ j) (s : MetricSpaceCountablePolynomialDep ce (c * j) C₀ B x carrierInProof_13 Θ sc h η M) :
    MetricSpaceCountablePolynomialDep ce c C₀ B x carrierInProof_13 (Θ ^ j) sc h η M' := by
  have hT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.tEqLeSelfPowLe
  have hh : (1 : ℝ) ≤ h := (one_le_pow₀ hT).trans s.isDedekindDomainNeIsIntegral.hPowLeH
  have hhT : 0 ≤ Real.log (h * sc.T) := Real.log_nonneg (by nlinarith)
  have hΘ : (1 : ℝ) ≤ Θ := le_trans (by norm_num) s.step.ge
  have hMvPolynomialEqPowLePowRight : Θ ≤ Θ ^ j := le_self_pow₀ hΘ (by omega)
  have hcj : c ≤ c * j := Nat.le_mul_of_pos_right c hj
  refine ⟨PostCarrier.leTransMaxBound hx hcj s.isDedekindDomainNeIsIntegral, { s.step with
      ge := s.step.ge.trans hMvPolynomialEqPowLePowRight
      pow_le := by rw [← pow_mul, mul_comm]; exact s.step.pow_le
      names := hM
      eta := s.step.eta.trans hMvPolynomialEqPowLePowRight
      oneLeMulOfOneLeOfOneLe := s.step.oneLeMulOfOneLeOfOneLe.trans hMvPolynomialEqPowLePowRight
      hT := s.step.hT.trans hMvPolynomialEqPowLePowRight }, s.hLe_20, s.hLe_14.trans hMvPolynomialEqPowLePowRight, s.hValuePos_2, s.hLe_3, s.oneLeMulOfOneLeOfOneLe, s.hT, ?_⟩
  have : (c : ℝ) ≤ ((c * j : ℕ) : ℝ) := Nat.cast_le.mpr hcj
  nlinarith [s.hLogBound_8]

structure MvPolynomialCardCondition_14 (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (h η β : ℝ) (r : ℕ) (Φ : Type) [Fintype Φ] [DecidableEq Φ]
    (finiteIndexInProof_18 : Φ × Fin (r + 1) → MatrixInProof) (k₀ : ℤ) (e e₂ : ℕ) (D R o S Λ em lo U δ δ₁ : ℝ) where
  u : FamImpl w (Box fun _ : SubringOrderExponentTestData Φ β r => 2 ^ e)
  rat : RationalPointInProof u R D o
  mod : distLeAdd u S Λ em
  abv : ResidueFamilyEstimates.AlgebraMapCondition_2 sc (fun x : SubringOrderExponentTestData Φ β r => (matrixInProof_144 (β := β) h η finiteIndexInProof_18 x).of_applyInProof h η) u lo U δ
  upper : ∀ ζ : ∀ x : SubringOrderExponentTestData Φ β r, NeZeroFamZModCellData w sc (2 ^ e₂) ((matrixInProof_145 (β := β) h η k₀ x).of_applyInProof h η), (∀ x, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ x)) →
    Le zMod_2 u (FamImpl.productSubmodules fun x => (ζ x).toFamImpl) (δ₁ * Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r)))

structure MatrixMvPolynomialElimPowLeData (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (h η : ℝ) (σ : Type) [Fintype σ] [DecidableEq σ] (θ : ℝ≥0)
    (K P : σ → MatrixInProof) (e ex e₃ : ℕ) (D R o ε S Λ em lo U δ δ₁ : ℝ) where
  st : mvPolynomialInProof_2 w sc h η (Sum.elim (matrixInProof_131 θ K) P) (Sum.elim (fun _ : σ => 2 ^ e) (fun _ : σ => 2 ^ ex)) D R o ε
  mod : distLeAdd st.y S Λ em
  comapBoundZeroLeOneLe : ∀ (naturalInProof_43 : σ → ℕ) [∀ i, NeZero (naturalInProof_43 i)], (∀ i, ((2 ^ ex : ℕ) : ℝ) * sc.T ^ 10 ≤ naturalInProof_43 i) →
    (∀ i, lo ≤ Real.log (naturalInProof_43 i) ∧ Real.log (naturalInProof_43 i) ≤ U) → ∀ J : ∀ i, w.AtTopMeasureCondition sc (naturalInProof_43 i) (ofApply h η P i),
      Le zMod_130 (FamImpl.productSubmodules fun i => (J i).toNeZeroSubmoduleZModDigitsData.toFamImpl) st.y (δ * Real.sqrt (Fintype.card σ))
  upper : ∀ sqrtInProof_25 : ∀ i, NeZeroFamZModCellData w sc (2 ^ e₃) (ofApply h η P i), (∀ i, ResidueFamilyEstimates.NeZeroSubmoduleZModData (sqrtInProof_25 i)) →
    Le zMod_132 st.y (FamImpl.productSubmodules fun i => (sqrtInProof_25 i).toFamImpl) (δ₁ * Real.sqrt (Fintype.card σ))

end ArtinLSeries.CutOutInWeightImpl.SubringCondition_2
