module

public import P.ResidueBoxFamilies.RampProfiles.NeZeroMatrixSubringBoxData
public import P.ResidueBoxFamilies.RampProfiles.ThinNEq
public import P.ResidueBoxFamilies.RampProfiles.AddBoundThinThinData
public import P.ResidueBoxFamilies.RampProfiles.Quantitative
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles.PowLeNamesTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.FilterExpCondition

open Classical

structure OrderReductionHypotheses (ce c : ℕ) (Θ B x : ℝ) (sc : UltrafilterTendstoAtTopRepData) (h η : ℝ) (σ : Type) [Fintype σ] (q q₁ q₁' q₂ q₃ : ℕ)
    (a b : σ → MatrixInProof) (m r : ℕ) (k₀ : ℤ) (D R o e U δ δ₁ subringInProof_5 neZeroSubring em : ℝ) : Prop where
  isDedekindDomainNeIsIntegral : RpowLeRpowOfExponentLeRpowOneTheory.AddBoundThinThinData ce c B x sc h
  step : PowLeNamesEtaBoxData c Θ sc h η (Fintype.card σ)
  natAbsLeSubgroup : (m : ℝ) ≤ sc.n
  r_le : (r : ℝ) ≤ sc.n
  forAllData_2 : ∀ α, (a α).SubringLamCondition m 0 (logInProof_3 η)
  logInProof_85 : ∀ α, (b α).SubringLamCondition r k₀ ⌈Real.log 2 / η⌉
  hValueNonpos : k₀ ≤ 0
  expBound_4 : Real.exp (-(k₀ * η)) ≤ Θ
  hPowLeQ : (q₁ : ℝ) * sc.T ^ 10 ≤ q
  hPowLeQ_2 : (q₂ : ℝ) * sc.T ^ 10 ≤ q
  hPowBound_49 : (q₁' : ℝ) * sc.T ^ 10 ≤ q₁
  hPowBound_40 : (q₁' : ℝ) * sc.T ^ 10 ≤ q₂
  hPowBound_39 : (q₃ : ℝ) * sc.T ^ 10 ≤ q₁'
  hPowBound_38 : sc.Y ^ sc.n * (h * sc.T) ^ c ≤ q₃
  hCardBound : Real.log q ≤ Θ
  hOneLeR_2 : 1 ≤ R
  iffKeySubringMembership : R ≤ Θ
  nonempty : Nonempty σ
  valueNonneg_4 : 0 ≤ D
  hDLeMul : D ≤ h * sc.T
  hSubringEqPow : subringInProof_5 = sc.T ^ (1 / 1000 : ℝ)
  hONonneg : 0 ≤ o
  powBoundInProof_47 : o ≤ sc.T ^ (-(6 / 10 : ℝ))
  hValueNonneg_8 : 0 ≤ δ
  arithmeticAllDegreesFormLe : sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U
  monotoneLe : U ≤ sc.T ^ (1 / 1000 : ℝ) / 2
  hValueNonneg_10 : 0 ≤ δ₁
  hEmNonneg : 0 ≤ em
  hValueNonneg_18 : 0 ≤ neZeroSubring
  eNonneg : 0 ≤ e
  addLeLog : e ≤ 1
  hPowBound_34 : neZeroSubring ≤ sc.T ^ (1 / 100 : ℝ)

end ArtinLSeries.RampProfiles.PowLeNamesTheory
