module

public import P.ResidueBoxFamilies.RampProfiles.NeZeroMatrixSubringBoxData
public import P.ResidueBoxFamilies.RampProfiles.ThinNEq
public import P.ResidueBoxFamilies.RampProfiles.AddBoundThinThinData
public import P.ResidueBoxFamilies.RampProfiles.Quantitative
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles.NEqSqrtTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.FilterExpCondition

structure OrderReductionHypotheses (ce c : ℕ) (Θ B x : ℝ) (sc : UltrafilterTendstoAtTopRepData) (h η : ℝ) (n m r : ℕ) (σ : Type) [Fintype σ] (N' eq eq₂ q₃ : ℕ)
    (k₀ : ℤ) (a b : σ → MatrixInProof) (D R o e U δ δ₁ subringInProof_5 neZeroSubring em : ℝ) : Prop where
  isDedekindDomainNeIsIntegral : RpowLeRpowOfExponentLeRpowOneTheory.AddBoundThinThinData ce c B x sc h
  n_eq : sc.n = n
  step : PowLeNamesEtaBoxData c Θ sc h η (Fintype.card σ)
  posCardLe : Θ ^ 25 ≤ N'
  expBound_3 : (N' : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ)
  logLePow_29 : N' * D ≤ h * sc.T / 2
  natAbsLeSubgroup : (m : ℝ) ≤ n
  hValuePos_2 : 0 < η
  hLe_3 : η ≤ 1 / 10000
  forAllData_2 : ∀ α, (a α).SubringLamCondition m 0 (logInProof_3 η)
  logInProof_85 : ∀ α, (b α).SubringLamCondition r k₀ ⌈Real.log 2 / η⌉
  hValueNonpos : k₀ ≤ 0
  hLogLeN : c * Real.log (h * sc.T) ≤ n
  hPowBound_61 : sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ 2 ^ eq₂
  hLogBound_29 : η ≤ (eq * Real.log 2) ^ (-3 : ℝ)
  expBound_4 : Real.exp (-(k₀ * η)) ≤ Θ
  hPowBound_43 : ((2 : ℝ) ^ eq₂) * sc.T ^ 10 ≤ 2 ^ eq
  hPowBound_71 : (q₃ : ℝ) * sc.T ^ 10 ≤ 2 ^ eq₂
  hPowBound_38 : sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ q₃
  hCardBound : eq * Real.log 2 ≤ Θ
  hOneLeR_2 : 1 ≤ R
  iffKeySubringMembership : R ≤ Θ
  nonempty : Nonempty σ
  r_le : (r : ℝ) ≤ sc.n
  hSubringEqPow : subringInProof_5 = sc.T ^ (1 / 1000 : ℝ)
  valueNonneg_4 : 0 ≤ D
  hDLeMul : D ≤ h * sc.T
  eNonneg : 0 ≤ e
  addLeLog : e ≤ 1 / 2
  hONonneg : 0 ≤ o
  powBoundInProof_47 : o ≤ sc.T ^ (-(6 / 10 : ℝ))
  hValueNonneg_8 : 0 ≤ δ
  arithmeticAllDegreesFormLe : sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U
  monotoneLe : U ≤ sc.T ^ (1 / 1000 : ℝ) / 2
  hValueNonneg_10 : 0 ≤ δ₁
  hEmNonneg : 0 ≤ em
  hValueNonneg_18 : 0 ≤ neZeroSubring
  hPowBound_34 : neZeroSubring ≤ sc.T ^ (1 / 100 : ℝ)

end ArtinLSeries.RampProfiles.NEqSqrtTheory
