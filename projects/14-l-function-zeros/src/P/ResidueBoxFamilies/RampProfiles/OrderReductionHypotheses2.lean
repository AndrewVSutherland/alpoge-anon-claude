module

public import P.ResidueBoxFamilies.RampProfiles.NeZeroMatrixSubringBoxData
public import P.ResidueBoxFamilies.RampProfiles.ThinNEq
public import P.ResidueBoxFamilies.RampProfiles.AddBoundThinThinData
public import P.ResidueBoxFamilies.RampProfiles.Quantitative
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles.PowLeNamesTheory_2

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.FilterExpCondition

open Classical

structure OrderReductionHypotheses (ce c : ℕ) (Θ B x : ℝ) (sc : UltrafilterTendstoAtTopRepData) (h η β : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀]
    (g : σ₀ → ℤ → ℕ) (q q₁ : ℕ) (k₀ : ℤ) (D R o e U δ δ₁ subringInProof_5 neZeroSubring em : ℝ) : Prop where
  isDedekindDomainNeIsIntegral : RpowLeRpowOfExponentLeRpowOneTheory.AddBoundThinThinData ce c B x sc h
  step : PowLeNamesEtaBoxData c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1)))
  hValuePos : 0 < β
  hLe_12 : β ≤ 1 / 500
  hValuePos_2 : 0 < η
  hLe_3 : η ≤ 1 / 10000
  hOneLeR : 1 ≤ r
  depth : ExpCondition_2 η m g
  subInProof : ∀ α k, ExpCondition_12 η β k → r ≤ g α k
  hValueNonpos : k₀ ≤ 0
  natAbsLeSubgroup : (m : ℝ) ≤ sc.n
  expBound_4 : Real.exp (-(k₀ * η)) ≤ Θ
  hPowLeQ : (q₁ : ℝ) * sc.T ^ 10 ≤ q
  hPowBound_35 : sc.Y ^ sc.n * (h * sc.T) ^ c ≤ q₁
  hCardBound : Real.log q ≤ Θ
  hOneLeR_2 : 1 ≤ R
  iffKeySubringMembership : R ≤ Θ
  nonempty : Nonempty σ₀
  r_le : (r : ℝ) ≤ sc.n
  hSubringEqPow : subringInProof_5 = sc.T ^ (1 / 1000 : ℝ)
  valueNonneg_4 : 0 ≤ D
  hDLeMul : D ≤ h * sc.T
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

def famBox_8 {w : PairMemDomUpperData} {σ : Type} [Fintype σ] [DecidableEq σ] {q : ℕ} [NeZero q] (q₁ : ℕ) [NeZero q₁]
    (y : FamImpl w (BoxShearEstimates.Box fun _ : σ => q)) : FamImpl w (BoxShearEstimates.Box fun _ : σ => q) :=
  FamImpl.smul 10 (famZMod_2 (1 / 10) (fun _ : σ => q₁) y)

end ArtinLSeries.RampProfiles.PowLeNamesTheory_2
