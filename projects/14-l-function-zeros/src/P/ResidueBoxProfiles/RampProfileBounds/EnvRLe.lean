module
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.BoxMap
public import P.ResidueBoxFamilies.ProductApproximation.HUSqrtNonneg

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ProjectiveLineCones

structure ParWidthFactorialBoundTestData (c : ℕ) (Θ : ℝ) (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (h η β : ℝ) (r : ℕ) (Φ : Type) [Fintype Φ]
    [DecidableEq Φ] (k₀ : ℤ) (z lo U envInProof US zc δ δ₁ o e Λ : ℝ) : Prop where
  env : BoxShearEstimates.padicAlgCl c Θ sc h η (Fintype.card (SubringOrderExponentTestData Φ β r))
  realInProof_8 : (artinLSeriesCutOutInWeight β r : ℝ) ≤ Θ
  mulLeDim : z ≤ Θ
  expBound_4 : Real.exp (-(k₀ * η)) ≤ Θ
  hLe_21 : 1 / β ≤ Θ
  r_le : r ≤ sc.n
  logInProof_10 : BoxShearEstimates.NumberFieldFinrankCondition_9 w sc h η r k₀ (logInProof_13 η) envInProof US zc
  hLoBound : envInProof ≤ lo
  hPowBound_36 : envInProof ≤ sc.T ^ (1 / 2000 : ℝ)
  hPowLeSide : U + 30 * Real.log sc.T ≤ US
  hUSLePow : US ≤ sc.T ^ (1 / 1000 : ℝ)
  arithmeticAllDegreesFormLe : z + 20 * Real.log sc.T + sc.T ^ (1 / 2000 : ℝ) ≤ U
  logBound_63 : Real.log h ≤ sc.T ^ (1 / 4000 : ℝ)
  hLogLeUS : envInProof + 2 * sc.T ^ (1 / 4000 : ℝ) + 40 * Real.log sc.T ≤ US
  card_le : (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) ≤ sc.T ^ (1 / 100000 : ℝ)
  hPowBound_37 : envInProof ≤ Θ ^ 2
  hValueNonneg_8 : 0 ≤ δ
  hValueNonneg_10 : 0 ≤ δ₁
  hONonneg : 0 ≤ o
  eNonneg : 0 ≤ e
  hValueNonneg_13 : 0 ≤ Λ

theorem ParWidthFactorialBoundTestData.mono {c c' : ℕ} {Θ : ℝ} {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {z lo U envInProof US zc δ δ₁ o e Λ : ℝ} (hc : c ≤ c')
    (hR : ParWidthFactorialBoundTestData c' Θ w sc h η β r Φ k₀ z lo U envInProof US zc δ δ₁ o e Λ) :
    ParWidthFactorialBoundTestData c Θ w sc h η β r Φ k₀ z lo U envInProof US zc δ δ₁ o e Λ :=
  { hR with env := BoxShearEstimates.padicAlgCl.mono hc hR.env }

end ArtinLSeries.CutOutInWeightImpl
