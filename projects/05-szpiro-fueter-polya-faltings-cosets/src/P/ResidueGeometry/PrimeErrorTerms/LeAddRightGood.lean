module

public import P.GaussianGeometryEstimates.Ultralimits.FilterLeLog
public import P.GaussianGeometryEstimates.Ultralimits.AlgebIdentity
public import P.GaussianGeometryEstimates.Ultralimits.ContBound
public import P.ResidueGeometry.PrimeErrorTerms.IndepCondition
public import P.ResidueGeometry.PrimeErrorTerms.AddLeCard
public import P.ResidueGeometry.PrimeErrorTerms.LeOfLtFilterUpwards
public import P.GaussianGeometryEstimates.Ultralimits.IsBigOCompTendsto
public import P.GaussianGeometryMethod.UltralimitSequences.CleanHw
public import P.GaussianGeometryMethod.UltralimitSequences.IsCMCondition
public import P.WittLinearExtension.WittFrames.DepthClip
public import P.Framework.TensorValuations.DyadicCycleApproximation.DyadicFourCycleTable
public import P.ResidueGeometry.PrimeErrorTerms.FoundationsLemmas

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework.Ultralimits

def IndepCondition.leAddRightGood {R : UltrafilterFilterAtTopUniformOnData} (S : IndepCondition R) (hn : 0 < R.n) {a b c : ℕ → ℕ}
    (h : ∀ i, 0 < a i ∧ a i ≤ b i ∧ a i + b i = c i ∧ Nat.Coprime (a i) (b i)) (hc : R.FilterExpCondition_2 (coeffEqSupport c)) :
    DistGtValuationSubringFilterDepth R a b c :=
  have hac : ∀ i, 0 < a i ∧ a i ≤ c i := fun i => ⟨(h i).1, (h i).2.2.1 ▸ Nat.le_add_right _ _⟩
  { toConeActMulActionDepthData := S.valuationLePow_3
    distGt := S.distGt hn
    good := S.algebIdentity hn
    hMvPolynomialLeBound := S.ssImpl
    S := S.SSImpl
    distBound_116 := S.subLeDist_26
    tendstoGtMvPolynomial := S.tendstoGtMvPolynomial
    infLog := S.infLog a c
    valuationSubringIdentity_4 := S.valuationSubringIdentity_4
    valueEqZero_252 := S.valueEqZero_252
    valuationSubringIdentity_3 := S.valuationSubringIdentity_3 hac hc
    subLeValuationSubring := S.subLeValuationSubring
    UniformBoundsImpl := S.mvPolynomialLeValuationSubring h hc
    κ₁ := S.κ₁
    filterLeLog := S.filterLeLog hn }

end ArithmeticProofFramework.Ultralimits
