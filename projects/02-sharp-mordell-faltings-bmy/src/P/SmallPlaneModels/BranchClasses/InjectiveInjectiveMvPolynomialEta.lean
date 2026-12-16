module
public import P.SmallPlaneModels.ChartEquations.IrredProxyEquiv

@[expose] public section

noncomputable section

open AlgebraicFunctionFields.V FunctionFieldDifferentials Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def aevalAevalDerivative (x y : K) (G : k[X][Y]) (n w : ℕ) (u : k[X][Y]) : K :=
  aevalAeval x y u / aevalAeval x y (derivative G) ^ (w * n)

namespace DepTauCardDepData

variable (σ : DepTauCardDepData) (ξ υ : K) (G : σ.Γ → k[X][Y]) (N : σ.mvPowerSeries_2 → k[X][Y])

abbrev chartSize_4 (w : ℕ) (u : k[X][Y]) : K := aevalAevalDerivative ξ υ (G σ.chartSize) σ.irredInProof w u

abbrev chartSize_5 (s : σ.mvPowerSeries_2) : K := σ.chartSize_4 ξ υ G (σ.wt s) (N s)

def chartSize_3 (c : σ.Γ) (j : Fin 3) : K := σ.chartSize_4 ξ υ G 4 (N (σ.s c j))

abbrev toAffinePoint_4 (c : σ.Γ) : K := arithmeticInProof_6 (σ.chartSize_3 ξ υ G N c)

abbrev toAffinePoint_5 (c : σ.Γ) : K := arithmeticInProof_10 (σ.chartSize_3 ξ υ G N c)

def etaInProof (c : σ.Γ) (w : ℕ) (u : k[X][Y]) : K :=
  aevalAevalDerivative (σ.toAffinePoint_4 ξ υ G N c) (σ.toAffinePoint_5 ξ υ G N c) (G c) σ.irredInProof w u *
    derivationRatFunc k ξ (σ.toAffinePoint_4 ξ υ G N c) ^ w

abbrev EtaCondition (c : σ.Γ) (P : valuationSubringInProof k K) : Prop := MvPolynomialSubtypeCondition (σ.toAffinePoint_4 ξ υ G N c) (σ.toAffinePoint_5 ξ υ G N c) (G c) P

structure MonicMonicNatDegreeEqEtaData : Prop where
  monic : ∀ c, (G c).Monic
  natDegree_eq : ∀ c, (G c).natDegree = σ.irredInProof
  coeffConditionNatDegree : ∀ c, CoeffCondition_5 σ.irredInProof (G c)
  ne_zero : ∀ c, σ.chartSize_3 ξ υ G N c 0 ≠ 0
  finsuppEqAdd : ∀ c, TranscendentalTranscendentalMonic (σ.toAffinePoint_4 ξ υ G N c) (σ.toAffinePoint_5 ξ υ G N c) (G c)
  mvPolynomialInProof_17 : ∀ c, CoeffSubfieldCondition k (σ.toAffinePoint_4 ξ υ G N c)
  hChartSizeIdentity : σ.toAffinePoint_4 ξ υ G N σ.chartSize = ξ
  hChartSizeIdentity_2 : σ.toAffinePoint_5 ξ υ G N σ.chartSize = υ

variable [IsAlgClosed k] [submoduleInProof_4 k K]

structure GenIndexLocRedData : Prop where
  genusIdentity : genusImpl k K = σ.g
  natDegree_eq : ∀ c, (G c).natDegree = σ.irredInProof
  chartImpl : ∀ c, CoeffConditionNatDegreeMvData (((4 : ℕ) : ℤ) • supportValuationSubring k ξ) (σ.chartSize_3 ξ υ G N c) (G c)
  hChartSizeIdentity : σ.toAffinePoint_4 ξ υ G N σ.chartSize = ξ
  hChartSizeIdentity_2 : σ.toAffinePoint_5 ξ υ G N σ.chartSize = υ
  mem : ∀ s, σ.chartSize_5 ξ υ G N s ∈ submoduleInProof_62 k ξ (σ.wt s)
  cover : ∀ P, σ.EtaCondition ξ υ G N (σ.base 0) P ∨ σ.EtaCondition ξ υ G N (σ.base 1) P
  formallyUnramifiedLocalization : ∀ P : valuationSubringInProof k K, -1 ≤ P.valuationIdentity ξ

variable {σ}

structure DepConstantFamilyCondition (x : σ.EqnNumUnitIrredCases → k) (ξ υ : K) : Prop extends σ.GenIndexLocRedData ξ υ (kerEqIdeal x) (chartSize_2 x) where
  value : ∀ c s, σ.chartSize_5 ξ υ (kerEqIdeal x) (chartSize_2 x) s =
    σ.etaInProof ξ υ (kerEqIdeal x) (chartSize_2 x) c (σ.wt s) (polynomialMvPolynomial_4 x c s)

end DepTauCardDepData

variable [IsAlgClosed k] [submoduleInProof_4 k K]

structure DPosEtaTopIrredData.InjectiveInjectiveMvPolynomialEta {σ : DepTauCardDepData} (β : DPosEtaTopIrredData σ) (ξ : K) (h : σ.mvPowerSeries_2 → K) (π : k[X])
    (a : Fin β.r → k) : Prop where
  injective : Function.Injective a
  mvPolynomialInProof_17 : CoeffSubfieldCondition k (aeval ξ π)
  formallyUnramifiedLocalization : ∀ P : valuationSubringInProof k K, P.1 ξ ≤ 1 → (∀ i, ¬P.1 (aeval ξ π - algebraMap k K (a i)) < 1) →
    valuationIdentity_12 k (aeval ξ π) P = 0
  valuationIdentity_19 : ∀ (P : valuationSubringInProof k K) (i : Fin β.r), P.1 (aeval ξ π - algebraMap k K (a i)) < 1 →
    ∃ e : Fin (σ.irredInProof * β.d), P.valuationIdentity (aeval ξ π - algebraMap k K (a i)) = e.val + 1 ∧
      valuationIdentity_12 k (aeval ξ π) P = e.val ∧ h β.eta ≠ 0 ∧ P.valuationIdentity (h β.eta) + σ.wt β.eta * supportValuationSubring k ξ P = 1 ∧
      WithZeroExpCondition ((σ.wt (β.top i e) : ℤ) • supportValuationSubring k ξ) (h (β.top i e)) P ∧
      WithZeroExpCondition ((σ.wt (β.bot i e) : ℤ) • supportValuationSubring k ξ) (h (β.bot i e)) P
  infinity : ∀ P : valuationSubringInProof k K, ¬P.1 ξ ≤ 1 → P.valuationIdentity ξ = -1 ∧ P.valuationIdentity (aeval ξ π) = -β.d

end Arithmetic.CurveReduction
