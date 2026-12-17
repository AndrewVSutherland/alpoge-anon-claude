module
public import P.SmallPlaneModels.ChartEquations.Proved
public import P.SmallPlaneModels.ChartEquations.CoreBranch
public import P.SmallPlaneModels.DifferentialsAndResidues.ValuationEqOne

@[expose] public section

noncomputable section

open AlgebraicFunctionFields.V FunctionFieldDifferentials Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic.CurveReduction

structure NumberFieldMvPolynomialCondition {σ : DepTauCardDepData} {k : Type} [Field k] [IsAlgClosed k] (x : σ.EqnNumUnitIrredCases → k) : Type 1 where
  K : Type
  [field : Field K]
  [algebra : Algebra k K]
  [fn : submoduleInProof_4 k K]
  ξ : K
  υ : K
  cardBoundCount : DepTauCardDepData.DepConstantFamilyCondition x ξ υ

attribute [instance] NumberFieldMvPolynomialCondition.field NumberFieldMvPolynomialCondition.algebra NumberFieldMvPolynomialCondition.fn

variable {k : Type} [Field k] [IsAlgClosed k]

instance {σ : DepTauCardDepData} {x : σ.EqnNumUnitIrredCases → k} (C : NumberFieldMvPolynomialCondition x) (p : ℕ) [CharP k p] : CharP C.K p :=
  charP_of_injective_algebraMap (algebraMap k C.K).injective p

theorem DepTauCardDepData.Core.coreInProof_65 {σ : DepTauCardDepData} {x : σ.EqnNumUnitIrredCases → k} (h : DepTauCardDepData.Core x)
    (hk : ArithmeticCondition_17 k σ.irredInProof) : Nonempty (NumberFieldMvPolynomialCondition x) := by
  obtain ⟨K, _, _, _, ξ, υ, hc⟩ := h.isAdmissibleEqRange hk
  exact ⟨{ K := K, ξ := ξ, υ := υ, cardBoundCount := h.cardBoundCount hk hc }⟩

theorem charPCastEqZeroIff (k : Type) [Field k] {p c : ℕ} [CharP k p] (h : c < p) : ArithmeticCondition_17 k c := by
  intro i hi hic h0
  rw [CharP.cast_eq_zero_iff k p] at h0
  have := Nat.le_of_dvd hi h0
  omega

namespace CoreBranchComputableGtBranchData

variable {s : BasisBranchData} (b : CoreBranchComputableGtBranchData s k) (C : NumberFieldMvPolynomialCondition b.core)

def chartSizeCore (i : BranchCarrier s.σ.g) : C.K :=
  s.σ.chartSize_5 C.ξ C.υ (DepTauCardDepData.kerEqIdeal b.core) (DepTauCardDepData.chartSize_2 b.core) (s.basis i)

abbrev toAffinePoint_7 (c : s.σ.Γ) : C.K := s.σ.toAffinePoint_4 C.ξ C.υ (DepTauCardDepData.kerEqIdeal b.core) (DepTauCardDepData.chartSize_2 b.core) c

abbrev toAffinePoint_20 (c : s.σ.Γ) : C.K := s.σ.toAffinePoint_5 C.ξ C.υ (DepTauCardDepData.kerEqIdeal b.core) (DepTauCardDepData.chartSize_2 b.core) c

def functionFieldInProof_4 (η : s.ArithmeticCarrierCarrier) : C.K := aeval (b.toAffinePoint_7 C (s.opensInProof_2 η)) (b.toAffinePoint_8 η)

def inlInr_31 (η : s.ArithmeticCarrierCarrier) : C.K :=
  aevalAeval (b.toAffinePoint_7 C (s.opensInProof_2 η)) (b.toAffinePoint_20 C (s.opensInProof_2 η)) (b.inlDerivative η)

def jumpInProof (sc : BranchCarrierCarrier s.σ.g → k) (η : s.ArithmeticCarrierCarrier) : BranchCarrierCarrier s.σ.g → C.K :=
  (b.fieldIdentity sc η).valueImpl (b.toAffinePoint_7 C (s.opensInProof_2 η)) (b.toAffinePoint_20 C (s.opensInProof_2 η))

abbrev aevalMonomialCoeff : C.K := aeval C.ξ (DPosEtaTopIrredData.monomialCoeff b.branch)

theorem chartMonic_2 : CoeffSubfieldCondition k C.ξ :=
  C.cardBoundCount.toGenIndexLocRedData.chartMonic.aevalAevalNeZero.2.1

theorem genusBound : 2 ≤ genusImpl k C.K :=
  C.cardBoundCount.genusIdentity ▸ s.σ.two_le

theorem chartInProof_3 (c : s.σ.Γ) : TranscendentalTranscendentalMonic (b.toAffinePoint_7 C c) (b.toAffinePoint_20 C c) (b.kerEqIdeal c) :=
  (C.cardBoundCount.chartImpl c).finsuppEqAdd

theorem aevalAevalNeZero_4 (c : s.σ.Γ) : aevalAeval (b.toAffinePoint_7 C c) (b.toAffinePoint_20 C c) (derivative (b.kerEqIdeal c)) ≠ 0 :=
  (b.chartInProof_3 C c).aevalAevalIff.2 (C.cardBoundCount.chartImpl c).mvPolynomialInProof_17

theorem submoduleMembership_50 (i : BranchCarrier s.σ.g) : b.chartSizeCore C i ∈ submoduleInProof_62 k C.ξ i.1.1 := by
  have hm := C.cardBoundCount.mem (s.basis i)
  rw [s.hBasisIdentity i] at hm
  exact hm

theorem aevalAevalIdentity_15 (c : s.σ.Γ) (i : BranchCarrier s.σ.g) :
    aevalAeval (b.toAffinePoint_7 C c) (b.toAffinePoint_20 C c) (b.polynomialMvPolynomial_4 c (s.basis i)) * derivationRatFunc k C.ξ (b.toAffinePoint_7 C c) ^ i.1.1 =
      b.chartSizeCore C i *
        aevalAeval (b.toAffinePoint_7 C c) (b.toAffinePoint_20 C c) (derivative (b.kerEqIdeal c)) ^ (i.1.1 * s.σ.irredInProof) := by
  have hvImpl := C.cardBoundCount.value c (s.basis i)
  rw [s.hBasisIdentity i] at hvImpl
  have h0 := b.aevalAevalNeZero_4 C c
  simp only [chartSizeCore, hvImpl, DepTauCardDepData.etaInProof, aevalAevalDerivative]
  field_simp

theorem jumpEqAlgebraMap_2 (sc : BranchCarrierCarrier s.σ.g → k) (η : s.ArithmeticCarrierCarrier) :
    b.jumpInProof C sc η (.inr true) = algebraMap k C.K (sc (.inr true)) * b.inlInr_31 C η :=
  fieldIdentityEqAlgebraMap

variable {b} (hb : b.LeadingDenominatorCondition)
include hb

private theorem linearIndependentEqSubmodule_6 (w : ValuationSubringNeZeroUnitGermData s.σ.g) :
    (LinearIndependent k fun a => b.chartSizeCore C ⟨w, a⟩) ∧
      Submodule.span k (Set.range fun a => b.chartSizeCore C ⟨w, a⟩) = submoduleInProof_62 k C.ξ w.1 :=
  C.cardBoundCount.valuationEqOne_4 (hb.independent w) (by have := (Finset.mem_Icc.1 w.2).1; omega)
    (fun a => s.hBasisIdentity ⟨w, a⟩) (Fintype.card_fin _)

theorem LeadingDenominatorCondition.submoduleBound_28 (w : ValuationSubringNeZeroUnitGermData s.σ.g) :
    submoduleInProof_62 k C.ξ w.1 ≤ Submodule.span k (Set.range fun a => b.chartSizeCore C ⟨w, a⟩) :=
  (linearIndependentEqSubmodule_6 C hb w).2.ge

theorem LeadingDenominatorCondition.valueNeZero_316 (i : BranchCarrier s.σ.g) : b.chartSizeCore C i ≠ 0 := by
  obtain ⟨w, a⟩ := i
  exact (linearIndependentEqSubmodule_6 C hb w).1.ne_zero a

theorem LeadingDenominatorCondition.functionFieldInProof_8 (η : s.ArithmeticCarrierCarrier) : CoeffSubfieldCondition k (b.functionFieldInProof_4 C η) := by
  have hX := (C.cardBoundCount.chartImpl (s.opensInProof_2 η)).mvPolynomialInProof_17
  refine (iffMulIdentityOneIdentity hX).2 ?_
  exact hb.aevalNeZero_22 (b.chartInProof_3 C _) (b.aevalAevalNeZero_4 C _)
    (by rw [oneIdentity_3 hX]; exact one_ne_zero)

theorem LeadingDenominatorCondition.inlInrNeZero (η : s.ArithmeticCarrierCarrier) : b.inlInr_31 C η ≠ 0 :=
  hb.aevalAevalNeZero_3 (b.chartInProof_3 C _) (b.aevalAevalNeZero_4 C _)

theorem LeadingDenominatorCondition.jumpEqAlgebraMap (sc : BranchCarrierCarrier s.σ.g → k) (η : s.ArithmeticCarrierCarrier) (i : BranchCarrier s.σ.g) :
    b.jumpInProof C sc η (.inl i) * derivationRatFunc k C.ξ (b.functionFieldInProof_4 C η) ^ i.1.1 =
      algebraMap k C.K (sc (.inl i)) * b.chartSizeCore C i * b.inlInr_31 C η ^ i.1.1 :=
  hb.fieldIdentityEqAlgebraMap_2 (b.chartInProof_3 C _) (b.aevalAevalNeZero_4 C _) (derivationRatFunc k C.ξ) i
    (b.aevalAevalIdentity_15 C _ i)

theorem LeadingDenominatorCondition.functionFieldJump {sc : BranchCarrierCarrier s.σ.g → k} {η : s.ArithmeticCarrierCarrier}
    {t : NumData (BranchCarrierCarrier s.σ.g) s.branchInProof_2 k} (ht : t.MonicEqnRangeNumData (b.fieldIdentity sc η) s.σ.irredInProof (s.elimInProof_23 η)) :
    t.ValuationConditionConjCondition (b.functionFieldInProof_4 C η) (b.jumpInProof C sc η) :=
  hb.chartRootsAndTraces (b.chartInProof_3 C _) ht

theorem LeadingDenominatorCondition.coreBranch : s.β.InjectiveInjectiveMvPolynomialEta C.ξ
    (s.σ.chartSize_5 C.ξ C.υ (DepTauCardDepData.kerEqIdeal b.core) (DepTauCardDepData.chartSize_2 b.core)) (DPosEtaTopIrredData.monomialCoeff b.branch)
    b.valueImpl :=
  hb.branch.coreBranch C.cardBoundCount

theorem LeadingDenominatorCondition.functionFieldEqAlgebraMap (v : ArithmeticCarrier_5 (Fin s.β.r)) : b.functionFieldInProof_4 C (.inr v) =
    (b.aevalMonomialCoeff C - algebraMap k C.K (b.valueImpl v.1.2.1)) / algebraMap k C.K (b.valueImpl v.1.2.2 - b.valueImpl v.1.2.1) := by
  have hx : b.toAffinePoint_7 C (s.opensInProof_2 (.inr v)) = C.ξ := C.cardBoundCount.hChartSizeIdentity
  rw [functionFieldInProof_4, hx, aevalIdentity_215 hb.branch]

theorem LeadingDenominatorCondition.inlInrEqAeval (v : ArithmeticCarrier_5 (Fin s.β.r)) :
    b.inlInr_31 C (.inr v) = aeval (b.functionFieldInProof_4 C (.inr v)) (arithmeticInProof_43 (RootParFinrankBoundJacData.arithmeticInProof_24 b.valueImpl) v) := by
  rw [inlInr_31, aevalAevalEqAeval_5, matrixIdentityEqValue hb.branch, functionFieldInProof_4]

end CoreBranchComputableGtBranchData

end Arithmetic.CurveReduction
