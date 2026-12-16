import P.PureShimuraBounds.ZariskiClosureBounds.IntermediateFieldCountableCondition
import P.SpecialClosureComplexity.HilbertFunctionBounds.CanonicalHeightsSubgroupZMod
import P.PureShimuraVarieties.SymplecticEmbeddings.CoreConditionSubmoduleCondition
import P.SpecialClosureComplexity.AdicGaloisRepresentations.SubgroupZModSubalgebraCondition
import P.SiegelModularVarieties.SiegelComplexStructures.SliceLie
import P.SiegelModularVarieties.SiegelComplexStructures.ContainsSpecialLinearCardCondition
import P.MumfordTateHeights.SymplecticBlockEmbeddings.LieToR
import P.MumfordTateHeights.ThetaFunctions.DualAddSubgroup
import P.MumfordTateHeights.SymplecticBlockEmbeddings.Hscalar
import P.SiegelSubdomainBounds.SiegelReductionTheory.ToRIsCompact

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory
open PureShimura ValInvImpTheory
open PureShimura.Top (SubmoduleForAllDataCondition)
open SiegelModularVarieties (idealMvPowerSeries_2)
variable (S : EvenAevalIdentityValuationData) (D : Dt) (U₀ : CoeffConstantZeroCondition D.n) (g R : ℕ)

def subalgebraInProof_47 := valuationLePow fun h : E.subalgebraInProof_25 S => h D
def SubalgebraCardCondition : Prop := (∃ c ≤ R, subalgebraInProof_47 S D c) ∧ (∃ c ≤ R, primeInProof_6 S D c) ∧ (∃ c ≤ R, primeInProof_7 S D c) ∧ (∃ c ≤ R, primeSizedMatrix c) ∧
  ∃ c ≤ R, sizedMatrix (Fin D.n) 3 (2 * D.n ^ 2) 1 c
def cardSubMembership (κ : Type) [Fintype κ] [DecidableEq κ] (c : ℝ) := valuationLePow fun h : SiegelModularVarieties.NumberFieldFinrankCondition_7 ∧ 0 < c => h.1 κ c h.2
structure subringMvPolynomial : Prop where
  io : Fintype.card (idealMvPowerSeries_2 g) ≤ R
  subMembership : ∃ M ≤ R, 0 < M ∧ 12 ∣ M ∧ (∃ c 𝒯, SiegelModularVarieties.Base g M c 𝒯) ∧ SiegelModularVarieties.FromBlocksMetricCondition g M ∧
    ∃ a ≤ R, ∃ b ≤ R, evalGt_3 (fun h : SiegelModularVarieties.LieMinpolyIdentityCondition_2 ⊥ M (SiegelModularVarieties.pNeEval g) => h) a b
  colLeSpan : ∃ e ≤ R, valuationLePow (fun h : SiegelModularVarieties.ContainsSpecialLinearCardCondition => h g) e
  red : ∃ c₀ c₁ c₂ C : ℝ, valuationLePow (fun h : SiegelModularVarieties.SubmoduleIsHomogeneousCondition => h g) c₀ ∧ valuationLePow (fun h : SiegelModularVarieties.mvPolynomialInProof_18 ∧ 0 < c₀ => h.1 g c₀ h.2) c₁ ∧
    valuationLePow (fun h : SiegelModularVarieties.matrixInProof_59 ∧ 0 < c₁ => h.1 (idealMvPowerSeries_2 g) c₁ h.2) c₂ ∧ cardSubMembership (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) (min c₁ c₂ ^ 2) C ∧ C ≤ R
def AnalyticAtFderivCondition : Prop := ∀ g R, ContainsSpecialLinearImpl R → g ≤ R → subringMvPolynomial g (A 9 R)

def topSubmoduleCondition := valuationLePow fun h : Top.SubmoduleCondition_17 S ∧ SubmoduleForAllDataCondition D U₀ => h.1 D U₀ h.2
def SubmoduleCondition_17 (F : ℕ → ℕ) : Prop := ∀ D U₀ R, ContainsSpecialLinearImpl R → subalgebraInProof S D U₀ R → SubalgebraCardCondition S D R → ∃ c ≤ F R, topSubmoduleCondition S D U₀ c
structure AddSubgroupDiffDifferentiableData : Prop where
  elimMono : SiegelModularVarieties.F.SubfieldCountableCondition_2 ∧ SiegelModularVarieties.coefficientNormImpl ∧ SiegelModularVarieties.TendstoFilterCondition ∧ SiegelModularVarieties.ModelSequenceOfBlowupsCondition ∧ SiegelModularVarieties.LieSubmoduleCondition ∧ SiegelModularVarieties.LieSubmoduleSubmoduleCondition ∧ SiegelModularVarieties.LieValuationPrimesCondition ∧ SiegelModularVarieties.LieSubmoduleSubmoduleCondition_3 ∧ SiegelModularVarieties.SymplecticGroupSubDepCondition ∧ SiegelModularVarieties.NumberFieldIndepConditionCondition ∧ SiegelModularVarieties.SubringBaseCondition ∧ SiegelModularVarieties.FromBlocksUCondition ∧ SiegelModularVarieties.CoreConditionToRCondition ∧
    SiegelModularVarieties.MumfordTateBounds.StdIntermediateFieldCondition ∧ ThetaFunctions.MatrixIntermediateFieldCondition ∧ ThetaFunctions.hcoordEach
  xs : F.LieSubmoduleCondition ∧ F.LieValuationPrimesCondition ∧ CoreConditionCondition ∧ CoreConditionSpanInsertCondition ∧ AdelicGaloisAction.ValuationPrimesExpSymCondition ∧ AdelicGaloisAction.ArithmeticActionSpanBoundCondition ∧ SymplecticEmbeddings.CoreConditionSubmoduleCondition ∧ BinaryPolynomialImpl.CanonicalHeightsLieCondition S ∧ BinaryPolynomialImpl.SubfieldSubringCondition S
  e : GaloisRepresentations.PrimeMatrixCondition_6 ∧ SpecialClosureComplexity.MvPolynomialCharZeroCondition ∧ GaloisRepresentations.NumberFieldMvPolynomialCondition_2 ∧ (E.EqvSymCondition → GaloisRepresentations.SubmoduleFiniteDimensionalCondition) ∧ GaloisRepresentations.NumberFieldMatrixCondition ∧ GaloisRepresentations.MatrixPrimeCondition ∧ SpecialClosureComplexity.EncArrCondition ∧ GaloisRepresentations.CenLieCondition ∧ GaloisRepresentations.MatrixIsIntegralCondition ∧ GaloisRepresentations.SubalgebraPrimeCondition_3 ∧ SpecialClosureComplexity.Ext S
def SubmoduleCompletionSubmodule : Prop := K.ContainsSpecialLinearNcardCondition → AddBoundEvalGtCondition → AnalyticAtFderivCondition → ∀ S, AddSubgroupDiffDifferentiableData S → ∀ F, submoduleCompletion F → SubgroupEquivSubCondition.FrameConditionCondition F → SubmoduleCondition_17 S (casesZero F)
end PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory
