import P.PureShimuraBounds.PolydiscPointCounting.ContainsSpecialLinear
import P.SpecialClosureComplexity.AdicGaloisRepresentations.LeftCommSpectrum
import P.PureShimuraBounds.ZariskiClosureBounds.MapRingHomNatCastInj
import P.SiegelThetaBounds.ThetaNullValues.SubIffHscalarCondition

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.ValInvImpTheory
open PureShimura GaloisRepresentations
open PureShimura.Top (CastAddCondition SubmoduleForAllDataCondition)
open InvariantKernel (PlaceValuationIdentityCondition)
def valuationLePow {X : Prop} {α : Type} {P : α → Prop} (_ : X → ∃ a, P a) := P
def evalGt_3 {X : Prop} {α β : Type} {P : α → β → Prop} (_ : X → ∃ a b, P a b) := P
def sizedMatrix_2 {X : Prop} {α β γ : Type} {P : α → β → γ → Prop} (_ : X → ∃ a b c, P a b c) := P
variable (S : EvenAevalIdentityValuationData) (D D' : Dt) (U₀ : CoeffConstantZeroCondition D.n) (factInProof_3 : CoeffConstantZeroCondition D'.n) (n f R : ℕ)

def subgroupSubalgebraSubmonoid := valuationLePow fun h : E.EqvSymCondition => h
def addBoundEvalGt_2 := valuationLePow fun h : SiegelModularVarieties.GaloisOrbitLemmas.IntermediateFieldIsAlgClosed => h
def addBoundEvalGt := valuationLePow fun h => SpecialClosureComplexity.MaxStepsIsLeTheory.existsNcardIsIntegral h n
def AddBoundEvalGtCondition : Prop := ∀ n (ε : FlipCondition n ℂ), valuationLePow (fun h => B.addBound_120 h ε) (2 * n ^ 2)
def evalGtSubgroupZMod := evalGt_3 fun h : SpecialClosureComplexity.NumberFieldPrimeCondition S ∧ CastAddCondition D => h.1 D h.2
def submoduleMvPolynomial_6 := valuationLePow fun h : AdelicGaloisAction.MatrixCondition_3 => h D
def IsAlgebraicSubringCondition_3 (r₀ : ℕ) [Fact r₀.Prime] := sizedMatrix_2 fun h : ToMonoidHomUnderTheory.PrimeTopCondition S ∧ CastAddCondition D ∧ 2 < r₀ => h.1 D h.2.1 r₀ h.2.2
def SubringSubalgebraCondition_8 (r₀ : ℕ) [Fact r₀.Prime] := evalGt_3 fun h : PadicFrobenius.BoxSubmoduleCondition S ∧ NumberFieldDifferentiableOnCondition ∧ CastAddCondition D ∧ Lie.SubmoduleColIdentityCondition D.L ∧ 2 < r₀ => h.1 h.2.1 D h.2.2.1 h.2.2.2.1 r₀ h.2.2.2.2
def SubMembershipArithmeticAction_7 (C : ℕ) : Prop := ∀ x ∈ D.X, ∃ γ ∈ D.subMembership 3, ∀ U N, D.SubSubmoduleCondition U (arithmeticAction γ x) → D.MatrixSubmoduleCondition U N →
  ∃ v, D.AddSubmonoidFormIsHomogeneousData U N v ∧ ∀ i j, |(v i j : ℝ)| ≤ (C * N ^ 2 : ℕ)
def TotalDegreeCondition : Prop := D.n ≤ R ∧ ∀ i j k, (D.L.c i j k).natAbs ≤ R
def SubmoduleSubmoduleCondition : Prop := ContainsSpecialLinearImpl R ∧ (∃ c ≤ R, subgroupSubalgebraSubmonoid c) ∧ ∃ c ≤ R, addBoundEvalGt_2 c
structure subalgebraInProof : Prop where
  selImpl : SubmoduleForAllDataCondition D U₀
  sz : TotalDegreeCondition D R
  minpolyIdentity : (S.C D).r 3 ≤ R ∧ IsAlgebraicSubringCondition R ((S.C D).ζ 3)
  hasDerivAtEqEta : ∃ c ≤ R, ∃ n ≤ R, evalGtSubgroupZMod S D c n
  prodEqZero : ∃ r₀ ≤ R, ∃ _ : Fact r₀.Prime, 2 < r₀ ∧ (∀ y ∈ D.X, y ∈ submoduleInProof_2 U₀ → MulFinTwoEtaFinTwoTheory.subringInProof_5 D r₀ y) ∧
    (∃ c, ∃ c' ≤ R, ∃ ζ, IsAlgebraicSubringCondition R ζ ∧ IsAlgebraicSubringCondition_3 S D r₀ c c' ζ) ∧ (PlaceValuationIdentityCondition D → ∃ c, ∃ c' ≤ R, SubringSubalgebraCondition_8 S D r₀ c c')
def FactCondition : Prop := PlaceValuationIdentityCondition D ∧ (∃ c ≤ R, submoduleMvPolynomial_6 D c) ∧ (∃ C ≤ R, SubMembershipArithmeticAction_7 D C) ∧ ∃ c ≤ R, addBoundEvalGt (1 + D.n + D.n) c

def primeInProof_24 := valuationLePow fun h : E.ModelSequenceOfBlowupsCondition_2 => h n
def primeInProof_22 (l : ℕ) [Fact l.Prime] := valuationLePow fun h : E.PrimeMatrixCondition_10 => h n l
def primeInProof_10 := valuationLePow fun h : AdicIndexBounds.IntermediateFieldIsAlgClosed => h n
def primeInProof_6 := valuationLePow fun h : E.SubalgebraNumberFieldCondition S => h D
def primeInProof_7 := valuationLePow fun h : E.SubMembershipValuationCondition S => h D
def primeSizedMatrix := valuationLePow fun h : SubmoduleFiniteDimensionalCondition => h
def sizedMatrix (κ : Type) [Fintype κ] [DecidableEq κ] (l : ℕ) [Fact l.Prime] (d s : ℕ) := valuationLePow fun h : PrimeMatrixCondition_6 => h κ l d s
def sizedMatrixEvalGt_2 := valuationLePow fun h : MatrixSubalgebraCondition S ∧ CastAddCondition D ∧ CastAddCondition D' => h.1 D D' h.2.1 h.2.2
def sizedMatrixEvalGt_3 := valuationLePow fun h : MatrixIsIntegralCondition => h D
def sizedMatrixEvalGt := sizedMatrix_2 fun h : IsAlgebraicSubmoduleCondition S ∧ SubmoduleForAllDataCondition D U₀ => h.1 D U₀ h.2
def mulIdentity_169 := valuationLePow fun h : MatrixContainsSpecialLinearCondition => h D
def evalGtLogBound := valuationLePow fun h : SubfieldSubringCondition => h D
def evalGtLogBound_2 := evalGt_3 fun h : SubsemiringDepSubmoduleCondition S ∧ SubmoduleForAllDataCondition D U₀ ∧ PlaceValuationIdentityCondition D => h.1 D U₀ h.2.1 h.2.2
def logBoundFullCondition_3 := valuationLePow fun h : ArithmeticBoundConditionCondition => h n
def logBoundFullCondition := valuationLePow fun h : subalgebraExpSym => h D
def logBoundFullCondition_2 := valuationLePow fun h : logBound_19 => h D
def fullCondition_8 := valuationLePow fun h : GaloisRepresentations.NumberFieldSubmoduleCondition S => h D
def fullCondition_6 := valuationLePow fun h : GaloisRepresentations.IntermediateFieldIsAlgClosed S => h f D
def factInProof := valuationLePow fun h : ForAllDataOverCondition S => h D' D

def IntermediateFieldAdjoinCondition_10 := valuationLePow fun h : SpecialClosureComplexity.R1Impl S ∧ SubmoduleForAllDataCondition D U₀ => h.1 D U₀ h.2
def subalgebraInProof_45 := valuationLePow fun h : SpecialClosureComplexity.MatrixSubmoduleCondition_7 S ∧ SubmoduleForAllDataCondition D U₀ ∧ PlaceValuationIdentityCondition D ∧ SubmoduleForAllDataCondition D' factInProof_3 => h.1 f D U₀ D' factInProof_3 h.2.1 h.2.2.1 h.2.2.2
def ContainsSpecialLinearFamCondition : Prop := ∀ D U₀ R, SubmoduleSubmoduleCondition R → subalgebraInProof S D U₀ R → ∃ c ≤ A 300 R, IntermediateFieldAdjoinCondition_10 S D U₀ c
def SubalgebraCanonicalHeightsCondition_3 : Prop := ∀ D D' U₀ factInProof_3 f R, SubmoduleSubmoduleCondition R → subalgebraInProof S D U₀ R → FactCondition D R → subalgebraInProof S D' factInProof_3 R → f ≤ R → ∃ c ≤ A 300 R, subalgebraInProof_45 S D D' U₀ factInProof_3 f c
def CanonicalHeightsSubgroupZMod_5 : Prop := F.CanonicalHeightsImpl → F.LieSubmoduleCondition → F.LieValuationPrimesCondition → F.SymplecticGroupSubDepCondition → SubmoduleIsHomogeneousCondition → LieDerivationCondition → AdelicGaloisAction.MatrixCondition_3 → ToMonoidHomUnderTheory.ValuationSubringComapCondition → SiegelModularVarieties.GaloisOrbitLemmas.NumberFieldPrimeCondition → AddBoundEvalGtCondition →
  ∀ S, SpecialClosureComplexity.Ext S → SpecialClosureComplexity.SubalgebraPrimeCondition_2 S → SpecialClosureComplexity.AevalIdentitySubmoduleSubmodule → ContainsSpecialLinearFamCondition S ∧ SubalgebraCanonicalHeightsCondition_3 S
end PureShimuraBounds.ValInvImpTheory
