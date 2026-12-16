import P.PureShimuraBounds.AlgebraicPointConditions.ExplicitConstantsFormCondition
import P.PureShimuraBounds.ZariskiClosureBounds.Vright
import P.SpecialClosureComplexity.AdicGaloisRepresentations.DetBound
import P.SiegelThetaBounds.ThetaMapImages.SubmoduleConditionTorsionPoints
import P.SiegelModularVarieties.ArithmeticSubgroupGrowth.StabEqv
import P.SiegelThetaBounds.ThetaNullValues.ContainsSpecialLinearCharZero
import P.SiegelThetaBounds.ThetaNullValues.BinaryPolynomialIsAlgClosedCondition
import P.SiegelModularVarieties.ArithmeticSubgroupGrowth.SubringAffineHeightCondition
import P.SiegelModularVarieties.AnalyticDiscs.ContainsSpecialLinearMvPolynomial2
import P.SiegelModularVarieties.AnalyticDiscs.ContainsSpecialLinearMvPolynomial

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.H
open PureShimura PureShimura.H PureShimura.MonodromyBounds ValInvImpTheory
variable (S : EvenAevalIdentityValuationData) (D : Dt) (R : ℕ)
def Le (j : ℕ) (P : ℕ → Prop) : Prop := ∃ c ≤ A j R, P c

def factorialBoundContainsSpecial := valuationLePow fun h : supportMonomialSubalgebraCondition => h D
structure SizedSubringUnivDescPochhammerClass : Prop where
  factorialBound : ContainsSpecialLinearImpl R
  sz : ValInvImpTheory.TotalDegreeCondition D R
  y0Impl : ‖D.y₀‖ ≤ R
  co : ∀ y ∈ D.X, ‖D.co D.y₀ y‖ ≤ R
  us : ∃ c ≤ R, factorialBoundContainsSpecial D c
def subgroupSubalgebra_4 := valuationLePow fun h : AevalIdentityArithmeticAction => h D
def subgroupSubalgebra_3 := valuationLePow fun h : SubmonoidCondition => h D
def submoduleBinaryPolynomial_3 (n : ℕ) := valuationLePow fun h : IsHomogeneousAevalCondition => h n
def subgroupSubalgebraSubmonoid_2 := valuationLePow fun h : SubmoduleCoreCondition_2 => h D
def subgroupSubalgebraSubmonoid_3 := valuationLePow fun h : SubfieldAddSubmonoidCondition => h D
def subgroupSubalgebraSubmonoid := valuationLePow fun h : MonodromyBounds.EqvSymCondition => h D
def submonoidSubgroupSubalgebra (c₀ : ℕ) := valuationLePow fun h : ExpLieCondition => h D c₀
def submonoidSubgroupSubalgebra_2 (c₀ : ℕ) (d : Type) [Fintype d] := valuationLePow fun h : IdealMvPolynomialCondition_8 => h D c₀ d
def submonoidInProof : Prop := ∀ D R c₀, SizedSubringUnivDescPochhammerClass D R → c₀ ≤ R → Le R 120 (subgroupSubalgebra_4 D) ∧ Le R 120 (subgroupSubalgebra_3 D) ∧ Le R 120 (submoduleBinaryPolynomial_3 D.n) ∧ Le R 120 (subgroupSubalgebraSubmonoid_2 D) ∧
  Le R 120 (subgroupSubalgebraSubmonoid_3 D) ∧ Le R 120 (subgroupSubalgebraSubmonoid D) ∧ Le R 120 (submonoidSubgroupSubalgebra D c₀)
def CanonicalHeightsSubmonoidCondition : Prop := N.EqvSymCondition → N.SubfieldCountableCondition → F.CanonicalHeightsImpl → F.LieSubmoduleCondition → F.LieSubmoduleSubmoduleCondition → F.LieValuationPrimesCondition → SiegelModularVarieties.GaloisOrbitLemmas.DifferentiableOnBallCondition_2 → SiegelModularVarieties.GaloisOrbitLemmas.ContainsSpecialLinearCardCondition_12 → submonoidInProof
def IdealMvPolynomialCondition_13 : Prop := ∀ D R c₀ (d : Type) [Fintype d], SizedSubringUnivDescPochhammerClass D R → c₀ ≤ R → Le R 200 (submonoidSubgroupSubalgebra_2 D c₀ d)
def UniqCondition : Prop := MonodromyFramework.MatrixIntermediateFieldCondition_3 → SiegelModularVarieties.GaloisOrbitLemmas.ContainsSpecialLinearMvPolynomial → SiegelModularVarieties.GaloisOrbitLemmas.ContainsSpecialLinearNcardCondition_2 → SiegelModularVarieties.GaloisOrbitLemmas.BallAlgebraicIndependentCondition → MvPolynomialSubgroupCondition_3 → submonoidInProof → IdealMvPolynomialCondition_13

section
variable {D} (C : D.BaseBaseIsAlgebraicYData) (ζ : ℂ)
def submoduleMvPolynomial_12 := valuationLePow fun h : ExpSpanBoundCondition => h D C
def submoduleMvPolynomial_6 (m : ℕ) := valuationLePow fun h : CanonicalHeightsCondition_2 C ζ m => h
def SubmoduleMvPolynomialCondition_9 : Prop := ∀ c₀, ∃ 𝓔, (∀ f ∈ 𝓔, SiegelModularVarieties.IntegralClosureBounds.submoduleInProof_10 f R (2 ^ R)) ∧ valuationLePow (fun h : SubringMvPolynomialCondition_3 ∧ IsIntegralSubgroupCondition C ζ => h.1 D C ζ h.2 c₀) 𝓔
structure ElimZeroCondition : Prop where
  totalDegreeEqElim : SizedSubringUnivDescPochhammerClass D R
  mvPolynomialInProof_7 : IsIntegralSubgroupCondition C ζ
  zeroLocusGt : IdealMvPolynomialCondition_6.ElimZeroCondition C ζ R
  matrixIdentity_5 : ∃ b ≤ R, submoduleMvPolynomial_12 C (b : ℕ)
  evalMemMul : ∃ c ≤ R, PureShimuraBounds.SubalgebraSubIffCondition C c
  eqn : SubmoduleMvPolynomialCondition_9 R C ζ
def canonicalHeights_34 (m n : ℕ) := valuationLePow fun h : CanonicalHeightsImpl ∧ IsIntegralSubgroupCondition C ζ ∧ H.SubalgebraSubIffCondition C => h.1 D C ζ h.2.1 m n h.2.2
def eqnInProof_3 (m₀ m c₁ : ℕ) := valuationLePow fun h : SubringNumberFieldCondition ∧ IsIntegralSubgroupCondition C ζ ∧ H.SubalgebraSubIffCondition C ∧ CanonicalHeightsCondition_2 C ζ m₀ => h.1 D C ζ h.2.1 m₀ m c₁ h.2.2.1 h.2.2.2
def CanonicalHeightsCondition_2 : Prop := ∃ ζ, IsAlgebraicSubringCondition R ζ ∧ IsIntegralSubgroupCondition C ζ ∧ ∃ m ≤ R, ∃ c ≤ R, submoduleMvPolynomial_6 C ζ m c
end
def canonicalHeightsUniformBounds := valuationLePow fun h : NumberFieldSubalgebraCondition S => h D
def ValuationConditionCondition_3 := valuationLePow fun h : SubringNumberFieldCondition_3 S => h D
def SubringContainsSpecialLinear_5 : Prop := ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData) ζ R m n, ElimZeroCondition R C ζ → m ≤ R → n ≤ R → Le R 260 (canonicalHeights_34 C ζ m n)
def CanonicalHeightsCondition : Prop := MonodromyFramework.BasisDifferentiableCondition → MonodromyFramework.UniformBoundsImpl → SiegelModularVarieties.SequenceOfBlowupsCondition.addSubgroupToAffine → MonodromyFramework.SubmoduleCharZeroCondition_2 → MonodromyFramework.MatrixIntermediateFieldCondition → MonodromyFramework.MatrixIntermediateFieldCondition_3 → SiegelModularVarieties.IntegralClosureBounds.colIdentityMemValuationSubring → SiegelModularVarieties.IntegralClosureBounds.H3Impl → SiegelModularVarieties.IntegralClosureBounds.PtsMatrixCondition → ThetaFunctions.NumberFieldLamCondition → SiegelModularVarieties.GaloisOrbitLemmas.ContainsSpecialLinearCharZero_2 →
  SiegelModularVarieties.GaloisOrbitLemmas.ContainsSpecialLinearCharZero_5 → SiegelModularVarieties.GaloisOrbitLemmas.CharZeroIsAlgClosedCondition_5 → SubgroupModelCondition → SubringCharZeroCondition_3 → SubringCharZeroCondition_6 → SubringCharZeroCondition_2 → SubringCharZeroCondition_7 → SiegelModularVarieties.GaloisOrbitLemmas.CharZeroIsAlgClosedCondition_8 → SiegelModularVarieties.GaloisOrbitLemmas.AlgebraicIndependentValuation → SiegelModularVarieties.GaloisOrbitLemmas.AlgebraicIndependentValuation_2 → SiegelModularVarieties.GaloisOrbitLemmas.LamSubgroupCondition → SiegelModularVarieties.GaloisOrbitLemmas.DisjointNcardCondition → IdealMvPolynomialCondition_13 → SubringContainsSpecialLinear_5
def SubringContainsSpecialLinear_9 : Prop := ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData) ζ R m₀ m c₁, ElimZeroCondition R C ζ → m₀ ≤ R → m ≤ R → c₁ ≤ R → (∃ c ≤ R, submoduleMvPolynomial_6 C ζ m₀ c) →
  Le R 320 (eqnInProof_3 C ζ m₀ m c₁)
def CanonicalHeightsPowerSeriesCondition : Prop := SiegelModularVarieties.IntegralClosureBounds.ContainsSpecialLinearCharZero_4 → SiegelModularVarieties.IntegralClosureBounds.ContainsSpecialLinearCharZero_3 → SiegelModularVarieties.IntegralClosureBounds.CharZeroIsAlgClosedCondition_4 → SiegelModularVarieties.GaloisOrbitLemmas.ContainsSpecialLinearCharZero_2 → SiegelModularVarieties.GaloisOrbitLemmas.SubalgebraIsTranscendenceBasis → SiegelModularVarieties.GaloisOrbitLemmas.FiniteDimensionalFinrankCondition_2 → SiegelModularVarieties.GaloisOrbitLemmas.NumberFieldIsAlgebraicCondition → CharZeroIsAlgClosedCondition_17 → SubringSpanBoundCondition → SiegelModularVarieties.F.SubfieldCountableCondition →
  SubringContainsSpecialLinear_5 → SubringContainsSpecialLinear_9
def SubringSubCondition_5 : Prop := ∀ (S : EvenAevalIdentityValuationData) D ζ R m₀, ElimZeroCondition R (S.C D) ζ → ExpSymCharZeroCondition (S.C D) → m₀ ≤ R → (∃ c ≤ R, submoduleMvPolynomial_6 (S.C D) ζ m₀ c) → Le R 360 (ValuationConditionCondition_3 S D)
def PowerSeriesSubIffCondition : Prop := F.LieSubmoduleCondition → SiegelModularVarieties.GaloisOrbitLemmas.NumberFieldPrimeCondition → SubringContainsSpecialLinear_9 → IdealMvPolynomialCondition_6.arithmeticActionSubring true → IdealMvPolynomialCondition_6.arithmeticActionSubring false → SubringSubCondition_5
def AdjoinRangeCondition_3 : Prop := ∀ (S : EvenAevalIdentityValuationData) D R, ContainsSpecialLinearImpl R → (∃ c ≤ R, canonicalHeightsUniformBounds S D c) → (∃ c ≤ R, ValuationConditionCondition_3 S D c) → SubalgebraSubIffCondition_2 (S.C D) (A 9 R)
def ContainsSpecialLinearCondition_13 : Prop := ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData) R, ContainsSpecialLinearImpl R → C.r 3 + 2 ≤ R → IdealMvPolynomialCondition_6.MvPolynomialMatrixCondition_7 C R → CanonicalHeightsCondition_2 R C →
  ∃ ζ, IsAlgebraicSubringCondition (A 20 R) ζ ∧ IsIntegralSubgroupCondition C ζ ∧ SubmoduleMvPolynomialCondition_9 (A 20 R) C ζ ∧ ∃ m ≤ R, ∃ c ≤ R, submoduleMvPolynomial_6 C ζ m c

structure subalgebraInProof : Prop where
  totalDegreeEqElim : SizedSubringUnivDescPochhammerClass D R
  r : (S.C D).r 3 + 2 ≤ R
  cl : IdealMvPolynomialCondition_6.MvPolynomialMatrixCondition_7 (S.C D) R
  matrixIdentity_5 : ∃ b ≤ R, submoduleMvPolynomial_12 (S.C D) (b : ℕ)
  evalMemMul : ∃ c ≤ R, PureShimuraBounds.SubalgebraSubIffCondition (S.C D) c
  sz : ∃ c ≤ R, canonicalHeightsUniformBounds S D c
  smImpl : CanonicalHeightsCondition_2 R (S.C D)
def SubringValuationConditionCondition : Prop := ∀ S D R, subalgebraInProof S D R → SubalgebraSubIffCondition_2 (S.C D) (A 400 R)
def SubIffHscalarCondition : Prop := (∀ (S : EvenAevalIdentityValuationData) D, ExpSymCharZeroCondition (S.C D)) → ContainsSpecialLinearCondition_13 → SubringSubCondition_5 → AdjoinRangeCondition_3 → SubringValuationConditionCondition
end PureShimuraBounds.H
