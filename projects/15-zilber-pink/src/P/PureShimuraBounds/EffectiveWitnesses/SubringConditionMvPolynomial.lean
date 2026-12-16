import P.PureShimuraBounds.EffectiveWitnesses.IntermediateFieldCondition
import P.PureShimuraBounds.EffectiveWitnesses.SubmoduleIsHomogeneousCondition
import P.PadicFrobeniusMethod.FrobeniusEigenvalues.PostCarrier
import P.PureShimuraVarieties.ProjectiveEmbeddings.PtsTailGtCondition
import P.PureShimuraVarieties.ChebotarevInputs.KeepCondition2

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.EffectiveWitnesses
open Matrix PureShimura PureShimura.PadicFrobenius PureShimuraBounds.ValInvImpTheory NumberField
open PureShimura.SubgroupZModCondition (MatrixSubmoduleArithmeticAction)
variable (S : EvenAevalIdentityValuationData) (D : Dt) (R : ℕ)
def subringSubgroup_2 := valuationLePow fun h : SpecialClosureComplexity.PlaceGenusCondition S ∧ InvariantKernel.PlaceValuationIdentityCondition D => h.1 D h.2
def subringSubgroup := valuationLePow fun h : SpecialClosureComplexity.subalgebraInProof_28 ∧ InvariantKernel.PlaceValuationIdentityCondition D => h.1 D h.2
def subringSubgroup_3 (k : ℕ) := valuationLePow fun h : H.PtsTailGtCondition ∧ ∀ i, D.subringInProof_4 3 k fun y => (S.C D).θ 3 y i => h.1 D _ k h.2
def SubgroupPrimeCondition_4 : Prop := ∃ (g : subgroupInProof_12 D (S.C D)) (ζ : ℂ), subgroupInProof_8 R g ∧ IsAlgebraicSubringCondition R ζ ∧
  ∀ (p : ℕ) [Fact p.Prime] (v : MatrixSubmoduleArithmeticAction p), R < p → ToMonoidHomUnderTheory.affineHeightIdeal v → v.σ ζ = ζ → ∃ e : padicAlgCl D (S.C D) p, e.v = v ∧ e.tosubgroupInProof_12 = g
structure subalgebraInProof : Prop where
  abs : SubmoduleSubmoduleCondition R
  env : SubgroupPrimeCondition_4 S D R
  mvPolynomialInProof_7 : IsAlgebraicSubringCondition R ((S.C D).ζ 3)
  valuationInProof_5 : InvariantKernel.PlaceValuationIdentityCondition D → (∃ c ≤ R, subringSubgroup_2 S D c) ∧ (∃ c ≤ R, subringSubgroup D c) ∧ (∃ c ≤ R, NumberFieldFullCondition.LogDetBoundCondition S D c) ∧
    ∀ k, (∀ i, D.subringInProof_4 3 k fun y => (S.C D).θ 3 y i) → ∃ ζ, IsAlgebraicSubringCondition R ζ ∧ subringSubgroup_3 S D k ζ
def SubmoduleSubringCondition_2 : Prop := DedekindZetaIsArithFrobAtTheory_2.KeepCondition → ∀ S D R (r₀ : ℕ) [Fact r₀.Prime], Top.CastAddCondition D → subalgebraInProof S D R → 2 < r₀ → r₀ ≤ R → PostCarrier S D (ack 8 R) r₀

def SubmoduleContainsSpecialLinear_6 : Prop := ∀ (s : submoduleInProof_7) R, ContainsSpecialLinearImpl R → MatrixDerivationCondition s.s.L R → ∀ a, ∃ c ≤ A 9 R, valuationLePow (fun h : PowerSeriesExpansions.SubmoduleMvPowerSeriesCondition => h s a) c
def SubmoduleContainsSpecialLinear_7 : Prop := ∀ (s : submoduleInProof_7) R, ContainsSpecialLinearImpl R → MatrixDerivationCondition s.s.L R → ∃ c ≤ A 9 R, ∃ r ≤ A 9 R, evalGt_3 (fun h : PowerSeriesExpansions.NumberFieldValuationSubringCondition => h s) c r
def ContainsSpecialLinearSubalgebra_3 : Prop := ∀ d J R, ContainsSpecialLinearImpl R → d ≤ R → J ≤ R → ∃ c ≤ A 9 R, valuationLePow (fun h : PowerSeriesExpansions.MatrixConditionSubringCondition => h d J) c
def ContainsSpecialLinearSubalgebra_4 : Prop := ∀ n R, ContainsSpecialLinearImpl R → n ≤ R → ∃ c ≤ A 9 R, valuationLePow (fun h : PowerSeriesExpansions.FiniteDimensionalNumberField_2 => h n) c
def SubalgebraStdCondition_6 : Prop := ∀ n l (H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData n l) (σ : ChevalleyGroups.Std H) R, ContainsSpecialLinearImpl R → MatrixDerivationCondition H.L R → ∃ N ≤ A 9 R, valuationLePow (fun h : IntegralBoundCenCondition => h n l H σ) N
def SubringConditionMvPolynomial_2 : Prop := ∀ S D R (a : Top.CastAddCondition D) (b : Lie.SubmoduleColIdentityCondition D.L), subalgebraInProof S D R → ∃ c ≤ A 30 R, valuationLePow (fun h : AffineHeightSubfieldCondition S => h D a b) c

end PureShimuraBounds.EffectiveWitnesses
