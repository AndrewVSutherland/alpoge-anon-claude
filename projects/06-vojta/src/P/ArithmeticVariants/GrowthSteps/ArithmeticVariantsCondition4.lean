import P.ArithmeticVariants.ExplicitTowerBounds.TowerConditionTowerCondition
import P.ArithmeticVariants.GrowthSteps.MvPolynomialCardCondition
import P.ArithmeticVariants.GrowthSteps.MvPolynomialAlgebraicIndependent

noncomputable section
namespace Arithmetic.Variants.PointsImpl.HeightTransferCondition_2
open MvPolynomial NumberField AbcStatement Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.GrowthSteps Arithmetic.V.GrowthSteps.InverseInverseMulCancelRightTheory
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition (subst)
open Arithmetic.RelativeForm (EtalePointTangentFrames heightImpl)
open Fintype (card)

def NumberFieldPolynomialCondition_17 (G : ℕ → ℕ) : Prop := ∀ (F γ : Type) [Field F] [NumberField F] [Fintype γ] (s g : ℕ)
  (W f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (c : γ → F) (H : ℝ) (K : Type) [Field K] [Algebra F K]
  (T : Fin s → K) (Θ : K) (t : Fin s → F) (ϑ : F), card γ ≤ g → W.Monic → NatDegreeBoundedDegreeCondition g W → NatDegreeBoundedDegreeCondition g f →
  1 ≤ H → (∀ k, ht (c k) ≤ H) → AlgebraicIndependent F T → evalDerivation (algebraMap F K ∘ c) T Θ W = 0 →
  MvPolynomialPolynomialRootClsData.DegreeEvalDerivationCondition (algebraMap F K ∘ c) T Θ W → evalDerivation (algebraMap F K ∘ c) T Θ f ≠ 0 →
  evalDerivation c t ϑ W = 0 → MvPolynomialAevalCondition_2 (G g) (G g * H) t ∨ evalDerivation c t ϑ f ≠ 0

def ArithmeticVariantsCondition_9 : Prop := PrimeCharPCondition_27 → ∀ a G, MonotoneCondition a G → PolynomialMvPolynomialCondition_3 G → NumberFieldQuotOfSizeCondition G → NumberFieldPolynomialCondition_17 G^[3]
end Arithmetic.Variants.PointsImpl.HeightTransferCondition_2
