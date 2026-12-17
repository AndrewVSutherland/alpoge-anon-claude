import P.ArithmeticVariants.GrowthSteps.ArithmeticVariantsCondition3
import P.ArithmeticVariants.GrowthSteps.ArithmeticVariantsCondition5

namespace Arithmetic.PointsImpl
open Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.GrowthSteps

def ArithmeticVariantsCondition_100 : Prop := EffectiveLogDerivatives.TopologicalSpaceENNRealCondition.CharZeroPointCondition → ∀ a G G', MatrixTranslateIsSymmPhaseCases a G G' → NumberFieldQuotOfSizeCondition G →
  CharZeroMvPolynomialCondition_4 a G → IsHomogeneousGenCondition_2 a G → PolynomialMvPolynomialCondition_3 G → NumberFieldMvPolynomialCondition_21 a G → MvPolynomialCardCondition_41 a G'

end Arithmetic.PointsImpl

noncomputable section
namespace Arithmetic.Variants.PointsImpl.HeightTransferCondition_2
open MvPolynomial NumberField AbcStatement Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.GrowthSteps Arithmetic.V.GrowthSteps.InverseInverseMulCancelRightTheory
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition (subst)
open Arithmetic.RelativeForm (EtalePointTangentFrames heightImpl)
open Fintype (card)

def NumberFieldPolynomialCondition_3 (a : ℕ) (G : ℕ → ℕ) : Prop := ∀ (F K γ : Type) [Field F] [NumberField F] [Fintype γ] [Field K]
  [Algebra F K] (s g : ℕ) (c : γ → F) (T : Fin s → K) (Θ : K) (W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (H : ℝ),
  s ≤ a → card γ ≤ g → W.Monic → NatDegreeBoundedDegreeCondition g W → 1 ≤ H → (∀ k, ht (c k) ≤ H) → AlgebraicIndependent F T →
  evalDerivation (algebraMap F K ∘ c) T Θ W = 0 → MvPolynomialPolynomialRootClsData.DegreeEvalDerivationCondition (algebraMap F K ∘ c) T Θ W →
    ∃ (δ : Type) (_ : Fintype δ) (d : δ → F) (W₁ : Polynomial (MvPolynomial ((γ ⊕ δ) ⊕ Fin s) ℤ)),
      W₁.Monic ∧ card δ ≤ G g ∧ NatDegreeBoundedDegreeCondition (G g) W₁ ∧ (∀ k, ht (d k) ≤ G^[3] g * H) ∧
      evalDerivation (algebraMap F K ∘ Sum.elim c d) T Θ W₁ = 0 ∧
      MvPolynomialPolynomialRootClsData.DegreeEvalDerivationCondition (algebraMap F K ∘ Sum.elim c d) T Θ W₁ ∧ AlgebraMapElimCondition (Sum.elim c d) T Θ W₁

def MonotoneConditionCondition_17 : Prop := ∀ a G, MonotoneCondition a G → NumberFieldQuotOfSizeCondition G → NumberFieldMvPolynomialCondition_21 a G → NumberFieldPolynomialCondition_3 a G

def ArithmeticPointsCondition_2 : Prop := PrimeCharPCondition_27 → SubringAlgebraMapCondition_2 → (∀ G, NumberFieldQuotOfSizeCondition G → NumberFieldMvPolynomialCondition_107 G) →
  MvPolynomialAlgebraicIndependent_3 → NumberFieldRelativeInequalityAt_3 → NumberFieldRelativeInequalityAt_5 → MonotoneConditionCondition_17 → ArithmeticVariantsCondition_9 → ArithmeticVariantsCondition_44 →
  Arithmetic.PointsImpl.ArithmeticVariantsCondition_100

end Arithmetic.Variants.PointsImpl.HeightTransferCondition_2
