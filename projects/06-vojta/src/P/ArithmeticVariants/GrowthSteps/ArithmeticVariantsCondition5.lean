import P.ArithmeticVariants.ExplicitTowerBounds.TowerConditionTowerCondition
import P.ArithmeticVariants.GrowthSteps.MvPolynomialCardCondition
import P.ArithmeticVariants.GrowthSteps.ArithmeticVariantsCondition4

noncomputable section
namespace Arithmetic.Variants.PointsImpl.HeightTransferCondition_2
open MvPolynomial NumberField AbcStatement Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.GrowthSteps Arithmetic.V.GrowthSteps.InverseInverseMulCancelRightTheory
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition (subst)
open Arithmetic.RelativeForm (EtalePointTangentFrames heightImpl)
open Fintype (card)

def NumberFieldRelativeInequalityAt_3 : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ] [DecidableEq σ] (r : ℕ)
  (𝓛 : IsAlgClosedCharZeroCondition_2 σ r) (c₀ : 𝓛.γ → F) (x : σ ⊕ Fin r → F) V A, EtalePointTangentFrames 𝓛 c₀ x V A →
    AevalPderivCondition (Finset.univ.map (vEqAlgebraicIndependent 𝓛)) (fun i => subst c₀ (matrixCard 𝓛 i)) x

def NumberFieldRelativeInequalityAt_5 : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ] [DecidableEq σ] (r : ℕ)
  (𝓛 : IsAlgClosedCharZeroCondition_2 σ r) (c₀ : 𝓛.γ → F) (x : σ ⊕ Fin r → F) V A (γ : Type) [Fintype γ] (𝒮 : FieldCharZeroCharZeroData γ 𝓛.s (σ ⊕ Fin r))
  (c : γ → F) (j : 𝓛.γ → γ) (ϑ : F), c ∘ j = c₀ → EtalePointTangentFrames 𝓛 c₀ x V A →
  𝒮.RegularImpl c (fun i => x (.inl (𝓛.e i))) ϑ → 𝒮.coordImpl c (fun i => x (.inl (𝓛.e i))) ϑ = x →
  (∀ (S : Type) [CommRing S] [Algebra F S] (t : Fin 𝓛.s → S) (θ : S), evalDerivation (algebraMap F S ∘ c) t θ 𝒮.W = 0 →
    IsUnit (evalDerivation (algebraMap F S ∘ c) t θ 𝒮.B) →
    let y := fun l => evalDerivation (algebraMap F S ∘ c) t θ (𝒮.A l) * Ring.inverse (evalDerivation (algebraMap F S ∘ c) t θ 𝒮.B)
    (∀ i, derivationInProof_2 (algebraMap F S ∘ c) y (rename (Sum.map j id) (matrixCard 𝓛 i)) = 0 ∨ i ∈ Set.range (vEqAlgebraicIndependent 𝓛)) ∧
      ∀ i, y (vEqAlgebraicIndependent 𝓛 i) = t i) →
  ∀ i l, 𝒮.valuationIdentity_9 c (fun i => x (.inl (𝓛.e i))) ϑ (Sum.elim 0 (Pi.single i 1)) l = A i l / x l

def ArithmeticVariantsCondition_67 : Prop := NumberFieldRelativeInequalityAt_3 → NumberFieldRelativeInequalityAt_5
end Arithmetic.Variants.PointsImpl.HeightTransferCondition_2
