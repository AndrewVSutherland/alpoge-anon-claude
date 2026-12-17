import P.ArithmeticVariants.GrowthSteps.ArithmeticVariantsCondition4

noncomputable section
namespace Arithmetic.Variants.PointsImpl.HeightTransferCondition_2
open MvPolynomial NumberField AbcStatement Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.GrowthSteps Arithmetic.V.GrowthSteps.InverseInverseMulCancelRightTheory
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition (subst)
open Arithmetic.RelativeForm (EtalePointTangentFrames heightImpl)
open Fintype (card)

def AlgebraMapElimCondition {F K γ : Type} [Field F] [Field K] [Algebra F K] {s : ℕ} (c : γ → F) (T : Fin s → K) (Θ : K)
    (W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : Prop :=
  ∀ (δ : Type) (d : δ → F), MvPolynomialPolynomialRootClsData.DegreeEvalDerivationCondition (algebraMap F K ∘ Sum.elim c d) T Θ
    (W.map (rename (Sum.map Sum.inl id)).toRingHom)

def NumberFieldMvPolynomialCondition_146 (a : ℕ) (G : ℕ → ℕ) : Prop := ∀ (F γ σ : Type) [Field F] [NumberField F] [Fintype γ]
  [Fintype σ] [DecidableEq σ] (s r g : ℕ) (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ)
  (c : γ → F) (t : Fin s → F) (ϑ : F) (H : ℝ) (K : Type) [Field K] [Algebra F K] (T : Fin s → K) (Θ : K),
  card σ + r ≤ a → 𝒮.CardNatAbsCondition ρ g → 1 ≤ H → (∀ k, ht (c k) ≤ H) → 𝒮.RegularImpl c t ϑ → AlgebraicIndependent F T →
  evalDerivation (algebraMap F K ∘ c) T Θ 𝒮.W = 0 → AlgebraMapElimCondition c T Θ 𝒮.W →
  ∀ (E : Type) [Field E] [Algebra F E] (z : Fin (card σ) → γ → F) (t₀ : Fin s → E) (germInProof_16 : E) (h : ℝ),
    (∀ b k, ht (z b k) ≤ h) → 𝒮.RegularImpl (algebraMap F E ∘ c) t₀ germInProof_16 →
    𝒮.ValuationIdentityElimCondition (algebraMap F E ∘ c) t₀ germInProof_16 (fun b k => algebraMap F E (z b k)) →
      MvPolynomialAevalCondition_2 (G g) (G g * (H + |h|)) t ∨ 𝒮.ValuationIdentityElimCondition c t ϑ z

def ArithmeticVariantsCondition_44 : Prop := PrimeCharPCondition_27 → ∀ a G, MonotoneCondition a G → NumberFieldPolynomialCondition_17 G^[3] →
  NumberFieldMvPolynomialCondition_146 a G^[4]
end Arithmetic.Variants.PointsImpl.HeightTransferCondition_2
