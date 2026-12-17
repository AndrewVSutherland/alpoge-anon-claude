module
public import P.ArithmeticVariants.GrowthSteps.Regular
public import P.ArithmeticVariants.GrowthSteps.MvPolynomial2

@[expose] public section

noncomputable section
namespace Arithmetic.V.GrowthSteps
open MvPolynomial NumberField AbcStatement Arithmetic.V.EffectiveForm
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition (subst CharZeroPointCondition)
open Fintype (card)

namespace InverseInverseMulCancelRightTheory

def matrixCard {σ : Type} {r : ℕ} (𝓛 : IsAlgClosedCharZeroCondition_2 σ r) : σ ⊕ Fin r → MvPolynomial (𝓛.γ ⊕ σ ⊕ Fin r) ℤ :=
  Sum.elim (fun i => rename (Sum.map id Sum.inl) (𝓛.R i)) 𝓛.ρ

def vEqAlgebraicIndependent {σ : Type} {r : ℕ} (𝓛 : IsAlgClosedCharZeroCondition_2 σ r) : Fin 𝓛.s ↪ σ ⊕ Fin r :=
  𝓛.e.trans ⟨Sum.inl, Sum.inl_injective⟩

def NumberFieldRelativeInequalityAt_3 : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r : ℕ) (𝓛 : IsAlgClosedCharZeroCondition_2 σ r) (x : σ ⊕ Fin r → ℚ) V A,
  𝓛.EtalePointTangentFrames x V A → AevalPderivCondition (Finset.univ.map (vEqAlgebraicIndependent 𝓛)) (fun i => subst 𝓛.c (matrixCard 𝓛 i)) x

def NumberFieldRelativeInequalityAt_5 : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r : ℕ) (𝓛 : IsAlgClosedCharZeroCondition_2 σ r) (x : σ ⊕ Fin r → ℚ) V A
  (γ : Type) [Fintype γ] (𝒮 : FieldCharZeroCharZeroData γ 𝓛.s (σ ⊕ Fin r)) (c : γ → ℚ) (j : 𝓛.γ → γ) (ϑ : ℚ), c ∘ j = 𝓛.c →
  𝓛.EtalePointTangentFrames x V A → 𝒮.RegularImpl c (fun i => x (.inl (𝓛.e i))) ϑ → 𝒮.coordImpl c (fun i => x (.inl (𝓛.e i))) ϑ = x →
  (∀ (S : Type) [CommRing S] [Algebra ℚ S] (t : Fin 𝓛.s → S) (θ : S), evalDerivation (algebraMap ℚ S ∘ c) t θ 𝒮.W = 0 →
    IsUnit (evalDerivation (algebraMap ℚ S ∘ c) t θ 𝒮.B) →
    let y := fun l => evalDerivation (algebraMap ℚ S ∘ c) t θ (𝒮.A l) * Ring.inverse (evalDerivation (algebraMap ℚ S ∘ c) t θ 𝒮.B)
    (∀ i, derivationInProof_2 (algebraMap ℚ S ∘ c) y (rename (Sum.map j id) (matrixCard 𝓛 i)) = 0 ∨ i ∈ Set.range (vEqAlgebraicIndependent 𝓛)) ∧
      ∀ i, y (vEqAlgebraicIndependent 𝓛 i) = t i) →
  ∀ i l, 𝒮.valuationIdentity_9 c (fun i => x (.inl (𝓛.e i))) ϑ (Sum.elim 0 (Pi.single i 1)) l = A i l / x l

def MvPolynomialCardCondition_29 : Prop := ∀ (a : ℕ) (G G' : ℕ → ℕ), MatrixTranslateIsSymmPhaseCases a G G' → NumberFieldQuotOfSizeCondition G → PolynomialMvPolynomialCondition_3 G →
  ∀ (γ σ K : Type) [Fintype γ] [Fintype σ] [DecidableEq σ] [Field K] [Algebra ℚ K] (s r g : ℕ)
    (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → ℚ) (T : Fin s → K) (sumSubtypeAddSumSubtype : K)
    (t : Fin s → ℚ) (ϑ : ℚ) (H : ℝ), card σ + r ≤ a → 𝒮.CardNatAbsCondition ρ (G g) → 1 ≤ H → (∀ k, ht (c k) ≤ G g * H) →
    AlgebraicIndependent ℚ T → evalDerivation (algebraMap ℚ K ∘ c) T sumSubtypeAddSumSubtype 𝒮.W = 0 →
    Arithmetic.V.MvPolynomialPolynomialRootClsData.DegreeEvalDerivationCondition (algebraMap ℚ K ∘ c) T sumSubtypeAddSumSubtype 𝒮.W → 𝒮.RegularImpl c t ϑ →
    ∀ (E : Type) [Field E] [CharZero E] (z : Fin (card σ) → γ → ℤ) (t₀ : Fin s → E) (germInProof_16 : E) (h : ℝ),
      (∀ b k, ht (z b k : ℚ) ≤ h) → 𝒮.RegularImpl (algebraMap ℚ E ∘ c) t₀ germInProof_16 →
      𝒮.ValuationIdentityElimCondition (algebraMap ℚ E ∘ c) t₀ germInProof_16 (fun b k => (z b k : E)) →
        MvPolynomialAevalCondition_2 (G' g) (G' g * (H + |h|)) t ∨ 𝒮.ValuationIdentityElimCondition c t ϑ fun b k => (z b k : ℚ)

end InverseInverseMulCancelRightTheory
end Arithmetic.V.GrowthSteps
