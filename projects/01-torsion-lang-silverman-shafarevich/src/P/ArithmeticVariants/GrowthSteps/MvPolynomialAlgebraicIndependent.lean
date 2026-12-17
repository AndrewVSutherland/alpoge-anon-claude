import P.ArithmeticVariants.ExplicitTowerBounds.TowerConditionTowerCondition
import P.ArithmeticVariants.GrowthSteps.MvPolynomialCardCondition

noncomputable section
namespace Arithmetic.Variants.PointsImpl.HeightTransferCondition_2
open MvPolynomial NumberField AbcStatement Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.GrowthSteps Arithmetic.V.GrowthSteps.InverseInverseMulCancelRightTheory
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition (subst)
open Arithmetic.RelativeForm (EtalePointTangentFrames heightImpl)
open Fintype (card)

def PrimeCharPCondition_27 : Prop := ∀ (F γ ι K S : Type) [Field F] [Field K] [Algebra F K] [CommRing S] [Algebra F S]
  (c : γ → F) (T : ι → K) (Θ : K) (W P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)), AlgebraicIndependent F T →
  W.Monic → MvPolynomialPolynomialRootClsData.DegreeEvalDerivationCondition (algebraMap F K ∘ c) T Θ W → evalDerivation (algebraMap F K ∘ c) T Θ W = 0 →
  evalDerivation (algebraMap F K ∘ c) T Θ P = 0 → ∀ (t : ι → S) (θ : S), evalDerivation (algebraMap F S ∘ c) t θ W = 0 →
    evalDerivation (algebraMap F S ∘ c) t θ P = 0

def SubringAlgebraMapCondition_2 : Prop := ∀ (F γ ι K : Type) [Field F] [Fintype ι] [DecidableEq ι] [Field K] [Algebra F K]
  (A : Subring K) (φ : A →+* F) (c : γ → F) (isAdicCompleteIdeal_2 : γ → A), (∀ k, (isAdicCompleteIdeal_2 k : K) = algebraMap F K (c k)) →
  (∀ k, φ (isAdicCompleteIdeal_2 k) = c k) → ∀ (T : Finset ι) (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (xA : ι → A) (x : ι → F),
  (∀ l, φ (xA l) = x l) → (∀ i ∉ T, aeval (fun l => (xA l : K)) (subst c (ρ i)) = 0) →
  AevalPderivCondition T (fun i => subst c (ρ i)) x → AevalPderivCondition T (fun i => subst c (ρ i)) fun l => (xA l : K)

def NumberFieldMvPolynomialCondition_107 (G : ℕ → ℕ) : Prop := ∀ (F γ K : Type) [Field F] [NumberField F] [Fintype γ] [Field K]
  [Algebra F K] (s N : ℕ) (c : γ → F) (T : Fin s → K) (q : MvPolynomial (γ ⊕ Fin s) ℤ) (t : Fin s → F),
  Bounded N q → derivationInProof_2 (algebraMap F K ∘ c) T q ≠ 0 → derivationInProof_2 c t q = 0 →
    MvPolynomialAevalCondition_2 N (G N * (1 + ∑ k, ht (c k))) t

def MvPolynomialAlgebraicIndependent_3 : Prop := ∀ (F γ σ K : Type) [Field F] [Fintype γ] [Fintype σ] [DecidableEq σ] (s r : ℕ)
  [Field K] [Algebra F K] (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → F)
  (e : Fin s ↪ σ) (x' : σ ⊕ Fin r → K) (sumSubtypeAddSumSubtype : K), AlgebraicIndependent F (fun j => x' (.inl (e j))) →
  MvPolynomialPolynomialRootClsData.DegreeEvalDerivationCondition (algebraMap F K ∘ c) (fun j => x' (.inl (e j))) sumSubtypeAddSumSubtype 𝒮.W →
  evalDerivation (algebraMap F K ∘ c) (fun j => x' (.inl (e j))) sumSubtypeAddSumSubtype 𝒮.W = 0 →
  evalDerivation (algebraMap F K ∘ c) (fun j => x' (.inl (e j))) sumSubtypeAddSumSubtype 𝒮.B ≠ 0 →
  (∀ l, evalDerivation (algebraMap F K ∘ c) (fun j => x' (.inl (e j))) sumSubtypeAddSumSubtype 𝒮.B * x' l =
    evalDerivation (algebraMap F K ∘ c) (fun j => x' (.inl (e j))) sumSubtypeAddSumSubtype (𝒮.A l)) →
  (∀ i, aeval x' (ρ i) = 0) → 𝒮.IsAdmissibleImpl ρ c e

end Arithmetic.Variants.PointsImpl.HeightTransferCondition_2
