module
public import P.ArithmeticVariants.UniformEffectiveAlgebra.ArithmeticCondition

@[expose] public section

noncomputable section
namespace Arithmetic.Variants.Toolkit.UniformEffectiveAlgebra
open MvPolynomial NumberField AbcStatement Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.GrowthSteps Arithmetic.V.WittTaylorExpansion Arithmetic.V.MvPolynomialPolynomialRootClsData
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition (subst CharZeroPointCondition)
open Arithmetic.V.EffectiveLogDerivatives (SubmonoidEtaleCoordinatesIsOpenData)
open Arithmetic.WittVectorMethod.Core (ModelInProof)
open Fintype (card)

def NumberFieldMvPolynomialCondition_25 : Prop := CharZeroPointCondition → ∀ (F γ ι : Type) (s : ℕ) [Field F] [NumberField F] [Fintype ι]
  (c : γ → F) (e : Fin s ↪ ι) (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → F),
  AevalPderivCondition (Finset.univ.map e) (fun i => subst c (ρ i)) x →
    ∃ (K : Type) (_ : Field K) (_ : Algebra F K) (x' : ι → K) (z : PointImpl K F), SubmonoidEtaleCoordinatesIsOpenData z ∧
      (∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f) ∧ (∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l) ∧
      AevalPderivCondition (Finset.univ.map e) (fun i => subst (algebraMap F K ∘ c) (ρ i)) x' ∧ AlgebraicIndependent F (x' ∘ e)

def NumberFieldMvPolynomialCondition_13 : Prop := ∀ (g s : ℕ) (F γ : Type) [Field F] [NumberField F] [Fintype γ] (c : γ → F)
  (q : MvPolynomial (γ ⊕ Fin s) ℤ) (t : Fin s → F), Bounded g q → subst c q ≠ 0 → aeval t (subst c q) = 0 →
    MvPolynomialAevalCondition_2 g ((g + 1) * (1 + ∑ k, ht (c k))) t

def CharZeroMvPolynomialCondition_30 (G : ℕ → ℕ) : Prop := ∀ (g s : ℕ) (F K γ ι Ψ : Type) [Field F] [CharZero F] [Field K] [Algebra F K]
  [Fintype γ] [Fintype ι] [Fintype Ψ] (c : γ → F) (e : Fin s ↪ ι) (x : ι → K) (θ : MvPolynomial (γ ⊕ ι) ℤ)
  (W B : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (A : ι → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
  (num den : Ψ → MvPolynomial (γ ⊕ ι) ℤ), 0 < s → card γ + card ι + card Ψ ≤ g → Bounded g θ → NatDegreeBoundedDegreeCondition g W →
  NatDegreeBoundedDegreeCondition g B → (∀ l, NatDegreeBoundedDegreeCondition g (A l)) → W.Monic → AlgebraicIndependent F (x ∘ e) → (∀ l, x l ≠ 0) →
  (∀ f, Bounded g (num f) ∧ Bounded g (den f) ∧ derivationInProof_2 (algebraMap F K ∘ c) x (num f) ≠ 0 ∧
    derivationInProof_2 (algebraMap F K ∘ c) x (den f) ≠ 0) →
  evalDerivation (algebraMap F K ∘ c) (x ∘ e) (derivationInProof_2 (algebraMap F K ∘ c) x θ) W = 0 →
  DegreeEvalDerivationCondition (algebraMap F K ∘ c) (x ∘ e) (derivationInProof_2 (algebraMap F K ∘ c) x θ) W →
  evalDerivation (algebraMap F K ∘ c) (x ∘ e) (derivationInProof_2 (algebraMap F K ∘ c) x θ) B ≠ 0 →
  (∀ l, evalDerivation (algebraMap F K ∘ c) (x ∘ e) (derivationInProof_2 (algebraMap F K ∘ c) x θ) B * x l =
    evalDerivation (algebraMap F K ∘ c) (x ∘ e) (derivationInProof_2 (algebraMap F K ∘ c) x θ) (A l)) →
    ∃ (Φ : Type) (_ : Fintype Φ) (𝓜 : ModelInProof γ s Φ Unit) (v : Φ → K) (co : ι → Φ) (sym : Ψ → Φ),
      IsAdmissibleImpl (G^[4] g) 𝓜 (evalEqZero_4 c) ∧ 𝓜.W = W ∧
      IsPointInProof 𝓜 (algebraMap F K ∘ c) (x ∘ e) (derivationInProof_2 (algebraMap F K ∘ c) x θ) v ∧ v ∘ co = x ∧
      ∀ (S : Type) [CommRing S] (c'' : γ → S) (T : Fin s → S) (Θ : S) (v' : Φ → S), AevalCondition_2 (evalEqZero_4 c) c'' →
        IsPointInProof 𝓜 c'' T Θ v' → v' ∘ co ∘ e = T ∧
          (∀ f, IsUnit (derivationInProof_2 c'' (v' ∘ co) (den f)) ∧
            v' (sym f) * derivationInProof_2 c'' (v' ∘ co) (den f) = derivationInProof_2 c'' (v' ∘ co) (num f)) ∧
          ∀ h, derivationInProof_2 (algebraMap F K ∘ c) x h = 0 → derivationInProof_2 c'' (v' ∘ co) h = 0

def MonotoneConditionCondition_2 : Prop := CharZeroIntermediateFieldCondition_8 → MvPolynomialPolynomialCondition → ∀ a G, MonotoneCondition a G → PolynomialMvPolynomialCondition_3 G → CharZeroMvPolynomialCondition_30 G

end Arithmetic.Variants.Toolkit.UniformEffectiveAlgebra
