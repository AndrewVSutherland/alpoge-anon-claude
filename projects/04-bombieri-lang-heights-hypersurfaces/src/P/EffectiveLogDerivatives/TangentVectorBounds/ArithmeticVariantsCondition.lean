module
public import P.EffectiveVojtaInequality.FunctionFieldDerivations.Sized

@[expose] public section

noncomputable section
namespace Arithmetic.Variants.LogDerivativeLemmas.Field.MatrixTranslateIsSymmPhaseCases
open AbcStatement NumberField Height MvPolynomial Module
open Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.Field
open Fintype (card)

def MvPolynomialTangentCondition : Prop := ∀ (σ ν F : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F]
  (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → F) (v v' : σ → σ ⊕ ν → F), TangentImpl ρ x v → TangentImpl ρ x v' → v = v'

def MvPolynomialSpecialisesCondition_3 : Prop := ∀ (σ ν K F : Type) [Fintype σ] [Fintype ν] [DecidableEq ν] [Field K] [Field F]
  (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x' : σ ⊕ ν → K) (x : σ ⊕ ν → F), Specialises x' x →
  (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0 →
    (Matrix.of fun i j => aeval x' (pderiv (.inr j) (ρ i))).det ≠ 0

def ValuationConditionSizedCondition : Prop := ∀ G : ℕ → ℕ, ValuationCondition G → SizeCalculus.ModelCondition G → ∀ (g : ℕ) (σ ν F : Type) [Fintype σ]
  [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F] (S : MvPolynomialSmallAevalIsLeftData σ) (X : FieldCharZeroCharZeroContractionData) (c' : S.γ → X.K)
  (x' : σ ⊕ ν → X.K) (c : S.γ → F) (x : σ ⊕ ν → F), SizedImpl (G g) X (S.vEqAlgebraicIndependent c' (x' ∘ .inl)) c' x' →
  Specialises (Sum.elim c' x') (Sum.elim c x) → ¬ AlgebraicIndependent ℚ (x' ∘ .inl) → Exceptional (G^[10] g) (x ∘ .inl)

def ValuationConditionSizedCondition_2 : Prop := ∀ G : ℕ → ℕ, ValuationCondition G → SizeCalculus.ModelCondition G → FamGenCondition G → ∀ (g : ℕ) (σ ν : Type) [Fintype σ]
  [DecidableEq σ] [Fintype ν] [DecidableEq ν] (S : MvPolynomialSmallAevalIsLeftData σ) (X : FieldCharZeroCharZeroContractionData) (c' : S.γ → X.K) (x' : σ ⊕ ν → X.K)
  (𝒢 : Finset X.K), SizedImpl (G g) X (S.vEqAlgebraicIndependent c' (x' ∘ .inl)) c' x' → FormsNcardCondition (G^[30] g) (S.vEqAlgebraicIndependent c' (x' ∘ .inl)) 𝒢 →
  ∀ (F : Type) [Field F] (c : S.γ → F) (x : σ ⊕ ν → F), Specialises (Sum.elim c' x') (Sum.elim c x) →
    Exceptional (G^[60] g) (S.vEqAlgebraicIndependent c (x ∘ .inl)) ∨ ∃ z : PointImpl X.K F, (∀ f ∈ 𝒢, f ∈ z.A) ∧
      (∀ j, c' j ∈ z.A ∧ z.val (c' j) = c j) ∧ ∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l

def ValuationConditionMvPolynomial_5 : Prop := ∀ G : ℕ → ℕ, ValuationCondition G → SizeCalculus.ModelCondition G → MvPolynomialCardCondition_9 G → ∀ (g : ℕ) (σ ν : Type)
  [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (S : MvPolynomialSmallAevalIsLeftData σ)
  (X : FieldCharZeroCharZeroContractionData) (c' : S.γ → X.K) (x' : σ ⊕ ν → X.K), card (σ ⊕ ν) ≤ g → (∀ i, Bounded g (ρ i)) →
  SizedImpl (G g) X (S.vEqAlgebraicIndependent c' (x' ∘ .inl)) c' x' → (∀ i, aeval x' (ρ i) = 0) →
  (Matrix.of fun i j => aeval x' (pderiv (.inr j) (ρ i))).det ≠ 0 →
    ∃ v' : σ → σ ⊕ ν → X.K, TangentImpl ρ x' v' ∧ (∀ s l, AlgOfSize (G^[5] g) (S.vEqAlgebraicIndependent c' (x' ∘ .inl)) (v' s l)) ∧
      ∀ I, AlgOfSize (G^[5] g) (S.vEqAlgebraicIndependent c' (x' ∘ .inl)) (matrixDet_3 x' v' I)

def MvPolynomialPointCondition : Prop := MvPolynomialTangentCondition → ∀ (σ ν K F : Type) [Fintype σ] [DecidableEq σ] [Fintype ν]
  [DecidableEq ν] [Field K] [Field F] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (z : PointImpl K F) (x' : σ ⊕ ν → K)
  (v' : σ → σ ⊕ ν → K) (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F), TangentImpl ρ x' v' → TangentImpl ρ x v →
  (∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l) → (∀ s l, v' s l ∈ z.A) → ∀ s l, z.val (v' s l) = v s l

def CharZeroMvPolynomialCondition_50 : Prop := MvPolynomialTangentCondition → ArithmeticRelativeFormCondition_2 → ∀ (σ ν K : Type) [Fintype σ] [DecidableEq σ] [Fintype ν]
  [DecidableEq ν] [Field K] [CharZero K] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x' : σ ⊕ ν → K) (v' : σ → σ ⊕ ν → K),
  TangentImpl ρ x' v' → AlgebraicIndependent ℚ (x' ∘ .inl) →
    ∃ (K₀ : Type) (_ : Field K₀) (_ : CharZero K₀) (ι : K₀ →+* K)
      (aevalEqPolynomial : Basis (Fin (card σ)) K₀ (Derivation ℚ K₀ K₀)) (x₀ : σ ⊕ ν → K₀) (e : Fin (card σ) ≃ σ),
      (⊤ : IntermediateField ℚ K₀).FG ∧ ι ∘ x₀ = x' ∧
      ∀ I : σ → σ ⊕ ν, ι (matrixDet_2 aevalEqPolynomial (x₀ ∘ I ∘ e)) = matrixDet_3 x' v' I

def ValuationConditionCharZeroCondition_3 : Prop := ∀ G : ℕ → ℕ, ValuationCondition G → SizeCalculus.ModelCondition G → SizedCharZeroCondition_2 G →
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (S : MvPolynomialSmallAevalIsLeftData σ) (X : FieldCharZeroCharZeroContractionData)
    (c' : S.γ → X.K) (x' : σ ⊕ ν → X.K) (v' : σ → σ ⊕ ν → X.K) (SubringEtaleLamEtaleRegData : Fin X.s ≃ S.T)
    (K₀ : Type) [Field K₀] [CharZero K₀] (ι : K₀ →+* X.K) (aevalEqPolynomial : Basis (Fin (card σ)) K₀ (Derivation ℚ K₀ K₀))
    (x₀ : σ ⊕ ν → K₀) (e : Fin (card σ) ≃ σ),
    card (σ ⊕ ν) ≤ g → (∀ i, X.T i = x' (.inl (SubringEtaleLamEtaleRegData i))) → SizedImpl (G g) X (S.vEqAlgebraicIndependent c' (x' ∘ .inl)) c' x' →
    (∀ s l, AlgOfSize (G^[5] g) (S.vEqAlgebraicIndependent c' (x' ∘ .inl)) (v' s l)) →
    (∀ I, AlgOfSize (G^[5] g) (S.vEqAlgebraicIndependent c' (x' ∘ .inl)) (matrixDet_3 x' v' I)) →
    (⊤ : IntermediateField ℚ K₀).FG → ι ∘ x₀ = x' →
    (∀ I : σ → σ ⊕ ν, ι (matrixDet_2 aevalEqPolynomial (x₀ ∘ I ∘ e)) = matrixDet_3 x' v' I) →
    ∃ 𝒢 : Finset X.K, FormsNcardCondition (G^[30] g) (S.vEqAlgebraicIndependent c' (x' ∘ .inl)) 𝒢 ∧ (∀ s l, v' s l ∈ 𝒢) ∧
      ∀ (F : Type) [Field F] [NumberField F] (g' : ℕ) (r : ℝ), g + finrank ℚ F ≤ g' → 1 ≤ g' * r →
        ∀ (z : PointImpl X.K F) (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (c : S.γ → F), (∀ f ∈ 𝒢, f ∈ z.A) →
          (∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l) → (∀ j, c' j ∈ z.A ∧ z.val (c' j) = c j) →
          (∀ s l, z.val (v' s l) = v s l) → LogDiscrCondition g x v →
          G^[60] g' * (1 + Real.log |(discr F : ℝ)|) ≤ ∑ l, ht (x l) →
          (∀ j, G^[60] g' * ht (c j) ≤ ∑ l, ht (x l)) →
          MvPolynomialAevalCondition_2 (G^[60] g) (r * ∑ l, ht (x l)) fun i : S.T => x (.inl i)

def ArithmeticVariantsCondition_84 : Prop := MvPolynomialTangentCondition → MvPolynomialSpecialisesCondition_3 → ValuationConditionSizedCondition → ValuationConditionSizedCondition_2 → ValuationConditionMvPolynomial_5 → MvPolynomialPointCondition →
  CharZeroMvPolynomialCondition_50 → ValuationConditionCharZeroCondition_3 → EffectiveFormLiftCondition_4

end Arithmetic.Variants.LogDerivativeLemmas.Field.MatrixTranslateIsSymmPhaseCases
