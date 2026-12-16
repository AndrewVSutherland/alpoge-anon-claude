import P.EffectiveVojtaInequality.VojtaBoundAssembly.Tangent
import P.AbcPolynomialMethod.AllDegreesAbc.AllDegrees

noncomputable section
namespace Arithmetic.AllDegreesForm.UniformVojtaSteps.ExplicitInequalitiesImpl
open NumberField Height MvPolynomial Module Arithmetic.V
open Arithmetic.V.EffectiveForm (Bounded Exceptional Specialises TangentImpl matrixDet_3 AlgebraicIndependentAlgOfSize DenBoundedDegreeCondition)

variable (G : ℕ → ℕ)

def MvPolynomialCardCondition_4 : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ),
    Fintype.card (σ ⊕ ν) ≤ g → (∀ i, Bounded g (ρ i)) →
    ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F), TangentImpl ρ x v →
      Exceptional (G g) (x ∘ .inl) ∨ ∀ (a : InfinitePlace F → σ → σ ⊕ ν) (b : FinitePlace F → σ → σ ⊕ ν),
        (∀ w, matrixDet_3 x v (a w) ≠ 0) → (∀ w, matrixDet_3 x v (b w) ≠ 0) →
        infinitePlaceMult (matrixDet_3 x v) (fun I s => x (I s)) a b ≤
          (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) + finrank ℚ F * sizeMvPolynomial (G g) F

def MvPolynomialCardCondition_3 : Prop :=
  ∀ (n : ℕ) (σ ν B : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype B] [DecidableEq B]
    (β : σ ⊕ ν → B) (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ), Fintype.card (σ ⊕ ν) ≤ n → (∀ i, IsWeightedHomogeneousLogHeightTheory.MatrixDerivationCondition β n (ρ i)) →
    ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F), TangentImpl ρ x v →
      (∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ IsWeightedHomogeneousLogHeightTheory.MatrixDerivationCondition (β ∘ .inl) (G n) H ∧ aeval (x ∘ .inl) H = 0) ∨
        logHeight (fun I : {I : σ → σ ⊕ ν // β ∘ I = β ∘ .inl} => (Matrix.of fun s t => v s (I.1 t)).det) ≤
          ∑ s, IsWeightedHomogeneousLogHeightTheory.logHeightInProof β x (β (.inl s)) + (1 / (n + 1) : ℝ) * ∑ b, IsWeightedHomogeneousLogHeightTheory.logHeightInProof β x b +
            finrank ℚ F * sizeMvPolynomial (G n) F

def NumberFieldExceptionalCondition : Prop :=
  ∀ g n : ℕ, n ≤ g → ∀ (F : Type) [Field F] [NumberField F] (x : Fin n → F), Exceptional (G g) x ∨
    logHeight (Fin.cons 1 x : Fin (n + 1) → F) ≤ (1 + 1 / (g + 1) : ℝ) *
      (∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1), PairForm.normFinrank w) +
      finrank ℚ F * sizeMvPolynomial (G g) F

def MvPolynomialIsHomogeneousCondition_11 : Prop :=
  ∀ (g n N : ℕ) (Φ : MvPolynomial (Option (Fin n)) ℤ), n + 1 < N → Φ.IsHomogeneous N → Bounded g Φ →
    (∀ x : Option (Fin n) → AlgebraicClosure ℚ, (∀ i, aeval x (pderiv i Φ) = 0) → x = 0) →
    ∀ (F : Type) [Field F] [NumberField F] (x : Option (Fin n) → F), aeval x Φ = 0 → aeval x (pderiv none Φ) ≠ 0 →
      (∃ (H : MvPolynomial (Fin n) ℤ) (k : ℕ), H ≠ 0 ∧ H.IsHomogeneous k ∧ Bounded (G g) H ∧ aeval (x ∘ some) H = 0) ∨
        logHeight x ≤ finrank ℚ F * sizeMvPolynomial (G g) F

def AbcStatementPairCondition : Prop :=
  ∀ (g : ℕ) (P : AbcStatement.Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K) (𝒞 : PairForm.UniformlyEncardCondition P m k f)
    (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K), AlgebraicIndependentAlgOfSize g P T → DenBoundedDegreeCondition g 𝒞 →
    (∀ i, Bounded g (p i)) → (∀ i, q * f i = aeval P.x (p i)) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), Specialises P.x y → Exceptional (G g) (y ∘ T) ∨
      logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤ m * P.heightOneSpectrumValuation y +
        (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) + sizeMvPolynomial (G g) F

def ArithmeticAllDegreesFormCondition_8 : Prop := MvPolynomialCardCondition_4 G ∧ MvPolynomialCardCondition_3 G ∧ NumberFieldExceptionalCondition G ∧ MvPolynomialIsHomogeneousCondition_11 G ∧ AbcStatementPairCondition G

end Arithmetic.AllDegreesForm.UniformVojtaSteps.ExplicitInequalitiesImpl
