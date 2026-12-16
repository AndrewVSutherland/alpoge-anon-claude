module
public import P.VojtaSharpForm.JacobianHeightDescent.ArithmeticCondition

@[expose] public section

noncomputable section
namespace Arithmetic.V.SharpForm
open Matrix Arithmetic.V.EffectiveForm
open Fintype (card)

namespace Germ
variable {F : Type} [Field F] (𝒢 : Germ F)

def LogCardCondition_6 (a a' X L r : ℕ) {ι γ β : Type} [Fintype ι] [Fintype γ] [Fintype β] (ξ : ι → 𝒢.K)
    (y : γ → 𝒢.K) (I : Fin r → ι) (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K) :
    Prop :=
  logInProof_15 r a ^ 2 ≤ a' ∧ 𝒢.s ≤ a ∧ 𝒢.IntermediateFieldValMaskMaskData a' X L 6 ∧ 𝒢.FieldIdentitySubmatrixCondition a X L ξ ∧ 𝒢.AevalIdentityCondition_2 X L v u ∧
    card γ ≤ a ∧ (∀ k, 𝒢.CoeffEvalCondition X L (y k) ∧ ∃ c : ℚ, 𝒢.z.val (y k) = c) ∧
    (∀ k, ∃ c : ℚ, 𝒢.z.val (ξ (I k)) = c) ∧ (∀ i k, v i (y k) = 0) ∧ matrixDet_2 v (ξ ∘ I) ≠ 0 ∧
    LinearIndependent F (𝒢.mvPolynomialIffEval u y).row ∧ MvPolynomialBoundedDegreeCondition_4 a y (ξ ∘ I) ξ

def DerivationAlgebraicClosureCondition (b : ℕ) {γ ι μ : Type} {r : ℕ} (y : γ → 𝒢.K) (t : Fin r → 𝒢.K) (ξ : ι → 𝒢.K)
    (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (f : μ → 𝒢.K) : Prop :=
  ∀ v' : Fin r → Derivation ℚ (AlgebraicClosure 𝒢.K) (AlgebraicClosure 𝒢.K),
    (∀ i g, v' i (algebraMap 𝒢.K (AlgebraicClosure 𝒢.K) g) = algebraMap 𝒢.K (AlgebraicClosure 𝒢.K) (v i g)) →
    ∀ (O : ValuationSubring (AlgebraicClosure 𝒢.K)) (𝒲 : ValuationSubringNeZeroUnitGermData O b)
      (D : Derivation ℚ (AlgebraicClosure 𝒢.K) (AlgebraicClosure 𝒢.K)),
      (∀ P : MvPolynomial (γ ⊕ Fin r) ℤ, Bounded b P →
        algebraMap 𝒢.K (AlgebraicClosure 𝒢.K) (MvPolynomial.aeval (Sum.elim y t) P) = 0 ∨
          algebraMap 𝒢.K (AlgebraicClosure 𝒢.K) (MvPolynomial.aeval (Sum.elim y t) P) ∈ 𝒲.H) →
      (∀ l, 𝒲.CondSuccCondition D (algebraMap 𝒢.K (AlgebraicClosure 𝒢.K) (f l))) →
        ∃ c : Fin r → AlgebraicClosure 𝒢.K, ∀ l, 𝒲.CondSuccCondition (D + ∑ i, c i • v' i) (algebraMap 𝒢.K (AlgebraicClosure 𝒢.K) (ξ l))

def AbsoluteValueCastCondition_3 (n M : ℕ) {ι μ κ β : Type} [Fintype κ] [Fintype β] (ξ : ι → 𝒢.K) (f : μ → 𝒢.K)
    (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K) : Prop :=
  ∀ (w : AbsoluteValue F ℝ) (C : β → ℚ), let a := fun l => ((Rat.cast ∘ C) ᵥ* 𝒢.mvPolynomialIffEval u f) l / 𝒢.z.val (f l)
    let b := fun (C' : κ → F) l => (C' ᵥ* 𝒢.mvPolynomialIffEval v ξ + (Rat.cast ∘ C) ᵥ* 𝒢.mvPolynomialIffEval u ξ) l / 𝒢.z.val (ξ l)
    (∀ d : ℕ, (∀ j : ℕ, j ≠ 0 → 1 ≤ w j * j ^ d) → (∀ l, w (a l) ≤ 1) → ∃ C', ∀ l, w (b C' l) ≤ M ^ (d + 1)) ∧
    ∀ q : ℕ, q.Prime → n < q → IsNonarchimedean w → w q < 1 → (∀ l, w (a l) ≤ 1) → ∃ C', ∀ l, w (b C' l) ≤ 1

def AbsoluteValueCastCondition_2 (n : ℕ) {ι μ κ β : Type} [Fintype κ] [Fintype β] (ξ : ι → 𝒢.K) (f : μ → 𝒢.K)
    (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K) : Prop :=
  ∀ (w : AbsoluteValue F ℝ) (C : β → ℚ), let a := fun l => ((Rat.cast ∘ C) ᵥ* 𝒢.mvPolynomialIffEval u f) l / 𝒢.z.val (f l)
    let b := fun (C' : κ → F) l => (C' ᵥ* 𝒢.mvPolynomialIffEval v ξ + (Rat.cast ∘ C) ᵥ* 𝒢.mvPolynomialIffEval u ξ) l / 𝒢.z.val (ξ l)
    ∀ q : ℕ, q.Prime → n < q → IsNonarchimedean w → w q < 1 →
      ∀ ρ : ℚ, w (q * ρ) ≤ 1 → (∀ l, ∃ e : ℤ, w (𝒢.z.val (f l)) = w q ^ e ∧ w (a l - ρ * e) ≤ 1) →
        ∃ C', ∀ l, w (q * b C' l) ≤ 1 ∧ ∀ e : ℤ, w (𝒢.z.val (ξ l)) = w q ^ e → w (q * (b C' l - ρ * e)) < 1
end Germ

def CharZeroGermCondition_17 : Prop := ∀ (F : Type) [Field F] [CharZero F] (𝒢 : Germ F) (a a' X L r : ℕ) (ι γ β : Type)
  [Fintype ι] [Fintype γ] [Fintype β] (ξ : ι → 𝒢.K) (y : γ → 𝒢.K) (I : Fin r → ι)
  (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K), 𝒢.LogCardCondition_6 a a' X L r ξ y I v u →
    ∃ (N : ℕ) (τ : Fin N → MvPolynomial γ ℤ), let f := fun l => MvPolynomial.aeval y (τ l)
      (∀ l, Bounded (logInProof_15 r a) (τ l)) ∧ 𝒢.FieldIdentitySubmatrixCondition (2 * logInProof_15 r a) X (L + dimInProof a' 1) f ∧
        LinearIndependent F (𝒢.mvPolynomialIffEval u f).row ∧ 𝒢.DerivationAlgebraicClosureCondition (logInProof_15 r a) y (ξ ∘ I) ξ v f

def CharZeroGermCondition_15 : Prop := ∀ (F : Type) [Field F] [CharZero F] (𝒢 : Germ F) (a a' X L r N : ℕ)
  (ι γ β : Type) [Fintype ι] [Fintype γ] [Fintype β] (ξ : ι → 𝒢.K) (y : γ → 𝒢.K) (I : Fin r → ι)
  (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K) (τ : Fin N → MvPolynomial γ ℤ),
  𝒢.LogCardCondition_6 a a' X L r ξ y I v u → let f := fun l => MvPolynomial.aeval y (τ l)
    (∀ l, Bounded (logInProof_15 r a) (τ l)) → 𝒢.FieldIdentitySubmatrixCondition (2 * logInProof_15 r a) X (L + dimInProof a' 1) f →
    LinearIndependent F (𝒢.mvPolynomialIffEval u f).row → 𝒢.DerivationAlgebraicClosureCondition (logInProof_15 r a) y (ξ ∘ I) ξ v f →
      𝒢.AbsoluteValueCastCondition_3 a' (X ^ size (L + dimInProof a' 6)) ξ f v u

def CharZeroGermCondition_16 : Prop := ∀ (F : Type) [Field F] [CharZero F] (𝒢 : Germ F) (a a' X L r N : ℕ)
  (ι γ β : Type) [Fintype ι] [Fintype γ] [Fintype β] (ξ : ι → 𝒢.K) (y : γ → 𝒢.K) (I : Fin r → ι)
  (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K) (τ : Fin N → MvPolynomial γ ℤ),
  𝒢.LogCardCondition_6 a a' X L r ξ y I v u → let f := fun l => MvPolynomial.aeval y (τ l)
    (∀ l, Bounded (logInProof_15 r a) (τ l)) → 𝒢.FieldIdentitySubmatrixCondition (2 * logInProof_15 r a) X (L + dimInProof a' 1) f →
    LinearIndependent F (𝒢.mvPolynomialIffEval u f).row → 𝒢.DerivationAlgebraicClosureCondition (logInProof_15 r a) y (ξ ∘ I) ξ v f →
      𝒢.AbsoluteValueCastCondition_2 a' ξ f v u

def GermCondition_6 : Prop := SpaceAnalyticAtCondition.CharZeroDerivationCondition_2 → CharZeroGermCondition → PrimeCharPCondition_4 → CharZeroGermCondition_2 → CharZeroIsAlgClosedCondition_21 → CharZeroGermCondition_17
def GermCondition_14 : Prop := SpaceAnalyticAtCondition.CharZeroDerivationCondition_2 → CharZeroValuationSubringCondition_7 → CharZeroGermCondition → PrimeCharPCondition_4 → CharZeroGermCondition_2 →
  CharZeroGermCondition_7 → CharZeroPointCondition_6 → CharZeroGermCondition_15
def GermCondition_13 : Prop := SpaceAnalyticAtCondition.CharZeroDerivationCondition_2 → CharZeroValuationSubringCondition_7 → CharZeroGermCondition → PrimeCharPCondition_4 → CharZeroGermCondition_2 →
  CharZeroPointCondition_6 → CharZeroGermCondition_16
def GermCondition_11 : Prop := CharZeroGermCondition_17 → CharZeroGermCondition_15 → CharZeroGermCondition_16 → CharZeroGermCondition_3

end Arithmetic.V.SharpForm
