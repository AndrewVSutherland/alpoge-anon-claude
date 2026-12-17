module
public import P.ArithmeticVariants.UniformEffectiveAlgebra.ArithmeticCondition
public import P.ArithmeticVariants.UniformEffectiveAlgebra.MvPolynomialEffectiveFormCondition

@[expose] public section

noncomputable section
namespace Arithmetic.V.GrowthSteps
open MvPolynomial AbcStatement Arithmetic.V.EffectiveForm Arithmetic.One
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition (subst)
open Arithmetic.V.UltrafilterLogDerivatives (elimPadicNorm)
open Fintype (card)

structure IsAlgClosedCharZeroCondition_2 (σ : Type) (r : ℕ) : Type 1 where
  γ : Type
  [fintype : Fintype γ]
  c : γ → ℚ
  s : ℕ
  e : Fin s ↪ σ
  R : σ → MvPolynomial (γ ⊕ σ) ℤ
  ρ : Fin r → MvPolynomial (γ ⊕ σ ⊕ Fin r) ℤ

attribute [instance] IsAlgClosedCharZeroCondition_2.fintype

namespace IsAlgClosedCharZeroCondition_2
variable {σ : Type} [Fintype σ] [DecidableEq σ] {r : ℕ} (𝓛 : IsAlgClosedCharZeroCondition_2 σ r)

def CardNatAbsCondition (g : ℕ) : Prop := card 𝓛.γ ≤ g ∧ (∀ i, Bounded g (𝓛.R i)) ∧ ∀ i, Bounded g (𝓛.ρ i)

def heightImpl : ℝ := 1 + ∑ k, ht (𝓛.c k)

def DerivationPderivCondition (x v : σ ⊕ Fin r → ℚ) : Prop := ∀ i, ∑ l, derivationInProof_2 𝓛.c x (pderiv (.inr l) (𝓛.ρ i)) * v l = 0

structure EtalePointTangentFrames (x : σ ⊕ Fin r → ℚ) (V : Matrix σ (σ ⊕ Fin r) ℚ) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ) : Prop where
  ne_zero : ∀ l, x l ≠ 0
  zero : ∀ i, derivationInProof_2 𝓛.c x (𝓛.ρ i) = 0
  hAevalNeZero : aeval x (matrixDependent fun i => subst 𝓛.c (𝓛.ρ i)) ≠ 0
  etale : AevalPderivCondition (Finset.univ.map 𝓛.e) (fun i => subst 𝓛.c (𝓛.R i)) (x ∘ .inl)
  dual : ∀ i j, V i (.inl j) = if i = j then 1 else 0
  tangent : ∀ i, 𝓛.DerivationPderivCondition x (V i)
  existsSubmoduleSpan : ∀ i j, A i (.inl (𝓛.e j)) = if i = j then 1 else 0
  cInProof : ∀ k, 𝓛.DerivationPderivCondition x (A k) ∧
    ∀ i ∉ Finset.univ.map 𝓛.e, ∑ l, derivationInProof_2 𝓛.c (x ∘ .inl) (pderiv (.inr l) (𝓛.R i)) * A k (.inl l) = 0

def SubMatrixLowRelEqCases {r' : ℕ} (x : σ ⊕ Fin r → ℚ) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ) (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ)
    (Λ : ℝ) : Prop :=
  (∀ b, 𝓛.DerivationPderivCondition x (ν b)) ∧ (∀ z : σ → ℚ, ∃ y y', ∀ i, z i = (Matrix.vecMul y A + Matrix.vecMul y' ν) (.inl i)) ∧
    ∃ m₀ m₁ : ℕ, 0 < m₀ ∧ 0 < m₁ ∧ Real.log (m₀ * m₁) ≤ Λ ∧ ∀ w, ∃ B : Fin 𝓛.s → σ ⊕ Fin r,
      (A.submatrix id B).det ≠ 0 ∧ ∀ b y, (∀ j, (ν b + Matrix.vecMul y A) (B j) = 0) →
        ∀ l, elimPadicNorm w (m₀ * ((ν b + Matrix.vecMul y A) l / x l)) ≤ w.elim (m₀ * m₁ : ℝ) fun _ => 1

def MatrixCardCondition_2 (x : σ ⊕ Fin r → ℚ) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ) (g : ℕ) (Λ : ℝ) : Prop :=
  ∃ (γ' : Type) (_ : Fintype γ') (c' : γ' → ℚ) (r' : ℕ) (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ), card γ' ≤ g ∧
    (∀ k, ht (c' k) ≤ Λ) ∧ r' ≤ card σ ∧ (∀ b l, QuotOfSize g (Sum.elim c' x) (ν b l)) ∧ 𝓛.SubMatrixLowRelEqCases x A ν Λ
end IsAlgClosedCharZeroCondition_2

variable (a : ℕ) (G : ℕ → ℕ)

def NumberFieldCardCondition : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r : ℕ) (𝓛 : IsAlgClosedCharZeroCondition_2 σ r) (K k δ l y g Q : ℕ)
  (x : σ ⊕ Fin r → ℚ) V A (J Λ : ℝ), 0 < r → 0 < 𝓛.s → 0 < k → card σ + r ≤ K →
  (∀ i, (subst 𝓛.c (𝓛.ρ i)).totalDegree ≤ 2 ^ δ) → (K + 1) * (2 * l + δ + 10 * K + 20) ≤ 2 ^ y →
  100 * k * (K + 1) ^ 2 * (y + K + 1) ≤ l → 2 ^ (l + 1) ≤ a → 𝓛.CardNatAbsCondition g → 𝓛.EtalePointTangentFrames x V A → 𝓛.MatrixCardCondition_2 x A g Λ →
  (Q + 2) ^ G g * (𝓛.heightImpl + Λ) ≤ J → ∑ l, Height.logHeight₁ (x l) ≤ K * J → FinitePlaceInfinitePlaceCondition x V (J / k) →
    MvPolynomialAevalCondition_2 (G g) (J / (Q + 1)) fun i => x (.inl (𝓛.e i))

def NumberFieldCardCondition_3 (Y : ℕ → ℕ) : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r : ℕ) (𝓛 : IsAlgClosedCharZeroCondition_2 σ r) (g : ℕ)
  (x : σ ⊕ Fin r → ℚ) V A, (card σ + r + 1) ^ (card σ + 1) ≤ a → (∀ i, ∃ f, 𝓛.ρ i = rename .inr f) → 𝓛.CardNatAbsCondition g →
  𝓛.EtalePointTangentFrames x V A → Exceptional (Y g) (x ∘ .inl) ∨ (MvPolynomialAevalCondition_2 (G g) (Y g * 𝓛.heightImpl) fun i => x (.inl (𝓛.e i))) ∨
    𝓛.MatrixCardCondition_2 x A (G g) (Y g * 𝓛.heightImpl)

end Arithmetic.V.GrowthSteps
