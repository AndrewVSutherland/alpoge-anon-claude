import P.NumberFieldAbc.UniformEffectiveAlgebra.ArithmeticCondition
import P.NumberFieldAbc.HasseDerivatives.ArithmeticOneCondition

section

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

end IsAlgClosedCharZeroCondition_2

variable (a : ℕ) (G : ℕ → ℕ)

end Arithmetic.V.GrowthSteps

end

end

section

noncomputable section
namespace Arithmetic.V.GrowthSteps
open MvPolynomial NumberField AbcStatement Arithmetic.V.EffectiveForm
open Arithmetic.V.UltrafilterLogDerivatives (elimPadicNorm)
open Fintype (card)

structure FieldCharZeroCharZeroData (γ : Type) (s : ℕ) (ι : Type) where
  W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  B : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  A : ι → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  monic : W.Monic

namespace FieldCharZeroCharZeroData
variable {γ σ S : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field S] {s r r' : ℕ}
  (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r))
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → S)

def valuationIdentity_5 (t : Fin s → S) (ϑ : S) (z : γ ⊕ Fin s → S)
    (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : S :=
  let d := fun h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ) =>
    ∑ k, z k * evalDerivation c t ϑ (h.sum fun n b => Polynomial.monomial n (pderiv k b))
  d f - evalDerivation c t ϑ (Polynomial.derivative f) * d 𝒮.W / evalDerivation c t ϑ
      (Polynomial.derivative 𝒮.W)

def valuationIdentity_9 (t : Fin s → S) (ϑ : S) (z : γ ⊕ Fin s → S) (l : σ ⊕ Fin r) : S :=
  𝒮.valuationIdentity_5 c t ϑ z (𝒮.A l) / evalDerivation c t ϑ (𝒮.A l) - 𝒮.valuationIdentity_5 c t ϑ z 𝒮.B / evalDerivation c t ϑ 𝒮.B

def adjugateEqPerm (t : Fin s → S) (ϑ : S) (I : Fin s → σ ⊕ Fin r) : S :=
  (Matrix.of fun j i => 𝒮.valuationIdentity_9 c t ϑ (Sum.elim 0 (Pi.single j 1)) (I i)).det

end FieldCharZeroCharZeroData

variable (a : ℕ) (G : ℕ → ℕ)

end Arithmetic.V.GrowthSteps

end

end
