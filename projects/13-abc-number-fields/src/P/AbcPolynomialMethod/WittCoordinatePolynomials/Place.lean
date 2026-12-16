import P.AbcPolynomialMethod.WittCoordinatePolynomials.Lift
import P.AbcPolynomialMethod.WittCoordinatePolynomials.UltrafilterNumberFieldCondition
import P.AbcPolynomialMethod.WittCoordinatePolynomials.AevalConditionIsUnitCondition

section

noncomputable section
namespace Arithmetic.AdditivePointCondition_2
open Module MvPolynomial Filter Height Real
open Arithmetic.V (PointImpl)
open Arithmetic.V.UltrafilterLogDerivatives (UltrafilterNumberFieldFieldCharData elimPadicNorm UltrafilterNumberFieldCondition)

abbrev PlaceImpl : Type := Option Nat.Primes

structure UltrafilterTendstoAtTopRepData : Type 1 where
  U : Ultrafilter ℕ
  J : ℕ → ℝ
  tendsto : Tendsto J U atTop
  𝔸 : UltrafilterNumberFieldFieldCharData U J fun _ => ℚ

def UltrafilterTendstoAtTopRepData.SubalgebraCondition (𝒮 : UltrafilterTendstoAtTopRepData) {M : ℕ} (P : ℕ → Set (Fin (M + 1) → ℚ))
    (x : Fin (M + 1) → 𝒮.𝔸.L) : Prop :=
  ∀ᶠ i in 𝒮.U, (fun a => 𝒮.𝔸.val i (x a)) ∈ P i

def UltrafilterTendstoAtTopRepData.supportIdentity_2 (𝒮 : UltrafilterTendstoAtTopRepData) {γ : Type} [Fintype γ] (g : γ → 𝒮.𝔸.L) (V : Finset (γ → ℚ)) (i : ℕ)
    (w : PlaceImpl) : ℝ :=
  ⨆ η : V, ∑ a, (η.1 a : ℝ) * log (elimPadicNorm w (𝒮.𝔸.val i (g a)))

structure System extends UltrafilterTendstoAtTopRepData where
  M : ℕ
  q : ℕ
  β : ℕ
  P : ℕ → ℕ → Set (Fin (M + 1) → ℚ)
  f : Fin (M + 1) → MvPolynomial (Fin (M + 1)) 𝔸.L
  I : Ideal (MvPolynomial (Fin (M + 1)) 𝔸.L)
  pos : 1 ≤ M
  two_le : 2 ≤ q
  cone : ∀ j i, ∀ y ∈ P j i, y ≠ 0 ∧ logHeight y ≤ J i ∧ ∀ c : ℚ, c ≠ 0 → c • y ∈ P j i
  anti : ∀ j i, P (j + 1) i ⊆ P j i
  homogeneous : ∀ l, (f l).IsHomogeneous q
  intermediateFieldAlgebraicNumbers : ∀ j x, toUltrafilterTendstoAtTopRepData.SubalgebraCondition (P (j + 1)) x → toUltrafilterTendstoAtTopRepData.SubalgebraCondition (P j) (lift f x)
  dense : ∀ j g, g ∈ I ↔ ∀ x, toUltrafilterTendstoAtTopRepData.SubalgebraCondition (P j) x → eval x g = 0
  prime : I.IsPrime
  normal : IsIntegrallyClosed (MvPolynomial (Fin (M + 1)) 𝔸.L ⧸ I)
  genInProof : ∀ g ∈ I, g.IsHomogeneous 1 → g = 0
  adjoinEqTop_2 : ∀ a, X a ^ β ∈ I ⊔ Ideal.span (Set.range f)

namespace System
variable (𝒯 : System)
end System

end Arithmetic.AdditivePointCondition_2

end

end

section

noncomputable section
namespace Arithmetic.AdditivePointCondition_2
open Module Real NumberField Matrix AbcStatement
variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] {n : ℕ}

def size (v : InfinitePlace K ⊕ FinitePlace K) (a : K) : ℝ :=
  v.elim (fun v => v a ^ v.mult) fun w => w a

structure ProjectiveVarietiesCondition_2 (K : Type) [Field K] [NumberField K] (n : ℕ) where
  A : InfinitePlace K ⊕ FinitePlace K → Matrix (Fin n) (Fin n) K
  y : InfinitePlace K ⊕ FinitePlace K → Fin n → ℝ
  matrixNeZero_3 : ∀ v, (A v).det ≠ 0
  finite : {v | A v ≠ 1 ∨ y v ≠ 0}.Finite

namespace ProjectiveVarietiesCondition_2
variable (g : ProjectiveVarietiesCondition_2 K n)
end ProjectiveVarietiesCondition_2

end Arithmetic.AdditivePointCondition_2

end

end
