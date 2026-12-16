import P.AbcPolynomialMethod.WittCoordinatePolynomials.Point
import Mathlib

section

noncomputable section
namespace Arithmetic.V.CharZeroCondition
open NumberField Height Module AbcStatement MvPolynomial

structure FramesImpl (P : Pair) : Type 1 where
  B : Type
  [fintype : Fintype B]
  u : B → Fin P.n → P.K
  ne_zero : ∀ β i, u β i ≠ 0
  valueNeZero_18 : ∀ β, P.matrixDet (u β) ≠ 0

attribute [instance] FramesImpl.fintype

def evalIff (P : Pair) {F : Type} [Field F] [NumberField F] (z : PointImpl P.K F) : ℝ :=
  logHeight (fun i => z.val (P.x i)) / finrank ℚ F

def AevalElimCondition_2 {γ σ L : Type} [CommRing L] (I : Ideal (MvPolynomial (γ ⊕ σ) ℤ))
    (h : MvPolynomial (γ ⊕ σ) ℤ)
    (c : γ → L) (v : σ → L) : Prop :=
  (∀ f ∈ I, aeval (Sum.elim c v) f = 0) ∧ aeval (Sum.elim c v) h ≠ 0

def CharZeroAlgebraicIndependent_2 {γ σ : Type} (I : Ideal (MvPolynomial (γ ⊕ σ) ℤ)) (h : MvPolynomial (γ ⊕ σ) ℤ)
    (s : ℕ) : Prop :=
  ∀ (L : Type) [Field L] [CharZero L] (c : γ → L) (v : σ → L), AevalElimCondition_2 I h c v →
    ∀ T : Fin s → σ, ¬ AlgebraicIndependent (IntermediateField.adjoin ℚ (Set.range c)) (v ∘ T)

def DominatesImpl {γ σ K : Type} [CommRing K] (I : Ideal (MvPolynomial (γ ⊕ σ) ℤ)) (e : σ → K) : Prop :=
  ∀ f : MvPolynomial σ ℤ, rename Sum.inr f ∈ I ↔ aeval e f = 0

namespace FramesImpl
variable {P : Pair} (𝒰 : FramesImpl P)

abbrev CardCarrier : Type := Fin (P.M + 1) ⊕ (𝒰.B × Fin P.n) ⊕ 𝒰.B

def gen : 𝒰.CardCarrier → P.K := Sum.elim P.x (Sum.elim (fun q => 𝒰.u q.1 q.2) fun β =>
    P.matrixDet (𝒰.u β))

end FramesImpl

end Arithmetic.V.CharZeroCondition

end

end

section

noncomputable section
namespace Arithmetic.V.CharZeroCondition
open NumberField Height Module AbcStatement

variable {F : Type} [Field F] [NumberField F]

theorem infinitePlaceEqZero_3 (ψ : F) (hψ : ψ ≠ 0) (S : Finset (FinitePlace F))
    (hS : ∀ w : FinitePlace F, w ∉ S → w ψ = 1) :
    ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v ψ) + ∑ w ∈ S, Real.log (w ψ) = 0 := by
  have hvImpl : ∀ v : InfinitePlace F, 0 < v ψ := fun v => v.1.pos hψ
  have hw : ∀ w : FinitePlace F, 0 < w ψ := fun w => w.1.pos hψ
  have hfin : ∏ᶠ w : FinitePlace F, w ψ = ∏ w ∈ S, w ψ := by
    apply finprod_eq_prod_of_mulSupport_subset
    intro w hw'
    by_contra h
    exact hw' (hS w h)
  have hprodImpl := NumberField.prod_abs_eq_one hψ
  rw [hfin] at hprodImpl
  have h := congrArg Real.log hprodImpl
  rw [Real.log_one, Real.log_mul (Finset.prod_pos fun v _ => pow_pos (hvImpl v) _).ne'
    (Finset.prod_pos fun w _ => hw w).ne', Real.log_prod, Real.log_prod] at h
  · simpa only [Real.log_pow] using h
  · intro w _
    exact (hw w).ne'
  · intro v _
    exact (pow_pos (hvImpl v) _).ne'

end Arithmetic.V.CharZeroCondition

end

end
