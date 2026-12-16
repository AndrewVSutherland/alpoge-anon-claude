import P.NumberFieldAbc.DenominatorBounds.Sized
import P.NumberFieldAbc.DenominatorBounds.SurjectiveIffValuation

section

noncomputable section
namespace Arithmetic.V.EffectiveLogDerivatives
open AbcStatement NumberField MvPolynomial Module Matrix Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.Field Arithmetic.V.UltrafilterLogDerivatives
open Arithmetic.V.UltrafilterLogDerivatives.PlaceDeterminants (surjectiveIffValuation)
open Fintype (card)

def SubmonoidEtaleCoordinatesIsOpenData {K F : Type} [Field K] [Field F] (z : PointImpl K F) : Prop :=
  ∀ f ∈ z.A, z.val f ≠ 0 → f⁻¹ ∈ z.A

structure EtaleCoordinates : Type 1 extends FieldCharZeroCharZeroContractionData where
  γ : Type
  ι : Type
  [primesInProof_27 : Fintype γ]
  [primesInProof_28 : Fintype ι]
  c : γ → K
  w : ι → K
  m : ℕ
  j : Fin m → γ
  z : PointImpl K ℚ
  isLocal : SubmonoidEtaleCoordinatesIsOpenData z
  mem : (∀ k, c k ∈ z.A) ∧ (∀ l, w l ∈ z.A) ∧ ∀ i, T i ∈ z.A

attribute [instance] EtaleCoordinates.primesInProof_27 EtaleCoordinates.primesInProof_28

namespace EtaleCoordinates
variable (X : EtaleCoordinates)

def y : Fin X.m ⊕ Fin X.s → X.K := Sum.elim (X.c ∘ X.j) X.T

def CardNatAbsCondition (g : ℕ) : Prop := SizedImpl g X.toFieldCharZeroCharZeroContractionData X.y X.c X.w

def row {κ : Type} (v : κ → Derivation ℚ X.K X.K) (f : X.K) : κ → ℚ := fun a => X.z.val (v a f / f)

end EtaleCoordinates

variable (G G' : ℕ → ℕ)

end Arithmetic.V.EffectiveLogDerivatives

end

end

section

noncomputable section
namespace Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition
open AbcStatement NumberField MvPolynomial Arithmetic.V.EffectiveForm
open Fintype (card)
variable (G G' : ℕ → ℕ)

def subst {π ι F : Type} [CommRing F] (p : π → F) (f : MvPolynomial (π ⊕ ι) ℤ) : MvPolynomial ι F :=
  aeval (Sum.elim (fun k => C (p k)) X) f

def CharZeroPointCondition : Prop := ∀ (K F π ι : Type) [Field K] [CharZero K] [Field F] [CharZero F]
    [Fintype ι] (z : PointImpl K F)
  (p : π → K) (T : Finset ι) (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (x : ι → F), (∀ k, p k ∈ z.A) →
  Subfield.closure (z.A : Set K) = ⊤ → AevalPderivCondition T (fun i => subst (z.val ∘ p) (ρ i)) x →
    ∃ (K' : Type) (_ : Field K') (_ : Algebra K K') (x' : ι → K') (z' : PointImpl K' F), SubmonoidEtaleCoordinatesIsOpenData z' ∧
      (∀ f ∈ z.A, algebraMap K K' f ∈ z'.A ∧ z'.val (algebraMap K K' f) = z.val f) ∧
      (∀ i, x' i ∈ z'.A ∧ z'.val (x' i) = x i) ∧
          (∀ i ∉ T, aeval (Sum.elim (algebraMap K K' ∘ p) x') (ρ i) = 0) ∧
      (AlgebraicIndependent K fun t : T => x' t) ∧ IntermediateField.adjoin K (Set.range x') = ⊤

end Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition

end

end
