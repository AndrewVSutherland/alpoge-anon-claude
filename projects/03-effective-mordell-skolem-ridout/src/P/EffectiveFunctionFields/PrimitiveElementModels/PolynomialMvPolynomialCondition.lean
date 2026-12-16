module

public import P.EffectiveFunctionFields.PrimitiveElementModels.ValuationConditionArithmetic2

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.ThetaNullHeight.ValuationConditionArithmetic.ValuationConditionArithmetic_2

open MvPolynomial Arithmetic.V.EffectiveForm Fintype Arithmetic.EffectiveAlgebra

def ValuationConditionArithmetic_3 : Prop := ∀ G, ValuationCondition G → Arithmetic.AbelianHeights.ThetaNullHeight.BallEtaleSizedIteratesData G → ∀ (E : FieldCharZeroCharZeroQuotData) (s : ℕ)
  (F : Polynomial (MvPolynomial E.τ ℤ)) (Y : E.K) (κ : Type) [Fintype κ] (x : κ → E.K),
  card E.τ ≤ s → card κ ≤ s → F.Monic → NatDegreeBoundedDegreeCondition s F →
  (∀ P : Polynomial (MvPolynomial E.τ ℤ), P.eval₂ (aeval E.y).toRingHom Y = 0 ↔ F ∣ P) →
  (∀ l, x l ∈ gen (fun o : Option E.τ => o.elim Y E.y) ∧
    IsIntegral (subalgebraInProof_16 fun o : Option E.τ => o.elim Y E.y) (x l) ∧ AlgOfSize s E.y (x l)) →
  ∃ (N : ℕ) (P W : κ → Polynomial (MvPolynomial E.τ ℤ)), 0 < N ∧ N ≤ G^[40] s ∧
    F.resultant F.derivative F.natDegree (F.natDegree - 1) ≠ 0 ∧
    ∀ l, NatDegreeBoundedDegreeCondition (G^[40] s) (P l) ∧ NatDegreeBoundedDegreeCondition (G^[40] s) (W l) ∧ (W l).Monic ∧
      (P l).eval₂ (aeval E.y).toRingHom Y =
        (N : E.K) * aeval E.y (F.resultant F.derivative F.natDegree (F.natDegree - 1)) * x l ∧
      (W l).eval₂ (aeval E.y).toRingHom ((N : E.K) * x l) = 0

def CharZeroGenCondition_2 : Prop := ∀ (K : Type) [Field K] [CharZero K] (ι μ : Type) (w : ι → K) (v : μ → K),
  (∀ l, w l ∈ subalgebraInProof_16 v) → (∀ k, v k ∈ gen w ∧ IsIntegral (subalgebraInProof_16 w) (v k)) →
  (∀ x ∈ gen w, IsIntegral (subalgebraInProof_16 w) x → x ∈ subalgebraInProof_16 v) → IsIntegrallyClosed (subalgebraInProof_16 v)

def PolynomialMvPolynomialCondition_23 : Prop := ∀ (σ : Type) (s wt : ℕ) (F : Polynomial (MvPolynomial σ ℤ)), F.Monic →
  NatDegreeBoundedDegreeCondition s F → (∀ i ≤ F.natDegree, (F.coeff i).IsHomogeneous ((F.natDegree - i) * wt)) →
  (F.resultant F.derivative F.natDegree (F.natDegree - 1)).IsHomogeneous (F.natDegree * (F.natDegree - 1) * wt) ∧
    Bounded (8 * s ^ 2) (F.resultant F.derivative F.natDegree (F.natDegree - 1))

end Arithmetic.AbelianHeights.ThetaNullHeight.ValuationConditionArithmetic.ValuationConditionArithmetic_2
