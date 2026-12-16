module
public import P.EffectiveFaltingsCosets.EffectiveCosetList.NumberFieldMvPolynomialCondition
public import P.EffectiveFaltingsCosets.HypersurfaceApproximation.CorollariesLogCotangentCondition
public import P.EffectiveFaltingsCosets.FiniteRankCosets.MvPolynomialHomogeneousCondition

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Height Module MvPolynomial Arithmetic.V.EffectiveForm

def CardExceptionalCondition (g : ℕ) {E : Type} [Field E] (V : Finset E) : Prop :=
  V.card ≤ g ∧ ∀ t ∈ V, Exceptional g fun _ : Unit => t

def ValuationCoeffTaylorData (g : ℕ) (Φ : Polynomial ℤ) : Prop := Φ.natDegree ≤ g ∧ ∀ i, (Φ.coeff i).natAbs ≤ g

def CharZeroIntermediateFieldCondition (e : ℕ) {ι E Ω : Type} [Field E] [Field Ω] [Algebra E Ω] (W : ι → Ω) (T : Finset ι) (w : ι → E) : Prop :=
  MvPolynomialAevalCondition_3 E W w ∧ ¬ Exceptional e fun t : T => w t

namespace UltrafilterTendstoTendstoCharZero
variable (S : UltrafilterTendstoTendstoCharZero)

def PointSupportMatrixCondition_2 (g : ℕ) (θ : S.k) : Prop :=
  S.GenCardCondition g θ ∧ (∀ b, S.ω.Λ b = ∅) ∧
    ∃ (K₀ : Type) (_ : Field K₀) (_ : Algebra S.k K₀) (_ : Algebra S.E K₀) (_ : IsScalarTower S.k S.E K₀)
      (Z : S.G.Point K₀) (finiteIndexInProof_14 : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K₀) (T₀ : Finset (Fin (S.r + 1))),
      S.AlgebraicIndependentAlgOfSize_2 g Z finiteIndexInProof_14 ζ T₀ ∧ S.supportMatrix Z = Set.univ

structure MvPolynomialIsHomogeneousCondition_6 (g : ℕ) {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
    (P : S.G.Point Ω) (o : Fin (S.r + 1)) (ξ : Fin (S.r + 1) → Ω) (T : Finset (Fin (S.r + 1))) where
  H : AddSubgroup (S.G.Point S.E)
  Q : S.G.Point Ω
  η : Fin (S.r + 1) → Ω
  p : ℕ
  lam : Fin p → Fin S.ω.g → S.E
  n : ℕ
  V : Finset S.E
  sized : S.AlgebraicIndependentAlgOfSize_2 g P o ξ T
  basis : IsTranscendenceBasis S.E fun t : T => ξ t
  hasImpl : S.ω.AevalCondition o η ∧ Q.SrcCompatAevalIffTgtData η ∧ ∀ l, AlgOfSize g (fun t : T => ξ t) (η l)
  hSupportMatrixEqH : S.supportMatrix (P - Q) = H
  sizeIdentity_3 : ∃ o' b T', S.AlgebraicIndependentAlgOfSize_2 g (P - Q) o' b T'
  le : H ≤ S.addSubgroupPoint P
  divisibleImpl : NumberFieldCondition H
  index : 0 < n ∧ n ≤ g ∧ ∀ s ∈ S.addSubgroupPoint P, n • s ∈ H
  constants : CardExceptionalCondition g V ∧ p ≤ g ∧ ∀ i a, lam i a ∈ V
  frame : ∀ v : Fin S.ω.g → S.E,
    (∀ i, ∑ a, lam i a * v a = 0) ↔ ∃ D, S.homogeneousRestrictScalars D P = fun a => algebraMap S.E Ω (v a)
  hValueEqZero_4 : ∀ D : Derivation S.E Ω Ω, (∀ i, ∑ a, lam i a • S.homogeneousRestrictScalars D P a = 0) → ∀ l, D (η l) = 0
  ofBasisInProof : ∀ τ : S.E ≃ₐ[S.k] S.E, (∀ t ∈ V, τ t = t) →
    ∀ x, (x ∈ S.supportMatrix P ↔ S.arithmeticActionImpl τ x ∈ S.supportMatrix P) ∧ (x ∈ H ↔ S.arithmeticActionImpl τ x ∈ H)

end UltrafilterTendstoTendstoCharZero
end Corollaries.LogCotangent
