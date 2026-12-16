module
public import P.ThetaNullHeights.SiegelMatrices.ConeCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial

structure ConeConeFrameData.PolynomialCyclotomicExpConeData {g M : ℕ} (T : ConeConeFrameData g M) : Prop where
  hPolynomialIdentity : T.Φ = Polynomial.cyclotomic (8 * M ^ 2) ℤ
  sMembership_2 : ∀ σ : CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M, ArithmeticAbelianHeightsCondition_9 σ → expInProof_16 M σ ≠ 0 →
    ∃ k, T.ρ (T.ch k) = algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (expInProof_16 M σ).1
  hMulMemCone : ∀ f : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ, T.ch T.k₂ * f ∈ T.cone.I ⊔ Ideal.span {T.ch T.k₁} →
    ∃ n : ℕ, 0 < n ∧ C (n : ℤ) * f ∈ T.cone.I ⊔ Ideal.span {T.ch T.k₁}

end Arithmetic.AbelianHeights
