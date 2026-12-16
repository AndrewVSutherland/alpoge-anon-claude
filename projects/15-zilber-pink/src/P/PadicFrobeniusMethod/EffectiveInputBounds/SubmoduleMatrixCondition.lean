import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.WeightSupportedMatrices.MvPowerSeriesTop

set_option autoImplicit false
namespace PureShimuraBounds.EffectiveWitnesses
open PureShimura PureShimura.PowerSeriesExpansions PureShimuraBounds.Y
def SubmoduleMatrixCondition_15 [MvPolynomialCarrier_2] : Prop := ∀ {D : Dt} {C : D.BaseBaseIsAlgebraicYData} (s : PadicFrobenius.submoduleInProof_7) {K N} (g : matrixInProof_3.DomIsDomainIsUnitSubringData C s.s K N) [FiniteDimensional ℚ K] {ζ : ℂ}, IsAlgebraic ℚ ζ →
  let S := (subringInProof_5 C).depGt ((subringInProof_5 s).depGt ((subringInProof_5 g).depGt (subringInProof_5 ζ)))
  matrixInProof_7 S (mvPolynomialInProof_3 1) subringInProof_5 fun n : ℕ => matrixInProof_7 S (mvPolynomialInProof_3 1) subringInProof_5 fun c : ℕ => ∃ r : Fin n → g.R,
    (∀ S : Subring g.R, (∀ i, r i ∈ S) → ∀ a, a ∈ S) ∧ ∀ x y E k η, g.subringInProof_3 x y E → C.subalgebraInProof k y →
      C.DerivationMvPolynomialCondition k y η → ∃ k' : H.snocLast, k ≤ k' ∧ FiniteDimensional ℚ k' ∧ Module.finrank ℚ k' ≤ c * Module.finrank ℚ k ∧
        ∀ i : Option _, i.elim ζ (x ∘ r) ∈ k' ∧ TrdegGeneralTypeCondition (c * (η + 1)) (i.elim ζ (x ∘ r))
end PureShimuraBounds.EffectiveWitnesses
