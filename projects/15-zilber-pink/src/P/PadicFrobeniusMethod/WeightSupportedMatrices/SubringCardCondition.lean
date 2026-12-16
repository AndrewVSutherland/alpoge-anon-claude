import P.PadicFrobeniusMethod.FrobeniusEigenvalues.IsNilpotentMinpoly

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius
open Matrix Dt

def ExistsSingleSubringCondition_2 : Prop := SubgroupTopCondition_2 fun {D _ p _} e _ => ∀ Λ (Q : Pt e) (Δ : ValuationAlgebraMapNatTraceDualData Λ Q) Z (ρ : ℝ), SubmoduleCondition e.H e.μ Λ Z → (∀ i, e.v.ν (Z i) ≤ ρ) →
  (p : ℝ)⁻¹ ≤ ρ → ρ ^ (p - 1) < (p : ℝ)⁻¹ → ∃ U ev g, U.a ∈ existsSingle D p 3 ∧ subringInProof_13 Q U ∧ Δ.subringInProof_3 ρ U ev g ∧
    AddSubgroupMonoEqZeroOfNegEqZeroOf e.H e.μ (g⁻¹ * (e.C Δ.h * ex e.H Z))
def PrimesLogCondition : Prop := SubgroupTopCondition_2 fun {D C p _} e _ => ∀ (f : ℕ) y y' u, C.SrcTgtCoreConditionToRData (e.v.σ ^ f) y y' u → ∃ u' ∈ existsSingle D p 3, subfieldInProof_3 u u'
def SubringCardCondition_2 : Prop := SubgroupTopCondition_2 fun {D _ p _} e _ => ∀ n₀ M N : ℕ, ∃ B, ∀ γ θ (ι : Type) (s : Finset ι) (P : ι → Pt e)
  (a : ι → FlipCondition D.n (expAevalIdentity p)), SubgroupZModCondition.subringInProof p M → B < s.card → θ ∈ subgroupZMod D p → (∀ i ∈ s, TopIsAlgebraicCondition (P i) γ ∧ KillingFormToSubmoduleCondition (P i) ((P i).existsDetNatAbs θ) ∧ a i ∈ subgroupZMod D p ∧
    (∀ k, IsUnitMvPolynomialCondition n₀ ((a i)⁻¹ * γ ^ k * a i)) ∧ IsUnitMvPolynomialCondition N ((a i)⁻¹ * θ * a i)) → ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ ∃ κ ∈ existsSingle D p M,
      let η := a i * κ * (a j)⁻¹
      η ∈ e.subfieldOneMem ∧ η * γ = γ * η ∧ η * θ = θ * η ∧ KillingFormToSubmoduleCondition ((P i).existsDetNatAbs η) (P j)

end PureShimura.PadicFrobenius
