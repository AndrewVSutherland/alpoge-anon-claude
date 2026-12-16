import P.SiegelModularVarieties.LieNormalizers.ClsSubfield
import P.SiegelModularVarieties.LieNormalizers.ToRowsFromRows

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties
open Matrix Complex SiegelModularVarieties Filter Topology Set

theorem detInl (h4 : DetMatrixCondition) (h8Impl : LieSubmoduleSubmoduleCondition_7) : LieMvPolynomialCondition_5 := by
  intro g r 𝔩 T₀ hN
  obtain ⟨D', Φ, Ξ, hC⟩ := h8Impl g r 𝔩 T₀ hN
  have hdetImpl : (vEqZero T₀).det ≠ 0 := (h4 g r T₀ hN.1).1
  have hcol : ∀ a j, vEqZero T₀ a (Sum.inl j) = Matrix.fromRows T₀ 1 a j := fun a j => by
    simp [vEqZero, matrixInProof_37]
  obtain ⟨𝒬, h1, h2⟩ := InstHMulOfFintypeOfMulOfAddCommTheory.vMembership_22 (vEqZero T₀) hdetImpl T₀ hcol hC.op.1 hC.op.2.2.1 Φ Ξ hC.ind hC.analyticAtGtPolynomial hC.op.2.2.2.1
    (fun c hc => by
      obtain ⟨k, hk1Impl, hk2Impl⟩ := hC.rat c hc
      exact ⟨k, hk1Impl, hk2Impl⟩)
    (evalEqCoeff 𝔩 T₀ : Set (Pt (g + r))) (fun Δ => by
      have k := (hC.tan 0 hC.op.2.2.1).2 Δ
      rw [hC.op.2.2.2.1] at k
      exact k)
  refine ⟨𝒬, fun P hP T hT => h1 P hP T (by rw [hC.op.2.2.2.2]; exact hT), fun Δ hΔ => h2 Δ hΔ⟩

end OptimalSubvarieties
