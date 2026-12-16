import P.ShafarevichVarieties.HermiteMinkowskiFiniteness.MonodromyEvalConditionGenerationData
import P.ShafarevichVarieties.HermiteMinkowskiFiniteness.CoeffEqSupport

set_option autoImplicit false
open Polynomial
namespace SmoothHypersurfaces

theorem denomRootSetMap : EvalCondition_6 → RatFuncIsAlgClosureCondition := by
  intro finsuppAntidiagIffDegree k Ω _ _ _ _ _ _ _ T hT
  have hS : (⋃ t ∈ T, t.denom.rootSet ℂ).Finite := hT.biUnion fun t _ => rootSet_finite _ _
  obtain ⟨s, hs⟩ := finsuppAntidiagIffDegree _ hS
  refine ⟨s, fun M _ _ hM => ?_⟩
  letI : Algebra k[X] M := ((algebraMap (RatFunc k) M).comp (algebraMap k[X] (RatFunc k))).toAlgebra
  haveI : IsScalarTower k[X] (RatFunc k) M := IsScalarTower.of_algebraMap_eq' rfl
  haveI : IsScalarTower k k[X] M := IsScalarTower.of_algebraMap_eq fun c =>
    (IsScalarTower.algebraMap_apply k (RatFunc k) M c).trans
      (congrArg (algebraMap (RatFunc k) M) (IsScalarTower.algebraMap_apply k k[X] (RatFunc k) c))
  obtain ⟨B, _, _, ρ, x, h1, h2, h3, h4⟩ := IsInvariantOfIsGaloisExistsAlgTheory.valuationIdentity_6 k M
  obtain ⟨g, hg⟩ := hs k B _ ρ x ⟨h1, h2, fun φ g hφ h => (h3 φ g h).elim id fun ⟨O, oneMemPow, powBoundInProof⟩ =>
    hM O (fun t ht => oneMemPow t fun e => hφ (Set.mem_iUnion₂.2 ⟨t, ht, (mem_rootSet_of_ne t.denom_ne_zero).2 e⟩)) g powBoundInProof⟩
  refine ⟨g, fun y hy => ?_⟩
  obtain ⟨b, q, μ, q0, m1, prodEqMul, maxLeMaxRightMap, modelInProof⟩ := h4 y
  obtain ⟨p, hp⟩ := hg b fun i => maxLeMaxRightMap _ (hy i)
  have := IsInvariantOfIsGaloisExistsAlgTheory.coeffEqSupport k Ω _ hS μ m1 p (fun t ht => by
    obtain ⟨φ, e1, e2⟩ := hp t ht
    have h := modelInProof φ
    rwa [e1, e2] at h) ((q • y : M) : Ω) ((IntermediateField.minpoly_eq (q • y : M)).symm.trans prodEqMul)
  have e : (y : Ω) = q⁻¹ • ((q • y : M) : Ω) := (inv_smul_smul₀ q0 (y : Ω)).symm
  rw [e]
  exact (intermediateFieldRatFunc_2 k Ω).smul_mem this

end SmoothHypersurfaces
