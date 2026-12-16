import P.SiegelModularVarieties.LieNormalizers.LieNormalizer
import P.SiegelModularVarieties.LieNormalizers.CastAddNatAdd
import P.SiegelModularVarieties.UniformizingMaps.AnalyticAt
set_option autoImplicit false

noncomputable section
namespace OptimalSubvarieties.LieSubmoduleSubmoduleCondition_5
open Matrix Complex SiegelModularVarieties
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem andCongrRightCharpolyIdentityEq : PrimrecConstCondition (EEImpl g r) = detEqUniv g r := Set.ext fun T => and_congr_right' (by rw [mulEqSubmatrix_4])
theorem charpolyIdentity_2 (T : Pt (g + r)) : vEqZero T = finrankIdentity (EEImpl g r * (EEImpl g r)ᵀ) T :=
  depIdentity_6 T _ (fun _ i => by simp) fun _ j => by simp [low]
theorem matrixIdentity_28 (𝔨 : Lie (g + r)) (T : Pt (g + r)) : {T' ∈ PrimrecConstCondition (EEImpl g r) | -I • grImpl T' - -I • grImpl T ∈ aevalIdentity_2 𝔨} = OptimalSubvarieties.submoduleSubmodule 𝔨 T := by
  rw [andCongrRightCharpolyIdentityEq]
  exact Set.ext fun T' => and_congr_right' (by rw [← smul_sub, Submodule.smul_mem_iff _ (neg_ne_zero.2 I_ne_zero)]; rfl)

theorem lieAevalIdentity (addLePow_2 : GrpOverDetCondition) (modelInProof : DetMatrixCondition) (sizeInProof : LieIntegralBoundCondition) : LieSubmoduleSubmoduleCondition_7 := by
  intro g r 𝔩 T h
  have e : ∀ (𝔨 : Lie (g + r)) T, evalEqCoeff 𝔨 T = (aevalIdentity_2 𝔨).map (ev T) := evalEqElim
  have m : ∀ 𝔨 : Lie (g + r), OptimalSubvarieties.minpolyIdentity 𝔨 T = Module.finrank ℂ ((aevalIdentity_2 𝔨).map (ev T)) := fun 𝔨 =>
    congrArg (fun U : Submodule ℂ (Pt (g + r)) => Module.finrank ℂ U) (evalEqElim 𝔨 T)
  obtain ⟨D, Φ, Ξ, a, b, c, d, f, s⟩ := chartImpl addLePow_2 mulEqOne_83 starRingEndIdentity_11 SequenceOfBlowupsCondition.hfInProof SequenceOfBlowupsCondition.analyticAtMemSingleton (H := fun T => -I • grImpl T)
    (fun T t => by
      have := (modelInProof g r T (andCongrRightCharpolyIdentityEq.le t)).1
      rw [← charpolyIdentity_2]
      exact ⟨this.isUnit, subsemiringDepEqMul this⟩) (andCongrRightCharpolyIdentityEq.ge h.1) (valuationLtOne h.2.2) (matrixIsSymm_7 (fun A a => (h.2.1 A a).1) h.1.1) (m 𝔩)
  rw [matrixIdentity_28] at a
  rw [← charpolyIdentity_2] at d
  refine ⟨D, Φ, Ξ, a, b, c, d, by simpa only [e] using f, fun 𝔨 k => (s _ (valuationLtOne k.2.2)).imp fun U u => ?_⟩
  have i := (sizeInProof g r).1 {𝔩, 𝔨}
  rw [sInf_pair, iInf_pair] at i
  rw [m (𝔩 ⊓ 𝔨), e 𝔨, ← matrixIdentity_28 𝔨, show aevalIdentity_2 (𝔩 ⊓ 𝔨) = aevalIdentity_2 𝔩 ⊓ aevalIdentity_2 𝔨 from i]
  exact u

end OptimalSubvarieties.LieSubmoduleSubmoduleCondition_5
