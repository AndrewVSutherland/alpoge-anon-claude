import P.FunctionFieldValuations.GaussValuationExtensions.ContractDataAtlasLocContractData
import P.FunctionFieldValuations.GaussValuationExtensions.Mono

noncomputable section
namespace Arithmetic.FunctionFieldValuations
open Polynomial IntermediateField Module AevalAevalYSubringTheory
open scoped Polynomial.Bivariate

theorem unfoldCoeffIff (_h : ContractData_4) : ValuationSubringSubringCondition := by
  unfold ValuationSubringSubringCondition IsAlgClosedCharZeroCondition_9
  intro K L _ _ _ _ _ _ m Q R c hc
  have hG : c.G ∈ T R := coeffIff.2 fun i j => (hc.coeff i j).1
  have hh : c.h ∈ T R := coeffIff.2 fun i j => (hc.coeff i j).2
  have n0 : c.G.natDegree ≠ 0 := by rw [hc.degree]; exact (finrankPos_5 c hc.monic hc.degree hc.root).ne'
  have hst : ({c.φ, c.z} : Set L) ⊆ {c.φ, c.z, (c.val c.h)⁻¹} :=
    Set.insert_subset_insert (Set.singleton_subset_iff.2 (Set.mem_insert _ _))
  have ht : ({c.φ, c.z, (c.val c.h)⁻¹} : Set L) ⊆ insert (c.val c.h)⁻¹ {c.φ, c.z} := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    tauto
  have hinv : (c.val c.h)⁻¹ ∈ ({c.φ, c.z, (c.val c.h)⁻¹} : Set L) := by simp
  refine ⟨rootsIffNatDegree c hc.tr hc.monic hc.degree hc.root hc.top,
    derivativeNeZero_5 c hc.tr hc.monic hc.degree hc.root hc.top, fun y => ⟨fun hy => ?_, ?_⟩,
    fun y => genIff_4 hst (aevalAevalMemGen c hh) hc.ne hinv ht y, ?_⟩
  · obtain ⟨p, hp, rfl⟩ := aevalAevalEqA c hy
    obtain ⟨r, hr, hd, e⟩ := reduce c hc.monic hc.root hG hp
    exact ⟨r, hd, coeffIff.1 hr, e⟩
  · rintro ⟨p, -, hp, rfl⟩
    exact aevalAevalMemGen c (coeffIff.2 hp)
  · intro R' _ _ hR
    apply algebraMapIdentity_171 R R' hR
    have hA : IsHomogeneousEvalCondition_4 R R' hR {c.φ, c.z} := repGen R R' hR _ (mono c) (fun p => addGtMonomial c p)
      (fun y hy => algebraMapIdentity_197 c hc.monic hc.root hG n0 hy) (linearIndependentMono c hc.tr hc.monic hc.degree hc.root hc.top)
    exact tensorProductAlgHom R R' hR (genBound_2 le_rfl hst) hA (aevalAevalMemGen c hh) hc.ne (genMembership hinv)
      (fun y hy => (genIff_4 hst (aevalAevalMemGen c hh) hc.ne hinv ht y).1 hy)

end Arithmetic.FunctionFieldValuations
