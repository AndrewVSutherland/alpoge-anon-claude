import P.FunctionFieldValuations.GaussValuationExtensions.ContractDataAtlasLocContractData

noncomputable section
namespace Arithmetic.FunctionFieldValuations.ApproxAbelTheory
open AlgebraicFunctionFields.V

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [submoduleInProof_4 k F]

theorem rangeInclusion {D : Dv k F} (hD : 2 * (genusImpl k F : ℤ) - 1 ≤ D.degree) :
    (canonicalHeights_2 D : ℤ) + genusImpl k F = D.degree + 1 := by
  obtain ⟨ω, W, hW⟩ := valuationSubringIdentity_2 (k := k) (F := F)
  have c := hW.canonInProof
  obtain ⟨t, ht, -⟩ := submoduleInProof_4.ex (k := k) (F := F)
  have d := c.asIdealEqP.1
  have z : canonicalHeights_2 (W - D) = 0 := by
    have : (W - D).degree < 0 := by simp; omega
    rw [canonicalHeights_2, (OfSubmoduleQuotientExpEqOneTheory.submonoidEnd.mk ht).botIdentity_4 this]
    simp
  have := c D
  rw [z] at this
  simpa using this

theorem approx {D E : Dv k F} (hE : E ≤ D) (h : 2 * (genusImpl k F : ℤ) - 1 ≤ E.degree) {α : valuationSubringInProof k F → F}
    (hα : α ∈ AdImpl D) : ∃ x ∈ pImpl D, (α - fun _ => x) ∈ AdImpl E := by
  have top := submoduleEqTop_20 (rangeInclusion h)
  have m : (⟨α, D, hα⟩ : submoduleValuationSubring k F) ∈ submoduleInProof_160 E := top ▸ Submodule.mem_top
  obtain ⟨f, hf⟩ := submoduleIffSub.1 m
  refine ⟨f, ?_, hf⟩
  change (fun _ => f) ∈ AdImpl D
  have e : (fun _ => f) = α - (α - fun _ => f) := by abel
  rw [e]
  exact sub_mem hα (withZeroExpLeExpLe_2 hE hf)

end Arithmetic.FunctionFieldValuations.ApproxAbelTheory

namespace Arithmetic.FunctionFieldValuations

theorem rangeInclusionApprox (_h : ContractData_9) : ExpSymSubmoduleValuationSubringData := by
  intro K L _ _ _ _ _ _
  exact ⟨fun D hD => ApproxAbelTheory.rangeInclusion hD, fun D E hE h α hα => ApproxAbelTheory.approx hE h hα⟩

end Arithmetic.FunctionFieldValuations
