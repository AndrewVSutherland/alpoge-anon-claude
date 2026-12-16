module
public import P.SmallPlaneModels.DifferentialsAndResidues.SubMembership
public import P.SmallPlaneModels.DifferentialsAndResidues.ValueEqZero

@[expose] public section

noncomputable section

open AlgebraicFunctionFields.V FunctionFieldDifferentials Polynomial IntermediateField
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [submoduleInProof_4 k F]

variable (k) in
def valuationSubringInProof_13 (x : F) (α : valuationSubringInProof k F → F) : k := ∑ᶠ P : valuationSubringInProof k F, existsPresheafStalk k x P (α P)

theorem mulMembership_78 {α β : valuationSubringInProof k F → F} (hα : α ∈ submoduleValuationSubring k F) (hβ : β ∈ submoduleValuationSubring k F) : α * β ∈ submoduleValuationSubring k F := by
  obtain ⟨D, hD⟩ := hα
  obtain ⟨E, hE⟩ := hβ
  exact ⟨D + E, fun P => by
    simpa [map_mul, WithZero.exp_add] using mul_le_mul' (hD P) (hE P)⟩

theorem powMembership_16 {α : valuationSubringInProof k F → F} (hα : α ∈ submoduleValuationSubring k F) (n : ℕ) : α ^ n ∈ submoduleValuationSubring k F := by
  induction n with
  | zero => rw [pow_zero]; exact smulDefSmulMemMem 1
  | succ n ih => simpa [pow_succ] using mulMembership_78 ih hα

theorem smulMemMem_2 {α : valuationSubringInProof k F → F} (hα : α ∈ submoduleValuationSubring k F) (c : k) : c • α ∈ submoduleValuationSubring k F := by
  obtain ⟨D, hD⟩ := hα
  exact ⟨D, (AdImpl D).smul_mem c hD⟩

theorem finsuppOnFinsetMem {α : valuationSubringInProof k F → F} (h : {P : valuationSubringInProof k F | ¬ P.1 (α P) ≤ 1}.Finite) :
    α ∈ submoduleValuationSubring k F := by
  classical
  refine ⟨Finsupp.onFinset h.toFinset
    (fun P => if P ∈ h.toFinset then WithZero.log (P.1 (α P)) else 0)
    (fun P hP => by by_contra hc; exact hP (ite_eq_right hc)), fun P => ?_⟩
  rw [Finsupp.onFinset_apply]
  split_ifs with hP
  · have hS : ¬ P.1 (α P) ≤ 1 := by simpa using hP
    have h0 : P.1 (α P) ≠ 0 := fun e => hS (e ▸ zero_le)
    rw [WithZero.exp_log h0]
  · have hS : P.1 (α P) ≤ 1 := by simpa using hP
    simpa using hS

variable {x : F} (hx : CoeffSubfieldCondition k x)
include hx

private theorem valuationSubringIdentity_2 : ∃ ω : (valuationSubringInProof k F → F) →ₗ[k] k, ValuationSubringConstKillKData ω (supportValuationSubring k x) ∧
    ∀ α ∈ submoduleValuationSubring k F, valuationSubringInProof_13 k x α = ω α := by
  obtain ⟨ω, hW, hω⟩ := valuationSubringIdentity_5 hx
  exact ⟨ω, hW, fun α hα => (hω α hα).symm⟩

theorem valuationSubringIdentity_10 {α β : valuationSubringInProof k F → F} (hα : α ∈ submoduleValuationSubring k F) (hβ : β ∈ submoduleValuationSubring k F) :
    valuationSubringInProof_13 k x (α + β) = valuationSubringInProof_13 k x α + valuationSubringInProof_13 k x β := by
  obtain ⟨ω, -, hω⟩ := valuationSubringIdentity_2 hx
  rw [hω _ (add_mem hα hβ), hω _ hα, hω _ hβ, map_add]

theorem valuationSubringIdentity_14 {α : valuationSubringInProof k F → F} (hα : α ∈ submoduleValuationSubring k F) (c : k) :
    valuationSubringInProof_13 k x (c • α) = c * valuationSubringInProof_13 k x α := by
  obtain ⟨ω, -, hω⟩ := valuationSubringIdentity_2 hx
  rw [hω _ (smulMemMem_2 hα c), hω _ hα, map_smul, smul_eq_mul]

theorem valuationSubringIdentity_6 {α β : valuationSubringInProof k F → F} (hα : α ∈ submoduleValuationSubring k F) (hβ : β ∈ submoduleValuationSubring k F) :
    valuationSubringInProof_13 k x (α - β) = valuationSubringInProof_13 k x α - valuationSubringInProof_13 k x β := by
  obtain ⟨ω, -, hω⟩ := valuationSubringIdentity_2 hx
  rw [hω _ (sub_mem hα hβ), hω _ hα, hω _ hβ, map_sub]

theorem valuationSubringIdentity_11 {ι : Type} (s : Finset ι) {α : ι → valuationSubringInProof k F → F} (hα : ∀ i ∈ s, α i ∈ submoduleValuationSubring k F) :
    valuationSubringInProof_13 k x (∑ i ∈ s, α i) = ∑ i ∈ s, valuationSubringInProof_13 k x (α i) := by
  obtain ⟨ω, -, hω⟩ := valuationSubringIdentity_2 hx
  rw [hω _ (Submodule.sum_mem _ hα), map_sum]
  exact Finset.sum_congr rfl fun i hi => (hω _ (hα i hi)).symm

theorem valuationSubringEqZero (f : F) : valuationSubringInProof_13 k x (fun _ => f) = 0 := by
  obtain ⟨ω, hW, hω⟩ := valuationSubringIdentity_2 hx
  rw [hω _ (smulDefSmulMemMem f), hW.const]

theorem valuationSubringEqZero_2 {α : valuationSubringInProof k F → F} (hα : α ∈ AdImpl (supportValuationSubring k x)) :
    valuationSubringInProof_13 k x α = 0 := by
  obtain ⟨ω, hW, hω⟩ := valuationSubringIdentity_2 hx
  rw [hω _ ⟨_, hα⟩]
  exact (hW.kill _).2 le_rfl α hα

theorem valuationSubringIdentity_17 {t : F} (ht : CoeffSubfieldCondition k t) (α : valuationSubringInProof k F → F) :
    valuationSubringInProof_13 k t α = valuationSubringInProof_13 k x (derivationRatFunc k x t • α) := by
  unfold valuationSubringInProof_13
  refine finsum_congr fun P => ?_
  rw [mulIdentity_141 hx ht P, Pi.smul_apply, smul_eq_mul, mul_comm]

theorem valuationSubringIdentity_13 {α : valuationSubringInProof k F → F} (hα : α ∈ submoduleValuationSubring k F) :
    ∃ φ : F →ₗ[k] k, ∀ h : F, φ h = valuationSubringInProof_13 k x (h • α) := by
  obtain ⟨ω, -, hω⟩ := valuationSubringIdentity_2 hx
  refine ⟨ω ∘ₗ LinearMap.smulRight (LinearMap.id : F →ₗ[k] F) α, fun h => ?_⟩
  rw [hω _ ((submoduleValuationSubring k F).smul_mem h hα)]
  rfl

theorem subMembership_19 (B : Dv k F) {α : valuationSubringInProof k F → F} (hα : α ∈ submoduleValuationSubring k F)
    (h0 : ∀ h ∈ pImpl (supportValuationSubring k x - B), valuationSubringInProof_13 k x (h • α) = 0) :
    ∃ f : F, (α - fun _ => f) ∈ AdImpl B := by
  refine subMembership_29 hx B hα fun h hh => ?_
  simpa [valuationSubringInProof_13, mul_comm] using h0 h hh

end Arithmetic.CurveReduction
