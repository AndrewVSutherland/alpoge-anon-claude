module
public import P.SmallPlaneModels.DifferentialsAndResidues.FinrankEqGenus

@[expose] public section

noncomputable section

open AlgebraicFunctionFields.V IntermediateField
open scoped WithZero

namespace FunctionFieldDifferentials

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [submoduleInProof_4 k F]

theorem subMembership_29 {x : F} (hx : CoeffSubfieldCondition k x) (D : Dv k F) {α : valuationSubringInProof k F → F}
    (hα : α ∈ submoduleValuationSubring k F)
    (h0 : ∀ h ∈ pImpl (supportValuationSubring k x - D), ∑ᶠ P : valuationSubringInProof k F, existsPresheafStalk k x P (α P * h) = 0) :
    ∃ f : F, (α - fun _ => f) ∈ AdImpl D := by
  classical
  obtain ⟨ω, hω, hres⟩ := valuationSubringIdentity_5 hx
  set W := supportValuationSubring k x
  by_contra hNeInProof
  let α' : submoduleValuationSubring k F := ⟨α, hα⟩
  have hα' : α' ∉ submoduleInProof_160 D := fun h => hNeInProof (submoduleIffSub.1 h)
  obtain ⟨η, hη, hmapImpl⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hα' inferInstance
  have derivationAlgebraicClosure : η ∈ (submoduleInProof_160 D).dualAnnihilator :=
    (Submodule.mem_dualAnnihilator _).2 fun β hβ => by
      have := Submodule.mem_map_of_mem (f := η) hβ
      rwa [hmapImpl, Submodule.mem_bot] at this
  let ω' : Module.Dual k (submoduleValuationSubring k F) := ω ∘ₗ (submoduleValuationSubring k F).subtype.restrictScalars k
  have m : ∀ E, ω' ∈ (submoduleInProof_160 E).dualAnnihilator ↔ E ≤ W := fun E => valueEqZero_537.trans
    ((and_iff_right hω.const).trans
      (Iff.trans ⟨fun a β b => a ⟨β, _, b⟩ b, fun a β => a β⟩ (hω.kill E)))
  obtain ⟨P⟩ : Nonempty (valuationSubringInProof k F) := inferInstance
  have n : ω' ≠ 0 := fun z => by simpa using (m (W + mvPolynomialEqAeval P)).1 (z ▸ zero_mem _) P
  obtain ⟨f, hf⟩ := dualIdentity_2 ((m (D ⊓ W)).2 inf_le_right)
    (Submodule.dualAnnihilator_anti
      (Submodule.comap_mono (sup_le_sup_right (withZeroExpLeExpLe_2 (inf_le_left (a := D))) _)) derivationAlgebraicClosure) n
  have hFLNePolynomial : f ∈ pImpl (W - D) := by
    rcases eq_or_ne f 0 with rfl | pairIdentity
    · exact zero_mem _
    have := dualMemSubmodule (hf ▸ derivationAlgebraicClosure) ((addIff_4 (D := natDegreeBound k f) (inv_ne_zero pairIdentity)).2 (by
      rw [← mulEqEval (inv_ne_zero pairIdentity) pairIdentity, inv_mul_cancel₀ pairIdentity, rangeIff_8.2 ⟨1, map_one _⟩]))
    rw [show dualInProof_5 (dualInProof_5 ω' f) f⁻¹ = ω' from LinearMap.ext fun β => by simp [dualIdentity_3, pairIdentity], m] at this
    rw [addIff_4 pairIdentity, ← add_sub_assoc, sub_nonneg, add_comm]
    exact sub_le_iff_le_add.1 this
  apply hη
  rw [← hf, dualIdentity_3]
  change ω (f • α) = 0
  rw [hres _ ((submoduleValuationSubring k F).smul_mem f hα)]
  simpa [mul_comm] using h0 f hFLNePolynomial

end FunctionFieldDifferentials
