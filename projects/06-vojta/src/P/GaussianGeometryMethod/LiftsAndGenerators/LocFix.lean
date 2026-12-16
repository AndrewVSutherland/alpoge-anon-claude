import P.GaussianGeometryMethod.LiftsAndGenerators.ArithmeticAllDegreesFormCondition
import P.Framework.GaussianModelRealization.PartitionPaths.Renaming
import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2
import P.Framework.SubmoduleSystems.CAT0Geometry.PriorityNormedAddCommGroup

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction IsCompleteCAT0
open ArithmeticProofFramework.ResidueGeometry (pairVariables SameLaw)

namespace SubmoduleLocCondition_4
variable {Γ : Type}
theorem allInjEq {E₁ E₂ E₃ E₄ : MixedSampleSpace → Γ} (h : Indep (pairVariables E₄ E₃) (pairVariables E₂ E₁)) (indepInProof_50 : Indep E₄ E₃) (h₂₁ : Indep E₂ E₁)
    (l : SameLaw E₃ E₁) : SameLaw (pairVariables (pairVariables E₄ E₃) (pairVariables E₂ E₁)) (pairVariables (pairVariables E₄ E₁) (pairVariables E₂ E₃)) := by
  have all : ∀ a b c d : Γ, eventProbability (fun ω => (E₄ ω = a ∧ E₃ ω = b) ∧ E₂ ω = c ∧ E₁ ω = d) =
      eventProbability (fun ω => E₄ ω = a) * eventProbability (fun ω => E₁ ω = b) * (eventProbability (fun ω => E₂ ω = c) * eventProbability fun ω => E₁ ω = d) := fun a b c d => by
    have e := h.2.2 (a, b) (c, d)
    simp only [Prod.mk.injEq] at e
    rw [e, indepInProof_50.2.2, h₂₁.2.2, l b]
  rintro ⟨⟨a, b⟩, c, d⟩
  simp only [Prod.mk.injEq]
  refine (all a b c d).trans (Eq.trans ?_ ((all a d c b).symm.trans (ResidueGeometry.ExportDependsOnTheory.propextSubmoduleEq fun ω => by tauto)))
  ring

theorem eIdentity (g : subgroupEquiv) (E : MixedSampleSpace → Γ) : moveVar g⁻¹ (moveVar g E) = E :=
  funext fun ω => congrArg E (g.1.symm_apply_apply ω)
end SubmoduleLocCondition_4
open SubmoduleLocCondition_4

theorem locFix : HeightTransferCondition_19 := by
  intro K _ W Γ E x δ loc fix cardBound
  have statement_eq_proof_type : ∀ a b : subgroupEquiv, moveVar a E = moveVar b E → a • x = b • x := fun a b e => by
    have := fix (b⁻¹ * a) ((congrArg (moveVar b⁻¹) e).trans (eIdentity b E))
    rwa [mul_smul, inv_smul_eq_iff] at this
  have matrixInProof_15 : ∀ a b : subgroupEquiv, Indep (moveVar a E) (moveVar b E) → dist (b • x) (a • x) ≤ δ := fun a b h => by
    have h' := h.locInProof b⁻¹
    rw [eIdentity] at h'
    have := cardBound (b⁻¹ * a) h'
    rwa [← _root_.dist_smul b, mul_smul, smul_inv_smul] at this
  refine ⟨fun h => ?_, fun g g' h₂₁ h => ?_⟩
  · obtain ⟨I, hE, hh⟩ := ResidueGeometry.ExportDependsOnTheory.existsDependsOn loc (loc.locInProof h)
    obtain ⟨g, I', disjointSpan, elimNeZero⟩ := ResidueGeometry.existsDisjoint I ∅
    rw [Finset.union_empty] at disjointSpan
    have hg := elimNeZero.dependsOnInProof_4 (Finset.disjoint_empty_left _) (Z := E) (by rwa [Finset.empty_union])
    rw [Finset.empty_union] at hg
    have d₁ := cardBound g (ResidueGeometry.indepInProof hg hE disjointSpan)
    have d₂ := matrixInProof_15 g h (ResidueGeometry.indepInProof hg hh disjointSpan)
    linarith [dist_triangle_right x (h • x) (g • x)]
  · have h' : Indep (pairVariables (moveVar (g' * g) E) (moveVar g' E)) (pairVariables (moveVar g E) E) := h
    have hDistEqMono : dist x (g' • x) ≤ δ :=
      cardBound g' (h'.mono (ResidueGeometry.ExportDependsOnTheory.submoduleInjective_2 _ _) (ResidueGeometry.ExportDependsOnTheory.submoduleInjective_2 _ _))
    have hDistEqMatrix : dist (g • x) ((g' * g) • x) ≤ δ :=
      matrixInProof_15 _ g (h'.mono (ResidueGeometry.ExportDependsOnTheory.submoduleInjective _ _) (ResidueGeometry.ExportDependsOnTheory.submoduleInjective _ _))
    obtain ⟨γ, hγ⟩ := ResidueGeometry.conj' (h'.1.evalEqZero h'.2.1) (((loc.locInProof (g' * g)).evalEqZero loc).evalEqZero ((loc.locInProof g).evalEqZero (loc.locInProof g')))
      (allInjEq h' (h₂₁.locInProof g') h₂₁ (ResidueGeometry.ExportDependsOnTheory.locInProof_6 loc g'))
    have e₄ : γ • (g' * g) • x = (g' * g) • x :=
      (mul_smul γ _ x).symm.trans (statement_eq_proof_type _ _ (funext fun ω => congrArg (·.1.1) (congrFun hγ ω)))
    have e₃ : γ • g' • x = x :=
      (mul_smul γ _ x).symm.trans (fix _ (funext fun ω => congrArg (·.1.2) (congrFun hγ ω)))
    have e₂ : γ • g • x = g • x := (mul_smul γ _ x).symm.trans (statement_eq_proof_type _ _ (funext fun ω => congrArg (·.2.1) (congrFun hγ ω)))
    have e₁ : γ • x = g' • x := statement_eq_proof_type _ _ (funext fun ω => congrArg (·.2.2) (congrFun hγ ω))
    have box : ∀ (a : subgroupEquiv) (y z : W.M.F), a • (y ⊞₂ z) = a • y ⊞₂ a • z := W.subgroupEquivNatAbsEq_2
    have diag : dist (g' • x ⊞₂ g • x) (x ⊞₂ (g' * g) • x) = dist (x ⊞₂ g • x) (g' • x ⊞₂ (g' * g) • x) := by
      rw [← _root_.dist_smul γ (x ⊞₂ g • x), box, box, e₁, e₂, e₃, e₄]
    have left : ∀ z : W.M.F, dist (x ⊞₂ z) (g' • x ⊞₂ z) ≤ δ := fun z =>
      (distBound _ _ _ _).trans (by rwa [dist_self, add_zero])
    have right : ∀ y : W.M.F, dist (y ⊞₂ g • x) (y ⊞₂ (g' * g) • x) ^ 2 ≤ δ ^ 2 := fun y =>
      pow_le_pow_left₀ dist_nonneg ((distBound _ _ _ _).trans (by rwa [dist_self, zero_add])) 2
    have δ0 : 0 ≤ δ := dist_nonneg.trans hDistEqMono
    have q := distBound_4 (x ⊞₂ g • x) (g' • x ⊞₂ g • x) (x ⊞₂ (g' * g) • x) (g' • x ⊞₂ (g' * g) • x)
    have prod := mul_le_mul (left (g • x)) (left ((g' * g) • x)) dist_nonneg δ0
    rw [box, ← mul_smul]
    refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
    rw [mul_pow, Real.sq_sqrt zero_le_two]
    rw [diag] at q
    linarith [right x, right (g' • x)]

end Arithmetic.AllDegreesForm.GaussianGeometryMethod
