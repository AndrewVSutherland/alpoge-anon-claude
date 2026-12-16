import P.GaussianGeometryMethod.LiftsAndGenerators.LocFix
import P.GaussianGeometryMethod.LiftsAndGenerators.MemInterDependsOn

noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction IsCompleteCAT0 SubmoduleLocCondition_4
open ArithmeticProofFramework.ResidueGeometry (pairVariables submoduleSize)
open ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory (submoduleInjective submoduleInjective_2 submoduleInjectiveSubmodule)

theorem exchangeInd : HeightTransferCondition_53 := by
  intro exchange K _ W Γ E I₀ x δ ind fix cardBound
  classical
  have loc := ind.1
  have statement_eq_proof_type : ∀ a b : subgroupEquiv, DifferentiableOnIccCondition I₀ a → DifferentiableOnIccCondition I₀ b → moveVar a E = moveVar b E → a • x = b • x := fun a b isNonarchimedeanFactorial cardFactorial e => by
    have := fix (b⁻¹ * a) (cardFactorial.fderivIdentity.mul isNonarchimedeanFactorial) ((congrArg (moveVar b⁻¹) e).trans (eIdentity b E))
    rwa [mul_smul, inv_smul_eq_iff] at this
  have matrixInProof_15 : ∀ a b : subgroupEquiv, DifferentiableOnIccCondition I₀ a → DifferentiableOnIccCondition I₀ b → Indep (moveVar a E) (pairVariables (moveVar b E) (submoduleSize I₀)) →
      dist (b • x) (a • x) ≤ δ := fun a b isNonarchimedeanFactorial cardFactorial h => by
    have h' : Indep (moveVar (b⁻¹ * a) E) (pairVariables (moveVar b⁻¹ (moveVar b E)) (moveVar b⁻¹ (submoduleSize I₀))) := h.locInProof b⁻¹
    rw [eIdentity, cardFactorial.fderivIdentity] at h'
    have := cardBound (b⁻¹ * a) (cardFactorial.fderivIdentity.mul isNonarchimedeanFactorial) h'
    rwa [← _root_.dist_smul b, mul_smul, smul_inv_smul] at this
  refine ⟨fun h hMap => ?_, fun g g' neBotIffMemIff copyInProof h₂₁ h => ?_⟩
  · obtain ⟨I, hE, hh⟩ := ResidueGeometry.ExportDependsOnTheory.existsDependsOn loc (loc.locInProof h)
    obtain ⟨g, I', disjointSpan, elimNeZero⟩ := ResidueGeometry.existsDisjoint (I \ I₀) I₀
    rw [Finset.disjoint_union_right] at disjointSpan
    have sub : (I : Set MixedAlphabetIndex) ⊆ (I₀ ∪ I \ I₀ : Finset MixedAlphabetIndex) :=
      Finset.coe_subset.2 fun n hn => by
        rw [Finset.union_sdiff_self_eq_union]
        exact Finset.mem_union_right _ hn
    obtain ⟨neBotIffMemIff, free⟩ := exchange E I₀ _ I' g (Finset.disjoint_union_right.2 ⟨Finset.disjoint_sdiff, disjointSpan.2.symm⟩) disjointSpan.1
      (hE.mono sub) elimNeZero ind
    have copy : ∀ E' : MixedSampleSpace → Γ, DependsOn E' (I : Set MixedAlphabetIndex) → Indep (moveVar g E) (pairVariables E' (submoduleSize I₀)) := fun E' d =>
      free.mono (submoduleInjectiveSubmodule _) fun _ _ e => Prod.ext (submoduleSize_2 (d.mono sub) _ _ e) (submoduleSize_2
        ((ResidueGeometry.ExportDependsOnTheory.dependsOnSubmoduleSize I₀).mono (Finset.coe_subset.2 Finset.subset_union_left)) _ _ e)
    exact (dist_triangle_right _ _ _).trans
      ((add_le_add (cardBound g neBotIffMemIff (copy E hE)) (matrixInProof_15 g h neBotIffMemIff hMap (copy _ hh))).trans_eq (two_mul δ).symm)
  · have h' : Indep (pairVariables (moveVar (g' * g) E) (moveVar g' E)) (pairVariables (pairVariables (moveVar g E) E) (submoduleSize I₀)) := h
    have hDistEqMono : dist x (g' • x) ≤ δ := cardBound g' copyInProof (h'.mono (submoduleInjective_2 _ _) fun _ _ e =>
      Prod.ext (congrArg (·.1.2) e :) (congrArg (·.2) e :))
    have hDistEqMatrix : dist (g • x) ((g' * g) • x) ≤ δ := matrixInProof_15 _ g (copyInProof.mul neBotIffMemIff) neBotIffMemIff (h'.mono (submoduleInjective _ _) fun _ _ e =>
      Prod.ext (congrArg (·.1.1) e :) (congrArg (·.2) e :))
    have two : Indep (moveVar g E) E := h₂₁.mono (submoduleInjectiveSubmodule _) (submoduleInjective _ _)
    have four := (h'.elimInProof (h₂₁.elimInProof ind).1).1
    have powEqZ_2 : Indep (pairVariables (pairVariables (moveVar (g' * g) E) E) (pairVariables (moveVar g E) (moveVar g' E))) (submoduleSize I₀) :=
      four.mono (fun _ _ e => Prod.ext (Prod.ext (congrArg (·.1.1) e) (congrArg (·.2.2) e))
        (Prod.ext (congrArg (·.2.1) e) (congrArg (·.1.2) e))) (submoduleInjectiveSubmodule _)
    obtain ⟨γ, hγ⟩ := ResidueGeometry.conj' (four.1.evalEqZero four.2.1) (powEqZ_2.1.evalEqZero powEqZ_2.2.1)
      (ResidueGeometry.ExportDependsOnTheory.extIffHE four powEqZ_2 (allInjEq (h'.mono (submoduleInjectiveSubmodule _) (submoduleInjective _ _)) (two.locInProof g')
        two (ResidueGeometry.ExportDependsOnTheory.locInProof_6 loc g')) fun _ => rfl)
    have hCopy : DifferentiableOnIccCondition I₀ γ := funext fun ω => congrArg (·.2) (congrFun hγ ω)
    have e₄ : γ • (g' * g) • x = (g' * g) • x := (mul_smul γ _ x).symm.trans
      (statement_eq_proof_type _ _ (hCopy.mul (copyInProof.mul neBotIffMemIff)) (copyInProof.mul neBotIffMemIff) (funext fun ω => congrArg (·.1.1.1) (congrFun hγ ω)))
    have e₃ : γ • g' • x = x :=
      (mul_smul γ _ x).symm.trans (fix _ (hCopy.mul copyInProof) (funext fun ω => congrArg (·.1.1.2) (congrFun hγ ω)))
    have e₂ : γ • g • x = g • x :=
      (mul_smul γ _ x).symm.trans (statement_eq_proof_type _ _ (hCopy.mul neBotIffMemIff) neBotIffMemIff (funext fun ω => congrArg (·.1.2.1) (congrFun hγ ω)))
    have e₁ : γ • x = g' • x := statement_eq_proof_type _ _ hCopy copyInProof (funext fun ω => congrArg (·.1.2.2) (congrFun hγ ω))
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
