module

public import P.ResidueConePoints.ProjectiveLinePoints.RangeIoi

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms

theorem zModBound_7 {σ Γ : Type} [Fintype σ] [DecidableEq σ] {Z : MixedSampleSpace → Γ} (hZImpl : Loc Z) {N m : ℕ} [NeZero N]
    [NeZero m] (hm : m ≤ N) {X : MixedSampleSpace → ZMod N} (hX : IsUniformLocal X) (hXZ : Indep X Z) {V : σ → MixedSampleSpace → ℤ}
    (hV : ∀ β, IsDeterminedBy (V β) Z) {E : σ → MixedSampleSpace → ZMod m} (hE : IsUniformLocal (fun ω β => E β ω)) :
    ∃ E' : Option σ → MixedSampleSpace → ZMod m, IsUniformLocal (fun ω α => E' α ω) ∧
      (∀ β, eventProbability (fun ω => E' (some β) ω ≠ submoduleInProof_2 m (V β) ω) ≤ eventProbability (fun ω => E β ω ≠ submoduleInProof_2 m (V β) ω)) ∧
      eventProbability (fun ω => E' none ω ≠ submoduleInProof_2 m (lieLeNorm X) ω) ≤ m / N := by
  classical
  set Et : MixedSampleSpace → (σ → ZMod m) := fun ω β => E β ω with hEt
  obtain ⟨I, submoduleSize_26, hXI⟩ := ExportDependsOnTheory.existsDependsOn hZImpl hX.1
  have hci : ConditionallyIndependent Z Et Z := by
    refine ⟨hZImpl, hE.1, hZImpl, fun c z e => ?_⟩
    by_cases hce : c = e
    · subst hce
      have h1 : eventProbability (fun ω => Z ω = c ∧ Et ω = z ∧ Z ω = c) = eventProbability (fun ω => Et ω = z ∧ Z ω = c) :=
        ExportDependsOnTheory.propextSubmoduleEq fun ω => ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2⟩⟩
      have h2 : eventProbability (fun ω => Z ω = c ∧ Z ω = c) = eventProbability (fun ω => Z ω = c) :=
        ExportDependsOnTheory.propextSubmoduleEq fun ω => ⟨fun h => h.1, fun h => ⟨h, h⟩⟩
      rw [h1, h2, mul_comm]
    · have h1 : eventProbability (fun ω => Z ω = c ∧ Et ω = z ∧ Z ω = e) = 0 :=
        ExportDependsOnTheory.valueEqZero_26 fun ω h => hce (h.1.symm.trans h.2.2)
      have h2 : eventProbability (fun ω => Z ω = c ∧ Z ω = e) = 0 :=
        ExportDependsOnTheory.valueEqZero_26 fun ω h => hce (h.1.symm.trans h.2)
      rw [h1, h2, zero_mul, zero_mul]
  obtain ⟨g, I₁, hd, hValueEqZero_21, hgEImpl⟩ := hci.algebraicNumbersEqConj (fun _ _ h => h) submoduleSize_26
  set E₁ : MixedSampleSpace → (σ → ZMod m) := moveVar g Et with hCoeffMemExpBound
  have hT : Indep (submoduleSize I₁) (pairVariables X Z) :=
    indepInProof (ExportDependsOnTheory.dependsOnSubmoduleSize I₁)
      (by simpa using ExportDependsOnTheory.dependsOnInProof hXI submoduleSize_26) hd.symm
  have hNormLeT : Indep X (pairVariables (submoduleSize I₁) Z) := (Indep.elimInProof hT hXZ).2
  have hIndepIdentity_57 : Indep X E₁ :=
    hNormLeT.mono (ExportDependsOnTheory.submoduleInjectiveSubmodule X) fun ω ω' h => hgEImpl ω ω' (by
      simp only [Prod.mk.injEq] at h ⊢
      exact ⟨h.2, h.1⟩)
  have hSubEqEquiv : IsUniformLocal E₁ := hE.locInProof g
  have hgV : ∀ β, moveVar g (V β) = V β := fun β => funext fun ω =>
    hV β _ _ (congrFun hValueEqZero_21 ω)
  obtain ⟨matrixInProof_7, Q, hGt_9, hDivDivEqMulDiv_3, hsplit⟩ := fEqCoeff hm hX hIndepIdentity_57
  have hMatrixIdentity_117 : IsUniformLocal matrixInProof_7 := ExportDependsOnTheory.submoduleSubmoduleHA hGt_9
  have hIndepEqMono_22 : Indep matrixInProof_7 E₁ := hDivDivEqMulDiv_3.mono (ExportDependsOnTheory.submoduleInjective matrixInProof_7 Q) (ExportDependsOnTheory.submoduleInjectiveSubmodule E₁)
  have pairInProof_27 : IsUniformLocal (pairVariables matrixInProof_7 E₁) := indepIff.2 ⟨hMatrixIdentity_117, hSubEqEquiv, hIndepEqMono_22⟩
  refine ⟨fun α ω => Option.elim α (matrixInProof_7 ω) (fun β => E₁ ω β), ?_, fun β => ?_, ?_⟩
  · have h := ExportDependsOnTheory.submoduleIndep pairInProof_27 (Equiv.piOptionEquivProd (β := fun _ => ZMod m)).symm
    convert h using 2 with ω
    funext α
    cases α <;> rfl
  ·
    have hloc : Loc (fun ω => E β ω ≠ submoduleInProof_2 m (V β) ω) :=
      (Loc.evalEqZero (hE.1.comp fun t => t β) (hZImpl.rootSharpMordellConjecture (hV β))).comp fun p : ZMod m × ℤ => p.1 ≠ (p.2 : ZMod m)
    have : (fun ω => (Option.elim (some β) (matrixInProof_7 ω) fun β => E₁ ω β) ≠ submoduleInProof_2 m (V β) ω) =
        moveVar g (fun ω => E β ω ≠ submoduleInProof_2 m (V β) ω) := by
      funext ω
      simp only [Option.elim_some, hCoeffMemExpBound, moveVar, Function.comp_apply, submoduleInProof_2, hEt]
      rw [show V β (g.1.symm ω) = V β ω from congrFun (hgV β) ω]
    rw [this, locIdentity_2 g hloc]
  ·
    refine le_trans (MeasureTheory.measureReal_mono fun ω (hω : matrixInProof_7 ω ≠ submoduleInProof_2 m (lieLeNorm X) ω) => ?_) hsplit
    intro h
    apply hω
    simp only [submoduleInProof_2, lieLeNorm] at h ⊢
    rw [h]
    push_cast
    simp

end ZeroFreeHalfPlane
