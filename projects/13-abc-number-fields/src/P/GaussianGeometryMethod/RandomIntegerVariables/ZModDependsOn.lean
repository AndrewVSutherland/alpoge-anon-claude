import P.GaussianGeometryMethod.RandomIntegerVariables.SubmoduleConditionZSubmodule

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace Arithmetic.E.elimInr
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits ArithmeticProofFramework.Ultralimits.IndexOfDiscreteTheory Arithmetic.E

theorem arithmeticElimInr_3 : NeZeroSubmoduleCondition_6 := by
  intro σ _ _ q _ Z π hl hR
  obtain ⟨E, hU, hp⟩ := ArithmeticProofFramework.Ultralimits.IndexOfDiscreteTheory.zModLeMeasure (q := q) hl
  exact ⟨E, hU, hp.trans hR⟩

theorem zModDependsOn : NeZeroSubmoduleCondition_12 := by
  intro σ _ _ q _ Z I K π hZImpl hR
  obtain ⟨E₀, J, hd, distInProof_12, hJImpl⟩ := ArithmeticProofFramework.ResidueGeometry.finsuppIdentity (σ → ZMod q) (I ∪ K)
  have hDependsOnIdentity_3 : DependsOn E₀ ((I ∪ J : Finset MixedAlphabetIndex) : Set MixedAlphabetIndex) :=
    (ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.dependsOnInProof_2 hJImpl).mono (by simp)
  have hZc : DependsOn (fun ω α => (Z α ω : ZMod q)) ((I ∪ J : Finset MixedAlphabetIndex) : Set MixedAlphabetIndex) := by
    intro ω ω' e
    funext α
    exact congrArg (fun z : ℤ => (z : ZMod q)) (hZImpl α fun i hi => e i (by simp [hi]))
  have l : ∀ α, Loc (Z α) := fun α => ⟨I, hZImpl α⟩
  have mulMemToSubmodule : Loc fun ω α => Z α ω % (q : ℤ) := (ArithmeticProofFramework.ResidueGeometry.Loc.productSubmodules l).comp fun x α => x α % (q : ℤ)
  have lv : Loc fun ω α => ((E₀ ω α).val : ℤ) := distInProof_12.1.comp fun x α => ((x α).val : ℤ)
  obtain ⟨g, hg, hgp⟩ := ArithmeticProofFramework.ResidueGeometry.renamingBound hDependsOnIdentity_3 hZc
    (ε := fderivEqAdd (productUniformMeasure.map fun ω α => Z α ω % (q : ℤ)) (Measure.pi fun _ => measureInProof_6 q)) fun A => by
      rw [← measureIdentity_16 distInProof_12, absSubCommMeasureEq]
      have h := (abs_sub_le_iff.1 (realBound (productUniformMeasure.map fun ω α => ((E₀ ω α).val : ℤ))
        (productUniformMeasure.map fun ω α => Z α ω % (q : ℤ)) {c | (fun α => (c α : ZMod q)) ∈ A})).1
      rw [map_measureReal_apply (measurableInProof lv) MeasurableSet.of_discrete,
        map_measureReal_apply (measurableInProof mulMemToSubmodule) MeasurableSet.of_discrete] at h
      simpa [eventProbability] using h
  have hvImpl := ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.dependsOnInProof_5 hg hDependsOnIdentity_3
  refine ⟨fun α ω => moveVar g E₀ ω α, J,
    Finset.disjoint_left.2 fun a ha haJ =>
        Finset.disjoint_left.1 hd (Finset.mem_union_right _ ha) haJ,
    fun α ω ω' e => congrFun (hvImpl fun i hi => e i (by simpa using hi)) α,
    distInProof_12.locInProof g, (measureRealMonoSubmoduleLe fun ω hω => Function.ne_iff.2 hω).trans (hgp.trans hR)⟩

end Arithmetic.E.elimInr
