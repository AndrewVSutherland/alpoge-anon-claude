import P.GaussianGeometryMethod.RandomIntegerVariables.SubmoduleConditionZSubmodule
import P.GaussianGeometryMethod.RandomIntegerVariables.LocProductSubmodules
import P.ResidueGeometry.PrimeErrorTerms.PrimesResSubmoduleErrData

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.elimInr
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits Arithmetic.E

private theorem locIffSubmodule {σ : Type} (g : subgroupEquiv) (Z Z' : σ → submoduleInProof_16) (ω : MixedSampleSpace) :
    (moveVar g (fun ω α => Z α ω) ω ≠ fun α => Z' α ω) ↔ ∃ α, submoduleInProof_21 g Z α ω ≠ Z' α ω := by
  rw [Ne, funext_iff, not_forall]
  rfl

private theorem submoduleInProof_483 {σ : Type} [Fintype σ] (g : subgroupEquiv) (Z Z' : σ → submoduleInProof_16) (π : ℝ)
    (h : productUniformMeasure.real {ω | moveVar g (fun ω α => Z α ω) ω ≠ fun α => Z' α ω} ≤ π) : subalgebraMvPolynomial (submoduleInProof_21 g Z) Z' π := by
  unfold subalgebraMvPolynomial eventProbability
  have e : {ω | ∃ α, submoduleInProof_21 g Z α ω ≠ Z' α ω} = {ω | moveVar g (fun ω α => Z α ω) ω ≠ fun α => Z' α ω} :=
    Set.ext fun ω => (locIffSubmodule g Z Z' ω).symm
  rw [e]
  exact h

theorem hZDependsOn : SubmoduleDependsOnCondition_4 := by
  intro σ _ Z Z' I π hZImpl hZ' hπ
  have d : DependsOn (fun ω α => Z α ω) (I : Set MixedAlphabetIndex) := fun ω ω' e => funext fun α => hZImpl α e
  have d' : DependsOn (fun ω α => Z' α ω) (I : Set MixedAlphabetIndex) := fun ω ω' e => funext fun α => hZ' α e
  have m := measurableInProof (⟨I, d⟩ : Loc fun ω α => Z α ω)
  have m' := measurableInProof (⟨I, d'⟩ : Loc fun ω α => Z' α ω)
  haveI : IsProbabilityMeasure (castGtNeSec Z) := isProbabilityMeasureInProof_2 m
  haveI : IsProbabilityMeasure (castGtNeSec Z') := isProbabilityMeasureInProof_2 m'
  obtain ⟨g, hg, hoff⟩ := ResidueGeometry.renamingBound d d' (ε := π) fun A => by
    have := realBound (castGtNeSec Z) (castGtNeSec Z') A
    unfold castGtNeSec at this
    rw [map_measureReal_apply m MeasurableSet.of_discrete,
      map_measureReal_apply m' MeasurableSet.of_discrete] at this
    exact (le_abs_self _).trans (this.trans hπ)
  exact ⟨g, hg, submoduleInProof_483 g Z Z' π hoff⟩

theorem hZLoc_2 : SubmoduleLocCondition_5 := by
  intro σ _ Z Z' π hZImpl hZ' hπ
  obtain ⟨g, hg⟩ := realBound_2 (ResidueGeometry.Loc.productSubmodules hZImpl) (ResidueGeometry.Loc.productSubmodules hZ')
  exact ⟨g, submoduleInProof_483 g Z Z' π (hg.trans hπ)⟩

theorem hZLoc : SubmoduleSubgroupEquivCondition_5 := by
  intro σ _ Z Z' z π π' hZImpl hZ'
  have m := measurableInProof (ResidueGeometry.Loc.productSubmodules hZImpl.1)
  have m' := measurableInProof (ResidueGeometry.Loc.productSubmodules hZ'.1)
  haveI : IsProbabilityMeasure (castGtNeSec Z) := isProbabilityMeasureInProof_2 m
  haveI : IsProbabilityMeasure (castGtNeSec Z') := isProbabilityMeasureInProof_2 m'
  have ht : fderivEqAdd (castGtNeSec Z) (castGtNeSec Z') ≤ π + π' := by
    refine (addBound_17 (castGtNeSec Z) (Measure.pi fun α => measureInProof_4 (z α)) (castGtNeSec Z')).trans ?_
    rw [absSubCommMeasureEq (Measure.pi fun α => measureInProof_4 (z α)) (castGtNeSec Z')]
    exact add_le_add hZImpl.2 hZ'.2
  exact hZLoc_2 Z Z' (π + π') hZImpl.1 hZ'.1 ht

theorem analyticAtLoc_2 : SubmoduleSizedCondition := by
  intro X x π hX hx
  have analyticAtInProof := BoundedDegreeCondition.locInProof_9 x
  have m0 := measurableInProof analyticAtInProof
  have gMemIdeal := measurableInProof hX.1
  haveI : IsProbabilityMeasure (productUniformMeasure.map (ResidueGeometry.submoduleInProof_60 x 0)) :=
      isProbabilityMeasureInProof_2 m0
  haveI : IsProbabilityMeasure (productUniformMeasure.map X) := isProbabilityMeasureInProof_2 gMemIdeal
  obtain ⟨g, hg⟩ := realBound_2 analyticAtInProof hX.1
  refine ⟨g, ?_⟩
  have ht : fderivEqAdd (productUniformMeasure.map (ResidueGeometry.submoduleInProof_60 x 0)) (productUniformMeasure.map X) ≤ π := by
    refine (addBound_17 _ (measureInProof_4 x) _).trans ?_
    rw [absSubCommMeasureEq (measureInProof_4 x) (productUniformMeasure.map X)]
    linarith [BoundedDegreeCondition.measureNonpos hx, hX.2]
  exact hg.trans ht

end Arithmetic.E.elimInr
