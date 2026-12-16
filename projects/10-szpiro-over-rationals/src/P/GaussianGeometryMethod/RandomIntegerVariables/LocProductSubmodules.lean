import P.GaussianGeometryMethod.RandomIntegerVariables.SubmoduleConditionZSubmodule

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.elimInr
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits Arithmetic.E

theorem isProbabilityMeasureInProof_2 {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {g : α → β} (hg : Measurable g) :
    IsProbabilityMeasure (μ.map g) :=
  ⟨by rw [Measure.map_apply hg MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

theorem isProbabilityMeasureInProof_3 {σ : Type} [Fintype σ] {Z : σ → submoduleInProof_16} (l : ∀ α, Loc (Z α)) :
    IsProbabilityMeasure (castGtNeSec Z) :=
  isProbabilityMeasureInProof_2 (measurableGt_2 l)

theorem unfoldMeasure : SubmoduleCondition_46 := by
  intro σ τ _ _ Z z π h e
  refine ⟨fun b => h.1 (e b), ?_⟩
  have hl := measurableGt_2 h.1
  have h1 : castGtNeSec (Z ∘ e) = (castGtNeSec Z).map (fun x b => x (e b)) := by
    unfold castGtNeSec
    rw [Measure.map_map Measurable.of_discrete hl]
    rfl
  have h2 : (Measure.pi fun b => measureInProof_4 ((z ∘ e) b)) =
      (Measure.pi fun α => measureInProof_4 (z α)).map (fun x b => x (e b)) :=
    (measureIdentity_11 (fun α => measureInProof_4 (z α)) e).symm
  rw [h1, h2]
  have := isProbabilityMeasureInProof_3 h.1
  exact (ciSupLeMapMeasureRealApplyLe _ _ _).trans h.2

theorem unfoldMeasure_2 : SubmoduleSizedCondition_3 := by
  intro σ _ Z z π h α
  refine ⟨h.1 α, ?_⟩
  have hl := measurableGt_2 h.1
  have h1 : productUniformMeasure.map (Z α) = (castGtNeSec Z).map (fun x => x α) := by
    unfold castGtNeSec
    rw [Measure.map_map Measurable.of_discrete hl]
    rfl
  have h2 : measureInProof_4 (z α) = (Measure.pi fun α => measureInProof_4 (z α)).map (fun x => x α) :=
    ((measurePreserving_eval (fun α => measureInProof_4 (z α)) α).map_eq).symm
  rw [h1, h2]
  have := isProbabilityMeasureInProof_3 h.1
  exact (ciSupLeMapMeasureRealApplyLe _ _ _).trans h.2

theorem locSubmodule : SubmoduleSubgroupEquivCondition_9 := by
  intro σ _ Z z π h g
  refine ⟨fun α => (h.1 α).locInProof g, ?_⟩
  have e : castGtNeSec (submoduleInProof_21 g Z) = castGtNeSec Z := by
    have h' := Measure.map_map (μ := productUniformMeasure) (measurableGt_2 h.1) (measurableSubmodule g⁻¹)
    rw [measureEqInfinitePiEq] at h'
    exact h'.symm
  rw [e]
  exact h.2

theorem locProductSubmodules : SubmoduleLocCondition_6 := by
  intro σ _ Z Z' z π π' h l' hoff
  refine ⟨l', ?_⟩
  have := isProbabilityMeasureInProof_3 h.1
  have := isProbabilityMeasureInProof_3 l'
  have h1 : fderivEqAdd (castGtNeSec Z') (castGtNeSec Z) ≤ π' := by
    refine (realBound_3 (ResidueGeometry.Loc.productSubmodules l') (ResidueGeometry.Loc.productSubmodules h.1)).trans (le_trans ?_ hoff)
    refine measureReal_mono (fun ω hω => ?_)
    by_contra hc
    simp only [Set.mem_setOf_eq, not_exists, not_not] at hc
    exact hω (funext fun α => (hc α).symm)
  have h2 := addBound_17 (castGtNeSec Z') (castGtNeSec Z) (Measure.pi fun α => measureInProof_4 (z α))
  linarith [h.2]

end Arithmetic.E.elimInr
