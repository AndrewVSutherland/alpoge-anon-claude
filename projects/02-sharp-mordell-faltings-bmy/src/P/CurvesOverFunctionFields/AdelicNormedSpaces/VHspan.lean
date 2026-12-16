import P.CurvesOverFunctionFields.AdelicNormedSpaces.CommonInterLevelVData

noncomputable section

namespace Arithmetic.FunctionFieldCurves.RangeUniqueCiInfConstTheory

open scoped NNReal

theorem integralIdentityIdentity_42 {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] (μ : V → ℝ≥0) (v : V) :
    integralIdentity Ω μ ![v] = μ v := by
  have hg : ∀ g : Matrix.SpecialLinearGroup (Fin 1) Ω, g.1 0 0 = 1 := fun g => by
    have h := g.2
    rwa [Matrix.det_fin_one] at h
  have hc : ∀ g : Matrix.SpecialLinearGroup (Fin 1) Ω,
      ∏ i, μ (∑ j, g.1 i j • (![v] : Fin 1 → V) j) = μ v := fun g => by
    simp [hg g]
  unfold integralIdentity
  simp only [hc, ciInf_const]

end Arithmetic.FunctionFieldCurves.RangeUniqueCiInfConstTheory

namespace Arithmetic.FunctionFieldCurves

open RangeUniqueCiInfConstTheory

theorem vHspan_2 : ValuationConditionVSubmodule_10 := by
  intro _ _ hSub hx'UInProof L Ω _ _ _ t hb V V' V'' _ _ _ _ _ _ ν W v hW hvImpl hv0Impl
  have hspanImpl : Submodule.span Ω (Set.range ![v]) = Ω ∙ v := by
    rw [Set.range_unique]; rfl
  have hLogBound_36 : SubmoduleSpanCondition_2 ν (Ω ∙ v) :=
    hSub L Ω t hb V V' V'' ν W _ hW ((Submodule.span_singleton_le_iff_mem v W).2 hvImpl)
  have hli : LinearIndependent Ω ![v] := linearIndependent_unique_iff.2 hv0Impl
  obtain ⟨hs, hdegImpl, -, -⟩ := hx'UInProof L Ω t hb V V' V'' ν 1 ![v] (hspanImpl ▸ hLogBound_36) hli
  simp only [integralIdentityIdentity_42] at hs hdegImpl
  exact ⟨hs, hspanImpl ▸ hdegImpl⟩

end Arithmetic.FunctionFieldCurves
