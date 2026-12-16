import P.PointedCurveHeights.CurvesAndFunctionFields.DimensionSections

noncomputable section

namespace Arithmetic.SmoothCurve

open MilnorWood

namespace submoduleSubmodule_12

theorem liftKaehlerDifferentialMemIdeal {F K : Type} [Field F] [Field K] [Algebra F K] (δ : Derivation F K K)
    (P : ValuationSubring K) (hF : ∀ c : F, algebraMap F K c ∈ P) (hδ : ∀ f ∈ P, δ f ∈ P)
    {ω : Ω[K⁄F]} (hω : ω ∈ formsOn F (P : Set K)) : δ.liftKaehlerDifferential ω ∈ P := by
  unfold formsOn at hω
  induction hω using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, hc, u, hu, rfl⟩ := hx
    rw [LinearMap.map_smul, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul]
    exact mul_mem hc (hδ u hu)
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx =>
    rw [← algebraMap_smul K a x, LinearMap.map_smul, smul_eq_mul]
    exact mul_mem (hF a) hx

end submoduleSubmodule_12

theorem submoduleSubmodule_12 : ModelConditionDegreeLeCondition := by
  intro hGermIdentity_2 liftKaehlerDifferentialCompD M Γ s z hs
  simp only [submoduleInProof_56, Submodule.mem_iInf]
  intro Q hQ
  obtain ⟨A, hA⟩ := hGermIdentity_2 M Γ Q hQ
  obtain ⟨c, hc, hCNotMemAdjoin, -⟩ := hA.chartImpl
  have hcVImpl : (c.1 : Set M.K) ⊆ Γ.V := fun x hx => hA.le (hCNotMemAdjoin hx)
  obtain ⟨-, hBBound_8, -⟩ := M.atlas.chartImpl c hc
  obtain ⟨δ, -, -, hInvAntiIdentity, -, hred⟩ := liftKaehlerDifferentialCompD M Γ ⟨c.2, hcVImpl hBBound_8⟩ c hc hcVImpl rfl
  obtain ⟨f', hf', hDz⟩ := hred z
  have hsA : s.1 * f'.1 ∈ A := by
    obtain ⟨a, ha, haAImpl⟩ := hA.normal (s.1 * f'.1) (fun P hP setInProof_2 => by
      simp only [submoduleInProof_56, Submodule.mem_iInf] at hs
      have h1 := submoduleSubmodule_12.liftKaehlerDifferentialMemIdeal δ P hP (hInvAntiIdentity P hP (fun x hx => setInProof_2 (hCNotMemAdjoin hx)))
        (hs P hP)
      rwa [LinearMap.map_smul, Derivation.liftKaehlerDifferential_comp_D, ← hf',
        smul_eq_mul] at h1)
    exact hA.existsHyperfilterGerm _ (mul_mem s.2 f'.2) a ha haAImpl
  rw [hDz, smul_smul, ← map_mul]
  apply Submodule.subset_span
  refine ⟨Γ.ρ (s * f'), ?_, Γ.ρ ⟨c.2, hcVImpl hBBound_8⟩, ?_, rfl⟩
  · rw [← hA.image]; exact ⟨s * f', hsA, rfl⟩
  · rw [← hA.image]; exact ⟨_, hCNotMemAdjoin hBBound_8, rfl⟩

end Arithmetic.SmoothCurve
