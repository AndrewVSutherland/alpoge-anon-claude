import P.EffectiveFaltingsCosets.GroupSchemeLogForms.GroupConditionCondition
import P.EffectiveFaltingsCosets.GroupSchemeLogForms.Preimage

namespace AbelianSetting.GrpOverSpecDomainData

open CategoryTheory AlgebraicGeometry MonObj NumberField Module MvPolynomial Corollaries.LogCotangent

namespace SubgroupOfCondition_2

variable {K : Ground} {G : GrpOverSpecDomainData K} {r n : ℕ} {ρ : Fin n → MvPolynomial (Fin (r + 1)) K}

theorem ofMulEq {ω : LogForms ρ} {c : G.MatrixLinearIndependentCondition (r + 1)} (h : ∀ o, ω.Λ o = ∅ ↔ c.CommGroupTopologicalSpaceOpenData o)
    {F : Type} [Field F] [NumberField F] (z : Fin (r + 1) → F) : ω.heightOneSpectrumValuation_2 z = c.finitePlaceLog z := by
  simp only [LogForms.heightOneSpectrumValuation_2, MatrixLinearIndependentCondition.finitePlaceLog, h]

end SubgroupOfCondition_2

open SubgroupOfCondition_2 AbelianSetting.SubgroupOfCondition_2 in
theorem cutPresentation : SubgroupOfCondition_2 := by
  intro embedsHchartIff effectiveFaltingsIffRoot K _ G
  obtain ⟨r, n, c, ρ, ω, H, e, hρ, span, closed, hΛ, he, hCutEqMin⟩ := embedsHchartIff K G
  refine ⟨r + 1, c, fun X hX => ?_⟩
  obtain ⟨n', σ, hEqInvOfMulEqOneLeftIdentity, hσ⟩ := hCutEqMin X hX
  obtain ⟨A₀, B₀, h⟩ := effectiveFaltingsIffRoot K r (Fin n) (Fin n') ρ hρ ω H span closed σ hEqInvOfMulEqOneLeftIdentity
  refine ⟨A₀, B₀, fun F _ hKLeF P z hz hP => ?_⟩
  letI : Algebra K F := (IntermediateField.inclusion hKLeF).toRingHom.toAlgebra
  haveI : IsScalarTower K F Algebraic := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsAlgClosure F Algebraic := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) F⟩
  rcases h F Algebraic z (e (.ofMul P)) ((he P _).2 hz) ((hσ P).1 hP) with ⟨H', hH, hb⟩ | hz'
  · refine .inl ⟨preimageImpl e H', ?_, fun b hb' => ?_⟩
    · exact Infinite.of_injective (β := H') (fun h => ⟨(e.symm h.1).toMul, by simp [mem_preimageImpl, h.2]⟩)
        fun h h' e' => Subtype.ext (e.symm.injective (by simpa using congrArg (fun x => Additive.ofMul x.1) e'))
    · rw [hσ, ofMul_mul, map_add]
      exact hb _ ((mem_preimageImpl e H' b).1 hb')
  · exact .inr (by rwa [ofMulEq hΛ] at hz')

end AbelianSetting.GrpOverSpecDomainData
