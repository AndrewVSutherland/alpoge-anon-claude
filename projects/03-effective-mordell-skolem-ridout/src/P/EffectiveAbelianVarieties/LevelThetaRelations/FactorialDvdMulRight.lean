import P.EffectiveAbelianVarieties.LevelThetaRelations.RootHy
import P.EffectiveAbelianVarieties.LevelThetaRelations.AffineMembership

namespace ExplicitAbelianVarieties

theorem factorialDvdMulRight_2 : FactorialCondition_10 := by
  intro g M hM hd
  have hL : factorialInProof g ∣ M := (dvd_mul_right _ _).trans hd
  have h₄ : 4 ∣ M := (Dvd.dvd.mul_right (pow_dvd_pow 2 (show 2 ≤ g + 4 by omega)) _).trans hL
  obtain ⟨δ, hδ⟩ := existsLK hM (Nat.le_of_dvd hM hL) h₄
  refine ⟨rootHy hM.ne' hd, fun τ h L _ _ i y hy hζ _ F _ _ ρ hρ s τ' σ ε h' hε ker k ⟨c, hc⟩ => ?_⟩
  exact affineMembership hM h hρ (rootHy hM.ne' hd τ h L i y hy hζ).1 (isAlgebraicInProof_43 hM
    (even_iff_two_dvd.2 (.trans (by decide) h₄)) (hδ τ h L i y hy F ρ hρ) h' hε ker hc)

end ExplicitAbelianVarieties
