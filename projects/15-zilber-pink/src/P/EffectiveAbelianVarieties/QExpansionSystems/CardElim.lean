import P.EffectiveAbelianVarieties.QExpansionSystems.IsHomogeneousNeEval
import P.EffectiveAbelianVarieties.QExpansionSystems.ExistsEtaleChart
import P.EffectiveAbelianVarieties.QExpansionSystems.MvPolynomialSingle
import P.EffectiveAbelianVarieties.QExpansionSystems.Computable

namespace QExpansionSystems

theorem System.analyticOnNhdValue {σ ι S : Type} [Fintype σ] [Fintype ι] [Fintype S] {B : ℕ} (X : System σ ι S B) (s : S) :
    AnalyticOnNhd ℂ (X.value s) X.domain := fun ξ hξ =>
  analyticAt_pi_iff.2 fun i => (X.domainGtNull s i).choose_spec.1.analyticOnNhdValue X.isOpen ξ hξ

theorem systemAddComm : SystemDominatesCondition := by
  intro σ ι S κ _ _ _ _ B X y f hy hf
  obtain ⟨C, hC⟩ := System.ptsLeEval X.analyticOnNhdValue hf
  obtain ⟨G, h₁, h₂, h₃⟩ := isHomogeneousNeEval_3 (τ := Option σ) (E := ℂ × (σ → ℂ)) (by simp [add_comm])
    (r := systemInProof B) (by
      rintro _ ⟨_, ⟨s, ξ, hξ, c, hc, rfl⟩, rfl⟩ d hd
      exact ⟨_, ⟨s, ξ, hξ, d * c, mul_ne_zero hd hc, rfl⟩, by funext o; simp [mul_assoc]⟩)
    (System.exists_etaleChart X.analyticOnNhdValue hy hf) (System.pMemElimCone X.analyticOnNhdValue hf) hC
    (System.evalEqZero_32 X.analyticOnNhdValue) fun L => by
      obtain ⟨P, h₁, h₂, h₃⟩ := mvPolynomialSingle σ ι S B X (L ∘ₗ LinearMap.funLeft ℂ ℂ fun o : Option κ => o.elim f y)
      exact ⟨P, h₁, h₂, by rintro _ ⟨p, hp, rfl⟩; exact h₃ p hp⟩
  exact ⟨G, h₁, h₂, fun p hp => h₃ _ ⟨p, hp, rfl⟩⟩

theorem cardElim : SystemCardCondition := cardElim_2 systemAddComm

end QExpansionSystems
