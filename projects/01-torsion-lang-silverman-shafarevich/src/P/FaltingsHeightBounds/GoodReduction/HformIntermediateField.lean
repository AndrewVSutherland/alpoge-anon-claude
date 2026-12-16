module
public import P.FaltingsHeightBounds.GoodReduction.HformHchart
public import P.FaltingsHeightBounds.GoodReduction.DepGtEventuallyGt

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.Neron.NumberFieldMvPolynomialCondition_4
open NumberField IsDedekindDomain

theorem hformIntermediateField (isTranscendenceBasisInProof_36 : NumberFieldMvPolynomialCondition_8) (isTranscendenceBasisInProof_35 : NumberFieldMvPolynomialCondition_10) :
    LogConditionCondition_5 := by
  intro kInProof_3 hclosedInProof_7 kInProof_4 isTranscendenceBasisInProof_37 hUp initInProof_2 threeInProof g M hM L _ _ y F _ _ ρ m m₀ a N₁ δ kInProof hy _ hInt
    lKCondition hform halg
  have htbImpl : ∃ x : Fin g → intermediateFieldInProof_4 hM ρ, IsTranscendenceBasis L x :=
    ⟨fun i => (m₀.coord i : intermediateFieldInProof_4 hM ρ), m₀.isTranscendenceBasis⟩
  obtain ⟨S, hS⟩ := isTranscendenceBasisInProof_36 kInProof_3 hclosedInProof_7 isTranscendenceBasisInProof_37 hUp g M hM L F ρ δ kInProof lKCondition halg htbImpl
  obtain ⟨L₁, _, _, a₁, h⟩ := depGtEventuallyGt L (intermediateFieldInProof_4 hM ρ)
    (fun L' K' _ _ _ _ _ _ w' => SubalgebraValuationCondition_5 hM ρ δ K' w') S hS
    (fun w _ => isTranscendenceBasisInProof_35 hclosedInProof_7 hUp initInProof_2 threeInProof g M hM L F ρ δ kInProof lKCondition halg htbImpl w)
  refine ⟨L₁, inferInstance, inferInstance, a₁, fun L' K' _ _ _ _ _ b hb c hc j hj w' => ?_⟩
  have hjb : j = b.comp a₁ :=
    RingHom.ext fun x => (algebraMap L' K').injective (RingHom.congr_fun (hj.trans hb.1) x)
  subst hjb
  exact NumberFieldMvPolynomialCondition_5.hformHchart kInProof_4 g M hM L y F ρ m m₀ a N₁ δ hy hInt hform halg L' K' _ hb w'
    (h L' K' b hb _ hj w') c hc

end Arithmetic.AbelianHeights.Neron.NumberFieldMvPolynomialCondition_4
