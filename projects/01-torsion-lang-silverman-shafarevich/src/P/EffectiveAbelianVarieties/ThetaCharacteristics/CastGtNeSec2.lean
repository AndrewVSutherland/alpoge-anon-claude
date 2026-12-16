import P.EffectiveAbelianVarieties.ThetaCharacteristics.FoundationsLemmas
import P.EffectiveAbelianVarieties.ThetaCharacteristics.IsPrimitiveRootCondition
import P.EffectiveAbelianVarieties.ThetaCharacteristics.FinFunctionFinEquivPiFinset
import P.EffectiveAbelianVarieties.ThetaCharacteristics.Submodule
import P.EffectiveAbelianVarieties.ThetaCharacteristics.PadicAlgClCondition2
import P.EffectiveAbelianVarieties.ThetaCharacteristics.ExistsPrime
import P.EffectiveAbelianVarieties.ThetaCharacteristics.XMemRange
import P.EffectiveAbelianVarieties.ThetaCharacteristics.SurjectiveIffValuation2
import P.EffectiveAbelianVarieties.ThetaCharacteristics.RingAut
import P.EffectiveAbelianVarieties.ThetaCharacteristics.InlIdentity
import P.EffectiveAbelianVarieties.ThetaCharacteristics.NNeIntermediateField
import P.EffectiveAbelianVarieties.ThetaCharacteristics.SubringMembership2

open Module Matrix ThetaCharacteristics.K ChartsAndUniformization AlgebraicNumberSetting
noncomputable section
namespace ThetaConstants.K.frameInProof

theorem castGtNeSec : ∃ R : ℕ → ℕ, Computable R ∧ ∀ g, R g ≠ 0 ∧ 8 ∣ R g ∧
    ∀ (Ω : Matrix (Fin g) (Fin g) ℂ) (c : ℂ) (σ : RingAut ℂ), subringMvPolynomial Ω → c ≠ 0 →
    σ (ex (1 / R g ^ 2)) = ex (1 / R g ^ 2) →
    (∀ b : toLexInProof (Fin g) (R g), σ (intermediateFieldInProof Ω (existsEncArr (natDegreeEqEval b)) / c) = intermediateFieldInProof Ω (existsEncArr (natDegreeEqEval b)) / c) → ∀ N : ℕ, N ≠ 0 →
      ∃ U, ComplexTori.SubmoduleCondition_5 (fun t : ℚ => ex t) (fun a => intermediateFieldInProof Ω (existsEncArr a) / c) σ N U ∧
        ∀ l ∈ ChartsAndUniformization.submoduleInProof_19 (Fin g), ∃ l' ∈ ChartsAndUniformization.submoduleInProof_19 (Fin g), U l = l + 32 • l' :=
  nNeIntermediateField (subringMembership_13.imp fun _ h g r => h.2 g r ℂ)

end ThetaConstants.K.frameInProof

end
