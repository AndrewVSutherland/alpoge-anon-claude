import P.TranscendenceValuations.DualDerivationBases.UncurryL
import P.TranscendenceValuations.ProjectiveEndomorphisms.HyperfilterTrivSqZeroExt
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace UniformBoundedness.subIff
open ProjectiveDynamics MvPolynomial Module IntermediateField Filter ValuationHeightToolkit FunctionFieldHeights ENNReal
noncomputable section

def containsSpecialLinear_14 (σ : UltrafilterTendstoAtTopRepData) : DynamicalSmallPoints.ContainsSpecialLinearImpl.snocLast where
  σ := σ
  K _ := ⟨⊥, inferInstance⟩
  neg _ := (σ.limsupENNRealIdentity _).trans (σ.limsupENNRealEqZero ofReal_ne_top)
theorem subalgebraIffGam (σ : UltrafilterTendstoAtTopRepData) (a : σ.Q) : (containsSpecialLinear_14 σ).subalgebraInProof a ↔ SubmoduleMatrixCondition a ∧ σ.gam ![1, a] ≠ ⊤ :=
  and_congr_left fun _ => eventually_congr (.of_forall fun _ => IntermediateField.mem_bot.trans (exists_congr fun _ => eq_comm))
theorem existsSubmoduleAlgebraMap (σ : UltrafilterTendstoAtTopRepData) : ∃ T : Subfield σ.Q, ∀ a, a ∈ T ↔ SubmoduleMatrixCondition a ∧ σ.gam ![1, a] ≠ ⊤ :=
  (containsSpecialLinear_14 σ).subalgebraIff_3.imp fun _ h a => (h a).trans (subalgebraIffGam σ a)
theorem gamNeTop_2 (σ : UltrafilterTendstoAtTopRepData) {ι : Type} [Fintype ι] (a : ι → σ.Q) (h : ∀ i, SubmoduleMatrixCondition (a i) ∧ σ.gam ![1, a i] ≠ ⊤) : σ.gam a ≠ ⊤ :=
  (containsSpecialLinear_14 σ).gamNeTop_2 a fun i => (subalgebraIffGam σ _).2 (h i)

end
end UniformBoundedness.subIff
