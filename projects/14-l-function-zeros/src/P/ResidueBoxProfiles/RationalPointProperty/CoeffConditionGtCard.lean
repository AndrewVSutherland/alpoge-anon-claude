module

public import P.ResidueBoxFamilies.OrderReduction.BoxValCastOfLt
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition
public import P.ResidueBoxProfiles.RationalPointProperty.DistEqCone
public import P.ResidueGeometry.SplittingSteps.FinitePlaceEqFinrank
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.ExactModel
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Isomorphic

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinLSeries.BoxShearEstimates.ApproxBoxTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates

theorem coeffConditionGtCard {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {σ Γ : Type} [Fintype σ] [DecidableEq σ] [Fintype Γ]
    {Q : σ → ℕ} [∀ α, NeZero (Q α)] {st : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.AtTopMeasureCondition sc (Q α) (st α))
    (g : Γ → Box Q) (hg : SubmoduleCondition_3 g) {t : ℝ≥0} (ht : 0 < t) {R : ℕ}
    (hR : (Fintype.card σ : ℝ) * ((t : ℝ) * sc.G + 2) ≤ R) :
    CoeffCondition_3 (comapSubmodule g hg (FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl)) (R / t) (Fintype.card σ * sc.e) := by
  intro X hX
  have hGDivisibility : IsUniformLocal fun o => g (X o) := comapGt hg X hX
  have hHyx_2 : ∀ α, IsUniformLocal fun o => g (X o) α := ZeroFreeHalfPlane.volumeIco (X := fun α o => g (X o) α) hGDivisibility
  choose u hu hd using fun α => (J α).toNeZeroSubmoduleZModDigitsData.approx _ (hHyx_2 α)
  refine ⟨boxSum Finset.univ u, ?_, ?_⟩
  · have prodMulDistribHprod : StepCondition (boxSum Finset.univ u) (∑ _α : σ, sc.G) :=
      spanMembership_4 (r := fun x a => StepCondition x a) InjInjectivePadicValNatData.negNonposTransLt
        (fun x a y b hx hy => hx.box hy) (fun α _ => (hu α).range)
    refine prodMulDistribHprod.mono ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, le_div_iff₀ (by exact_mod_cast ht)]
    have hσ : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
    nlinarith
  · calc dist (boxSum Finset.univ u) ((comapSubmodule g hg (FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl)).Y X)
        ≤ ∑ α : σ, dist (u α) ((J α).Y fun o => g (X o) α) := distBound_7 _ _ _
      _ ≤ ∑ _α : σ, sc.e := Finset.sum_le_sum fun α _ => hd α
      _ = Fintype.card σ * sc.e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end ArtinLSeries.BoxShearEstimates.ApproxBoxTheory
