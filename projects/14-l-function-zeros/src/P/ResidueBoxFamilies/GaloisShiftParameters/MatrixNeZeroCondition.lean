module
public import P.ResidueBoxFamilies.GaloisShiftParameters.ArtinLSeries2
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.ExistsOneDivInvAnti
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.CoefficientNormLeTrans
public import P.BoxTileEstimates.RationalApproximation.DistLeMul

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.RpowLeRpowOfExponentLeRpowOneTheory.HcellSqrtTheory
open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates

def MatrixNeZeroCondition_2 : Prop :=
  ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → MatrixInProof} {q : ℕ} [NeZero q]
    {D₁ R₁ o ε D R : ℝ}, mvPolynomialInProof_2 w sc h η P (fun _ => q) D₁ R₁ o ε → ResidueFamilyEstimates.TendstoNhdsCondition sc → Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) →
    (∀ α, ∃ Q : ℕ, ∃ _ : NeZero Q, (q : ℝ) * sc.T ^ 10 ≤ Q ∧ Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) ∧
      Nonempty (w.AtTopMeasureCondition sc Q ((P α).of_applyInProof h η))) →
    D₁ ≤ D → R₁ ≤ R →
    ∀ (J : ∀ α, w.AtTopMeasureCondition sc q ((P α).of_applyInProof h η)) (X : ∀ α, MixedSampleSpace → ZMod q), IsUniformLocal (fun ω α => X α ω) →
      w.IsHomogeneousSubalgebraCondition (w.spanUniv_2 J X) R D (o + ε * Real.sqrt (Fintype.card σ) + 2 * (Fintype.card σ : ℝ) / sc.T)

theorem hcellDist : MatrixNeZeroCondition_2 := by
  intro w sc h η σ _ _ P q _ D₁ R₁ o ε D R st hT hLogLePow_13 hQ hD hR J X hX
  choose ζ hζ _ using fun α => ResidueFamilyEstimates.existsOneDivInvAnti hT hLogLePow_13 (J α)
  have hcell : ∀ α, dist ((st.ζ α).Y (X α)) ((J α).Y (X α)) ≤ 2 / sc.T := by
    intro α
    obtain ⟨Q, _, hQ1Impl, hQ2Impl, ⟨hjj_2⟩⟩ := hQ α
    have hn := ResidueFamilyEstimates.coefficientNormLeTrans hQ1Impl hQ2Impl hjj_2 (st.ζ α) (ζ α) (X α) ((iffCardSubmoduleIndep.mp hX).1 α)
    have hY : (ζ α).Y (X α) = (J α).Y (X α) := congrArg (fun F : FamImpl w (ZMod q) => F.Y (X α)) (hζ α)
    rw [← hY]
    exact hn
  have hpi : dist ((FamImpl.productSubmodules fun α => (st.ζ α).toFamImpl).Y fun o α => X α o) (w.spanUniv_2 J X) ≤
      (Fintype.card σ : ℝ) * (2 / sc.T) := by
    show dist (boxSum Finset.univ fun α => (st.ζ α).Y (X α)) (boxSum Finset.univ fun α => (J α).Y (X α)) ≤ _
    refine (ArtinLSeries.LeDivSelfDistTriangleRightTheory.distBound_60 Finset.univ _ _).trans ?_
    calc ∑ α, dist ((st.ζ α).Y (X α)) ((J α).Y (X α)) ≤ ∑ _α : σ, 2 / sc.T :=
          Finset.sum_le_sum fun α _ => hcell α
      _ = (Fintype.card σ : ℝ) * (2 / sc.T) := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hd : dist (st.y.Y fun o α => X α o) (w.spanUniv_2 J X) ≤
      ε * Real.sqrt (Fintype.card σ) + (Fintype.card σ : ℝ) * (2 / sc.T) :=
    (dist_triangle _ _ _).trans (add_le_add (st.isOpenMemTarget _ hX) hpi)
  refine PairMemDomUpperData.IsHomogeneousSubalgebraCondition.mono _ (PairMemDomUpperData.IsHomogeneousSubalgebraCondition.evalBoundInProof_4 _ (st.rat _ hX) hd) hR hD (le_of_eq ?_)
  ring

end ArtinLSeries.RpowLeRpowOfExponentLeRpowOneTheory.HcellSqrtTheory
