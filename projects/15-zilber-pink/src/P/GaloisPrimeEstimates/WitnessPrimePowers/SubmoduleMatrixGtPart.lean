module
public import P.GaloisPrimeEstimates.WitnessPrimePowers.NeZeroLeRflOfApplyPhiData
public import P.GaloisPrimeEstimates.WitnessContexts.SpanUniv
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.SpanIdentity
public import P.GaloisReductionEstimates.EquivariantFamilies.MatrixDerivationCondition
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Matrix

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.CoeffCondition
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem FamImpl.spanIdentity_43 {w : PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι]
    [DecidableEq ι] {AlgebraicNumbersImpl : κ ⊕ ι → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)] {a : (κ ⊕ ι) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {o : ℝ}
    (Λ : w.FamImpl sc (κ ⊕ ι) AlgebraicNumbersImpl a o) (X : ∀ γ, MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ)) (hX : IsUniformLocal (fun t γ => X γ t)) :
    Λ.mvPolynomialEqAeval X = boxSum Finset.univ (fun α => Λ.part (Sum.inl α) (X (Sum.inl α))) ⊞₂
        boxSum Finset.univ (fun i => Λ.part (Sum.inr i) (X (Sum.inr i))) ∧
      IsPolarToInvariants (boxSum Finset.univ fun i => Λ.part (Sum.inr i) (X (Sum.inr i))) ∧
      radius (boxSum Finset.univ fun i => Λ.part (Sum.inr i) (X (Sum.inr i))) ^ 2 =
        ∑ i, radius (Λ.part (Sum.inr i) (X (Sum.inr i))) ^ 2 ∧
      radius (Λ.mvPolynomialEqAeval X) ^ 2 = ∑ γ, radius (Λ.part γ (X γ)) ^ 2 := by
  classical
  have hU := iffCardSubmoduleIndep.1 hX
  have hx : ∀ γ, IsPolarToInvariants (Λ.part γ (X γ)) ∧ IsFixedByStabilizer (X γ) (Λ.part γ (X γ)) :=
    fun γ => ⟨Λ.topInProof_2 γ _ (hU.1 γ), Λ.fix γ _ (hU.1 γ)⟩
  haveI : w.W.IsDense := ZeroFreeHalfPlane.Field.Ext.isDense w.toExt
  obtain ⟨𝒦, spanInProof_19, hmem, hN⟩ := matrixConditionMembership hU.2 hx
  have hA : boxSum Finset.univ (fun α => Λ.part (Sum.inl α) (X (Sum.inl α))) ∈ 𝒦 :=
    spanInProof_19.spanMembership fun α _ => hmem _
  have hB : boxSum Finset.univ (fun i => Λ.part (Sum.inr i) (X (Sum.inr i))) ∈ 𝒦 :=
    spanInProof_19.spanMembership fun i _ => hmem _
  have hP : Λ.mvPolynomialEqAeval X ∈ 𝒦 := spanInProof_19.spanMembership fun γ _ => hmem γ
  refine ⟨?_, hN _ hB, ?_, (ZeroFreeHalfPlane.Field.QuantitativeImpl.zMod_8 (h := w.toSubmoduleMaskElimMaskData) hU.2 hx hx).2.1⟩
  · refine spanInProof_19.ext hP (spanInProof_19.box _ hA _ hB) fun z hz => ?_
    rw [spanInProof_19.add _ hA _ hB z hz, ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData.FamImpl.mvPolynomialEqAeval, spanInProof_19.matrixBound_2 hz fun γ _ => hmem γ, spanInProof_19.matrixBound_2 hz fun α _ => hmem _,
      spanInProof_19.matrixBound_2 hz fun i _ => hmem _, Fintype.sum_sum_type]
  · let v : κ ⊕ ι → w.W.M.F := Sum.elim (fun _ => 0) fun i => Λ.part (Sum.inr i) (X (Sum.inr i))
    have hvImpl : ∀ γ, IsPolarToInvariants (v γ) ∧ IsFixedByStabilizer (X γ) (v γ) := by
      rintro (α | i)
      · exact ⟨IndepIsDenseTheory.matrixCondition_3, MvPolynomialReflMoveIntegerCases.submoduleMatrix_12 _⟩
      · exact hx _
    have hValueEqZero_23 : ∀ γ, v γ ∈ 𝒦 := by
      rintro (α | i)
      · exact spanInProof_19.zero
      · exact hmem _
    have hembImpl : boxSum Finset.univ v = boxSum Finset.univ (v ∘ Function.Embedding.inr) :=
      spanInProof_19.spanIdentity_19 Function.Embedding.inr hValueEqZero_23 (by
        rintro (α | i) h
        · rfl
        · exact absurd ⟨i, rfl⟩ h)
    have hr := (ZeroFreeHalfPlane.Field.QuantitativeImpl.zMod_8 (h := w.toSubmoduleMaskElimMaskData) hU.2 hvImpl hvImpl).2.1
    rw [hembImpl, Fintype.sum_sum_type] at hr
    refine Eq.trans hr ?_
    simp [v, radius]

theorem FamImpl.submoduleMatrixGtPart {w : PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι]
    [DecidableEq ι] {AlgebraicNumbersImpl : κ ⊕ ι → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)] {a : (κ ⊕ ι) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {o : ℝ}
    (Λ : w.FamImpl sc (κ ⊕ ι) AlgebraicNumbersImpl a o) (X : ∀ γ, MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ)) (hX : IsUniformLocal (fun t γ => X γ t))
    {carrierInProof : Type} (Z : MixedSampleSpace → carrierInProof) (hZImpl : ∀ i, ∃ f : carrierInProof → expIdentity w.D (AlgebraicNumbersImpl (Sum.inr i)), ∀ t, X (Sum.inr i) t = f (Z t)) :
    IsFixedByStabilizer Z (boxSum Finset.univ fun i => Λ.part (Sum.inr i) (X (Sum.inr i))) := by
  classical
  have hU := iffCardSubmoduleIndep.1 hX
  refine (submoduleMatrixIsClosed Z).1.spanInProof fun i _ => ?_
  obtain ⟨f, hf⟩ := hZImpl i
  exact (Λ.fix _ _ (hU.1 _)).mono fun t t' h => by rw [hf t, hf t', h]

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.CoeffCondition
