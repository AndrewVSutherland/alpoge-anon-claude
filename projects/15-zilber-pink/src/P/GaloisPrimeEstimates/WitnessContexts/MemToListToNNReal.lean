module
public import P.GaloisPrimeEstimates.WitnessContexts.Submodule
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.LogBound
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.SubmoduleElimZMod

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.WeightsMapCongrLeftTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem matrixConditionSpan_3 (w : PairMemDomUpperData L) {σ : Type} (s : Finset σ) {u : σ → w.W.M.F}
    (hu : ∀ i ∈ s, IsPolarToInvariants (u i)) : IsPolarToInvariants (boxSum s u) := by
  unfold boxSum
  have key : ∀ l : List σ, (∀ i ∈ l, IsPolarToInvariants (u i)) → IsPolarToInvariants ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil =>
      intro _
      haveI := w.isDense
      exact ArithmeticProofFramework.ResidueGeometry.IndepIsDenseTheory.matrixCondition_3
    | cons a l ih =>
      intro h
      simp only [List.map_cons, List.foldr_cons]
      exact (Ext.isClosedMatrixCondition w.toSubmoduleMaskElimMaskData.toExt).2.1 _ _ (h a (by simp)) (ih fun i hi => h i (by simp [hi]))
  exact key _ fun i hi => hu i (Finset.mem_toList.1 hi)

theorem submoduleMatrixSpan (w : PairMemDomUpperData L) {Δ : Type} {Z : MixedSampleSpace → Δ} {σ : Type} (s : Finset σ) {u : σ → w.W.M.F}
    (hu : ∀ i ∈ s, ResidueGeometry.IsFixedByStabilizer Z (u i)) : ResidueGeometry.IsFixedByStabilizer Z (boxSum s u) := by
  intro g hg
  rw [spanIdentity_2]
  unfold boxSum
  congr 1
  exact List.map_congr_left fun i hi => hu i (Finset.mem_toList.1 hi) g hg

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.WeightsMapCongrLeftTheory

namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.IsGaloisLetITheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem letIInProof_11 {c c₂ cF : ℕ} (w : PairMemDomUpperData L) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA tA : κ → ℕ) (S : κ → DepTauCardDepData g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.MulSemiringActionCarrier sc (q α) (fun τ' => (leRfl_2 σ (g.leRfl (iA α) (tA α)) (S α) τ').of_applyInProof))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, MixedSampleSpace → expIdentity w.D (q α)) (V : ∀ α, MixedSampleSpace → Θ α) (Ps : Finset (valuationSubringInProof L)) (s : κ → valuationSubringInProof L → ℝ)
    (hC : NeZeroSubmoduleExpIdentityPhiData w c sc g σ iA tA S q X V Ps s) (U : NeZeroLeRflOfApplyCtxData w c c₂ cF sc g σ iA tA S q J X V Ps) (p : valuationSubringInProof L) :
    letI := U.lv.letIInProof_74
    spanUnivSubmodule w J X V U.lv.subringMvPolynomial s p ≤
      (w.surjectiveIffValuation p).b (U.lv.Λ.mvPolynomialEqAeval U.lv.hExpIdentityIdentity) ((w.surjectiveIffValuation p).isUnitIffEval (submoduleInProof_115 w p X fun α => (s α p).toNNReal)) +
        ∑ α, s α p * Real.log (Fintype.card (Θ α)) := by
  letI := U.lv.letIInProof_74
  have hu := indepIff.mp U.lv.hGt_3
  have hW := iffCardSubmoduleIndep.mp hu.1
  have hfunImpl : ∀ γ, IsDeterminedBy (U.lv.hExpIdentityIdentity γ) (fun o γ' => U.lv.hExpIdentityIdentity γ' o) := fun γ o o' h => congrFun h γ
  have hΛ : IsPolarToInvariants (U.lv.Λ.mvPolynomialEqAeval U.lv.hExpIdentityIdentity) :=
    WeightsMapCongrLeftTheory.matrixConditionSpan_3 w _ fun γ _ => U.lv.Λ.topInProof_2 γ _ (hW.1 γ)
  have submoduleMatrix_219 : ResidueGeometry.IsFixedByStabilizer (fun o γ' => U.lv.hExpIdentityIdentity γ' o) (U.lv.Λ.mvPolynomialEqAeval U.lv.hExpIdentityIdentity) :=
    WeightsMapCongrLeftTheory.submoduleMatrixSpan w _ fun γ _ => (U.lv.Λ.fix γ _ (hW.1 γ)).mono (hfunImpl γ)
  have hE : ∀ α, IsDeterminedBy (fun o => p.1.ι (w.submoduleInProof_5 1 (X α) o)) (fun o γ' => U.lv.hExpIdentityIdentity γ' o) := by
    intro α o o' h
    have h1 : X α o = X α o' := by
      have h2 : U.lv.hExpIdentityIdentity (Sum.inl α) o = U.lv.hExpIdentityIdentity (Sum.inl α) o' := congrFun h (Sum.inl α)
      rwa [U.lv.hInlIdentity] at h2
    simp only [PairMemDomUpperData.submoduleInProof_5, h1]
  have hEi : MutuallyIndependent (fun α o => p.1.ι (w.submoduleInProof_5 1 (X α) o)) := by
    refine ZeroFreeHalfPlane.LocSubmoduleCondition.locLoc (iffCardSubmoduleIndep.mp hC.valuationIdentity_2).2 fun α o o' h => ?_
    have h1 : X α o = X α o' := congrArg Prod.fst h
    simp only [PairMemDomUpperData.submoduleInProof_5, h1]
  have key := PairMemDomUpperData.logBound_99 w p hu.1.1 hu.2.1 hu.2.2.symm hΛ submoduleMatrix_219 hE hEi (fun α => (s α p).toNNReal)
  have hs : ∀ α, ((s α p).toNNReal : ℝ) = s α p := fun α => Real.coe_toNNReal _ (hC.weights α p).1
  simp only [hs] at key
  unfold spanUnivSubmodule submoduleInProof_115
  rw [← U.lv.wittVectorIdentity]
  exact key

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.IsGaloisLetITheory
