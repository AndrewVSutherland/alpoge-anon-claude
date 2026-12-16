module
public import P.GaloisPrimeEstimates.WitnessContexts.ExistsNeZeroLeRfl
public import P.GaloisPrimeEstimates.WitnessContexts.Submodule
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.LogBound
import P.GaloisReductionEstimates.PrimeDigitCones.LocLocGt
import P.GaloisReductionEstimates.EquivariantFamilies.ZilberPinkHeightsIdentity

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.WeightsMemToListTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem matrixConditionSpan_5 (w : PairMemDomUpperData L) {σ : Type} (s : Finset σ) {u : σ → w.W.M.F}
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

theorem submoduleMatrixSpan_4 (w : PairMemDomUpperData L) {Δ : Type} {Z : MixedSampleSpace → Δ} {σ : Type} (s : Finset σ) {u : σ → w.W.M.F}
    (hu : ∀ i ∈ s, ResidueGeometry.IsFixedByStabilizer Z (u i)) : ResidueGeometry.IsFixedByStabilizer Z (boxSum s u) := by
  unfold boxSum
  have key : ∀ l : List σ, (∀ i ∈ l, ResidueGeometry.IsFixedByStabilizer Z (u i)) →
      ResidueGeometry.IsFixedByStabilizer Z ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => intro _ g _; exact valueEqZero_4 g
    | cons a l ih =>
      intro h
      simp only [List.map_cons, List.foldr_cons]
      exact ENNRealIsDenseTheory.submoduleMatrixGt (h a (by simp)) (ih fun i hi => h i (by simp [hi]))
  exact key _ fun i hi => hu i (Finset.mem_toList.1 hi)

open Classical in
theorem letIInProof_15 {w : PairMemDomUpperData L} {c c₂ cF : ℕ} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {σ : L ≃ₐ[ℚ] L} {κ : Type}
    [Fintype κ] [DecidableEq κ] {iA tA : κ → ℕ} {S : κ → DepTauCardDepData g} {q : κ → ℕ} [∀ α, NeZero (q α)]
    {J : ∀ α, w.MulSemiringActionCarrier sc (q α) (fun τ' => (leRfl_2 σ (g.leRfl (iA α) (tA α)) (S α) τ').of_applyInProof)}
    {Θ : κ → Type} [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
    {X : ∀ α, MixedSampleSpace → expIdentity w.D (q α)} {V : ∀ α, MixedSampleSpace → Θ α} {Ps : Finset (valuationSubringInProof L)} {s : κ → valuationSubringInProof L → ℝ}
    (hyp : NeZeroSubmoduleExpIdentityPhiData w c sc g σ iA tA S q X V Ps s) (U : NeZeroLeRflOfApplyCtxData w c c₂ cF sc g σ iA tA S q J X V Ps)
    (p : valuationSubringInProof L) (hp : p ∈ Ps) :
    letI := U.lv.letIInProof_74
    spanUnivSubmodule w J X V U.lv.subringMvPolynomial s p ≤
      (w.surjectiveIffValuation p).b (U.lv.Λ.mvPolynomialEqAeval U.lv.hExpIdentityIdentity)
          ((w.surjectiveIffValuation p).isUnitIffEval (submoduleInProof_115 w p (fun α => U.lv.hExpIdentityIdentity (inlInr_18 ⟨p, hp⟩ 0 α)) fun α => (s α p).toNNReal)) +
        ∑ α, s α p * Real.log (Fintype.card (Θ α)) := by
  letI := U.lv.letIInProof_74
  set W₁ : MixedSampleSpace → ∀ γ, expIdentity w.D (elimFind (Ps := Ps) g sc.T sc.n q γ) := fun o γ => U.lv.hExpIdentityIdentity γ o with submoduleExpIdentity_38
  have pairInProof_27 := (indepIff (E := W₁) (E' := fun o α => V α o)).mp U.lv.hGt_3
  obtain ⟨hToNNReal_17, hOneIdentity_15, hVW⟩ := pairInProof_27
  have hExpLeMul_4 := (iffCardSubmoduleIndep (E := U.lv.hExpIdentityIdentity)).mp hToNNReal_17
  have hfunImpl : ∀ γ, IsDeterminedBy (U.lv.hExpIdentityIdentity γ) W₁ := fun γ o o' h => congrFun h γ
  have hΛ : IsPolarToInvariants (U.lv.Λ.mvPolynomialEqAeval U.lv.hExpIdentityIdentity) :=
    matrixConditionSpan_5 w _ fun γ _ => U.lv.Λ.topInProof_2 γ (U.lv.hExpIdentityIdentity γ) (hExpLeMul_4.1 γ)
  have submoduleMatrix_219 : ResidueGeometry.IsFixedByStabilizer W₁ (U.lv.Λ.mvPolynomialEqAeval U.lv.hExpIdentityIdentity) :=
    submoduleMatrixSpan_4 w _ fun γ _ => IsFixedByStabilizer.mono (U.lv.Λ.fix γ (U.lv.hExpIdentityIdentity γ) (hExpLeMul_4.1 γ)) (hfunImpl γ)
  set E : ∀ _ : κ, MixedSampleSpace → AlgebraicClosureZMod p.1.P := fun α o => p.1.ι (w.submoduleInProof_5 1 (X α) o) with hBallIdentity_2
  have hE : ∀ α, IsDeterminedBy (E α) W₁ := by
    intro α o o' h
    have h1 := congrFun h (Sum.inl α)
    simp only [submoduleExpIdentity_38, U.lv.hInlIdentity] at h1
    simp only [hBallIdentity_2, PairMemDomUpperData.submoduleInProof_5, h1]
  have indepInProof_41 := ((iffCardSubmoduleIndep (E := fun α o => (X α o, V α o))).mp hyp.valuationIdentity_2).2
  have hEi : MutuallyIndependent E := locLocGt indepInProof_41 (fun α nodeInProof => p.1.ι (lieLeNorm (w.linearIndependentMemSubmodule 1) nodeInProof.1))
  have key := w.logBound_99 p hToNNReal_17.1 hOneIdentity_15 hVW.symm hΛ submoduleMatrix_219 hE hEi (fun α => (s α p).toNNReal)
  have hMatrixGt_2 : submoduleInProof_115 w p (fun α => U.lv.hExpIdentityIdentity (inlInr_18 ⟨p, hp⟩ 0 α)) (fun α => (s α p).toNNReal) =
      ZeroFreeHalfPlane.normLeBoundedContinuousFunction w.W E (fun α => (s α p).toNNReal) := by
    have hZImpl : (fun α o => p.1.ι (w.submoduleInProof_5 1 (U.lv.hExpIdentityIdentity (inlInr_18 (n := sc.n) ⟨p, hp⟩ 0 α)) o)) = E := by
      funext α o
      exact congrArg (fun Y : MixedSampleSpace → expIdentity w.D (elimFind (Ps := Ps) g sc.T sc.n q (Sum.inl α)) =>
        p.1.ι (w.submoduleInProof_5 1 Y o)) (U.lv.hInlIdentity α)
    unfold submoduleInProof_115
    exact congrArg (fun Z => ZeroFreeHalfPlane.normLeBoundedContinuousFunction w.W Z (fun α => (s α p).toNNReal)) hZImpl
  have hsum : ∑ α, ((s α p).toNNReal : ℝ) * Real.log (Fintype.card (Θ α)) =
      ∑ α, s α p * Real.log (Fintype.card (Θ α)) := by
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Real.coe_toNNReal _ (hyp.weights α p).1]
  rw [hMatrixGt_2, ← hsum]
  unfold spanUnivSubmodule
  rw [← U.lv.wittVectorIdentity]
  exact key

end ZeroFreeHalfPlane.Field.QuantitativeImpl.WeightsMemToListTheory
