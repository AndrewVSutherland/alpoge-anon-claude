module
public import P.GaloisReductionEstimates.LiftingModels.TopToExt
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.ResDistSmul
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.NormLeBoundedContinuousFunction
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.DistBound
public import P.GaloisReductionEstimates.CoordinateRenamings.HaveIIsDenseLe
public import P.GaloisReductionEstimates.CoordinateRenamings.Matrix
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.SubmoduleElim
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.IndepGt
public import P.GaloisReductionEstimates.EquivariantFamilies.ZilberPinkHeightsIdentity

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal

namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.IndepHsplitTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : PairMemDomUpperData L)

theorem submoduleMatrixSpan_2 {Δ : Type} {Z : MixedSampleSpace → Δ} {σ : Type} (s : Finset σ) {u : σ → w.W.M.F}
    (h0 : ResidueGeometry.IsFixedByStabilizer Z (0 : w.W.M.F)) (hu : ∀ i ∈ s, ResidueGeometry.IsFixedByStabilizer Z (u i)) :
    ResidueGeometry.IsFixedByStabilizer Z (boxSum s u) := by
  unfold boxSum
  have key : ∀ l : List σ, (∀ i ∈ l, ResidueGeometry.IsFixedByStabilizer Z (u i)) →
      ResidueGeometry.IsFixedByStabilizer Z ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => intro _; simpa using h0
    | cons a l ih =>
      intro h
      simp only [List.map_cons, List.foldr_cons]
      exact ENNRealIsDenseTheory.submoduleMatrixGt (h a (by simp)) (ih fun i hi => h i (by simp [hi]))
  exact key _ fun i hi => hu i (Finset.mem_toList.1 hi)

theorem matrixConditionSpan_6 {σ : Type} (s : Finset σ) {u : σ → w.W.M.F} (h0 : IsPolarToInvariants (0 : w.W.M.F))
    (hu : ∀ i ∈ s, IsPolarToInvariants (u i)) : IsPolarToInvariants (boxSum s u) := by
  unfold boxSum
  have key : ∀ l : List σ, (∀ i ∈ l, IsPolarToInvariants (u i)) → IsPolarToInvariants ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => intro _; simpa using h0
    | cons a l ih =>
      intro h
      simp only [List.map_cons, List.foldr_cons]
      exact (Ext.isClosedMatrixCondition w.toExt).2.1 _ _ (h a (by simp)) (ih fun i hi => h i (by simp [hi]))
  exact key _ fun i hi => hu i (Finset.mem_toList.1 hi)

end ZeroFreeHalfPlane.Field.QuantitativeImpl.IndepHsplitTheory

namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.ToExtExtTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : PairMemDomUpperData L)

theorem twoNeZeroSubmoduleElimLe (p : valuationSubringInProof L) {Γ₁ : Type} {W₁ : MixedSampleSpace → Γ₁} (hW₁ : Loc W₁) {κ : Type} [Fintype κ]
    [DecidableEq κ] {Θ : κ → Type} [∀ α, Fintype (Θ α)] {V : ∀ α, MixedSampleSpace → Θ α} (hV : IsUniformLocal fun o α => V α o)
    (hVW : Indep (fun o α => V α o) W₁) {Λ : w.W.M.F} (hΛ : IsPolarToInvariants Λ) (submoduleMatrix_219 : ResidueGeometry.IsFixedByStabilizer W₁ Λ)
    {Γ : κ → Type} {E : ∀ α, MixedSampleSpace → Γ α} (hE : ∀ α, IsDeterminedBy (E α) W₁) (hEi : MutuallyIndependent E) (s : κ → ℝ≥0) :
    (w.surjectiveIffValuation p).b Λ ((w.surjectiveIffValuation p).isUnitIffEval (ZeroFreeHalfPlane.normLeBoundedContinuousFunction w.W (fun α => pairVariables (E α) (V α)) s)) ≤
      (w.surjectiveIffValuation p).b Λ ((w.surjectiveIffValuation p).isUnitIffEval (ZeroFreeHalfPlane.normLeBoundedContinuousFunction w.W E s)) := by
  classical
  have hK : ∃ c : L, c ≠ 0 ∧ c ≠ 1 := ⟨2, two_ne_zero, by norm_num⟩
  set Z' := IndepHsplitTheory.submoduleElim E V with hZ'
  have hAlgebraicIndependentGt : MutuallyIndependent Z' := IndepHsplitTheory.submoduleElim_2 hV hVW hE hEi
  have hLocIdentity_6 : ∀ j, Loc (Z' j) := hAlgebraicIndependentGt.1
  set mvPowerSeries_4 : Finset κ → κ ⊕ κ → ℝ≥0 := fun S => Sum.elim s fun α => if α ∈ S then s α else 0 with htS
  have pairInProof_27 : ZeroFreeHalfPlane.normLeBoundedContinuousFunction w.W (fun α => pairVariables (E α) (V α)) s = ZeroFreeHalfPlane.normLeBoundedContinuousFunction w.W Z' (mvPowerSeries_4 Finset.univ) := by
    have hα : ∀ α, s α • entropyFiltration w.W (pairVariables (E α) (V α)) =
        ZeroFreeHalfPlane.normLeBoundedContinuousFunction w.W Z' (s α • (Pi.single (Sum.inl α) 1 + Pi.single (Sum.inr α) 1)) := by
      intro α
      rw [ZeroFreeHalfPlane.spanIdentitySmulApplyEq]
      have h := ZeroFreeHalfPlane.singleIdentity_33 w.W hAlgebraicIndependentGt hLocIdentity_6 (i := Sum.inl α) (j := Sum.inr α) Sum.inl_ne_inr
      rw [← h]
      rfl
    unfold ZeroFreeHalfPlane.normLeBoundedContinuousFunction
    rw [show (fun α => s α • entropyFiltration w.W (pairVariables (E α) (V α))) = fun α =>
        ZeroFreeHalfPlane.normLeBoundedContinuousFunction w.W Z' (s α • (Pi.single (Sum.inl α) 1 + Pi.single (Sum.inr α) 1)) from funext hα]
    rw [ZeroFreeHalfPlane.spanEqSum w.W hK hAlgebraicIndependentGt hLocIdentity_6]
    unfold ZeroFreeHalfPlane.normLeBoundedContinuousFunction
    congr 2
    funext j
    rcases j with β | β <;> simp [htS, Finset.sum_apply, Pi.single_apply]
  have hEmptyIdentity_3 : ZeroFreeHalfPlane.normLeBoundedContinuousFunction w.W E s = ZeroFreeHalfPlane.normLeBoundedContinuousFunction w.W Z' (mvPowerSeries_4 ∅) := by
    have hα : ∀ α, s α • entropyFiltration w.W (E α) = ZeroFreeHalfPlane.normLeBoundedContinuousFunction w.W Z' (Pi.single (Sum.inl α) (s α)) := by
      intro α
      rw [ZeroFreeHalfPlane.singleIdentity_17]
      rfl
    conv_lhs => unfold ZeroFreeHalfPlane.normLeBoundedContinuousFunction
    rw [show (fun α => s α • entropyFiltration w.W (E α)) = fun α => ZeroFreeHalfPlane.normLeBoundedContinuousFunction w.W Z' (Pi.single (Sum.inl α) (s α)) from
      funext hα]
    rw [ZeroFreeHalfPlane.spanEqSum w.W hK hAlgebraicIndependentGt hLocIdentity_6]
    congr 1
    funext j
    rcases j with β | β <;> simp [htS, Finset.sum_apply, Pi.single_apply]
  rw [pairInProof_27, hEmptyIdentity_3]
  have hF0 : ∀ {Δ : Type} (colIdentity_3 : MixedSampleSpace → Δ), IsDeterminedBy W₁ colIdentity_3 → ResidueGeometry.IsFixedByStabilizer colIdentity_3 (0 : w.W.M.F) := by
    intro Δ colIdentity_3 hW
    have h := ENNRealIsDenseTheory.submoduleMatrix_7 (IsFixedByStabilizer.mono (submoduleMatrix_3 (W := w.W) hW₁) hW) (0 : ℝ≥0)
    rwa [RadialMetricAction.zero_smul'] at h
  have inlInr : IsPolarToInvariants (0 : w.W.M.F) := by
    have h := (matrixCondition (W := w.W) hW₁).smul (0 : ℝ≥0)
    rwa [RadialMetricAction.zero_smul'] at h
  have key : ∀ S : Finset κ, (w.surjectiveIffValuation p).b Λ ((w.surjectiveIffValuation p).isUnitIffEval (ZeroFreeHalfPlane.normLeBoundedContinuousFunction w.W Z' (mvPowerSeries_4 S))) ≤
      (w.surjectiveIffValuation p).b Λ ((w.surjectiveIffValuation p).isUnitIffEval (ZeroFreeHalfPlane.normLeBoundedContinuousFunction w.W Z' (mvPowerSeries_4 ∅))) := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact le_rfl
    | insert a S ha ih =>
      refine le_trans ?_ ih
      have hsplit : mvPowerSeries_4 (insert a S) = mvPowerSeries_4 S + Pi.single (Sum.inr a) (s a) := by
        funext j
        rcases j with β | β
        · simp [htS, Pi.single_apply]
        · by_cases hβ : β = a
          · subst hβ
            simp [htS, ha]
          · simp [htS, hβ, Pi.single_apply]
      rw [hsplit, ZeroFreeHalfPlane.addIdentity_48 w.W hK hAlgebraicIndependentGt hLocIdentity_6, ZeroFreeHalfPlane.singleIdentity_17]
      set colIdentity_3 : MixedSampleSpace → Γ₁ × (∀ β : {β : κ // β ≠ a}, Θ β.1) := pairVariables W₁ fun o β => V β.1 o with hSubsetIdentity
      have hW : IsDeterminedBy W₁ colIdentity_3 := fun o o' h => congrArg Prod.fst h
      have hind : Indep (V a) colIdentity_3 := IndepHsplitTheory.indepGt_14 hV hVW a
      have hPowIdentity_94 : ResidueGeometry.IsFixedByStabilizer colIdentity_3 (ZeroFreeHalfPlane.normLeBoundedContinuousFunction w.W Z' (mvPowerSeries_4 S)) := by
        unfold ZeroFreeHalfPlane.normLeBoundedContinuousFunction
        refine IndepHsplitTheory.submoduleMatrixSpan_2 w _ (hF0 colIdentity_3 hW) ?_
        intro j _
        rcases j with α | β
        · exact ENNRealIsDenseTheory.submoduleMatrix_7 (IsFixedByStabilizer.mono (submoduleMatrix_3 (W := w.W) (hLocIdentity_6 (Sum.inl α)))
            fun o o' h => hE α o o' (congrArg Prod.fst h)) _
        · by_cases hβ : β ∈ S
          · have hNeInProof : β ≠ a := fun h => ha (h ▸ hβ)
            exact ENNRealIsDenseTheory.submoduleMatrix_7 (IsFixedByStabilizer.mono (submoduleMatrix_3 (W := w.W) (hLocIdentity_6 (Sum.inr β)))
              fun o o' h => congrFun (congrArg Prod.snd h) ⟨β, hNeInProof⟩) _
          · have h0 : mvPowerSeries_4 S (Sum.inr β) = 0 := by simp [htS, hβ]
            rw [h0, RadialMetricAction.zero_smul']
            exact hF0 colIdentity_3 hW
      have hMatrixConditionEqBy_4 : IsPolarToInvariants (ZeroFreeHalfPlane.normLeBoundedContinuousFunction w.W Z' (mvPowerSeries_4 S)) := by
        unfold ZeroFreeHalfPlane.normLeBoundedContinuousFunction
        exact IndepHsplitTheory.matrixConditionSpan_6 w _ inlInr fun j _ => (matrixCondition (W := w.W) (hLocIdentity_6 j)).smul _
      exact haveIIsDenseLe (hxDistIdentity w.toSubmoduleMaskElimMaskData) p (IndepHsplitTheory.quantitativeInProof_10 hV a) hind hPowIdentity_94 hMatrixConditionEqBy_4
        (IsFixedByStabilizer.mono submoduleMatrix_219 hW) hΛ (s a)
  exact key Finset.univ

end ZeroFreeHalfPlane.Field.QuantitativeImpl.ToExtExtTheory
