module

public import P.ResidueBoxFamilies.RampProfiles.BigOperatorsElim
public import P.ResidueBoxFamilies.RampProfiles.NeZeroMatrixSubringBoxData
public import P.ResidueBoxFamilies.RampProfiles.ThinNEq
public import P.ResidueBoxFamilies.RampProfiles.AddBoundThinThinData
public import P.ResidueBoxFamilies.RampProfiles.Quantitative
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition
public import P.ResidueBoxFamilies.RampProfiles.PowLeThin
public import P.ResidueBoxFamilies.RampProfiles.QLePow
public import P.ResidueBoxFamilies.UniformVariables.CutOutInWeightGtSqrt
public import P.ResidueBoxFamilies.RampProfiles.MatrixLog
public import P.ResidueBoxFamilies.OrderReduction.ULeMvPolynomial
public import P.ResidueBoxFamilies.RampProfiles.PowBound2
public import P.ResidueBoxFamilies.ProductApproximation.InlAbsurd
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.ExistsOneDivInvAnti
public import P.ResidueBoxFamilies.UniformVariables.ActGt
public import P.ResidueBoxFamilies.OrderReduction.ElimBoundHRData
import P.BoxTileEstimates.TiledBoxFamilies.DistIdentity

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles.SqrtRpowLeRpowOfExponentLeTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.FilterExpCondition ArtinLSeries.RampProfiles

open Classical

theorem powBoundInProof_813 (hH : NeZeroMeasurableConditionCondition) : ∃ naturalInProof_34 : ℕ, ∀ CutOutInWeightContainsSpecial : ℝ, 0 < CutOutInWeightContainsSpecial → ∃ C : ℝ, 1 ≤ C ∧ ∀ ce : ℕ, naturalInProof_34 ≤ ce →
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (h η : ℝ) (n m : ℕ) (σ₁ σ₀ : Type) [Fintype σ₁] [DecidableEq σ₁]
      [Nonempty σ₁] [Fintype σ₀] [DecidableEq σ₀] (g : σ₁ ⊕ σ₀ → ℤ → ℕ) (side N : ℕ) (D o ε U δ : ℝ),
    RpowLeRpowOfExponentLeRpowOneTheory.AddBoundThinThinData ce c B x sc h → sc.n = n → PowLeNamesEtaBoxData c Θ sc h η (Fintype.card (σ₁ ⊕ σ₀)) →
    c * Real.log (h * sc.T) ≤ n → m ≤ n → AddMonoidAlgebraCondition η g → (∀ α k, g α k ≤ m) →
    (Fintype.card (σ₁ ⊕ σ₀) : ℝ) ≤ CutOutInWeightContainsSpecial * Fintype.card σ₁ →
    Θ ^ 25 ≤ N → (N : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) → side * Real.log 2 ≤ Θ →
    sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ 2 ^ side → η ≤ (side * Real.log 2) ^ (-3 : ℝ) →
    0 ≤ D → N * D ≤ h * sc.T / 2 → 0 ≤ ε → ε ≤ 1 / 4 → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ →
    sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    ∀ s : mvPolynomialInProof_2 w sc h η (fun α => MatrixInProof.matrixInProof_42 (g α)) (fun _ => 2 ^ side) D (Θ ^ 2)
        (o + sc.T ^ (-(19 / 20 : ℝ))) (2 * ε + ResidueFamilyEstimates.oneInProof sc 5),
    ResidueFamilyEstimates.AlgebraMapCondition_2 sc (fun α => (MatrixInProof.matrixInProof_42 (g α)).of_applyInProof h η) s.y (3 * sc.n * Real.log sc.Y) (U - 10 * Real.log sc.T)
      (2 * δ + ResidueFamilyEstimates.oneInProof sc 5) →
    Nonempty (NeZeroMvPolynomialMatrixBoxData w sc h η (σ₁ × Fin N) (fun α => g (Sum.inl α.1)) (2 ^ side)
      (N * D - N * h * (∑ i : σ₀, MatrixInProof.wt (MatrixInProof.matrixInProof_42 (g (Sum.inr i))) η m 0 (logInProof_3 η)) * (side * Real.log 2) +
        C * h * Fintype.card (σ₁ ⊕ σ₀) * N * (n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1))
      (Θ ^ C * N) (Real.sqrt N * o + sc.T ^ (-(9 / 10 : ℝ))) (C * ε + ResidueFamilyEstimates.oneInProof sc 9) (3 * sc.n * Real.log sc.Y)
      (U - side * Real.log 2 - c₀ * Real.log sc.T) (C * δ + ResidueFamilyEstimates.oneInProof sc 9)) := by
  obtain ⟨c₀, hRMembership⟩ := CutOutInWeightImpl.existsNeZeroFrame hH
  obtain ⟨hSide_6, isLtInProof_6⟩ := NEqSqrtTheory.artinLSeriesGtOfApply c₀
  obtain ⟨hBox_25, hJLeIsLocalRing⟩ := NEqSqrtTheory.qLePow hH c₀
  obtain ⟨hHcomap_2, hCm⟩ := ToExtBigOperatorsTheory.uLeMvPolynomial_3 hH
  obtain ⟨hMaxInProof_3, hMatrixBound_9⟩ := ToExtBigOperatorsTheory.powBoundInProof_339 c₀
  refine ⟨hSide_6 + hBox_25 + hHcomap_2 + hMaxInProof_3, fun CutOutInWeightContainsSpecial hKc => ?_⟩
  obtain ⟨C, hcomapImpl, extInProof_15⟩ := hMatrixBound_9 CutOutInWeightContainsSpecial hKc
  refine ⟨C, hcomapImpl, fun ce hce => ?_⟩
  obtain ⟨c₁, hR⟩ := isLtInProof_6 ce (by omega)
  obtain ⟨c₂, hJImpl⟩ := hJLeIsLocalRing ce (by omega)
  obtain ⟨c₃, hAddIdentity_11⟩ := hCm ce (by omega)
  obtain ⟨c₄, hN⟩ := extInProof_15 ce (by omega)
  refine ⟨c₁ + c₂ + c₃ + c₄ + 20, fun c hc => ?_⟩
  intro Θ B x w sc h η n m σ₁ σ₀ _ _ _ _ _ g side N D o ε U δ hS hn stepsInProof hclImpl hm sizesInProof_7 hg hK hN1 hN2 hz hq hη
    hD transcendentalZMod hε0 hSubMemPow hONonneg_2 hPrimrecSuccIdentity hδ extInProof hU2Impl s hMatrixGtOfApply
  haveI : Nonempty (σ₁ ⊕ σ₀) := ⟨Sum.inl (Classical.arbitrary σ₁)⟩
  have hh : 0 < h := lt_of_lt_of_le (by have := sc.tEqLeSelfPowLe; positivity) hS.hPowLeH
  have hValueNonneg_21 : 0 < η := stepsInProof.subringMembershipIdentity
  have existsCongr : η ≤ 1 / 50 := stepsInProof.arithmeticPos.trans (by norm_num)
  have hβ : (MeasurableCeilLtSelfPowTheory.expToNat hh hValueNonneg_21 existsCongr 0 (logInProof_3 η)).β = h := by simp [MeasurableCeilLtSelfPowTheory.expToNat]
  have hP : ∀ α, (MatrixInProof.matrixInProof_42 (g α)).SubringLamCondition m 0 (logInProof_3 η) := fun α =>
    ToExtBigOperatorsTheory.matrixLog_3 hValueNonneg_21 (hg α) (fun k hk => sizesInProof_7 α k hk)
  have AlgSpanBoundCondition : NEqSqrtTheory.MatrixNEqStepPowLeData ce c Θ B x sc h η n m (σ₁ ⊕ σ₀) (Fintype.card (σ₁ ⊕ σ₀)) N side
      (fun α => MatrixInProof.matrixInProof_42 (g α)) (fun _ => side) U :=
    ⟨hS, hn, stepsInProof, inferInstance, by linarith [stepsInProof.names, stepsInProof.ge], hN1, hN2, by exact_mod_cast hm, hP,
      fun _ => le_rfl, fun _ => hq, hz, hη, hclImpl, extInProof⟩
  obtain ⟨hByIdentity, separableInProof_20, ⟨Ω, hClosedBallCons⟩, hHfLe⟩ := hR c (by omega) Θ B x w sc h η n m (σ₁ ⊕ σ₀)
    (Fintype.card (σ₁ ⊕ σ₀)) N side (fun α => MatrixInProof.matrixInProof_42 (g α)) (fun _ => side) U hh hValueNonneg_21 existsCongr AlgSpanBoundCondition
  obtain ⟨hJ0Impl, hM1, hM2, hM3, containsSpecialLinearLog, logInProof_150, h5, hSide_11, hdescInProof_4⟩ := hJImpl c (by omega) Θ B x w sc h η n m
    (σ₁ ⊕ σ₀) (Fintype.card (σ₁ ⊕ σ₀)) N side (fun α => MatrixInProof.matrixInProof_42 (g α)) (fun _ => side) U AlgSpanBoundCondition
  obtain ⟨⟨hCorePowBound_6, hCorePowBound_10, hCorePowBound_9, hCorePowBound_4, hCorePowBound_8, hCorePowBound_12⟩, ⟨coreInProof_15, coreInProof_18, hCorePowBound_11, hCorePowBound_2, hCorePowBound_7, hCorePowBound, hCorePowBound_3, hCorePowBound_5⟩, toNNRealSubmodule, powBoundInProof_3, addLePow, mulLePow_4, coreInProof_4, hMulEqLeTrans, hDepthEqBy,
    hMulIdentityEqAckMonoRight, hPowBoundCore, hNeInProof_7, hP1Distinct⟩ := hN c (by omega) Θ B x sc h η n m σ₁ σ₀ g side N D o ε U δ hS hn stepsInProof hclImpl hm sizesInProof_7 hg
    hK hN1 hN2 hz hq hη hD transcendentalZMod hε0 hSubMemPow hONonneg_2 hPrimrecSuccIdentity hδ extInProof hU2Impl
  obtain ⟨y, hyR, hyDImpl, hyA⟩ := hAddIdentity_11 c (by omega) Θ B x w sc h η n m (σ₁ ⊕ σ₀) (Fintype.card (σ₁ ⊕ σ₀)) N side
    (fun α => MatrixInProof.matrixInProof_42 (g α)) U AlgSpanBoundCondition hD hCorePowBound_12 (by positivity) le_rfl hCorePowBound_6 hCorePowBound_10 hCorePowBound_9 hCorePowBound_4 hCorePowBound_8 hU2Impl s hMatrixGtOfApply
  let J : ∀ α : σ₁ ⊕ σ₀, w.AtTopMeasureCondition sc (2 ^ side) ((MatrixInProof.matrixInProof_42 (g α)).of_applyInProof h η) := fun α => (hJ0Impl α).some
  let ArithmeticActionDenCondition : σ₁ ⊕ σ₀ → ℕ := fun _ => 2 ^ (side + 2 * sc.n)
  have realInProof_76 : ∀ α, (((fun _ : σ₁ ⊕ σ₀ => 2 ^ side) α : ℕ) : ℝ) *
      ((MeasurableCeilLtSelfPowTheory.expToNat hh hValueNonneg_21 existsCongr 0 (logInProof_3 η)).β * sc.T) ^ c₀ ≤ ArithmeticActionDenCondition α := by
    intro α
    rw [hβ]
    exact hM1 α
  have hQLeSide : ∀ α (Q : ℕ) [NeZero Q], ArithmeticActionDenCondition α ≤ Q → Q ≤ ArithmeticActionDenCondition α * (fun _ : σ₁ ⊕ σ₀ => 2 ^ side) α →
      Nonempty (w.AtTopMeasureCondition sc Q ((MatrixInProof.matrixInProof_42 (g α)).of_applyInProof h η)) := fun α Q _ h1 h2 => hM3 α Q h1 h2
  let q' : σ₀ → ℕ := fun _ => 2 ^ (5 * sc.n)
  have hOneLeIffNeZeroIdentity_2 : ∀ i, (5 : ℝ) ^ sc.n * sc.T ^ c₀ ≤ q' i := by
    intro i
    push_cast [q']
    exact h5
  have hLogBound_66 : ∀ i, (q' i : ℝ) * ((MeasurableCeilLtSelfPowTheory.expToNat hh hValueNonneg_21 existsCongr 0 (logInProof_3 η)).β * sc.T) ^ (2 * c₀) ≤
      (((fun _ : σ₁ ⊕ σ₀ => 2 ^ side) (Sum.inr i) : ℕ) : ℝ) := by
    intro i
    rw [hβ]
    push_cast [q']
    exact hSide_11 (Sum.inr i)
  let ζ' : ∀ i, NeZeroFamZModCellData w sc (q' i) ((MatrixInProof.matrixInProof_42 (g (Sum.inr i))).of_applyInProof h η) := fun i =>
    (hdescInProof_4 (Sum.inr i)).choose
  have hζ' : ∀ i (X : MixedSampleSpace → ZMod (q' i)), IsUniformLocal X →
      |radius ((ζ' i).Y X) ^ 2 - rangeIoi sc.n ((MatrixInProof.matrixInProof_42 (g (Sum.inr i))).of_applyInProof h η)
        ((MatrixInProof.matrixInProof_42 (g (Sum.inr i))).of_applyInProof h η)| ≤ 1 / sc.T :=
    fun i X hX => (hdescInProof_4 (Sum.inr i)).choose_spec.powEqFinrank X hX
  have hy₀ : ∀ X : MixedSampleSpace → ∀ k : (σ₁ ⊕ σ₀) × Fin N, ZMod ((fun _ : σ₁ ⊕ σ₀ => 2 ^ side) k.1), IsUniformLocal X →
      w.IsHomogeneousSubalgebraCondition (y.Y X) (Θ ^ 5 * Real.sqrt N) (N * D + h)
          (Real.sqrt N * (o + sc.T ^ (-(19 / 20 : ℝ))) + 1 / sc.T) ∧
        dist (y.Y X) (w.spanUniv_7 N J fun k ω => X ω k) ≤
          (2 * ε + ResidueFamilyEstimates.oneInProof sc 5 + ResidueFamilyEstimates.oneInProof sc 6) * Real.sqrt ((Fintype.card (σ₁ ⊕ σ₀) * N : ℕ) : ℝ) :=
    fun X hX => ⟨hyR X hX, hyDImpl J X hX⟩
  have hI : ValuationSubringDistCondition w.A := fun ℓ x x' hx hx' => distIdentity_22 w.exact ℓ hx hx'
  obtain ⟨submoduleInProof_35, hNBound_4, y', -, hnr, hrtImpl, -, hkp, -⟩ := hRMembership w hI sc (MeasurableCeilLtSelfPowTheory.expToNat hh hValueNonneg_21 existsCongr 0 (logInProof_3 η))
    (2 * Θ) (side * Real.log 2) separableInProof_20 σ₁ σ₀ N (fun α => (MatrixInProof.matrixInProof_42 (g α)).of_applyInProof h η) (fun _ => 2 ^ side) Ω
    hClosedBallCons J ArithmeticActionDenCondition realInProof_76 hM2 hQLeSide q' hOneLeIffNeZeroIdentity_2 hLogBound_66 ζ' hζ' y _ _ _ (2 * ε + ResidueFamilyEstimates.oneInProof sc 5 + ResidueFamilyEstimates.oneInProof sc 6) hy₀ coreInProof_15 coreInProof_18 hCorePowBound_11
    (by rw [hβ]; exact hCorePowBound_2) hCorePowBound_7 hCorePowBound hCorePowBound_3 hCorePowBound_5 ((h * sc.T) ^ 2) sc.T (1 / sc.T) hHfLe toNNRealSubmodule (by rw [hβ]; exact powBoundInProof_3)
    (by rw [hβ]; exact addLePow)
  have hC2Nonneg : (20 : ℝ) ≤ ((c₁ + c₂ + c₃ + c₄ + 20 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 20 ≤ c₁ + c₂ + c₃ + c₄ + 20)
  have hUle : U - side * Real.log 2 - ((c₁ + c₂ + c₃ + c₄ + 20 : ℕ) : ℝ) * Real.log sc.T ≤
      U - 20 * Real.log sc.T := by
    have := mul_le_mul_of_nonneg_right hC2Nonneg hP1Distinct
    linarith
  have hMatrixGt_6 : ResidueFamilyEstimates.AlgebraMapCondition_2 sc (fun α : σ₁ × Fin N => (MatrixInProof.matrixInProof_42 (g (Sum.inl α.1))).of_applyInProof h η) y'
      (3 * sc.n * Real.log sc.Y) (U - side * Real.log 2 - ((c₁ + c₂ + c₃ + c₄ + 20 : ℕ) : ℝ) * Real.log sc.T)
      (C * δ + ResidueFamilyEstimates.oneInProof sc 9) := by
    intro Q _ hQ hQl J'
    have inrInProof_38 : ∀ j : σ₀, (((fun _ : σ₁ ⊕ σ₀ => 2 ^ side) (Sum.inr j) : ℕ) : ℝ) * sc.T ^ 10 ≤
        (((fun _ : σ₀ => 2 ^ (side + 2 * sc.n)) j : ℕ) : ℝ) := fun j => (containsSpecialLinearLog (Sum.inr j)).1
    have hLoLeLog_2 : ∀ j : σ₀, 3 * sc.n * Real.log sc.Y ≤ Real.log (((fun _ : σ₀ => 2 ^ (side + 2 * sc.n)) j : ℕ) : ℝ) ∧
        Real.log (((fun _ : σ₀ => 2 ^ (side + 2 * sc.n)) j : ℕ) : ℝ) ≤ U - 20 * Real.log sc.T :=
      fun j => ⟨(containsSpecialLinearLog (Sum.inr j)).2.1, hPowBoundCore⟩
    let J₀ : ∀ j : σ₀, w.AtTopMeasureCondition sc ((fun _ : σ₀ => 2 ^ (side + 2 * sc.n)) j)
        ((MatrixInProof.matrixInProof_42 (g (Sum.inr j))).of_applyInProof h η) := fun j =>
      (hM3 (Sum.inr j) (2 ^ (side + 2 * sc.n)) le_rfl (Nat.le_mul_of_pos_right _ (by positivity))).some
    have hMaxIdentity_14 : ∀ k, 3 * sc.n * Real.log sc.Y ≤ Real.log (Q k) ∧ Real.log (Q k) ≤ U - 20 * Real.log sc.T :=
      fun k => ⟨(hQl k).1, (hQl k).2.trans hUle⟩
    have hk := NEqSqrtTheory.cutOutInWeightGtSqrt (q := fun _ : σ₁ ⊕ σ₀ => 2 ^ side)
      (p := fun α => (MatrixInProof.matrixInProof_42 (g α)).of_applyInProof h η) y hyA inrInProof_38 hLoLeLog_2 J₀ hQ hMaxIdentity_14 J'
    exact actInProof (hkp _ _ hk) hMulIdentityEqAckMonoRight
  let sideMatrix : ∀ k : σ₁ × Fin N, NeZeroFamZModCellData w sc (2 ^ side) ((MatrixInProof.matrixInProof_42 (g (Sum.inl k.1))).of_applyInProof h η) := fun k =>
    (ResidueFamilyEstimates.existsOneDivInvAnti hByIdentity (logInProof_150 (Sum.inl k.1)) (J (Sum.inl k.1))).choose
  have hSubfieldIdentity : ∀ k, (sideMatrix k).toFamImpl = (J (Sum.inl k.1)).toNeZeroSubmoduleZModDigitsData.toFamImpl ∧ ResidueFamilyEstimates.NeZeroSubmoduleZModData (sideMatrix k) := fun k =>
    (ResidueFamilyEstimates.existsOneDivInvAnti hByIdentity (logInProof_150 (Sum.inl k.1)) (J (Sum.inl k.1))).choose_spec
  have hpi : (FamImpl.productSubmodules fun k : σ₁ × Fin N => (sideMatrix k).toFamImpl) =
      FamImpl.productSubmodules fun k : σ₁ × Fin N => (J (Sum.inl k.1)).toNeZeroSubmoduleZModDigitsData.toFamImpl := by
    congr 1
    funext k
    exact (hSubfieldIdentity k).1
  refine ⟨⟨⟨sideMatrix, fun k => (hSubfieldIdentity k).2, y', rationalPoint hrtImpl coreInProof_4 (by rw [hβ]; exact mulLePow_4) hMulEqLeTrans, ?_⟩, hMatrixGt_6⟩⟩
  intro X hX
  rw [hpi]
  exact (hnr X hX).trans hDepthEqBy

end ArtinLSeries.RampProfiles.SqrtRpowLeRpowOfExponentLeTheory
