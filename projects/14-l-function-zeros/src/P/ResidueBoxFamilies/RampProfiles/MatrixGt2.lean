module

public import P.ResidueBoxFamilies.RampProfiles.OrderReductionHypotheses3
public import P.ResidueBoxFamilies.RampProfiles.NeZeroMatrixSubringBoxData
public import P.ResidueBoxFamilies.ProductApproximation.SwapElim
public import P.ResidueBoxFamilies.RampProfiles.PowLeThin
public import P.ResidueBoxFamilies.RampProfiles.QLePow
public import P.ResidueBoxFamilies.ProductApproximation.PowBound5
public import P.ResidueBoxFamilies.UniformVariables.CutOutInWeightGtSqrt
public import P.ResidueBoxFamilies.RampProfiles.MatrixLeSqrt
public import P.ResidueBoxFamilies.OrderReduction.DistComm
public import P.ResidueBoxFamilies.RampProfiles.ActPiCongrLeft
public import P.ResidueBoxFamilies.ProductApproximation.InlAbsurd
public import P.ResidueBoxFamilies.RampProfiles.FamLeCard
public import P.ResidueBoxFamilies.RampProfiles.SubmoduleBound
public import P.ResidueBoxFamilies.RampProfiles.OfApplyIdentity
public import P.ResidueBoxFamilies.UniformVariables.ActGt
public import P.ResidueBoxFamilies.RationalPointProperty.ZModGtRestrict
public import P.ResidueBoxFamilies.FamilyClosenessBounds.ProductSubmodules
import P.BoxTileEstimates.TiledBoxFamilies.DistIdentity

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles.NEqSqrtTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.FilterExpCondition ArtinLSeries.RampProfiles

open Classical

theorem cardMatrix_8 {ce c : ℕ} {Θ B x : ℝ} {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ} {n m r : ℕ} {σ : Type} [Fintype σ]
    {N' eq eq₂ q₃ : ℕ} {k₀ : ℤ} {a b : σ → MatrixInProof} {D R o e U δ δ₁ subringInProof_5 neZeroSubring em : ℝ}
    (H : OrderReductionHypotheses ce c Θ B x sc h η n m r σ N' eq eq₂ q₃ k₀ a b D R o e U δ δ₁ subringInProof_5 neZeroSubring em) :
    MatrixNEqStepPowLeData ce c Θ B x sc h η n m (σ ⊕ σ) (Fintype.card σ) N' eq (matrixInProof_291 a) (elimInProof_114 σ eq eq₂) U := by
  have hT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.tEqLeSelfPowLe
  have memComplSingletonIff_2 : ((2 : ℝ) ^ eq₂) ≤ 2 ^ eq :=
    le_trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hT)) H.hPowBound_43
  have hle : eq₂ ≤ eq := by
    by_contra hc
    push_neg at hc
    have := pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) hc
    linarith
  refine ⟨H.isDedekindDomainNeIsIntegral, H.n_eq, H.step, ⟨Sum.inl H.nonempty.some⟩, ?_, H.posCardLe, H.expBound_3, H.natAbsLeSubgroup, ?_, ?_, ?_, H.hCardBound, H.hLogBound_29, H.hLogLeN, H.arithmeticAllDegreesFormLe⟩
  · rw [Fintype.card_sum]
    push_cast
    linarith [H.step.names]
  · rintro (α | α)
    · exact PowLeNamesTheory.MinLeMinRightTsubLeTsubRightTheory.matrixInProof_324 (H.forAllData_2 α) _
    · exact PowLeNamesTheory.MinLeMinRightTsubLeTsubRightTheory.matrixInProof_404 (H.forAllData_2 α) _
  · rintro (α | α)
    · exact hle
    · exact le_rfl
  · rintro (α | α)
    · exact H.hPowBound_61
    · exact H.hPowBound_61.trans memComplSingletonIff_2

theorem matrixGt_51 (hH : NeZeroMeasurableConditionCondition) : ∃ (naturalInProof_34 : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ ce : ℕ, naturalInProof_34 ≤ ce → ∃ c : ℕ,
    ∀ (Θ B x : ℝ) (w : PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (h η : ℝ) (n m r : ℕ) (σ : Type) [Fintype σ] [DecidableEq σ]
      (N' eq eq₂ : ℕ) (q₃ : ℕ) [NeZero q₃] (k₀ : ℤ) (a b : σ → MatrixInProof) (D R o ν e U δ δ₁ subringInProof_5 neZeroSubring em : ℝ),
    OrderReductionHypotheses ce c Θ B x sc h η n m r σ N' eq eq₂ q₃ k₀ a b D R o e U δ δ₁ subringInProof_5 neZeroSubring em →
    NeZeroMatrixSubringBoxData_2 w sc h η σ (2 ^ eq) (2 ^ eq₂) q₃ a b (1 / 2) (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ subringInProof_5 neZeroSubring
      em →
    Nonempty (NeZeroMatrixSubringBoxData w sc h η (σ × Fin N') (2 ^ eq₂) q₃ (fun α => matrixInProof_111 (a α.1) (1 / 2))
      (fun α => b α.1) 0 (1 / 2)
      (N' * (D - h * (∑ α, MatrixInProof.wt (matrixInProof_146 (a α) (1 / 2)) η m 0 (logInProof_3 η)) * (eq * Real.log 2)) +
        C * h * Fintype.card σ * N' * (n ^ 2 + e * n * (eq * Real.log 2) ^ 2 + 1))
      (Θ ^ C * N') (Real.sqrt N' * o + sc.T ^ (-(9 / 10 : ℝ))) (C * Real.sqrt ((m + 1) * Fintype.card (σ × Fin N')))
      (C * e + ResidueFamilyEstimates.oneInProof sc 9) (3 * sc.n * Real.log sc.Y) (U - eq * Real.log 2 - c * Real.log sc.T) (C * δ + ResidueFamilyEstimates.oneInProof sc 9)
      (δ₁ + ResidueFamilyEstimates.oneInProof sc 9) subringInProof_5 (C * N' * (neZeroSubring + Θ ^ C)) (C * N' * em)) := by
  obtain ⟨c₀, hRMembership⟩ := CutOutInWeightImpl.existsNeZeroFrame hH
  obtain ⟨hSide_6, isLtInProof_6⟩ := artinLSeriesGtOfApply c₀
  obtain ⟨hBox_25, hJLeIsLocalRing⟩ := qLePow hH c₀
  obtain ⟨hMaxInProof_3, C, submoduleMatrix_8, -, hMatrixBound_9⟩ := powBoundInProof_339 c₀ 2
  refine ⟨hSide_6 + hBox_25 + hMaxInProof_3, C, by linarith, fun ce hce => ?_⟩
  obtain ⟨c₁, hR⟩ := isLtInProof_6 ce (by omega)
  obtain ⟨c₂, hJImpl⟩ := hJLeIsLocalRing ce (by omega)
  obtain ⟨c₄, hN⟩ := hMatrixBound_9 ce (by omega)
  refine ⟨c₁ + c₂ + c₄, ?_⟩
  intro Θ B x w sc h η n m r σ _ _ N' eq eq₂ q₃ _ k₀ a b D R o ν e U δ δ₁ subringInProof_5 neZeroSubring em H s
  have supportMonomial := cardMatrix_8 H
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.tEqLeSelfPowLe
  have hh : 0 < h := lt_of_lt_of_le (by positivity) H.isDedekindDomainNeIsIntegral.hPowLeH
  have hη : 0 < η := H.hValuePos_2
  have existsCongr : η ≤ 1 / 50 := H.hLe_3.trans (by norm_num)
  have hβ : (MeasurableCeilLtSelfPowTheory.expToNat hh hη existsCongr 0 (logInProof_3 η)).β = h := by simp [MeasurableCeilLtSelfPowTheory.expToNat]
  obtain ⟨hByIdentity, separableInProof_20, ⟨Ω, hClosedBallCons⟩, hHfLe⟩ := hR _ (by omega) Θ B x w sc h η n m (σ ⊕ σ) (Fintype.card σ) N' eq
    (matrixInProof_291 a) (elimInProof_114 σ eq eq₂) U hh hη existsCongr supportMonomial
  obtain ⟨hJ0Impl, hM1, hM2, hM3, containsSpecialLinearLog, logInProof_150, h5, hSide_11, hdescInProof_4⟩ := hJImpl _ (by omega) Θ B x w sc h η n m (σ ⊕ σ)
    (Fintype.card σ) N' eq (matrixInProof_291 a) (elimInProof_114 σ eq eq₂) U supportMonomial
  have hqf : elimInProof_64 σ (2 ^ eq) (2 ^ eq₂) = fun α => 2 ^ elimInProof_114 σ eq eq₂ α := funext (elimIdentity_56 eq eq₂)
  have hArtinLSeriesFrame : ArtinLSeries.Frame c₀ sc (MeasurableCeilLtSelfPowTheory.expToNat hh hη existsCongr 0 (logInProof_3 η)) (2 * Θ) (eq * Real.log 2) N'
      (matrixOfApply_5 h η a) (elimInProof_64 σ (2 ^ eq) (2 ^ eq₂)) Ω := by
    rw [hqf]
    exact hClosedBallCons
  let J : ∀ α, w.AtTopMeasureCondition sc (elimInProof_64 σ (2 ^ eq) (2 ^ eq₂) α) (matrixOfApply_5 h η a α) := fun α =>
    Sum.rec (motive := fun α => w.AtTopMeasureCondition sc (elimInProof_64 σ (2 ^ eq) (2 ^ eq₂) α) (matrixOfApply_5 h η a α))
      (fun β => (hJ0Impl (Sum.inl β)).some) (fun β => (hJ0Impl (Sum.inr β)).some) α
  let M : σ ⊕ σ → ℕ := fun α => 2 ^ (elimInProof_114 σ eq eq₂ α + 2 * sc.n)
  have realInProof_76 : ∀ α, ((elimInProof_64 σ (2 ^ eq) (2 ^ eq₂) α : ℕ) : ℝ) *
      ((MeasurableCeilLtSelfPowTheory.expToNat hh hη existsCongr 0 (logInProof_3 η)).β * sc.T) ^ c₀ ≤ M α := by
    intro α
    rw [hβ, elimIdentity_56]
    exact hM1 α
  have hQLeSide : ∀ α (Q : ℕ) [NeZero Q], M α ≤ Q → Q ≤ M α * elimInProof_64 σ (2 ^ eq) (2 ^ eq₂) α →
      Nonempty (w.AtTopMeasureCondition sc Q (matrixOfApply_5 h η a α)) := by
    intro α Q _ h1 h2
    rw [elimIdentity_56] at h2
    exact hM3 α Q h1 h2
  let q' : σ → ℕ := fun _ => 2 ^ (5 * sc.n)
  have hOneLeIffNeZeroIdentity_2 : ∀ i, (5 : ℝ) ^ sc.n * sc.T ^ c₀ ≤ q' i := by
    intro i
    push_cast [q']
    exact h5
  have hLogBound_66 : ∀ i, (q' i : ℝ) * ((MeasurableCeilLtSelfPowTheory.expToNat hh hη existsCongr 0 (logInProof_3 η)).β * sc.T) ^ (2 * c₀) ≤
      elimInProof_64 σ (2 ^ eq) (2 ^ eq₂) (Sum.inr i) := by
    intro i
    rw [hβ, elimIdentity_56]
    push_cast [q']
    exact hSide_11 (Sum.inr i)
  let ζ' : ∀ i, NeZeroFamZModCellData w sc (q' i) (matrixOfApply_5 h η a (Sum.inr i)) := fun i => (hdescInProof_4 (Sum.inr i)).choose
  have hζ' : ∀ i (X : MixedSampleSpace → ZMod (q' i)), IsUniformLocal X →
      |radius ((ζ' i).Y X) ^ 2 - rangeIoi sc.n (matrixOfApply_5 h η a (Sum.inr i)) (matrixOfApply_5 h η a (Sum.inr i))| ≤
        1 / sc.T := fun i X hX => (hdescInProof_4 (Sum.inr i)).choose_spec.powEqFinrank X hX
  obtain ⟨hMinGt, minInProof_12, hPowEqOne, minInProof_13, valuationAlgebraMap_5⟩ := s.isOpenMemTarget
  have hν := matrixLeSqrt_4 ce (c₁ + c₂ + c₄) Θ B x w sc h η n m r σ N' eq eq₂ q₃ k₀ a b D R o e U δ δ₁ subringInProof_5 neZeroSubring em ν H s
  obtain ⟨⟨hCorePowBound_6, hCorePowBound_10, hCorePowBound_9, hCorePowBound_4, hCorePowBound_8⟩, ⟨coreInProof_15, coreInProof_18, hCorePowBound_11, hCorePowBound_2, hCorePowBound_7, hCorePowBound, hCorePowBound_3, hCorePowBound_5⟩, toNNRealSubmodule, powBoundInProof_3, addLePow, mulLePow_4, coreInProof_4, hMulEqLeTrans, hDepthEqBy, hMulIdentityEqAckMonoRight,
    hPowBoundCore, hNeInProof_7, hP1Distinct, subringInProof_525⟩ := hN _ (by omega) Θ B x w sc h η n m r σ N' eq eq₂ q₃ k₀ a b D R o e U δ δ₁ subringInProof_5 neZeroSubring em H q'
    (fun _ => rfl) (10 * Real.sqrt N' * (3 * Real.sqrt ((m + 1) * Fintype.card σ) + o + 1) * Real.log sc.T)
    (N' * D + sc.T ^ 5 * Real.log ((h * sc.T) ^ 2)) (Real.sqrt N' * o + 1 / sc.T) (e + 2 / sc.T) rfl rfl rfl rfl
  have hIsRatIdentity := rationalPointFamBox_2 (N := N') hHfLe hCorePowBound_10 hCorePowBound_9 hCorePowBound_4 s.rat hν hCorePowBound_8 hCorePowBound_6
  have hn0Impl := distLeSqrt_6 (fun α => (hMinGt α).toFamImpl) (fun α => (minInProof_12 α).toFamImpl) N' valuationAlgebraMap_5
  have hbig : ∀ α, ∃ (Q : ℕ) (_ : NeZero Q), ((2 ^ elimInProof_114 σ eq eq₂ α : ℕ) : ℝ) * sc.T ^ 10 ≤ Q ∧
      Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) ∧ Nonempty (w.AtTopMeasureCondition sc Q ((matrixInProof_291 a α).of_applyInProof h η)) := fun α =>
    ⟨M α, inferInstance, (containsSpecialLinearLog α).1, (containsSpecialLinearLog α).2.2.2,
      hM3 α (M α) le_rfl (Nat.le_mul_of_pos_right _ (by positivity))⟩
  have hcf : ∀ k : (σ ⊕ σ) × Fin N', CondSuccCondition (famZMod_20 (fun α => (hMinGt α).toFamImpl) (fun α => (minInProof_12 α).toFamImpl) N' k)
      ((J k.1).toNeZeroSubmoduleZModDigitsData.toFamImpl) (2 / sc.T) := by
    rintro ⟨α | α, i⟩
    · exact (distComm (q := 2 ^ eq₂) hByIdentity (logInProof_150 (Sum.inl α)) (hbig (Sum.inl α)) (minInProof_12 α) (J (Sum.inl α))).1
    · exact (distComm (q := 2 ^ eq) hByIdentity (logInProof_150 (Sum.inr α)) (hbig (Sum.inr α)) (hMinGt α) (J (Sum.inr α))).1
  have realInProof_56 := CondSuccCondition.productSubmodules hcf
  have hy₀ : ∀ X : MixedSampleSpace → ∀ k : (σ ⊕ σ) × Fin N', ZMod (elimInProof_64 σ (2 ^ eq) (2 ^ eq₂) k.1), IsUniformLocal X →
      w.IsHomogeneousSubalgebraCondition ((famBox_9 N' s.y).Y X) (10 * Real.sqrt N' * (3 * Real.sqrt ((m + 1) * Fintype.card σ) + o + 1) *
        Real.log sc.T) (N' * D + sc.T ^ 5 * Real.log ((h * sc.T) ^ 2)) (Real.sqrt N' * o + 1 / sc.T) ∧
      dist ((famBox_9 N' s.y).Y X) (w.spanUniv_7 N' J fun k ω => X ω k) ≤
        (e + 2 / sc.T) * Real.sqrt ((Fintype.card (σ ⊕ σ) * N' : ℕ) : ℝ) := fun X hX =>
    ⟨hIsRatIdentity X hX, le_trans (dist_triangle _ _ _) (le_trans (add_le_add (hn0Impl X hX) (realInProof_56 X hX)) coreInProof_4)⟩
  have hI : ValuationSubringDistCondition w.A := fun ℓ x x' hx hx' => distIdentity_22 w.exact ℓ hx hx'
  obtain ⟨submoduleInProof_35, hNBound_4, y', -, hnr, hrtImpl, hmdImpl, hkp, algebraMapInProof_147⟩ := hRMembership w hI sc (MeasurableCeilLtSelfPowTheory.expToNat hh hη existsCongr 0 (logInProof_3 η))
    (2 * Θ) (eq * Real.log 2) separableInProof_20 σ σ N' (matrixOfApply_5 h η a) (elimInProof_64 σ (2 ^ eq) (2 ^ eq₂)) Ω hArtinLSeriesFrame J M realInProof_76 hM2 hQLeSide q'
    hOneLeIffNeZeroIdentity_2 hLogBound_66 ζ' hζ' (famBox_9 N' s.y) _ _ _ (e + 2 / sc.T) hy₀ coreInProof_15 coreInProof_18 hCorePowBound_11 (by rw [hβ]; exact hCorePowBound_2) hCorePowBound_7 hCorePowBound hCorePowBound_3 hCorePowBound_5
    ((h * sc.T) ^ 2) sc.T (1 / sc.T) hHfLe toNNRealSubmodule (by rw [hβ]; exact powBoundInProof_3) (by rw [hβ]; exact addLePow)
  have hErrBound : 0 ≤ ResidueFamilyEstimates.oneInProof sc 9 := Real.rpow_nonneg (by linarith) _
  have hmn : m ≤ sc.n := by
    have := H.natAbsLeSubgroup
    rw [← H.n_eq] at this
    exact_mod_cast this
  have hMatrixIdentity_168 : ∀ k : σ × Fin N', (matrixInProof_111 (a k.1) (1 / 2)).SubringLamCondition m 0 (logInProof_3 η) := fun k =>
    PowLeNamesTheory.MinLeMinRightTsubLeTsubRightTheory.matrixInProof_324 (H.forAllData_2 k.1) _
  have hInlIdentity_7 : ∀ k : σ × Fin N', CondSuccCondition ((J (Sum.inl k.1)).toNeZeroSubmoduleZModDigitsData.toFamImpl) ((minInProof_12 k.1).toFamImpl) (2 / sc.T) := fun k =>
    (distComm (q := 2 ^ eq₂) hByIdentity (logInProof_150 (Sum.inl k.1)) (hbig (Sum.inl k.1)) (minInProof_12 k.1) (J (Sum.inl k.1))).2
  have hFamGt_3 : CondSuccCondition y' (FamImpl.productSubmodules fun k : σ × Fin N' => (minInProof_12 k.1).toFamImpl)
      ((e + 2 / sc.T + (2 * Θ) ^ 10 * sc.T ^ (-(1 / 4 : ℝ))) * Real.sqrt ((Fintype.card (σ ⊕ σ) * N' : ℕ) : ℝ) +
        Real.sqrt (∑ _k : σ × Fin N', (2 / sc.T) ^ 2)) := fun X hX =>
    le_trans (dist_triangle _ _ _) (add_le_add (hnr X hX) (CondSuccCondition.productSubmodules hInlIdentity_7 X hX))
  have hAlgebraMapNeHv : ResidueFamilyEstimates.AlgebraMapCondition_2 sc (fun k : (σ ⊕ σ) × Fin N' => matrixOfApply_5 h η a k.1) (famBox_9 N' s.y)
      (3 * sc.n * Real.log sc.Y) U δ := by
    rw [elimIdentity_66]
    exact elimGt_32 N' s.abv
  refine ⟨⟨y', ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [hβ] at hrtImpl
    exact rationalPoint hrtImpl hDepthEqBy hMulEqLeTrans hMulIdentityEqAckMonoRight
  · by_cases hx : ∃ X : MixedSampleSpace → (Box fun _ : σ × Fin N' => 2 ^ eq₂), IsUniformLocal X
    · obtain ⟨X, hX⟩ := hx
      refine (le_of_eq (submoduleIdentity_5 y' X hX)).trans ?_
      have e1 := TsubSelfDifNegTheory.distBound_86 (y'.Y X) ((FamImpl.productSubmodules fun k : σ × Fin N' => (minInProof_12 k.1).toFamImpl).Y X)
      have e2 : radius ((FamImpl.productSubmodules fun k : σ × Fin N' => (minInProof_12 k.1).toFamImpl).Y X) ^ 2 ≤
          (m + 1) * Fintype.card (σ × Fin N') :=
        CeilToNatSelfLeToNatTheory.famLeCard (q := 2 ^ eq₂) (a := fun k : σ × Fin N' => matrixInProof_111 (a k.1) (1 / 2))
          coefficientNormInProof hh hη existsCongr hmn hMatrixIdentity_168 (fun k => minInProof_12 k.1) (fun k => minInProof_13 k.1) X hX
      have e4 : radius ((FamImpl.productSubmodules fun k : σ × Fin N' => (minInProof_12 k.1).toFamImpl).Y X) ≤
          Real.sqrt ((m + 1) * Fintype.card (σ × Fin N')) := (le_abs_self _).trans (Real.abs_le_sqrt e2)
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have e5 : Real.sqrt (Fintype.card (σ × Fin N')) ≤ Real.sqrt ((m + 1) * Fintype.card (σ × Fin N')) :=
        Real.sqrt_le_sqrt (le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith))
      have e6 := Real.sqrt_nonneg ((m + 1) * Fintype.card (σ × Fin N'))
      have e3Impl := (hFamGt_3 X hX).trans hNeInProof_7
      calc radius (y'.Y X) ≤ _ := e1
        _ ≤ Real.sqrt (Fintype.card (σ × Fin N')) + Real.sqrt ((m + 1) * Fintype.card (σ × Fin N')) :=
          add_le_add e3Impl e4
        _ ≤ C * Real.sqrt ((m + 1) * Fintype.card (σ × Fin N')) := by
          have h7 := mul_le_mul_of_nonneg_right submoduleMatrix_8 e6
          linarith
    · unfold submoduleInProof_46
      rw [dif_neg hx]
      exact mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  · exact ⟨fun k => minInProof_12 k.1, fun k => minInProof_13 k.1, fun X hX => (hFamGt_3 X hX).trans hPowBoundCore⟩
  · intro Q _ hQ hQl submoduleInProof_75
    have hU' : U - eq * Real.log 2 - ((c₁ + c₂ + c₄ : ℕ) : ℝ) * Real.log sc.T ≤ U := by
      have u1 : 0 ≤ (eq : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
      have primrecGtUnpair : 0 ≤ ((c₁ + c₂ + c₄ : ℕ) : ℝ) * Real.log sc.T := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg coefficientNormInProof)
      linarith only [u1, primrecGtUnpair]
    have hk := cutOutInWeightGtSqrt (famBox_9 N' s.y) hAlgebraMapNeHv (Q₀ := fun _ : σ => 2 ^ (eq + 2 * sc.n))
      (fun j => (containsSpecialLinearLog (Sum.inr j)).1)
      (fun j => ⟨(containsSpecialLinearLog (Sum.inr j)).2.1, (containsSpecialLinearLog (Sum.inr j)).2.2.1.trans (by
        have wittVector := Real.log_nonneg coefficientNormInProof
        linarith only [wittVector])⟩)
      (fun j => (hM3 (Sum.inr j) (2 ^ (eq + 2 * sc.n)) le_rfl (Nat.le_mul_of_pos_right _ (by positivity))).some)
      (Q := Q) hQ (fun k => ⟨(hQl k).1, (hQl k).2.trans hU'⟩) submoduleInProof_75
    refine actInProof (hkp _ _ hk) ?_
    have hc2Impl : (Fintype.card ((σ ⊕ σ) × Fin N') : ℝ) = 2 * Fintype.card (σ × Fin N') := by
      simp only [Fintype.card_prod, Fintype.card_sum]
      push_cast
      ring
    have hs2Impl : Real.sqrt 2 ≤ 2 := by
      have h1 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
      have h2 := Real.sqrt_nonneg 2
      nlinarith only [h1, h2]
    have hδ := H.hValueNonneg_8
    have mulIdentity_8 : δ * Real.sqrt 2 ≤ C * δ + ResidueFamilyEstimates.oneInProof sc 9 := by
      have k1Impl := mul_le_mul_of_nonneg_left hs2Impl hδ
      have k2Impl := mul_le_mul_of_nonneg_right submoduleMatrix_8 hδ
      linarith only [k1Impl, k2Impl, hErrBound]
    rw [hc2Impl, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    calc δ * (Real.sqrt 2 * Real.sqrt (Fintype.card (σ × Fin N'))) =
        (δ * Real.sqrt 2) * Real.sqrt (Fintype.card (σ × Fin N')) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right mulIdentity_8 (Real.sqrt_nonneg _)
  · intro ζ₁ hζ₁
    have h1 := ofApplyZMod s.upper N' ζ₁ hζ₁
    have h2 := algebraMapInProof_147 (FamImpl.smul (1 / 2) (FamImpl.productSubmodules fun k => (ζ₁ k).toFamImpl)) (boxInProof σ q₃ N') _ h1
    have hact : (zMod_50 (boxInProof σ q₃ N') : (∀ k : σ × Fin N', ZMod (elimInProof_64 σ (2 ^ eq) (2 ^ eq₂) (Sum.inl k.1))) →
        (Box fun _ : σ × Fin N' => q₃) → _) = zMod_2 := by
      funext X d k
      simp [zMod_50, zMod_2, boxInProof]
    rw [hact] at h2
    refine actInProof (PiCongrLeftActTheory.xInProof (fun X hX => ?_) h2) ?_
    · show _ = (0 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry X ⊞₂ _
      rw [RadialMetricAction.zero_smul', ArithmeticProofFramework.RadialMetricAction.xIdentity]
    · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hErrBound) (Real.sqrt_nonneg _)
  · exact hXValueNonneg (hmdImpl subringInProof_5 (N' * neZeroSubring) (N' * em) (famBox_12 N' s.mod) mulLePow_4) hP1Distinct subringInProof_525

end ArtinLSeries.RampProfiles.NEqSqrtTheory
