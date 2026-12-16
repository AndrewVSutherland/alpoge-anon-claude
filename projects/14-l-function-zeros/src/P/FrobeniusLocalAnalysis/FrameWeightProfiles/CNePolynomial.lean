module

public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.CardInfinitePlaceCondition
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.PiSplitAtProdProdProdComm
public import P.FrobeniusLocalAnalysis.MixedRadixResidues.PowEqLog
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.MatrixIdentity
public import P.GaloisReductionEstimates.RationalPointHeights.FoldrLeSuppLog
public import P.GaloisPrimeEstimates.TelescopingSums.MatrixBound
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.MatrixEqZero

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinLSeries.IsGaloisProdCongrTheory.ToNNRealCoeToNNRealTheory

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArtinLSeries.LocalResolutionData

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem cNePolynomial : ∀ infinitePlaceInProof : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (detEqFromCols : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → MixedSampleSpace → expIdentity E.w.D q) (Xb : ι → MixedSampleSpace → expIdentity E.w.D q'),
      E.CardInfinitePlaceCondition infinitePlaceInProof detEqFromCols m q q' X Xb →
    ∀ (Θ : ι → MeasurableBddAboveCarrier L) (s : ℝ), (∀ b, MeasurableBddAboveCarrier.subringInProof_3 E.g m (Θ b)) → s ≤ E.A →
    ∀ (a : MeasurableBddAboveCarrier L) (k₁ : κ), E.MatrixPosCardBitsData m a q →
      (E.ℛ.fractionRingAlgebraMap a q (X k₁)).firstMoment = 0 ∧ radius (E.ℛ.fractionRingAlgebraMap a q (X k₁)) ≤ E.Z ^ (infinitePlaceInProof + 2) ∧
      (E.ℛ.fractionRingAlgebraMap (Θ (detEqFromCols k₁)) q (X k₁)).firstMoment = 0 ∧ radius (E.ℛ.fractionRingAlgebraMap (Θ (detEqFromCols k₁)) q (X k₁)) ≤ E.Z ^ (infinitePlaceInProof + 2) ∧
      (boxSum (Finset.univ.filter fun b => b ≠ detEqFromCols k₁) (fun b => E.ℛ.fractionRingAlgebraMap (Θ b) q' (Xb b)) ⊞₂
          (s / E.A).toNNReal • E.artinLSeriesLocalResolutionData_2 detEqFromCols X Xb).firstMoment = 0 ∧
      radius (boxSum (Finset.univ.filter fun b => b ≠ detEqFromCols k₁) (fun b => E.ℛ.fractionRingAlgebraMap (Θ b) q' (Xb b)) ⊞₂
              (s / E.A).toNNReal • E.artinLSeriesLocalResolutionData_2 detEqFromCols X Xb) ≤ E.Z ^ (infinitePlaceInProof + 2) := by
  intro infinitePlaceInProof
  obtain ⟨c1, h1⟩ := ArtinLSeries.LocalResolutionData.powBoundInProof_44 (L := L)
  refine ⟨c1, ?_⟩
  intro E hE ι κ _ _ _ _ detEqFromCols m q q' _ _ X Xb hF Θ s hdiscInProof_2 hsA a k₁ elimSym_2
  have hVarsSubsetUniv := ArtinLSeries.IsGaloisProdCongrTheory.liftInProof_4 E detEqFromCols m q q' X Xb infinitePlaceInProof hF
  obtain ⟨hm1, realInProof_34, hU, hι, -, mvPolynomialEval_43, -, hALeAdd, hHcardHstalk, -, -, -⟩ := hF
  have hZ1 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hZBound
  have hZ0 : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos hZ1
  have coefficientNormInProof : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.tEqLeSelfPowLe
  have hAddBound_15 : (1 : ℝ) ≤ E.g.β := le_trans (one_le_pow₀ coefficientNormInProof) E.logBound.1.2.2.2.1
  have hA0Impl : (0 : ℝ) < (E.A : ℝ) := by
    rw [LocalResolutionData.A, Real.coe_toNNReal _ (mul_nonneg (by linarith) hZ0.le)]
    exact mul_pos (by linarith) hZ0
  have hUX : IsUniformLocal (fun o k => X k o) :=
    ExportDependsOnTheory.submoduleSubmoduleHA (E := fun o k => X k o) (E' := fun o b => Xb b o) hU
  have hToNNReal_6 : IsUniformLocal (fun o b => Xb b o) :=
    ExportDependsOnTheory.submoduleHASubmodule (E := fun o k => X k o) (E' := fun o b => Xb b o) hU
  have hBoundedDegreeIdentity : IsUniformLocal (X k₁) := (iffCardSubmoduleIndep.mp hUX).1 k₁
  have eqnsInProof_3 : ∀ b, IsUniformLocal (Xb b) := (iffCardSubmoduleIndep.mp hToNNReal_6).1
  have hSuppLogBound : IsUniformLocal (fun o k => E.submoduleExpIdentity_10 detEqFromCols X Xb k o) :=
    ExportDependsOnTheory.submoduleHASubmodule (E := fun o b => Xb b o) (E' := fun o k => E.submoduleExpIdentity_10 detEqFromCols X Xb k o) hVarsSubsetUniv.1
  have hn : m ≤ E.sc.n := elimSym_2.2.1
  have hEqInProof_37 : lamInProof E.w E.sc E.matrixInProof_11 E.B m a := ⟨hm1, hn, E.g, E.logBound, E.hMulLeB, elimSym_2.2.2.2.1⟩
  have hExpBound_12 : ∀ b, lamInProof E.w E.sc E.matrixInProof_11 E.B m (Θ b) := fun b => ⟨hm1, hn, E.g, E.logBound, E.hMulLeB, hdiscInProof_2 b⟩
  have hToNNReal : E.MatrixPosCardBitsData m (Θ (detEqFromCols k₁)) q := ⟨hm1, hn, realInProof_34, hdiscInProof_2 _, hALeAdd⟩
  have hMatrixCondition_2 : ∀ {x : E.w.W.M.F}, IsPolarToInvariants x → x.firstMoment = 0 := fun hx =>
    ArtinLSeries.LocalResolutionData.REqIsGaloisTheory.IsGaloisPiOptionEquivProdTheory.ExtIsGaloisTheory.valueEqZero_194 E.w.toExt hx
  have sqrtLog_7 : ∀ {a' : MeasurableBddAboveCarrier L} {q₀ : ℕ} [NeZero q₀] {Y : MixedSampleSpace → expIdentity E.w.D q₀}, E.MatrixPosCardBitsData m a' q₀ → IsUniformLocal Y →
      radius (E.ℛ.fractionRingAlgebraMap a' q₀ Y) ≤ E.Z := by
    intro a' q₀ _ Y hf hY
    have h := h1 E hE m q₀ a' Y hf hY
    nlinarith [h, hZ0, ArithmeticProofFramework.RadialMetricAction.valueNonneg (E.ℛ.fractionRingAlgebraMap a' q₀ Y)]
  have hZLePow : E.Z ≤ E.Z ^ (infinitePlaceInProof + 2) := le_self_pow₀ hZ1 (by omega)
  have ht1Impl : (((s / (E.A : ℝ)).toNNReal : ℝ≥0) : ℝ) ≤ 1 := by
    rw [Real.coe_toNNReal']
    exact max_le ((div_le_one hA0Impl).2 hsA) zero_le_one
  have hSubalgebraEqMatrixCondition : (E.artinLSeriesLocalResolutionData_2 detEqFromCols X Xb).firstMoment = 0 := ZeroFreeHalfPlane.valueEqZero_44 E.w.W hSuppLogBound.1
  have hInfinitePlaceEqBy_4 : radius (E.artinLSeriesLocalResolutionData_2 detEqFromCols X Xb) ≤ E.Z ^ infinitePlaceInProof := by
    have h := ArtinLSeries.LocalResolutionData.powEqLog E (fun o k => E.submoduleExpIdentity_10 detEqFromCols X Xb k o) hSuppLogBound
    have hcard : Real.log (Fintype.card (κ → expIdentity E.w.D q)) = E.cardLog κ q := by
      rw [ArtinLSeries.LocalResolutionData.cardLog]
      simp only [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
      ring
    have h' : radius (E.artinLSeriesLocalResolutionData_2 detEqFromCols X Xb) ^ 2 ≤ E.Z ^ infinitePlaceInProof := by
      have e : radius (E.artinLSeriesLocalResolutionData_2 detEqFromCols X Xb) ^ 2 = E.cardLog κ q := h.trans hcard
      rw [e]; exact mvPolynomialEval_43
    have hInfinitePlaceEqOneLePow : (1 : ℝ) ≤ E.Z ^ infinitePlaceInProof := one_le_pow₀ hZ1
    nlinarith [h', ArithmeticProofFramework.RadialMetricAction.valueNonneg (E.artinLSeriesLocalResolutionData_2 detEqFromCols X Xb)]
  have hbmImpl : (boxSum (Finset.univ.filter fun b => b ≠ detEqFromCols k₁) (fun b => E.ℛ.fractionRingAlgebraMap (Θ b) q' (Xb b))).firstMoment = 0 := by
    rw [ZeroFreeHalfPlane.Field.QuantitativeImpl.spanEqZero_2 (h := E.w.toSubmoduleMaskElimMaskData)]
    exact Finset.sum_eq_zero fun b _ => hMatrixCondition_2 (E.ℛ.topInProof_2 (Xb b) (hExpBound_12 b) hHcardHstalk (eqnsInProof_3 b))
  have hbnImpl : radius (boxSum (Finset.univ.filter fun b => b ≠ detEqFromCols k₁) (fun b => E.ℛ.fractionRingAlgebraMap (Θ b) q' (Xb b))) ≤
      (Fintype.card ι : ℝ) * E.Z := by
    calc radius (boxSum (Finset.univ.filter fun b => b ≠ detEqFromCols k₁) (fun b => E.ℛ.fractionRingAlgebraMap (Θ b) q' (Xb b)))
          ≤ ∑ b ∈ Finset.univ.filter (fun b => b ≠ detEqFromCols k₁), radius (E.ℛ.fractionRingAlgebraMap (Θ b) q' (Xb b)) :=
          ZeroFreeHalfPlane.Field.QuantitativeImpl.SumMapToListSqrtMulTheory.spanLeCard_3 E.w _ _
      _ ≤ ∑ b ∈ Finset.univ.filter (fun b => b ≠ detEqFromCols k₁), E.Z :=
          Finset.sum_le_sum fun b _ => sqrtLog_7 ⟨hm1, hn, realInProof_34, hdiscInProof_2 b, hHcardHstalk⟩ (eqnsInProof_3 b)
      _ = ((Finset.univ.filter fun b => b ≠ detEqFromCols k₁).card : ℝ) * E.Z := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Fintype.card ι : ℝ) * E.Z := by
          refine mul_le_mul_of_nonneg_right ?_ hZ0.le
          exact_mod_cast (Finset.card_filter_le _ _).trans_eq Finset.card_univ
  refine ⟨hMatrixCondition_2 (E.ℛ.topInProof_2 (X k₁) hEqInProof_37 hALeAdd hBoundedDegreeIdentity), (sqrtLog_7 elimSym_2 hBoundedDegreeIdentity).trans hZLePow,
    hMatrixCondition_2 (E.ℛ.topInProof_2 (X k₁) (hExpBound_12 _) hALeAdd hBoundedDegreeIdentity), (sqrtLog_7 hToNNReal hBoundedDegreeIdentity).trans hZLePow, ?_, ?_⟩
  · rw [ArithmeticProofFramework.L2Filtration.addIdentity, ArithmeticProofFramework.L2Filtration.mulIdentity_2, hbmImpl, hSubalgebraEqMatrixCondition]
    simp
  · have hsmImpl : radius ((s / (E.A : ℝ)).toNNReal • E.artinLSeriesLocalResolutionData_2 detEqFromCols X Xb) ≤ E.Z ^ infinitePlaceInProof := by
      rw [ArithmeticProofFramework.RadialMetricAction.valuationIdentity_3]
      calc (((s / (E.A : ℝ)).toNNReal : ℝ≥0) : ℝ) * radius (E.artinLSeriesLocalResolutionData_2 detEqFromCols X Xb) ≤ 1 * E.Z ^ infinitePlaceInProof :=
            mul_le_mul ht1Impl hInfinitePlaceEqBy_4 (ArithmeticProofFramework.RadialMetricAction.valueNonneg _) zero_le_one
        _ = E.Z ^ infinitePlaceInProof := one_mul _
    have htriImpl : ∀ x y : E.w.W.M.F, radius (x ⊞₂ y) ≤ radius x + radius y := by
      intro x y
      have h := ArithmeticProofFramework.RadialMetricAction.distBound x y 0 0
      rw [ArithmeticProofFramework.RadialMetricAction.boxEqTop] at h
      exact h
    have hZZ : E.Z + 1 ≤ E.Z * E.Z := by nlinarith [E.hZBound]
    have hpowImpl : E.Z ^ (infinitePlaceInProof + 2) = E.Z ^ infinitePlaceInProof * (E.Z * E.Z) := by ring
    have hP0 : (0 : ℝ) ≤ E.Z ^ infinitePlaceInProof := pow_nonneg hZ0.le _
    calc _ ≤ _ := htriImpl _ _
      _ ≤ (Fintype.card ι : ℝ) * E.Z + E.Z ^ infinitePlaceInProof := add_le_add hbnImpl hsmImpl
      _ ≤ E.Z ^ infinitePlaceInProof * E.Z + E.Z ^ infinitePlaceInProof := by nlinarith [hι, hZ0]
      _ = E.Z ^ infinitePlaceInProof * (E.Z + 1) := by ring
      _ ≤ E.Z ^ infinitePlaceInProof * (E.Z * E.Z) := mul_le_mul_of_nonneg_left hZZ hP0
      _ = E.Z ^ (infinitePlaceInProof + 2) := hpowImpl.symm

end ArtinLSeries.IsGaloisProdCongrTheory.ToNNRealCoeToNNRealTheory

end
