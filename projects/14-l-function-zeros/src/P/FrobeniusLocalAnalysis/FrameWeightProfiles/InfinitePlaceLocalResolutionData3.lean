module

public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.CardInfinitePlaceCondition
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AlgebraMapLogCondition
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.LocalResolutionDataNeZero2
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.ExpIdentityBound
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ToExtNeZero
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.CNePolynomial
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.PiSplitAtProdProdProdComm
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Matrix

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinLSeries.IsGaloisProdCongrTheory.ToNNRealCoeToNNRealTheory.IsGaloisREqTheory

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArtinLSeries.LocalResolutionData

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem infinitePlaceLocalResolutionData_2 : ∀ infinitePlaceInProof k : ℕ, ∃ k' c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (detEqFromCols : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → MixedSampleSpace → expIdentity E.w.D q) (Xb : ι → MixedSampleSpace → expIdentity E.w.D q'),
      E.CardInfinitePlaceCondition infinitePlaceInProof detEqFromCols m q q' X Xb →
    ∀ (r : ℕ) (Θ : ι → MeasurableBddAboveCarrier L) (s : ℝ), (∀ b, MeasurableBddAboveCarrier.subringInProof_3 E.g m (Θ b)) → (∀ b, E.NeZeroSubmoduleCondition m r (E.Z ^ k')⁻¹ (Θ b)) →
      E.NumberFieldCloseLogHeightSetupData m r q → E.NumberFieldCloseLogHeightSetupData m r q' → (r : ℝ) ≤ E.Z ^ 3 → s ≤ E.A → E.g.β ≤ s → ∀ k₁ : κ,
      conePairing (E.S.polynomialIdentity (E.ℛ.fractionRingAlgebraMap (Θ (detEqFromCols k₁)) q (X k₁))) (E.S.polynomialIdentity (boxSum (Finset.univ.filter fun b => b ≠ detEqFromCols k₁) (fun b => E.ℛ.fractionRingAlgebraMap (Θ b) q' (Xb b)) ⊞₂
               (s / E.A).toNNReal • E.artinLSeriesLocalResolutionData_2 detEqFromCols X Xb)) ≤ (E.Z ^ k)⁻¹ := by
  intro infinitePlaceInProof k
  obtain ⟨k', c₁, h₁⟩ := LocalResolutionData.localResolutionDataNeZero_3 (L := L) (infinitePlaceInProof + 2) k
  obtain ⟨c₂, h₂⟩ := IsGaloisProdCongrTheory.expIdentityBound_5 (L := L) infinitePlaceInProof
  obtain ⟨c₃, h₃⟩ := LocalResolutionData.valuationPrimesBound (L := L) infinitePlaceInProof
  obtain ⟨c₄, h₄⟩ := ToNNRealCoeToNNRealTheory.cNePolynomial (L := L) infinitePlaceInProof
  refine ⟨k', max c₁ (max c₂ (max c₃ c₄)), ?_⟩
  intro E hE ι κ _ _ _ _ detEqFromCols m q q' _ _ X Xb hF r Θ s hdiscInProof_2 evalInProof_33 hS hS' hr hsA _ k₁
  have hCoeffMemExpBound : E.SubringLamCondition c₁ := hE.mono (le_max_left _ _)
  have monicInProof_35 : E.SubringLamCondition c₂ := hE.mono ((le_max_left _ _).trans (le_max_right _ _))
  have hMonoIdentity : E.SubringLamCondition c₃ := hE.mono (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have hMonoIdentity_4 : E.SubringLamCondition c₄ := hE.mono (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have hVarsSubsetUniv := IsGaloisProdCongrTheory.liftInProof_4 E detEqFromCols m q q' X Xb infinitePlaceInProof hF
  obtain ⟨Ê, hHS_9, hHS_4⟩ := h₂ E monicInProof_35 detEqFromCols m q q' X Xb hF r hS' k₁
  obtain ⟨hm1, realInProof_34, hU, hι, -, mvPolynomialEval_43, -, hALeAdd, hHcardHstalk, -, -, -⟩ := id hF
  have hmn : m ≤ E.sc.n := by exact_mod_cast realInProof_34.trans E.hZLeSc
  have hZ1 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hZBound
  have hZ0 : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos hZ1
  have coefficientNormInProof : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.tEqLeSelfPowLe
  have hAddBound_15 : (1 : ℝ) ≤ E.g.β := le_trans (one_le_pow₀ coefficientNormInProof) E.logBound.1.2.2.2.1
  have hA0Impl : (0 : ℝ) < (E.A : ℝ) := by
    rw [LocalResolutionData.A, Real.coe_toNNReal _ (mul_nonneg (by linarith) hZ0.le)]
    exact mul_pos (by linarith) hZ0
  have hToNNReal : E.MatrixPosCardBitsData m (Θ (detEqFromCols k₁)) q := ⟨hm1, hmn, realInProof_34, hdiscInProof_2 _, hALeAdd⟩
  have hToNNReal_13 : ∀ b, E.MatrixPosCardBitsData m (Θ b) q' := fun b => ⟨hm1, hmn, realInProof_34, hdiscInProof_2 b, hHcardHstalk⟩
  have hExpBound_12 : ∀ b, lamInProof E.w E.sc E.matrixInProof_11 E.B m (Θ b) := fun b => ⟨hm1, hmn, E.g, E.logBound, E.hMulLeB, hdiscInProof_2 b⟩
  have hshapeImpl := h₄ E hMonoIdentity_4 detEqFromCols m q q' X Xb hF Θ s hdiscInProof_2 hsA (Θ (detEqFromCols k₁)) k₁ hToNNReal
  have hUX : IsUniformLocal (fun o k => X k o) :=
    ExportDependsOnTheory.submoduleSubmoduleHA (E := fun o k => X k o) (E' := fun o b => Xb b o) hU
  have hToNNReal_6 : IsUniformLocal (fun o b => Xb b o) :=
    ExportDependsOnTheory.submoduleHASubmodule (E := fun o k => X k o) (E' := fun o b => Xb b o) hU
  have hBoundedDegreeIdentity : IsUniformLocal (X k₁) := (iffCardSubmoduleIndep.mp hUX).1 k₁
  obtain ⟨eqnsInProof_3, hIntegrableGt_2⟩ := (iffCardSubmoduleIndep (E := fun b => Xb b)).1 hToNNReal_6
  have hSuppLogBound : IsUniformLocal (fun o k => E.submoduleExpIdentity_10 detEqFromCols X Xb k o) :=
    ExportDependsOnTheory.submoduleHASubmodule (E := fun o b => Xb b o) (E' := fun o k => E.submoduleExpIdentity_10 detEqFromCols X Xb k o) hVarsSubsetUniv.1
  set V : MixedSampleSpace → (κ → expIdentity E.w.D q) × ({b : ι // b ≠ detEqFromCols k₁} → expIdentity E.w.D q') :=
    fun o => ((fun k' => E.submoduleExpIdentity_10 detEqFromCols X Xb k' o), fun b => Xb b.1 o) with hVdef
  let toFunFinsupp : expIdentity E.w.D q ≃ (Unit → expIdentity E.w.D q) :=
    { toFun := fun x _ => x, invFun := fun f => f (), left_inv := fun _ => rfl,
      right_inv := fun f => funext fun u => by cases u; rfl }
  have hJImpl : IsUniformLocal (fun o (_ : Unit) => X k₁ o) := ExportDependsOnTheory.submoduleIndep hBoundedDegreeIdentity toFunFinsupp
  let expIdentity_324 : expIdentity E.w.D (E.P ^ r) × ((κ → expIdentity E.w.D q) × ({b : ι // b ≠ detEqFromCols k₁} → expIdentity E.w.D q')) ≃
      (Unit → expIdentity E.w.D (E.P ^ r)) × ((κ → expIdentity E.w.D q) × ({b : ι // b ≠ detEqFromCols k₁} → expIdentity E.w.D q')) :=
    Equiv.prodCongr
      { toFun := fun x _ => x, invFun := fun f => f (), left_inv := fun _ => rfl,
        right_inv := fun f => funext fun u => by cases u; rfl } (Equiv.refl _)
  have hUV : IsUniformLocal (fun o => ((fun _ : Unit => Ê o), V o)) := ExportDependsOnTheory.submoduleIndep hHS_9 expIdentity_324
  haveI := E.w.toExt.isDense
  obtain ⟨𝒦, hK, hIsIntegralIdentity, -⟩ := matrixConditionMembership (W := E.w.W) hIntegrableGt_2 (x := fun b => E.ℛ.fractionRingAlgebraMap (Θ b) q' (Xb b))
    (fun b => ⟨E.ℛ.topInProof_2 _ (hExpBound_12 b) hHcardHstalk (eqnsInProof_3 b), E.ℛ.fix _ (hExpBound_12 b) hHcardHstalk (eqnsInProof_3 b)⟩)
  have hmapImpl : (Finset.univ : Finset {b : ι // b ≠ detEqFromCols k₁}).map (Function.Embedding.subtype _) =
      Finset.univ.filter fun b => b ≠ detEqFromCols k₁ := by
    ext b; simp
  have hsub : boxSum (Finset.univ : Finset {b : ι // b ≠ detEqFromCols k₁}) (fun i => E.ℛ.fractionRingAlgebraMap (Θ i.1) q' (Xb i.1)) =
      boxSum (Finset.univ.filter fun b => b ≠ detEqFromCols k₁) (fun b => E.ℛ.fractionRingAlgebraMap (Θ b) q' (Xb b)) := by
    rw [← hmapImpl, IndepIsDenseTheory.spanIdentity_7 hK (Function.Embedding.subtype _) (fun i _ => hIsIntegralIdentity _)]
    rfl
  have hcard : Real.log (Fintype.card (κ → expIdentity E.w.D q)) = E.cardLog κ q := by
    rw [ArtinLSeries.LocalResolutionData.cardLog]
    simp only [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
    ring
  have hLogLeAdd_3 : Real.log (Fintype.card (κ → expIdentity E.w.D q)) ≤ E.Z ^ infinitePlaceInProof := hcard.trans_le mvPolynomialEval_43
  have hCardEqBy_31 : (Fintype.card {b : ι // b ≠ detEqFromCols k₁} : ℝ) ≤ E.Z ^ infinitePlaceInProof :=
    le_trans (by exact_mod_cast Fintype.card_subtype_le _) hι
  have ht1Impl : (s / (E.A : ℝ)).toNNReal ≤ 1 := Real.toNNReal_le_one.2 ((div_le_one hA0Impl).2 hsA)
  have hValuationPrimesDistinct : E.valuationPrimes (boxSum (Finset.univ.filter fun b => b ≠ detEqFromCols k₁) (fun b => E.ℛ.fractionRingAlgebraMap (Θ b) q' (Xb b)) ⊞₂
      (s / E.A).toNNReal • E.artinLSeriesLocalResolutionData_2 detEqFromCols X Xb) := by
    have h := h₃ E hMonoIdentity (ν := {b : ι // b ≠ detEqFromCols k₁}) (μ := Unit) m (fun b => Θ b.1) (fun _ => q')
      (fun b => Xb b.1) (fun _ => κ → expIdentity E.w.D q) (fun _ o k => E.submoduleExpIdentity_10 detEqFromCols X Xb k o) (fun _ => 1)
      (fun _ => (s / (E.A : ℝ)).toNNReal) hCardEqBy_31
      (by simp only [Fintype.card_unit, Nat.cast_one]; exact one_le_pow₀ hZ1)
      (fun b => hToNNReal_13 b.1) (fun b => eqnsInProof_3 b.1) (fun _ => hSuppLogBound) (fun _ => hLogLeAdd_3) (fun _ => le_rfl) (fun _ => ht1Impl)
    rw [← hsub]
    simpa [Finset.univ_unique, LocalResolutionData.artinLSeriesLocalResolutionData_2] using h
  have hSubmoduleMatrixDistinct : IsFixedByStabilizer V (boxSum (Finset.univ.filter fun b => b ≠ detEqFromCols k₁) (fun b => E.ℛ.fractionRingAlgebraMap (Θ b) q' (Xb b)) ⊞₂
      (s / E.A).toNNReal • E.artinLSeriesLocalResolutionData_2 detEqFromCols X Xb) := by
    have hb : IsFixedByStabilizer V (boxSum (Finset.univ.filter fun b => b ≠ detEqFromCols k₁) (fun b => E.ℛ.fractionRingAlgebraMap (Θ b) q' (Xb b))) :=
      (submoduleMatrixIsClosed V).1.spanInProof fun b hb => IsFixedByStabilizer.mono (E.ℛ.fix (Xb b) (hExpBound_12 b) hHcardHstalk (eqnsInProof_3 b)) fun ω ω' h =>
        congrFun (congrArg Prod.snd h) ⟨b, (Finset.mem_filter.1 hb).2⟩
    have hA : IsFixedByStabilizer V (E.artinLSeriesLocalResolutionData_2 detEqFromCols X Xb) := IsFixedByStabilizer.mono (submoduleMatrix_3 hSuppLogBound.1) fun ω ω' h => congrArg Prod.fst h
    exact (submoduleMatrixIsClosed V).1.box _ hb _ ((submoduleMatrixIsClosed V).1.smul _ _ hA)
  have hres := h₁ E hCoeffMemExpBound (ν := Unit) m r (fun _ => Θ (detEqFromCols k₁)) (fun _ => q) (fun _ => X k₁) (fun _ => Ê) V
    (boxSum (Finset.univ.filter fun b => b ≠ detEqFromCols k₁) (fun b => E.ℛ.fractionRingAlgebraMap (Θ b) q' (Xb b)) ⊞₂
      (s / E.A).toNNReal • E.artinLSeriesLocalResolutionData_2 detEqFromCols X Xb)
    (by simp only [Fintype.card_unit, Nat.cast_one]; exact one_le_pow₀ hZ1) realInProof_34 hr (fun _ => hToNNReal)
    (fun _ => evalInProof_33 _) (fun _ => hS) hJImpl hUV (fun _ => hHS_4) hValuationPrimesDistinct hshapeImpl.2.2.2.2.2 hSubmoduleMatrixDistinct
  have hsum : E.spanUniv (fun _ : Unit => Θ (detEqFromCols k₁)) (fun _ => q) (fun _ => X k₁) = E.ℛ.fractionRingAlgebraMap (Θ (detEqFromCols k₁)) q (X k₁) := by
    simp [LocalResolutionData.spanUniv, Finset.univ_unique]
  rw [hsum] at hres
  exact hres

end ArtinLSeries.IsGaloisProdCongrTheory.ToNNRealCoeToNNRealTheory.IsGaloisREqTheory

end
