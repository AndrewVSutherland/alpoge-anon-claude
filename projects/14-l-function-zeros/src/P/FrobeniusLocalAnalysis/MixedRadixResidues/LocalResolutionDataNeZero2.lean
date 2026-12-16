module
public import P.FrobeniusLocalAnalysis.MixedRadixResidues.MatrixBound
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ZModLePow
public import P.FrobeniusLocalAnalysis.MixedRadixResidues.PowEqLog
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ZModElim
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.AppStep
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.TwoNeZeroSubmoduleElimLe
public import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.MatrixDerivationCondition

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace SurjectiveEvalDistCommTheory

theorem submoduleMatrixGtPolynomial (E : LocalResolutionData L) {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (a : ι → MeasurableBddAboveCarrier L)
    (q : ι → ℕ) [∀ i, NeZero (q i)] (X : ∀ i, MixedSampleSpace → expIdentity E.w.D (q i)) (hFa : ∀ i, E.MatrixPosCardBitsData m (a i) (q i))
    (hX : E.LocalResolutionDataCondition X) : IsFixedByStabilizer (fun ω i => X i ω) (E.S.polynomialIdentity (E.spanUniv a q X)) := by
  have hfix : IsFixedByStabilizer (fun ω i => X i ω) (E.spanUniv a q X) := by
    show IsFixedByStabilizer _ (boxSum Finset.univ fun i => E.ℛ.fractionRingAlgebraMap (a i) (q i) (X i))
    refine ZeroFreeHalfPlane.Field.QuantitativeImpl.IndepHsplitTheory.submoduleMatrixSpan_2 E.w Finset.univ (MvPolynomialReflMoveIntegerCases.submoduleMatrix_12 _) fun i _ => ?_
    have addBoundCls : lamInProof E.w E.sc E.matrixInProof_11 E.B m (a i) :=
      ⟨(hFa i).1, (hFa i).2.1, E.g, E.logBound, E.hMulLeB, (hFa i).2.2.2.1⟩
    have hf := E.ℛ.fix (X i) addBoundCls (hFa i).2.2.2.2 (expIdentityEvalAddMonoidHom_2 E X hX i)
    have hfunImpl : IsDeterminedBy (X i) (fun ω j => X j ω) := fun ω ω' h => congrFun h i
    intro g hg
    apply hf g
    funext ω
    exact hfunImpl _ _ (congrFun hg ω)
  intro g hg
  rw [← ArtinLSeries.LamDenseIsDenseLamData.polynomialIdentityEqRes E.S g (E.spanUniv a q X), hfix g hg]

theorem localResolutionDataNeZero_4 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (a : ι → MeasurableBddAboveCarrier L) (s : MeasurableBddAboveCarrier L) (mvPolynomialGt_2 naturalInProof_52 : ι → ℕ)
      [∀ i, NeZero (mvPolynomialGt_2 i)] [∀ i, NeZero (naturalInProof_52 i)] (X : ∀ i, MixedSampleSpace → expIdentity E.w.D (mvPolynomialGt_2 i))
      (D : ∀ i, MixedSampleSpace → expIdentity E.w.D (naturalInProof_52 i)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → (∀ i, E.MatrixPosCardBitsData m (a i) (mvPolynomialGt_2 i)) →
      (∀ i, E.MatrixPosCardBitsData m s (naturalInProof_52 i)) → E.NeZeroSubmoduleCondition m r (E.Z ^ k')⁻¹ s → (∀ i, E.NumberFieldCloseLogHeightSetupData m r (naturalInProof_52 i)) →
      E.LocalResolutionDataCondition X → E.LocalResolutionDataCondition D → IsUniformLocal (fun ω => ((fun i => X i ω), (fun i => D i ω))) →
      conePairing (E.S.polynomialIdentity (E.spanUniv a mvPolynomialGt_2 X)) (E.S.polynomialIdentity (E.spanUniv (fun _ => s) naturalInProof_52 D)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨spanBoundSubmodule, hI⟩ := ArtinLSeries.LocalResolutionData.NeZeroMeasureTheoryTheory.submoduleMatrixLePow_2 (L := L) κ (k + κ + 1)
  obtain ⟨countableMvPolynomial, hM⟩ := powBoundInProof_42 (L := L) κ
  refine ⟨0, max spanBoundSubmodule countableMvPolynomial, ?_⟩
  intro E hE ι _ _ m r a s mvPolynomialGt_2 naturalInProof_52 _ _ X D hcard _ hFa hFs _ _ hX _ hXD
  have h1 := hI E (hE.mono (le_max_left _ _)) m (fun _ => s) naturalInProof_52 D (fun ω i => X i ω)
    (E.S.polynomialIdentity (E.spanUniv a mvPolynomialGt_2 X)) hcard hFs hXD (submoduleMatrixGtPolynomial E m a mvPolynomialGt_2 X hFa hX)
  have hAuxBnd := hM E (hE.mono (le_max_right _ _)) m a mvPolynomialGt_2 X hcard hFa (expIdentityEvalAddMonoidHom_2 E X hX)
  have hr : radius (E.S.polynomialIdentity (E.spanUniv a mvPolynomialGt_2 X)) = radius (E.spanUniv a mvPolynomialGt_2 X) :=
    ArtinLSeries.LamDenseIsDenseLamData.SqrtDivSelfStripTheory.tendstoGtRes E.S (E.spanUniv a mvPolynomialGt_2 X)
  have hZImpl : (100 : ℝ) ≤ E.Z := E.hZBound
  have hZ0 : E.Z ≠ 0 := by positivity
  rw [matrixIdentity]
  calc conePairing (E.S.polynomialIdentity (E.spanUniv (fun _ => s) naturalInProof_52 D)) (E.S.polynomialIdentity (E.spanUniv a mvPolynomialGt_2 X))
        ≤ radius (E.S.polynomialIdentity (E.spanUniv a mvPolynomialGt_2 X)) * (E.Z ^ (k + κ + 1))⁻¹ := h1
    _ ≤ E.Z ^ (κ + 1) * (E.Z ^ (k + κ + 1))⁻¹ := by rw [hr]; gcongr
    _ = (E.Z ^ k)⁻¹ := by
      rw [show k + κ + 1 = k + (κ + 1) by ring, pow_add E.Z k (κ + 1), mul_inv, mul_left_comm,
        mul_inv_cancel₀ (pow_ne_zero _ hZ0), mul_one]
theorem localResolutionDataNeZero_6 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (a c : ι → MeasurableBddAboveCarrier L) (s : MeasurableBddAboveCarrier L) (mvPolynomialGt_2 hQuotOfSizeIdentity naturalInProof_52 : ι → ℕ)
      [∀ i, NeZero (mvPolynomialGt_2 i)] [∀ i, NeZero (hQuotOfSizeIdentity i)] [∀ i, NeZero (naturalInProof_52 i)] (X : ∀ i, MixedSampleSpace → expIdentity E.w.D (mvPolynomialGt_2 i))
      (W : ∀ i, MixedSampleSpace → expIdentity E.w.D (hQuotOfSizeIdentity i)) (D : ∀ i, MixedSampleSpace → expIdentity E.w.D (naturalInProof_52 i)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → (∀ i, E.MatrixPosCardBitsData m (a i) (mvPolynomialGt_2 i)) →
      (∀ i, E.MatrixPosCardBitsData m (c i) (hQuotOfSizeIdentity i)) → (∀ i, E.MatrixPosCardBitsData m s (naturalInProof_52 i)) → E.NeZeroSubmoduleCondition m r (E.Z ^ k')⁻¹ s →
      (∀ i, E.NumberFieldCloseLogHeightSetupData m r (naturalInProof_52 i)) → E.LocalResolutionDataCondition X → E.LocalResolutionDataCondition W → E.LocalResolutionDataCondition D →
      IsUniformLocal (fun ω => ((fun i => X i ω), (fun i => D i ω))) →
      conePairing (E.S.polynomialIdentity (E.spanUniv a mvPolynomialGt_2 X)) (E.S.polynomialIdentity (E.spanUniv c hQuotOfSizeIdentity W)) ≤
        conePairing (E.S.polynomialIdentity (E.spanUniv a mvPolynomialGt_2 X ⊞₂ E.spanUniv (fun _ => s) naturalInProof_52 D)) (E.S.polynomialIdentity (E.spanUniv c hQuotOfSizeIdentity W)) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k', isAdicCompleteSpan, hO⟩ := localResolutionDataNeZero_4 (L := L) κ (2 * (k + κ + 5))
  obtain ⟨cN, hN⟩ := powLeMatrix_18 (L := L) κ (2 * (k + κ + 5))
  obtain ⟨matrixInProof_11, hR⟩ := powLeMatrix_20 (L := L) κ (k + 1)
  obtain ⟨countableMvPolynomial, hM⟩ := powBoundInProof_42 (L := L) κ
  refine ⟨k', max (max isAdicCompleteSpan cN) (max matrixInProof_11 countableMvPolynomial), ?_⟩
  intro E hE ι _ _ m r a c s mvPolynomialGt_2 hQuotOfSizeIdentity naturalInProof_52 _ _ _ X W D hcard hr hFa hFc hFs hRs numInProof_5 hX hW hD hXD
  have hO' := hO E (hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))) m r a s mvPolynomialGt_2 naturalInProof_52 X D hcard hr hFa hFs hRs
    numInProof_5 hX hD hXD
  have hN' := hN E (hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))) m a (fun _ => s) mvPolynomialGt_2 naturalInProof_52 X D hcard
    hcard hFa hFs hX hD
  have hR' := hR E (hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))) m (fun _ => s) c naturalInProof_52 hQuotOfSizeIdentity D W hcard
    hcard hFs hFc hD hW
  have hMonoIdentity_44 := hE.mono (le_trans (le_max_right _ _) (le_max_right _ _))
  have hAuxBnd := hM E hMonoIdentity_44 m a mvPolynomialGt_2 X hcard hFa (expIdentityEvalAddMonoidHom_2 E X hX)
  have boxSubmoduleZMod := hM E hMonoIdentity_44 m (fun _ => s) naturalInProof_52 D hcard hFs (expIdentityEvalAddMonoidHom_2 E D hD)
  have mulIdentityNatAbs_2 := hM E hMonoIdentity_44 m c hQuotOfSizeIdentity W hcard hFc (expIdentityEvalAddMonoidHom_2 E W hW)
  set A := E.spanUniv a mvPolynomialGt_2 X with hAEqAdd
  set S := E.spanUniv (fun _ => s) naturalInProof_52 D with hSdef
  set C := E.spanUniv c hQuotOfSizeIdentity W with hCdef
  set K := k + κ + 5 with hK
  have hZImpl : (100 : ℝ) ≤ E.Z := E.hZBound
  have hZ0 : (0 : ℝ) < E.Z := by linarith
  have hSubringEqRpowNonneg : (0 : ℝ) < (E.Z ^ K)⁻¹ := by positivity
  have e2 : (E.Z ^ (2 * K))⁻¹ = ((E.Z ^ K)⁻¹) ^ 2 := by rw [inv_pow, ← pow_mul, mul_comm K 2]
  rw [e2] at hO' hN'
  have hsq := ArtinLSeries.LamDenseIsDenseLamData.SqrtDivSelfStripTheory.distLeMatrix E.S A S
  have hd0Impl : 0 ≤ dist (E.S.polynomialIdentity (A ⊞₂ S)) (E.S.polynomialIdentity A ⊞₂ E.S.polynomialIdentity S) := dist_nonneg
  have hd : dist (E.S.polynomialIdentity (A ⊞₂ S)) (E.S.polynomialIdentity A ⊞₂ E.S.polynomialIdentity S) ≤ 2 * (E.Z ^ K)⁻¹ := by
    by_contra hcon'
    have hcon := not_le.mp hcon'
    have := mul_lt_mul'' hcon hcon (by positivity) (by positivity)
    nlinarith
  have submoduleValuationSubring : radius (E.S.polynomialIdentity A) = radius A := ArtinLSeries.LamDenseIsDenseLamData.SqrtDivSelfStripTheory.tendstoGtRes E.S A
  have dualInProof_5 : radius (E.S.polynomialIdentity S) = radius S := ArtinLSeries.LamDenseIsDenseLamData.SqrtDivSelfStripTheory.tendstoGtRes E.S S
  have matrixZModIdentity : radius (E.S.polynomialIdentity C) = radius C := ArtinLSeries.LamDenseIsDenseLamData.SqrtDivSelfStripTheory.tendstoGtRes E.S C
  have prodMulDistribHprod : radius (E.S.polynomialIdentity A ⊞₂ E.S.polynomialIdentity S) ≤ radius (E.S.polynomialIdentity A) + radius (E.S.polynomialIdentity S) := by
    have hb := distBound (E.S.polynomialIdentity A) (E.S.polynomialIdentity S) 0 0
    rwa [boxEqTop] at hb
  have hd' : dist (E.S.polynomialIdentity A ⊞₂ E.S.polynomialIdentity S) (E.S.polynomialIdentity (A ⊞₂ S)) ≤ 2 * (E.Z ^ K)⁻¹ := by rw [dist_comm]; exact hd
  have homogeneousComponentMemMove := matrixBound_141 (x := E.S.polynomialIdentity C) hd'
  have hsup := matrixBound (E.S.polynomialIdentity C) (E.S.polynomialIdentity A) (E.S.polynomialIdentity S)
  rw [matrixIdentity (E.S.polynomialIdentity C) (E.S.polynomialIdentity A), matrixIdentity (E.S.polynomialIdentity C) (E.S.polynomialIdentity S)] at hsup
  rw [matrixIdentity (E.S.polynomialIdentity C) (E.S.polynomialIdentity (A ⊞₂ S))] at homogeneousComponentMemMove
  have hMatrixIdentity_103 : conePairing (E.S.polynomialIdentity C) (E.S.polynomialIdentity A ⊞₂ E.S.polynomialIdentity S) - 2 * (E.Z ^ K)⁻¹ *
      (radius (E.S.polynomialIdentity C) + 2 * radius (E.S.polynomialIdentity A ⊞₂ E.S.polynomialIdentity S) + 2 * (E.Z ^ K)⁻¹) ≤ conePairing (E.S.polynomialIdentity (A ⊞₂ S)) (E.S.polynomialIdentity C) :=
    homogeneousComponentMemMove
  rw [matrixIdentity (E.S.polynomialIdentity C) (E.S.polynomialIdentity A ⊞₂ E.S.polynomialIdentity S)] at hMatrixIdentity_103
  set t := (E.Z ^ k)⁻¹ with ht
  have ht0Impl : 0 < t := by positivity
  have hPowEqLeTrans_11 : (0 : ℝ) < E.Z ^ (κ + 1) := by positivity
  have hAevalGt_2 : (E.Z ^ K)⁻¹ * E.Z ^ (κ + 1) = t * (E.Z ^ 4)⁻¹ := by
    rw [hK, ht, show k + κ + 5 = k + 4 + (κ + 1) by ring, pow_add, pow_add, mul_inv, mul_inv]
    field_simp
  have hk1Impl : (E.Z ^ (k + 1))⁻¹ = t * E.Z⁻¹ := by rw [ht, pow_succ, mul_inv]
  have hPowEqLeSelfPow : (E.Z ^ 4)⁻¹ ≤ (100 : ℝ)⁻¹ ^ 4 := by
    rw [← inv_pow]; exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) hZImpl) 4
  have hZ1 : E.Z⁻¹ ≤ (100 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hZImpl
  have hPowEqInvLeOneOfOneLe_4 : (E.Z ^ K)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hPowEqOneLePow_101 : (1 : ℝ) ≤ E.Z ^ (κ + 1) := one_le_pow₀ (by linarith)
  have hValuationLeOne : radius (E.S.polynomialIdentity C) ≤ E.Z ^ (κ + 1) := by rw [matrixZModIdentity]; exact mulIdentityNatAbs_2
  have hny : radius (E.S.polynomialIdentity A ⊞₂ E.S.polynomialIdentity S) ≤ 2 * E.Z ^ (κ + 1) := by rw [submoduleValuationSubring, dualInProof_5] at prodMulDistribHprod; linarith
  have hn0Impl : 0 ≤ radius (E.S.polynomialIdentity C) := dist_nonneg
  have hy0 : 0 ≤ radius (E.S.polynomialIdentity A ⊞₂ E.S.polynomialIdentity S) := dist_nonneg
  have hErrBound : 2 * (E.Z ^ K)⁻¹ * (radius (E.S.polynomialIdentity C) + 2 * radius (E.S.polynomialIdentity A ⊞₂ E.S.polynomialIdentity S) + 2 * (E.Z ^ K)⁻¹) ≤
      12 * (E.Z ^ K)⁻¹ * E.Z ^ (κ + 1) := by
    have hPowEqLeTrans_85 : (2 : ℝ) ≤ E.Z ^ (κ + 1) := le_trans (by linarith) (le_self_pow₀ (by linarith : (1 : ℝ) ≤ E.Z) (by omega))
    have : radius (E.S.polynomialIdentity C) + 2 * radius (E.S.polynomialIdentity A ⊞₂ E.S.polynomialIdentity S) + 2 * (E.Z ^ K)⁻¹ ≤ 6 * E.Z ^ (κ + 1) := by
      linarith
    calc _ ≤ 2 * (E.Z ^ K)⁻¹ * (6 * E.Z ^ (κ + 1)) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  have hLogEqBy_17 : 2 * (E.Z ^ K)⁻¹ * (radius (E.S.polynomialIdentity C) + 2 * radius (E.S.polynomialIdentity A ⊞₂ E.S.polynomialIdentity S) + 2 * (E.Z ^ K)⁻¹) ≤
      12 * (t * (E.Z ^ 4)⁻¹) := by
    rw [← hAevalGt_2]; linarith
  rw [hk1Impl] at hR'
  have hfin : 12 * (t * (E.Z ^ 4)⁻¹) + t * E.Z⁻¹ ≤ t := by
    have h1 : t * (E.Z ^ 4)⁻¹ ≤ t * (100 : ℝ)⁻¹ ^ 4 := mul_le_mul_of_nonneg_left hPowEqLeSelfPow ht0Impl.le
    have h2 : t * E.Z⁻¹ ≤ t * (100 : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hZ1 ht0Impl.le
    nlinarith
  linarith

end SurjectiveEvalDistCommTheory

end ArtinLSeries.LocalResolutionData

end
