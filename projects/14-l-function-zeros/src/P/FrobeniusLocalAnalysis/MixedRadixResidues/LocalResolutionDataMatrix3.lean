module

public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ToExtNeZero
public import P.FrobeniusLocalAnalysis.MixedRadixResidues.PowEqLog
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.MatrixEqZero
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ZModLePow
public import P.FrobeniusLocalAnalysis.MixedRadixResidues.ExistsLocalResolutionDataTop
public import P.FrobeniusLocalAnalysis.MixedRadixResidues.ValNatCastModEqOfLt
public import P.FrobeniusLocalAnalysis.MixedRadixResidues.NeZeroPowNeZeroGt
public import P.FrobeniusLocalAnalysis.MixedRadixResidues.LocalResolutionDataNeZero
public import P.FrobeniusLocalAnalysis.MixedRadixResidues.MulLeDist
public import P.FrobeniusLocalAnalysis.MixedRadixResidues.LocalResolutionDataMatrix2
public import P.FrobeniusLocalAnalysis.MixedRadixResidues.LocalResolutionDataMatrix
public import P.FrobeniusLocalAnalysis.MixedRadixResidues.Transfer

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace MulInvIsGaloisTheory

private theorem matrixIdentity_1275 {X : Type*} [MetricSpace X] [RadialMetricAction X] (x y : X) : conePairing x y = conePairing y x := by
  simp only [conePairing, dist_comm]
  ring

private theorem propextNeCommGt {α : Type*} (A B : MixedSampleSpace → α) :
    eventProbability (fun ω => A ω ≠ B ω) = eventProbability (fun ω => B ω ≠ A ω) := by
  congr 1
  funext ω
  exact propext ne_comm

private theorem addBound_717 {α : Type*} (A B C : MixedSampleSpace → α) :
    eventProbability (fun ω => A ω ≠ C ω) ≤ eventProbability (fun ω => A ω ≠ B ω) + eventProbability (fun ω => B ω ≠ C ω) := by
  unfold eventProbability
  calc productUniformMeasure.real {ω | A ω ≠ C ω} ≤ productUniformMeasure.real ({ω | A ω ≠ B ω} ∪ {ω | B ω ≠ C ω}) := by
        refine measureReal_mono ?_ (measure_ne_top _ _)
        intro ω hω
        by_contra h'
        simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at h'
        exact hω (h'.1.trans h'.2)
    _ ≤ _ := measureReal_union_le _ _

private theorem finrankBoundBound_7 (E : LocalResolutionData L) {ι : Type} [Fintype ι] (G : Matrix ι ι ℤ) (r : ℕ)
    {q q' : ι → ℕ} (X : ∀ i, MixedSampleSpace → expIdentity E.w.D (q i)) (X' : ∀ i, MixedSampleSpace → expIdentity E.w.D (q' i)) (i : ι) :
    eventProbability (fun ω => E.submoduleExpIdentity_6 G r X i ω ≠ E.submoduleExpIdentity_6 G r X' i ω) ≤
      ∑ l, eventProbability (fun ω => E.finrankBound r (X l) ω ≠ E.finrankBound r (X' l) ω) := by
  unfold eventProbability
  calc productUniformMeasure.real {ω | E.submoduleExpIdentity_6 G r X i ω ≠ E.submoduleExpIdentity_6 G r X' i ω} ≤
        productUniformMeasure.real (⋃ l ∈ (Finset.univ : Finset ι), {ω | E.finrankBound r (X l) ω ≠ E.finrankBound r (X' l) ω}) := by
        refine measureReal_mono ?_ (measure_ne_top _ _)
        intro ω hω
        simp only [Set.mem_iUnion, Set.mem_setOf_eq, Finset.mem_univ, exists_prop, true_and]
        by_contra h'
        push_neg at h'
        apply hω
        simp only [LocalResolutionData.submoduleExpIdentity_6]
        exact Finset.sum_congr rfl fun l _ => by rw [h' l]
    _ ≤ _ := measureReal_biUnion_finset_le _ _


theorem localResolutionDataMatrix_8 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (a c : ι → MeasurableBddAboveCarrier L) (s : MeasurableBddAboveCarrier L) (G : Matrix ι ι ℤ)
      (q q' q'' : ι → ℕ) [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)] [∀ i, NeZero (q'' i)]
      (X : ∀ i, MixedSampleSpace → expIdentity E.w.D (q i)) (W : ∀ i, MixedSampleSpace → expIdentity E.w.D (q' i)) (W' : ∀ i, MixedSampleSpace → expIdentity E.w.D (q'' i)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → (∀ i j, G i j = 0 ∨ G i j = 1) → G.det = 1 →
      (∀ i, E.MatrixPosCardBitsData m (a i) (q i)) → (∀ i, E.MatrixPosCardBitsData m s (q i)) → (∀ i, E.MatrixPosCardBitsData m (c i) (q' i)) →
      (∀ i, E.MatrixPosCardBitsData m (c i) (q'' i)) → (∀ i τ j μ, a i τ j μ ≤ s τ j μ) →
      (∀ i, E.NeZeroSubmoduleCondition m r (E.Z ^ k')⁻¹ (a i)) → E.NeZeroSubmoduleCondition m r (E.Z ^ k')⁻¹ s → (∀ i, E.NeZeroSubmoduleCondition m r (E.Z ^ k')⁻¹ (c i)) →
      (∀ i, E.NumberFieldCloseLogHeightSetupData m r (q i)) → (∀ i, E.NumberFieldCloseLogHeightSetupData m r (q' i)) → (∀ i, E.NumberFieldCloseLogHeightSetupData m r (q'' i)) →
      E.LocalResolutionDataCondition X → E.LocalResolutionDataCondition W → E.LocalResolutionDataCondition W' →
      (∀ i, eventProbability (fun ω => E.finrankBound r (W i) ω ≠ E.submoduleExpIdentity_6 G r X i ω) ≤ E.sc.τ / 16) →
      (∀ i, eventProbability (fun ω => E.finrankBound r (W' i) ω ≠ E.submoduleExpIdentity_6 G r X i ω) ≤ E.sc.τ / 16) →
      conePairing (E.S.polynomialIdentity (E.spanUniv a q X)) (E.S.polynomialIdentity (E.spanUniv c q' W)) ≤
        conePairing (E.S.polynomialIdentity (E.spanUniv (fun _ => s) q X)) (E.S.polynomialIdentity (E.spanUniv c q'' W')) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨cS, hS⟩ := IsGaloisNeZeroTheory_3.topBound_3 (L := L)
  obtain ⟨cF, hF⟩ := IsGaloisNeZeroTheory_3.existsLocalResolutionDataTop (L := L)
  obtain ⟨hFieldIdentity_14, hLinearIndependentGt⟩ := IsGaloisNeZeroTheory_3.finsuppIdentity (L := L) κ
  obtain ⟨powEqMul, isAdicCompleteIdeal_2, hA⟩ := IsGaloisNeZeroTheory_3.localResolutionDataNeZero_9 (L := L) κ (k + 4)
  obtain ⟨hQInProof_5, depInProof_133⟩ := IsGaloisNeZeroTheory_3.mulLeDist_3 (L := L) κ (k + 4 + κ + 1)
  obtain ⟨toXInProof, hK⟩ := IsGaloisNeZeroTheory_3.localResolutionDataMatrix_6 (L := L) κ (k + 4)
  obtain ⟨hHst_4, hSt⟩ := IsGaloisNeZeroTheory_3.localResolutionDataMatrix_4 (L := L) κ (k + 4)
  obtain ⟨traceEqMul_2, gam_2, hT⟩ := IsGaloisNeZeroTheory_3.transfer (L := L) κ (k + 4)
  obtain ⟨k1Impl, c1, hR1⟩ := finrankBoundBound (L := L) κ (k + 4 + κ + 1)
  obtain ⟨k2Impl, c2, hR2Impl⟩ := finrankBoundBound (L := L) κ (k + 5 + κ + 1)
  obtain ⟨k3, c3Impl, hR3⟩ := finrankBoundBound (L := L) κ (k + 4 + κ + 1)
  obtain ⟨cN, hN⟩ := powBoundInProof_42 (L := L) κ
  refine ⟨powEqMul + traceEqMul_2 + k1Impl + k2Impl + k3, cS + cF + hFieldIdentity_14 + isAdicCompleteIdeal_2 + hQInProof_5 + toXInProof + hHst_4 + gam_2 + c1 + c2 + c3Impl + cN, ?_⟩
  intro E hE ι _ _ m r a c s G q q' q'' _ _ _ X W W' hcard hr hEqInProof_59 hDetEqMatrix hFa hFs hFc qHcard hle hRLeA hRs houseCoeff
    hSqImpl hcardHf hWInProof_11 hX hW hW' indepInProof_42 hWInProof_10
  have hZ1 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hZBound
  have hZ0 : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos hZ1
  have hτ : 0 < E.sc.τ := E.sc.valuePos_2
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · have e1 : E.spanUniv a q X = E.spanUniv (fun _ => s) q X := by
      unfold LocalResolutionData.spanUniv
      congr 1
      funext i
      exact isEmptyElim i
    have e2 : E.spanUniv c q' W = E.spanUniv c q'' W' := by
      unfold LocalResolutionData.spanUniv
      congr 1
      funext i
      exact isEmptyElim i
    rw [e1, e2]
    have : (0 : ℝ) < (E.Z ^ k)⁻¹ := by positivity
    linarith
  have hESImpl : E.SubringLamCondition cS := hE.mono (by omega)
  have hEF : E.SubringLamCondition cF := hE.mono (by omega)
  have hMonoIdentity_48 : E.SubringLamCondition hFieldIdentity_14 := hE.mono (by omega)
  have hEAImpl : E.SubringLamCondition isAdicCompleteIdeal_2 := hE.mono (by omega)
  have hMonoIdentity_52 : E.SubringLamCondition hQInProof_5 := hE.mono (by omega)
  have hBoundedDegreeMemUniv : E.SubringLamCondition toXInProof := hE.mono (by omega)
  have hMonoIdentity_61 : E.SubringLamCondition hHst_4 := hE.mono (by omega)
  have hIndepGt_2 : E.SubringLamCondition gam_2 := hE.mono (by omega)
  have hE1 : E.SubringLamCondition c1 := hE.mono (by omega)
  have hE2Impl : E.SubringLamCondition c2 := hE.mono (by omega)
  have hMap_3 : E.SubringLamCondition c3Impl := hE.mono (by omega)
  have primesInProof_23 : E.SubringLamCondition cN := hE.mono (by omega)
  have fractionRingAlgebraMap : ∀ {b : MeasurableBddAboveCarrier L} (j : ℕ), j ≤ powEqMul + traceEqMul_2 + k1Impl + k2Impl + k3 →
      E.NeZeroSubmoduleCondition m r (E.Z ^ (powEqMul + traceEqMul_2 + k1Impl + k2Impl + k3))⁻¹ b → E.NeZeroSubmoduleCondition m r (E.Z ^ j)⁻¹ b := fun j hj h =>
    NeZeroSubmoduleCondition.mono le_rfl le_rfl (inv_anti₀ (pow_pos hZ0 _) (pow_le_pow_right₀ hZ1 hj)) h
  have hpowImpl : ∀ j : ℕ, E.Z ^ (κ + 1) * (E.Z ^ (j + κ + 1))⁻¹ = (E.Z ^ j)⁻¹ := by
    intro j
    rw [show j + κ + 1 = (κ + 1) + j by ring, pow_add E.Z (κ + 1) j, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ hZ0.ne'), one_mul]
  have realInProof_34 : (m : ℝ) ≤ E.Z := (hFa i₀).2.2.1
  obtain ⟨hS2, frameInProof_2, hST, hd2Impl, hD3EqAdd, -, h32, hPowEqLeTrans_3, hEquivEqBy, hValuationEqValuationLeOne, hRLePow⟩ := hS E hESImpl m r realInProof_34 hr
  obtain ⟨ratFuncSubmodule_2, D, H, hMvPolynomialIdentity_7, hQInProof_6, hD, hQInProof_9, realInProof_52, hIndepIffIdentity_14, overIndep_2⟩ :=
    hLinearIndependentGt E hMonoIdentity_48 r q q' X W hcard hr (fun i => (hSqImpl i).2.1) hX hW
  have hTopIdentity_37 : ∀ i, E.MatrixPosCardBitsData m (a i) (IsGaloisNeZeroTheory_3.topInProof_23 E 2) := fun i => hF E hEF m r (q i) _ (a i) (hFa i) hS2 hEquivEqBy
  have hTopEqFrame : ∀ i, E.MatrixPosCardBitsData m s (IsGaloisNeZeroTheory_3.topInProof_23 E 3) := fun i => hF E hEF m r (q i) _ s (hFs i) frameInProof_2 hValuationEqValuationLeOne
  have hTopEqLeRfl : ∀ i, E.MatrixPosCardBitsData m (c i) E.top := fun i => hF E hEF m r (q' i) _ (c i) (hFc i) hST le_rfl
  obtain ⟨hIndepIffIdentity, hToExtEqBy, -, -⟩ := IsGaloisNeZeroTheory_3.neZeroPowNeZeroGt E G r ratFuncSubmodule_2 D H hRLePow (fun _ => hD3EqAdd) hDetEqMatrix hIndepIffIdentity_14
  have hnW : radius (E.S.polynomialIdentity (E.spanUniv c q' W)) ≤ E.Z ^ (κ + 1) := by
    rw [ArtinLSeries.LamDenseIsDenseLamData.SqrtDivSelfStripTheory.tendstoGtRes (S := E.S)]
    exact hN E primesInProof_23 m c q' W hcard hFc (HfHyTheory.artinLSeriesLocalResolutionData_4 hW)
  have hNLeX : radius (E.S.polynomialIdentity (E.spanUniv (fun _ => s) q X)) ≤ E.Z ^ (κ + 1) := by
    rw [ArtinLSeries.LamDenseIsDenseLamData.SqrtDivSelfStripTheory.tendstoGtRes (S := E.S)]
    exact hN E primesInProof_23 m (fun _ => s) q X hcard hFs (HfHyTheory.artinLSeriesLocalResolutionData_4 hX)
  have hnα : radius (E.S.polynomialIdentity (E.spanUniv a (fun _ => IsGaloisNeZeroTheory_3.topInProof_23 E 2) (fun i => IsGaloisNeZeroTheory_3.computableGtSub (ratFuncSubmodule_2 i) (D i)) ⊞₂
      E.spanUniv (fun _ => s) (fun _ => IsGaloisNeZeroTheory_3.topInProof_23 E 3) D)) ≤ 2 * E.Z ^ (κ + 1) := by
    rw [ArtinLSeries.LamDenseIsDenseLamData.SqrtDivSelfStripTheory.tendstoGtRes (S := E.S)]
    refine (ArtinLSeries.LamDenseIsDenseLamData.SqrtDivSelfStripTheory.addBound_19 (h := E.w.toSubmoduleMaskElimMaskData) _ _).trans ?_
    have h1 := hN E primesInProof_23 m a (fun _ => IsGaloisNeZeroTheory_3.topInProof_23 E 2) (fun i => IsGaloisNeZeroTheory_3.computableGtSub (ratFuncSubmodule_2 i) (D i)) hcard hTopIdentity_37 hIndepIffIdentity
    have h2 := hN E primesInProof_23 m (fun _ => s) (fun _ => IsGaloisNeZeroTheory_3.topInProof_23 E 3) D hcard hTopEqFrame (HfHyTheory.artinLSeriesLocalResolutionData_4 hD)
    linarith
  have hFinrankBoundIdentity_4 : ∀ i, eventProbability (fun ω => E.finrankBound r (X i) ω ≠ E.finrankBound r (ratFuncSubmodule_2 i) ω) ≤ E.sc.τ / (32 * E.Z ^ κ) := fun i => by
    rw [propextNeCommGt]
    exact hQInProof_6 i
  have hPowEqLeTrans_11 : (1 : ℝ) ≤ E.Z ^ κ := one_le_pow₀ hZ1
  have hsum : ∀ i, eventProbability (fun ω => E.submoduleExpIdentity_6 G r X i ω ≠ E.submoduleExpIdentity_6 G r ratFuncSubmodule_2 i ω) ≤ E.sc.τ / 32 := fun i => by
    refine (finrankBoundBound_7 E G r X ratFuncSubmodule_2 i).trans ?_
    calc ∑ l, eventProbability (fun ω => E.finrankBound r (X l) ω ≠ E.finrankBound r (ratFuncSubmodule_2 l) ω) ≤ ∑ _l : ι, E.sc.τ / (32 * E.Z ^ κ) :=
          Finset.sum_le_sum fun l _ => hFinrankBoundIdentity_4 l
      _ = (Fintype.card ι : ℝ) * (E.sc.τ / (32 * E.Z ^ κ)) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      _ ≤ E.Z ^ κ * (E.sc.τ / (32 * E.Z ^ κ)) :=
          mul_le_mul_of_nonneg_right hcard (div_nonneg hτ.le (by positivity))
      _ = E.sc.τ / 32 := by field_simp
  have hPowIdentity_650 : E.sc.τ / (32 * E.Z ^ κ) ≤ E.sc.τ / 8 :=
    div_le_div_of_nonneg_left hτ.le (by norm_num) (by nlinarith)
  have d0 := hR1 E hE1 m r a q (fun _ => IsGaloisNeZeroTheory_3.topInProof_23 E 2) X ratFuncSubmodule_2 hcard hFa hTopIdentity_37 (fun i => fractionRingAlgebraMap k1Impl (by omega) (hRLeA i))
    hSqImpl (fun _ => hS2) hX hMvPolynomialIdentity_7 (fun i => (hFinrankBoundIdentity_4 i).trans hPowIdentity_650)
  have expSymElim : conePairing (E.S.polynomialIdentity (E.spanUniv a q X)) (E.S.polynomialIdentity (E.spanUniv c q' W)) ≤
      conePairing (E.S.polynomialIdentity (E.spanUniv a (fun _ => IsGaloisNeZeroTheory_3.topInProof_23 E 2) ratFuncSubmodule_2)) (E.S.polynomialIdentity (E.spanUniv c q' W)) + (E.Z ^ (k + 4))⁻¹ := by
    have h := matrixLeDist_2 (E.S.polynomialIdentity (E.spanUniv c q' W)) (E.S.polynomialIdentity (E.spanUniv a q X))
      (E.S.polynomialIdentity (E.spanUniv a (fun _ => IsGaloisNeZeroTheory_3.topInProof_23 E 2) ratFuncSubmodule_2))
    rw [matrixIdentity_1275 (E.S.polynomialIdentity (E.spanUniv c q' W)), matrixIdentity_1275 (E.S.polynomialIdentity (E.spanUniv c q' W))] at h
    have hb : radius (E.S.polynomialIdentity (E.spanUniv c q' W)) * dist (E.S.polynomialIdentity (E.spanUniv a q X))
        (E.S.polynomialIdentity (E.spanUniv a (fun _ => IsGaloisNeZeroTheory_3.topInProof_23 E 2) ratFuncSubmodule_2)) ≤ (E.Z ^ (k + 4))⁻¹ := by
      rw [← hpowImpl (k + 4)]
      exact mul_le_mul hnW d0 dist_nonneg (by positivity)
    linarith [(abs_le.mp h).2]
  have SubDegCondition := hA E hEAImpl m r a c s (fun _ => IsGaloisNeZeroTheory_3.topInProof_23 E 2) q' (fun _ => IsGaloisNeZeroTheory_3.topInProof_23 E 3) ratFuncSubmodule_2 W D hcard hr hTopIdentity_37
    hFc hTopEqFrame (fractionRingAlgebraMap powEqMul (by omega) hRs) (fun i => fractionRingAlgebraMap powEqMul (by omega) (houseCoeff i)) (fun _ => frameInProof_2) hcardHf hMvPolynomialIdentity_7 hW hD hQInProof_9 overIndep_2
  have d2 := depInProof_133 E hMonoIdentity_52 m a s (fun _ => IsGaloisNeZeroTheory_3.topInProof_23 E 2) (fun _ => IsGaloisNeZeroTheory_3.topInProof_23 E 3) ratFuncSubmodule_2 D hcard hTopIdentity_37 hTopEqFrame hle
    (fun _ => h32) hQInProof_9
  have countInProof : conePairing (E.S.polynomialIdentity (E.spanUniv a (fun _ => IsGaloisNeZeroTheory_3.topInProof_23 E 2) ratFuncSubmodule_2 ⊞₂
        E.spanUniv (fun _ => s) (fun _ => IsGaloisNeZeroTheory_3.topInProof_23 E 3) D)) (E.S.polynomialIdentity (E.spanUniv c q' W)) ≤
      conePairing (E.S.polynomialIdentity (E.spanUniv a (fun _ => IsGaloisNeZeroTheory_3.topInProof_23 E 2) (fun i => IsGaloisNeZeroTheory_3.computableGtSub (ratFuncSubmodule_2 i) (D i)) ⊞₂
        E.spanUniv (fun _ => s) (fun _ => IsGaloisNeZeroTheory_3.topInProof_23 E 3) D)) (E.S.polynomialIdentity (E.spanUniv c q' W)) + (E.Z ^ (k + 4))⁻¹ := by
    have h := matrixLeDist_2 (E.S.polynomialIdentity (E.spanUniv c q' W))
      (E.S.polynomialIdentity (E.spanUniv a (fun _ => IsGaloisNeZeroTheory_3.topInProof_23 E 2) ratFuncSubmodule_2 ⊞₂ E.spanUniv (fun _ => s) (fun _ => IsGaloisNeZeroTheory_3.topInProof_23 E 3) D))
      (E.S.polynomialIdentity (E.spanUniv a (fun _ => IsGaloisNeZeroTheory_3.topInProof_23 E 2) (fun i => IsGaloisNeZeroTheory_3.computableGtSub (ratFuncSubmodule_2 i) (D i)) ⊞₂
        E.spanUniv (fun _ => s) (fun _ => IsGaloisNeZeroTheory_3.topInProof_23 E 3) D))
    rw [matrixIdentity_1275 (E.S.polynomialIdentity (E.spanUniv c q' W)), matrixIdentity_1275 (E.S.polynomialIdentity (E.spanUniv c q' W))] at h
    have hb : radius (E.S.polynomialIdentity (E.spanUniv c q' W)) * dist
        (E.S.polynomialIdentity (E.spanUniv a (fun _ => IsGaloisNeZeroTheory_3.topInProof_23 E 2) ratFuncSubmodule_2 ⊞₂ E.spanUniv (fun _ => s) (fun _ => IsGaloisNeZeroTheory_3.topInProof_23 E 3) D))
        (E.S.polynomialIdentity (E.spanUniv a (fun _ => IsGaloisNeZeroTheory_3.topInProof_23 E 2) (fun i => IsGaloisNeZeroTheory_3.computableGtSub (ratFuncSubmodule_2 i) (D i)) ⊞₂
          E.spanUniv (fun _ => s) (fun _ => IsGaloisNeZeroTheory_3.topInProof_23 E 3) D)) ≤ (E.Z ^ (k + 4))⁻¹ := by
      rw [← hpowImpl (k + 4), dist_comm]
      exact mul_le_mul hnW d2 dist_nonneg (by positivity)
    linarith [(abs_le.mp h).2]
  have hFinrankBoundDistinct_2 : ∀ i, eventProbability (fun ω => E.finrankBound r (W i) ω ≠ E.finrankBound r ((IsGaloisNeZeroTheory_3.submoduleExpIdentity_13 E G (IsGaloisNeZeroTheory_3.submoduleExpIdentity_7 E G r D H) (fun l => IsGaloisNeZeroTheory_3.computableGtSub (ratFuncSubmodule_2 l) (D l))) i) ω) ≤ E.sc.τ / 8 := fun i => by
    rw [IsGaloisNeZeroTheory_3.finrankBoundIdentity_16 E G r ratFuncSubmodule_2 D H hRLePow (fun _ => hd2Impl) (fun _ => hD3EqAdd) i]
    have h := addBound_717 (E.finrankBound r (W i)) (E.submoduleExpIdentity_6 G r X i) (E.submoduleExpIdentity_6 G r ratFuncSubmodule_2 i)
    linarith [indepInProof_42 i, hsum i]
  have d3 := hR2Impl E hE2Impl m r c q' (fun _ => E.top) W (IsGaloisNeZeroTheory_3.submoduleExpIdentity_13 E G (IsGaloisNeZeroTheory_3.submoduleExpIdentity_7 E G r D H) (fun l => IsGaloisNeZeroTheory_3.computableGtSub (ratFuncSubmodule_2 l) (D l))) hcard hFc hTopEqLeRfl (fun i => fractionRingAlgebraMap k2Impl (by omega) (houseCoeff i))
    hcardHf (fun _ => hST) hW hToExtEqBy hFinrankBoundDistinct_2
  have matrixFromBlocks : conePairing (E.S.polynomialIdentity (E.spanUniv a (fun _ => IsGaloisNeZeroTheory_3.topInProof_23 E 2) (fun i => IsGaloisNeZeroTheory_3.computableGtSub (ratFuncSubmodule_2 i) (D i)) ⊞₂ E.spanUniv (fun _ => s) (fun _ => IsGaloisNeZeroTheory_3.topInProof_23 E 3) D)) (E.S.polynomialIdentity (E.spanUniv c q' W)) ≤ conePairing (E.S.polynomialIdentity (E.spanUniv a (fun _ => IsGaloisNeZeroTheory_3.topInProof_23 E 2) (fun i => IsGaloisNeZeroTheory_3.computableGtSub (ratFuncSubmodule_2 i) (D i)) ⊞₂ E.spanUniv (fun _ => s) (fun _ => IsGaloisNeZeroTheory_3.topInProof_23 E 3) D)) (E.S.polynomialIdentity (E.spanUniv c (fun _ => E.top) (IsGaloisNeZeroTheory_3.submoduleExpIdentity_13 E G (IsGaloisNeZeroTheory_3.submoduleExpIdentity_7 E G r D H) (fun l => IsGaloisNeZeroTheory_3.computableGtSub (ratFuncSubmodule_2 l) (D l))))) + (E.Z ^ (k + 4))⁻¹ := by
    have h := matrixLeDist_2 (E.S.polynomialIdentity (E.spanUniv a (fun _ => IsGaloisNeZeroTheory_3.topInProof_23 E 2) (fun i => IsGaloisNeZeroTheory_3.computableGtSub (ratFuncSubmodule_2 i) (D i)) ⊞₂ E.spanUniv (fun _ => s) (fun _ => IsGaloisNeZeroTheory_3.topInProof_23 E 3) D)) (E.S.polynomialIdentity (E.spanUniv c q' W)) (E.S.polynomialIdentity (E.spanUniv c (fun _ => E.top) (IsGaloisNeZeroTheory_3.submoduleExpIdentity_13 E G (IsGaloisNeZeroTheory_3.submoduleExpIdentity_7 E G r D H) (fun l => IsGaloisNeZeroTheory_3.computableGtSub (ratFuncSubmodule_2 l) (D l)))))
    have hb : radius (E.S.polynomialIdentity (E.spanUniv a (fun _ => IsGaloisNeZeroTheory_3.topInProof_23 E 2) (fun i => IsGaloisNeZeroTheory_3.computableGtSub (ratFuncSubmodule_2 i) (D i)) ⊞₂ E.spanUniv (fun _ => s) (fun _ => IsGaloisNeZeroTheory_3.topInProof_23 E 3) D)) * dist (E.S.polynomialIdentity (E.spanUniv c q' W)) (E.S.polynomialIdentity (E.spanUniv c (fun _ => E.top) (IsGaloisNeZeroTheory_3.submoduleExpIdentity_13 E G (IsGaloisNeZeroTheory_3.submoduleExpIdentity_7 E G r D H) (fun l => IsGaloisNeZeroTheory_3.computableGtSub (ratFuncSubmodule_2 l) (D l))))) ≤ (E.Z ^ (k + 4))⁻¹ := by
      have h5 : E.Z ^ (κ + 1) * (E.Z ^ (k + 5 + κ + 1))⁻¹ = (E.Z ^ (k + 5))⁻¹ := hpowImpl (k + 5)
      have hLogEqLogLeSubOneOfPos : 2 * (E.Z ^ (k + 5))⁻¹ ≤ (E.Z ^ (k + 4))⁻¹ := by
        rw [pow_succ, mul_inv]
        have : 0 < (E.Z ^ (k + 4))⁻¹ := by positivity
        have : 2 * E.Z⁻¹ ≤ 1 := by
          rw [← div_eq_mul_inv, div_le_one hZ0]
          linarith [E.hZBound]
        nlinarith
      calc _ ≤ (2 * E.Z ^ (κ + 1)) * (E.Z ^ (k + 5 + κ + 1))⁻¹ :=
            mul_le_mul hnα d3 dist_nonneg (by positivity)
        _ = 2 * (E.Z ^ (k + 5))⁻¹ := by rw [mul_assoc, h5]
        _ ≤ _ := hLogEqLogLeSubOneOfPos
    linarith [(abs_le.mp h).2]
  have hIndepEqIdealCondition := hK E hBoundedDegreeMemUniv m r a c s G (fun _ => IsGaloisNeZeroTheory_3.topInProof_23 E 2) (fun _ => IsGaloisNeZeroTheory_3.topInProof_23 E 3) ratFuncSubmodule_2 D H hcard hr hEqInProof_59
    hDetEqMatrix hTopIdentity_37 hTopEqFrame hTopEqLeRfl (fun _ => hd2Impl) (fun _ => hD3EqAdd) (fun _ => h32) (fun _ => hPowEqLeTrans_3) hIndepIffIdentity_14
  have hIndepEqIdealCondition_2 := hSt E hMonoIdentity_61 m r a c s G (fun _ => IsGaloisNeZeroTheory_3.topInProof_23 E 2) (fun _ => IsGaloisNeZeroTheory_3.topInProof_23 E 3) ratFuncSubmodule_2 D H hcard hr hEqInProof_59
    hDetEqMatrix hTopIdentity_37 hTopEqFrame hTopEqLeRfl (fun _ => hd2Impl) (fun _ => hD3EqAdd) (fun _ => h32) (fun _ => hPowEqLeTrans_3) hIndepIffIdentity_14
  have IndepConditionColIdentityCondition := hT E hIndepGt_2 m r c s G q q' (fun _ => IsGaloisNeZeroTheory_3.topInProof_23 E 3) X W D H hcard hr hEqInProof_59 hDetEqMatrix hFs hTopEqFrame hFc hTopEqLeRfl
    (fractionRingAlgebraMap traceEqMul_2 (by omega) hRs) (fun i => fractionRingAlgebraMap traceEqMul_2 (by omega) (houseCoeff i)) hSqImpl hcardHf (fun _ => frameInProof_2) (fun _ => hD3EqAdd) hX hW realInProof_52 indepInProof_42
  have hFinrankBoundIdentity_5 : ∀ i, eventProbability (fun ω => E.finrankBound r (W i) ω ≠ E.finrankBound r (W' i) ω) ≤ E.sc.τ / 8 := fun i => by
    have h := addBound_717 (E.finrankBound r (W i)) (E.submoduleExpIdentity_6 G r X i) (E.finrankBound r (W' i))
    rw [propextNeCommGt (E.submoduleExpIdentity_6 G r X i)] at h
    linarith [indepInProof_42 i, hWInProof_10 i]
  have hPrimrecGtZip := hR3 E hMap_3 m r c q' q'' W W' hcard hFc qHcard (fun i => fractionRingAlgebraMap k3 (by omega) (houseCoeff i)) hcardHf hWInProof_11 hW hW'
    hFinrankBoundIdentity_5
  have OverCondition_2 : conePairing (E.S.polynomialIdentity (E.spanUniv (fun _ => s) q X)) (E.S.polynomialIdentity (E.spanUniv c q' W)) ≤ conePairing (E.S.polynomialIdentity (E.spanUniv (fun _ => s) q X)) (E.S.polynomialIdentity (E.spanUniv c q'' W')) + (E.Z ^ (k + 4))⁻¹ := by
    have h := matrixLeDist_2 (E.S.polynomialIdentity (E.spanUniv (fun _ => s) q X)) (E.S.polynomialIdentity (E.spanUniv c q' W)) (E.S.polynomialIdentity (E.spanUniv c q'' W'))
    have hb : radius (E.S.polynomialIdentity (E.spanUniv (fun _ => s) q X)) * dist (E.S.polynomialIdentity (E.spanUniv c q' W)) (E.S.polynomialIdentity (E.spanUniv c q'' W')) ≤ (E.Z ^ (k + 4))⁻¹ := by
      rw [← hpowImpl (k + 4)]
      exact mul_le_mul hNLeX hPrimrecGtZip dist_nonneg (by positivity)
    linarith [(abs_le.mp h).2]
  have h8Impl : 8 * (E.Z ^ (k + 4))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    have hk0Impl : 0 < (E.Z ^ k)⁻¹ := by positivity
    have hPrimrecSuccEqTotalDegree : (8 : ℝ) ≤ E.Z ^ 4 :=
      le_trans (by norm_num) (le_trans E.hZBound (by simpa using pow_le_pow_right₀ hZ1 (show 1 ≤ 4 by norm_num)))
    have h4 : (E.Z ^ 4)⁻¹ ≤ (8 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hPrimrecSuccEqTotalDegree
    rw [pow_add, mul_inv]
    nlinarith
  linarith [expSymElim, SubDegCondition, countInProof, matrixFromBlocks, hIndepEqIdealCondition, hIndepEqIdealCondition_2, IndepConditionColIdentityCondition, OverCondition_2]

end MulInvIsGaloisTheory

end ArtinLSeries.LocalResolutionData

end
