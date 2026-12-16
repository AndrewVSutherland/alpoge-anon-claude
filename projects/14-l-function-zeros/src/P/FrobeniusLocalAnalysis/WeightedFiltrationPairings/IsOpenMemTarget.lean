module
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.SubmoduleExpIdentity
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.AevalEqRange
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ToExtNeZero
public import P.FrobeniusLocalAnalysis.IteratedBoxSums.ZMemRange
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.SubmoduleMatrixGtSpan
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.MatrixLePow
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ZModLePow

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.MLeNEvalAddMonoidHomTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem powBoundInProof_1284 (E : LocalResolutionData L) (K : ℕ) (hE : E.SubringLamCondition (K + 2)) : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ K)⁻¹ := by
  have he : E.sc.e ≤ (E.sc.T ^ E.matrixInProof_11)⁻¹ := E.logBound.1.1.1
  have hT : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.tEqLeSelfPowLe
  have hZ1 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hZBound
  have hcR : K + 2 ≤ E.matrixInProof_11 := hE.1
  have hZT : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ hZ1 (by omega)) hE.2.1
  have hsplit : E.sc.T ^ E.matrixInProof_11 = E.sc.T ^ (E.matrixInProof_11 - 2) * E.sc.T ^ 2 := by
    rw [← pow_add]; congr 1; omega
  have h1 : E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.matrixInProof_11)⁻¹ * E.sc.T ^ 2 :=
    mul_le_mul_of_nonneg_right he (by positivity)
  rw [hsplit, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one] at h1
  refine h1.trans ((inv_anti₀ (by positivity) (pow_le_pow_right₀ hT (by omega : K ≤ E.matrixInProof_11 - 2))).trans ?_)
  exact inv_anti₀ (pow_pos (lt_of_lt_of_le one_pos hZ1) _) (pow_le_pow_left₀ (by linarith) hZT K)

theorem expIdentityToFunGt_3 (E : LocalResolutionData L) {ν : Type} [Fintype ν] [DecidableEq ν] {Q : ℕ} [NeZero Q]
    (W : Option ν → MixedSampleSpace → expIdentity E.w.D Q) (h : E.LocalResolutionDataCondition W) : E.LocalResolutionDataCondition (fun j : ν => W (some j)) := by
  let f : (Option ν → expIdentity E.w.D Q) →+ (ν → expIdentity E.w.D Q) :=
    { toFun := fun x j => x (some j)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := fun y => ⟨fun i => i.elim 0 y, rfl⟩
  exact ArithmeticProofFramework.ResidueGeometry.IsUniformLocal.comp h (f := fun x j => x (some j)) (ArithmeticProofFramework.ResidueGeometry.cardEqFintypeCardCardSubtype f hf)

theorem quantitativeInProof_10 (E : LocalResolutionData L) {ν : Type} [Fintype ν] [DecidableEq ν] {Q : ℕ} [NeZero Q]
    (W : ν → MixedSampleSpace → expIdentity E.w.D Q) (h : E.LocalResolutionDataCondition W) (i : ν) : IsUniformLocal (W i) :=
  ArithmeticProofFramework.ResidueGeometry.IsUniformLocal.comp h (f := fun x => x i)
    (ArithmeticProofFramework.ResidueGeometry.cardEqFintypeCardCardSubtype (Pi.evalAddMonoidHom (fun _ : ν => expIdentity E.w.D Q) i) (Function.surjective_eval i))

theorem isOpenMemTarget (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c → ∀ F : E.NeZeroSubmoduleExpIdentityMLeNData,
    (F.M : ℝ) ≤ E.Z ^ κ → ∀ W : Option (Fin F.M) → MixedSampleSpace → expIdentity E.w.D E.top, E.LocalResolutionDataCondition W →
    (∀ j, eventProbability (fun ω => E.finrankBound (2 * F.r) (E.coeffIdentity F.X (F.elimInProof_4 j)) ω ≠ E.finrankBound (2 * F.r) (W (some j)) ω) ≤
      E.sc.τ / 8) →
    ∀ w : Fin F.M → ℝ≥0, w ≤ 1 →
      dist (E.S.polynomialIdentity (F.CastCharZeroIntegerData w))
        (E.S.polynomialIdentity (E.spanUniv (fun i : Option (Fin F.M) => i.elim 0 fun j => w j • F.c) (fun _ => E.top) W)) ≤
        (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c1, h1⟩ := ArtinLSeries.LocalResolutionData.distGe_5 hH κ (k + 2)
  obtain ⟨c2, h2⟩ := ArtinLSeries.LocalResolutionData.distLePow_13 (L := L) κ (k + 2)
  obtain ⟨c3Impl, h3⟩ := ArtinLSeries.LocalResolutionData.residueIdentityLeTop (L := L)
  obtain ⟨ofNatCond, h4⟩ := ArtinLSeries.LocalResolutionData.localResolutionData_4 hH (k + κ + 2)
  refine ⟨c1 + c2 + c3Impl + ofNatCond + k + κ + 4, ?_⟩
  intro E hE F hM W hW hres w hw
  haveI : NeZero F.q := F.hq
  have hZImpl : (100 : ℝ) ≤ E.Z := E.hZBound
  have hZ0 : E.Z ≠ 0 := by positivity
  have hMatrixEqLeTrans : 1 ≤ E.matrixInProof_11 := by have := hE.1; omega
  obtain ⟨elimSym_2, hCardBound_12, -, -⟩ := h3 E (hE.mono (by omega)) F
  have hct : E.MatrixPosCardBitsData F.m F.c E.top := elimSym_2 F.c (by simp) E.top (by simp)
  have hwjImpl : ∀ j, w j ≤ 1 := fun j => hw j
  have hTopIdentity_48 : ∀ j, E.MatrixPosCardBitsData F.m (w j • F.c) E.top := fun j =>
    ⟨hct.1, hct.2.1, hct.2.2.1, ArtinLSeries.LocalResolutionData.singleSumEqSingleEq hct.2.2.2.1 (hwjImpl j), hct.2.2.2.2⟩
  have hTopEqBy_13 : E.MatrixPosCardBitsData F.m 0 E.top := by
    have h0 : (0 : MeasurableBddAboveCarrier L) = (0 : ℝ≥0) • F.c := (zero_smul _ _).symm
    rw [h0]
    exact ⟨hct.1, hct.2.1, hct.2.2.1, ArtinLSeries.LocalResolutionData.singleSumEqSingleEq hct.2.2.2.1 zero_le_one, hct.2.2.2.2⟩
  have primeFactorsInProof_6 : ∀ {a : MeasurableBddAboveCarrier L} {q : ℕ}, E.MatrixPosCardBitsData F.m a q → lamInProof E.w E.sc E.matrixInProof_11 E.B F.m a :=
    fun h => ⟨h.1, h.2.1, E.g, E.logBound, E.hMulLeB, h.2.2.2.1⟩
  set a : Option (Fin F.M) → MeasurableBddAboveCarrier L := fun i => i.elim 0 fun j => w j • F.c with ha
  have hTopEqBy_12 : ∀ i, E.MatrixPosCardBitsData F.m (a i) E.top := by
    intro i
    cases i with
    | none => exact hTopEqBy_13
    | some j => exact hTopIdentity_48 j
  have coeffReverse : ∀ i, IsUniformLocal (W i) := quantitativeInProof_10 E W hW
  have hsplit : E.spanUniv a (fun _ => E.top) W =
      E.spanUniv (fun j => w j • F.c) (fun _ => E.top) (fun j => W (some j)) := by
    have hb := ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.spanIdentity_26 (w := E.w) (X := W) hW (fun i => E.ℛ.fractionRingAlgebraMap (a i) E.top (W i))
      (fun i => E.ℛ.topInProof_2 (W i) (primeFactorsInProof_6 (hTopEqBy_12 i)) (hTopEqBy_12 i).2.2.2.2 (coeffReverse i))
      (fun i => E.ℛ.fix (W i) (primeFactorsInProof_6 (hTopEqBy_12 i)) (hTopEqBy_12 i).2.2.2.2 (coeffReverse i))
    have hz : E.ℛ.fractionRingAlgebraMap (a none) E.top (W none) = 0 := E.ℛ.zero E.top (W none)
    show boxSum Finset.univ (fun i => E.ℛ.fractionRingAlgebraMap (a i) E.top (W i)) = _
    rw [hb, hz, RadialMetricAction.xIdentity]
    rfl
  have hR := h2 E (hE.mono (by omega)) F.m (fun j => w j • F.c) (fun _ => E.top) (fun j => W (some j))
    (by simpa using hM) (fun j => hTopIdentity_48 j) (expIdentityToFunGt_3 E W hW)
  have hG := h1 E (hE.mono (by omega)) F hM w hw
  set δ : ℝ := (E.Z ^ (k + κ + 2))⁻¹ with hδ
  have hEBound : E.sc.e * E.sc.T ^ 2 ≤ δ := powBoundInProof_1284 E (k + κ + 2) (hE.mono (by omega))
  have flagInProof := (h4 E (hE.mono (by omega)) F).1
  have htermImpl : ∀ j, dist (w j • E.S.polynomialIdentity (F.matrixInProof_23 j)) (E.rangeInclusion (w j • F.c) E.top (W (some j))) ≤ δ + δ := by
    intro j
    have hd1Impl : dist (E.rangeInclusion F.c F.q (E.coeffIdentity F.X (F.elimInProof_4 j))) (E.rangeInclusion F.c E.top (W (some j))) ≤ δ :=
      flagInProof F.q E.top (E.coeffIdentity F.X (F.elimInProof_4 j)) (W (some j)) (hCardBound_12 F.q (by simp)) (hCardBound_12 E.top (by simp))
        ((ArtinLSeries.LocalResolutionData.elimCoeffIdentity F).2.2.1 j) (coeffReverse (some j)) (hres j)
    have hd2Impl : dist (E.S.polynomialIdentity (E.ℛ.fractionRingAlgebraMap (w j • F.c) E.top (W (some j))))
        (E.S.polynomialIdentity (w j • E.ℛ.fractionRingAlgebraMap F.c E.top (W (some j)))) ≤ E.sc.e * E.sc.T ^ 2 :=
      (ArtinLSeries.LamDenseIsDenseLamData.SqrtDivSelfStripTheory.distBound_38 E.S _ _).trans
        (ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.distBound_54 E.ℛ (hwjImpl j) hMatrixEqLeTrans (primeFactorsInProof_6 hct) (primeFactorsInProof_6 (hTopIdentity_48 j)) hct.2.2.2.2 (coeffReverse (some j)))
    have hwr : ((w j : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast hwjImpl j
    calc dist (w j • E.S.polynomialIdentity (F.matrixInProof_23 j)) (E.rangeInclusion (w j • F.c) E.top (W (some j)))
        ≤ dist (w j • E.S.polynomialIdentity (F.matrixInProof_23 j)) (E.S.polynomialIdentity (w j • E.ℛ.fractionRingAlgebraMap F.c E.top (W (some j)))) +
          dist (E.S.polynomialIdentity (w j • E.ℛ.fractionRingAlgebraMap F.c E.top (W (some j)))) (E.rangeInclusion (w j • F.c) E.top (W (some j))) :=
          dist_triangle _ _ _
      _ ≤ δ + δ := by
        refine add_le_add ?_ ?_
        · rw [ArtinLSeries.LamDenseIsDenseLamData.SqrtDivSelfStripTheory.polynomialIdentityEqResidue, RadialMetricAction.dist_smul_eq_mul]
          exact (mul_le_of_le_one_left dist_nonneg hwr).trans hd1Impl
        · rw [dist_comm]
          exact hd2Impl.trans hEBound
  have hmid : dist (boxSum Finset.univ fun j => w j • E.S.polynomialIdentity (F.matrixInProof_23 j))
      (boxSum Finset.univ fun j => E.rangeInclusion (w j • F.c) E.top (W (some j))) ≤ 2 * (E.Z ^ (k + 2))⁻¹ := by
    refine (ArtinLSeries.LocalResolutionData.LimTendstoAtTopAntiData.distBound_44 _ _ _).trans ?_
    refine (Finset.sum_le_sum fun j _ => htermImpl j).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hLe_2 : E.Z ^ (k + κ + 2) = E.Z ^ (k + 2) * E.Z ^ κ := by ring
    calc (F.M : ℝ) * (δ + δ) ≤ E.Z ^ κ * (δ + δ) := mul_le_mul_of_nonneg_right hM (by positivity)
      _ = 2 * (E.Z ^ (k + 2))⁻¹ := by rw [hδ, hLe_2]; field_simp; ring
  have hfin : 4 * (E.Z ^ (k + 2))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    have hZ2 : (4 : ℝ) ≤ E.Z ^ 2 := by nlinarith
    have hspImpl : (E.Z ^ (k + 2))⁻¹ = (E.Z ^ k)⁻¹ * (E.Z ^ 2)⁻¹ := by rw [pow_add, mul_inv]
    have hLeTransIdentity_84 : 4 * (E.Z ^ 2)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact hZ2
    have hk0Impl : 0 ≤ (E.Z ^ k)⁻¹ := by positivity
    calc 4 * (E.Z ^ (k + 2))⁻¹ = (E.Z ^ k)⁻¹ * (4 * (E.Z ^ 2)⁻¹) := by rw [hspImpl]; ring
      _ ≤ (E.Z ^ k)⁻¹ * 1 := mul_le_mul_of_nonneg_left hLeTransIdentity_84 hk0Impl
      _ = (E.Z ^ k)⁻¹ := mul_one _
  rw [hsplit]
  calc dist (E.S.polynomialIdentity (F.CastCharZeroIntegerData w)) (E.S.polynomialIdentity (E.spanUniv (fun j => w j • F.c) (fun _ => E.top) fun j => W (some j)))
      ≤ dist (E.S.polynomialIdentity (F.CastCharZeroIntegerData w)) (boxSum Finset.univ fun j => w j • E.S.polynomialIdentity (F.matrixInProof_23 j)) +
        dist (boxSum Finset.univ fun j => w j • E.S.polynomialIdentity (F.matrixInProof_23 j))
          (boxSum Finset.univ fun j => E.rangeInclusion (w j • F.c) E.top (W (some j))) +
        dist (boxSum Finset.univ fun j => E.rangeInclusion (w j • F.c) E.top (W (some j)))
          (E.S.polynomialIdentity (E.spanUniv (fun j => w j • F.c) (fun _ => E.top) fun j => W (some j))) :=
        dist_triangle4 _ _ _ _
    _ ≤ (E.Z ^ (k + 2))⁻¹ + 2 * (E.Z ^ (k + 2))⁻¹ + (E.Z ^ (k + 2))⁻¹ := by
        refine add_le_add (add_le_add hG hmid) ?_
        rw [dist_comm]; exact hR
    _ = 4 * (E.Z ^ (k + 2))⁻¹ := by ring
    _ ≤ (E.Z ^ k)⁻¹ := hfin

end ArtinLSeries.LocalResolutionData.MLeNEvalAddMonoidHomTheory

end
