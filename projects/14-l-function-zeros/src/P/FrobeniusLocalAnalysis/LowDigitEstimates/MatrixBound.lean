module
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.LocalResolutionDataLabAlgebraMapData
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AlgebraMapLogCondition
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ExistsToExtValuationSubring
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.Sector
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.AppStep
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ZModLePow
public import P.FrobeniusLocalAnalysis.MixedRadixResidues.PowEqLog
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.SubringIdealInclusion
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.AddLeMatrix
public import P.GaloisPrimeEstimates.WitnessUpdates.MatrixIdentityPowLeftInjEq
public import P.GaloisPrimeEstimates.ModulusChanges.CardStrictBound2
public import P.GaloisPrimeEstimates.PrimeDigitElements.ProjCardSubtypeLe
public import P.GaloisPrimeEstimates.PrimeDigitElements.SmallBound
public import P.GaloisPrimeEstimates.TruncatedTowers.LeTransNotNonemptyIffEqEmpty
public import P.GaloisPrimeEstimates.ScaleParameters.ExistsNeZeroMeasurableCondition

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.NEqAdmTheory.NEqToNNRealPosTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArtinLSeries.ResidueInvariance

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem lab_12 {w : QuantitativeImpl.PairMemDomUpperData L} {G : BasisPrimesNeZeroData (w.linearIndependentMemSubmodule 1) w.algebraMapInProof} {c c' : ℕ} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {p₀ : valuationSubringInProof L}
    {lab : ℕ → (L ≃ₐ[ℚ] L)} (hc : c ≤ c') (h : AlgebraMapValuationSubringLabSize w G c' sc g p₀ lab) : AlgebraMapValuationSubringLabSize w G c sc g p₀ lab := by
  have hT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.tEqLeSelfPowLe
  obtain ⟨⟨⟨⟨he, hArithmeticActionMemSubmodule⟩, hW⟩, withTopInProof_6⟩, h2, h3, h4, h5, h6Impl, h7, h8Impl, h9Impl, h10Impl⟩ := h
  have hβ : 1 ≤ g.β := (one_le_pow₀ hT).trans hW.2.2.1
  have logInProof_149 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hβ hT
  refine ⟨⟨⟨⟨le_trans he ?_, hArithmeticActionMemSubmodule⟩, SubringOrderExponentTestData.oneLePowOneLeMulOfOneLeOfOneLe hW hT hc⟩, ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData.AlgebraMapCondition_4.oneLePowOneLeMulOfOneLeOfOneLe w withTopInProof_6 hT hc⟩,
    h2, h3, h4, h5, le_trans (pow_le_pow_right₀ hT hc) h6Impl, h7, h8Impl, ?_, h10Impl⟩
  · exact inv_anti₀ (pow_pos (lt_of_lt_of_le one_pos hT) _) (pow_le_pow_right₀ hT hc)
  · exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ logInProof_149 hc) (pow_nonneg sc.valueNonneg_42 _)) h9Impl

theorem distLeAdd_65 {h : SubmoduleMaskElimMaskData L} {cp : ExtSpecSubgroupEquivToExtData h.toExt} {p : valuationSubringInProof L} (S : LamDenseIsDenseLamData h cp p) {y y' : h.W.M.F}
    (hy : y.firstMoment = 0) (hy' : y'.firstMoment = 0) {t₀ : ℝ≥0} (ht : 0 < t₀) {w : ℝ}
    (hw : dist (S.isUnitIffEval (t₀ • y)) (S.isUnitIffEval (t₀ • y')) ≤ w) :
    dist (S.polynomialIdentity y) (S.polynomialIdentity y') ^ 2 ≤ (radius y + radius y') * (w + 2) / t₀ := by
  have h1 := ArtinLSeries.LamDenseIsDenseLamData.relBound_49 S.res hy hy' ht hw
  have h2 := ArtinLSeries.LamDenseIsDenseLamData.relBound_49 S.res hy' hy ht (w := w) (by rw [dist_comm]; exact hw)
  have h3 : dist (S.polynomialIdentity y) (S.polynomialIdentity y') = dist (S.polynomialIdentity y') (S.polynomialIdentity y) := dist_comm _ _
  have e : (radius y + radius y') * (w + 2) / (t₀ : ℝ) =
      (2 * radius y * (w + 2) / t₀ + 2 * radius y' * (w + 2) / t₀) / 2 := by ring
  change dist (S.polynomialIdentity y) (S.polynomialIdentity y') ^ 2 ≤ radius y' ^ 2 - radius y ^ 2 + 2 * radius y * (w + 2) / t₀ at h1
  change dist (S.polynomialIdentity y') (S.polynomialIdentity y) ^ 2 ≤ radius y ^ 2 - radius y' ^ 2 + 2 * radius y' * (w + 2) / t₀ at h2
  rw [e]; rw [← h3] at h2; linarith

theorem matrixIdentity_996 {X : Type} [MetricSpace X] [RadialMetricAction X] [MulAction mixedRenamingGroup X] [IsIsometricSMul mixedRenamingGroup X] (g : mixedRenamingGroup)
    (a b : X) (ha : radius (g⁻¹ • a) = radius a) (hb : radius (g • b) = radius b) : conePairing (g⁻¹ • a) b = conePairing a (g • b) := by
  have hd : dist (g⁻¹ • a) b = dist a (g • b) := by
    rw [← dist_smul g (g⁻¹ • a) b, smul_inv_smul]
  unfold conePairing; rw [ha, hb, hd]

theorem addLePow_182 (k : ℕ) {Z T n e β x x' w : ℝ} (hZImpl : 100 ≤ Z) (hT : Z ^ (2 * k + 20) ≤ T) (hn0Impl : 0 ≤ n)
    (hn : n ≤ Z ^ 3) (he0 : 0 ≤ e) (he : e ≤ 1 / T) (hβ : T ≤ β) (hx0 : 0 ≤ x) (hx : x ≤ Z ^ 4) (hValueNonneg_37 : 0 ≤ x')
    (hx' : x' ≤ Z ^ 4) (hw0 : 0 ≤ w) (hw : w ≤ 2 * n * β / T + 20 * n * e * β) :
    (x + x') * (w + 2) / β ≤ ((Z ^ (k + 5))⁻¹) ^ 2 := by
  have hZ1 : (1 : ℝ) ≤ Z := by linarith
  have hZ0 : (0 : ℝ) < Z := by linarith
  have hT0Impl : 0 < T := lt_of_lt_of_le (by positivity) hT
  have filterInProof_54 : 0 < β := lt_of_lt_of_le hT0Impl hβ
  have hPowEqLeTrans_7 : (1 : ℝ) ≤ Z ^ 3 := one_le_pow₀ hZ1
  have hq : (w + 2) / β ≤ 24 * Z ^ 3 / T := by
    rw [div_le_div_iff₀ filterInProof_54 hT0Impl]
    have h1 : w * T ≤ 2 * n * β + 20 * n * e * β * T := by
      calc w * T ≤ (2 * n * β / T + 20 * n * e * β) * T := mul_le_mul_of_nonneg_right hw hT0Impl.le
        _ = 2 * n * β + 20 * n * e * β * T := by rw [add_mul, div_mul_cancel₀ _ hT0Impl.ne']
    have h2 : e * T ≤ 1 := (le_div_iff₀ hT0Impl).1 he
    have h3 : n * β * (e * T) ≤ n * β * 1 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hn0Impl filterInProof_54.le)
    have h5 : n * β ≤ Z ^ 3 * β := mul_le_mul_of_nonneg_right hn filterInProof_54.le
    have h6Impl : β ≤ Z ^ 3 * β := le_mul_of_one_le_left filterInProof_54.le hPowEqLeTrans_7
    nlinarith
  have zMod_269 : (48 : ℝ) ≤ Z ^ 3 := by
    have : (100 : ℝ) ^ 3 ≤ Z ^ 3 := pow_le_pow_left₀ (by norm_num) hZImpl 3
    norm_num at this; linarith
  calc (x + x') * (w + 2) / β = (x + x') * ((w + 2) / β) := mul_div_assoc _ _ _
    _ ≤ (2 * Z ^ 4) * (24 * Z ^ 3 / T) :=
        mul_le_mul (by linarith) hq (div_nonneg (by linarith) filterInProof_54.le) (by positivity)
    _ = 48 * Z ^ 7 / T := by ring
    _ ≤ ((Z ^ (k + 5))⁻¹) ^ 2 := by
        rw [div_le_iff₀ hT0Impl, inv_pow, ← pow_mul, inv_mul_eq_div, le_div_iff₀ (by positivity)]
        calc 48 * Z ^ 7 * Z ^ ((k + 5) * 2) = 48 * Z ^ (2 * k + 17) := by ring
          _ ≤ Z ^ 3 * Z ^ (2 * k + 17) := mul_le_mul_of_nonneg_right zMod_269 (by positivity)
          _ = Z ^ (2 * k + 20) := by ring
          _ ≤ T := hT

theorem addLePow_208 (k : ℕ) {Z δ a b : ℝ} (hZImpl : 100 ≤ Z) (hδ : δ = (Z ^ (k + 5))⁻¹) (ha0 : 0 ≤ a) (ha : a ≤ Z)
    (hb0Impl : 0 ≤ b) (hb : b ≤ Z ^ 4) : (2 * δ) * (a + 2 * b + 2 * δ) ≤ (Z ^ k)⁻¹ / 3 := by
  have hZ1 : (1 : ℝ) ≤ Z := by linarith
  have hZ0 : (0 : ℝ) < Z := by linarith
  rw [hδ, pow_add, mul_inv]
  set u := (Z ^ k)⁻¹ with hu
  set v := (Z ^ 5)⁻¹ with hvImpl
  have hu0 : 0 < u := by positivity
  have hv0Impl : 0 < v := by positivity
  have hu1 : u ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hZ1)
  have hv1 : v ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hZ1)
  have hMulEqMulLeOne : u * v ≤ 1 := mul_le_one₀ hu1 hv0Impl.le hv1
  have hPowEqLeSelfPow : Z ≤ Z ^ 4 := le_self_pow₀ hZ1 (by norm_num)
  have h2 : (2 : ℝ) ≤ Z ^ 4 := le_trans (by linarith) hPowEqLeSelfPow
  have hs : a + 2 * b + 2 * (u * v) ≤ 4 * Z ^ 4 := by linarith
  have hPowEqInvMulCancel_2 : v * Z ^ 5 = 1 := inv_mul_cancel₀ (by positivity)
  have valueInProof_5 : v * Z ^ 4 * Z = 1 := by rw [← hPowEqInvMulCancel_2]; ring
  have hPowIdentity_821 : 0 ≤ v * Z ^ 4 := by positivity
  have hPowEqMulNonneg_24 : v * Z ^ 4 ≤ 1 / 100 := by nlinarith [mul_nonneg hPowIdentity_821 (sub_nonneg.2 hZImpl)]
  calc 2 * (u * v) * (a + 2 * b + 2 * (u * v)) ≤ 2 * (u * v) * (4 * Z ^ 4) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
    _ = 8 * u * (v * Z ^ 4) := by ring
    _ ≤ 8 * u * (1 / 100) := mul_le_mul_of_nonneg_left hPowEqMulNonneg_24 (by positivity)
    _ ≤ u / 3 := by linarith

end ArtinLSeries.NEqAdmTheory.NEqToNNRealPosTheory

namespace ArtinLSeries.NEqAdmTheory.NEqToNNRealPosTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArtinLSeries.ResidueInvariance

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aLeB_7 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (h : x ^ 2 ≤ t ^ 2) : x ≤ t := by
  nlinarith

theorem spanLeSum_4 {E : LocalResolutionData L} {κ : Type} (s : Finset κ) (u : κ → E.w.W.M.F) :
    radius (boxSum s u) ≤ ∑ i ∈ s, radius (u i) := by
  unfold boxSum
  rw [← Finset.sum_map_toList]
  generalize s.toList = l
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (ArtinLSeries.LamDenseIsDenseLamData.SqrtDivSelfStripTheory.addBound_19 _ _).trans (add_le_add le_rfl ih)

theorem spanLeMul_2 {E : LocalResolutionData L} (n : ℕ) (u : ℕ → E.w.W.M.F) {Z : ℝ}
    (hu : ∀ k < n, radius (u k) ≤ Z) : radius (boxSum (Finset.range n) u) ≤ n * Z := by
  refine (spanLeSum_4 _ _).trans ?_
  have := Finset.sum_le_card_nsmul (Finset.range n) (fun k => radius (u k)) Z
    (fun k hk => hu k (Finset.mem_range.mp hk))
  simpa [Finset.card_range, nsmul_eq_mul] using this

theorem polynomialIdentityIdentity_70 (E : LocalResolutionData L) (g : mixedRenamingGroup) (x : E.w.W.M.F) : radius (g • E.S.polynomialIdentity x) = radius (E.S.polynomialIdentity x) := by
  rw [← ArtinLSeries.LamDenseIsDenseLamData.polynomialIdentityEqRes (S := E.S) g x, ArtinLSeries.LamDenseIsDenseLamData.SqrtDivSelfStripTheory.tendstoGtRes, ArtinLSeries.LamDenseIsDenseLamData.SqrtDivSelfStripTheory.tendstoGtRes,
    ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.ValuationSubringAlgebraicNumbersNe_2.PiSplitAtPowLeftInjTheory.matrixIdentityPowLeftInjEq]

end ArtinLSeries.NEqAdmTheory.NEqToNNRealPosTheory

namespace ArtinLSeries.NEqAdmTheory.AevalIffSymPosSingleDotProductData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArtinLSeries.ResidueInvariance

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem matrixBound_178 (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ k : ℕ, ∃ c cF : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ (m r : ℕ) (F : ℕ → LocalResolutionData.MvPolynomialSubringCondition L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → 1 ≤ r → (r : ℝ) ≤ E.Z ^ 3 →
      E.SubmoduleLenCondition m r F → ∀ hAlgebraicClosureIdentity : ℕ, cF ≤ hAlgebraicClosureIdentity → ∀ (K : LocalResolutionDataLabAlgebraMapData E m r F hAlgebraicClosureIdentity) (j : Fin 2),
      conePairing (E.S.polynomialIdentity (spanRange_19 E.ℛ K.G K.C.coneAckMembershipNe)) (E.rangeInclusion (E.idealInclusion (F r)) (K.G.M 0) (fun ω => expIdentity_2 (E.w.linearIndependentMemSubmodule 1) (K.G.M 0) (K.G.factorialBound 0 ω))) - (E.Z ^ k)⁻¹ / 3 ≤ conePairing (E.S.polynomialIdentity (spanRange_14 E.ℛ K.G K.C.coneAckMembershipNe)) (K.g j • (E.rangeInclusion (E.idealInclusion (F r)) (K.G.M 0) (fun ω => expIdentity_2 (E.w.linearIndependentMemSubmodule 1) (K.G.M 0) (K.G.factorialBound 0 ω)))) := by
  intro k
  obtain ⟨c₀, hc₀⟩ := ArtinLSeries.ResidueInvariance.existsToExtValuationSubring_4 hH
  obtain ⟨cbImpl, hb⟩ := ArtinLSeries.ResidueInvariance.depthLeLam (L := L) c₀
  obtain ⟨cs, hs⟩ := ArtinLSeries.ResidueInvariance.existsToExtValuationSubring_2 (L := L) c₀
  obtain ⟨cn, hn⟩ := LocalResolutionData.powBoundInProof_44 (L := L)
  refine ⟨max cn (2 * k + 20), max cbImpl cs, ?_⟩
  intro E hE m r F hm1 realInProof_34 hmn hr1 realInProof_42 hch hAlgebraicClosureIdentity hcF K j
  have hAddBound_21 := hn E (hE.mono (le_max_left _ _))
  have epInProof_3 := hE.mono (le_max_right _ _)
  have hZT : E.Z ^ (2 * k + 20) ≤ E.sc.T := epInProof_3.2.1
  have hZImpl : (100 : ℝ) ≤ E.Z := E.hZBound
  have hZ0 : (0 : ℝ) ≤ E.Z := by linarith
  have coefficientNormInProof : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.tEqLeSelfPowLe
  have logInProof_149 : E.sc.T ≤ E.g.β := by
    have h1 : 1 ≤ E.matrixInProof_11 := le_trans (by omega) hE.1
    exact (le_self_pow₀ coefficientNormInProof (by omega)).trans E.logBound.1.2.2.2.1
  have filterInProof_54 : 0 < E.g.β := E.g.hValuePos
  have hnr : (K.G.n : ℝ) ≤ E.Z ^ 3 := by rw [K.n_eq]; exact realInProof_42
  have hn0Impl : (0 : ℝ) ≤ K.G.n := Nat.cast_nonneg _
  have hdiscInProof_2 : ∀ i ≤ K.G.n, MeasurableBddAboveCarrier.subringInProof_3 E.g m (K.C.coneAckMembershipNe i) := by
    intro i hi
    rw [K.hIdealInclusionIdentity i hi]
    have hir : i ≤ r := K.n_eq ▸ hi
    exact ArtinLSeries.NeCommMeasurableSetBiUnionTheory.subringIdealInclusion_2 E ⟨F, ⟨hch.1, fun j hj => hch.2.1 j (by omega),
      fun j hj => hch.2.2 j (by omega)⟩, rfl⟩
  have hXm : ∀ i < K.G.n, (E.ℛ.fractionRingAlgebraMap (K.C.coneAckMembershipNe (K.G.n - i)) (K.G.submoduleInProof_18 i) (K.G.X i)).firstMoment = 0 ∧
      radius (E.ℛ.fractionRingAlgebraMap (K.C.coneAckMembershipNe (K.G.n - i)) (K.G.submoduleInProof_18 i) (K.G.X i)) ≤ E.Z := by
    intro i hi
    have hu := ZeroFreeHalfPlane.Field.BasisPrimesNeZeroData.ZeroHomSizeLeTheory.ZeroHomProdLeProdTheory.indepIffBlank K.G hi
    have ht := K.powDvdIdeal (K.G.n - i) (Nat.sub_le _ _)
    have ha := (K.adm i hi).1
    refine ⟨IsPolarToInvariants.eNNRealLeBall (E.ℛ.topInProof_2 _ ht ha hu), NEqToNNRealPosTheory.aLeB_7 (valueNonneg _) hZ0 ?_⟩
    exact hAddBound_21 m _ _ _ ⟨hm1, hmn, realInProof_34, hdiscInProof_2 _ (Nat.sub_le _ _), ha⟩ hu
  have hMatrixBound_2 : ∀ i < K.G.n, (E.ℛ.fractionRingAlgebraMap (K.C.coneAckMembershipNe (K.G.n - i)) (K.G.M i)
      (fun ω => expIdentity_2 (E.w.linearIndependentMemSubmodule 1) (K.G.M i) (K.G.factorialBound i ω))).firstMoment = 0 ∧
      radius (E.ℛ.fractionRingAlgebraMap (K.C.coneAckMembershipNe (K.G.n - i)) (K.G.M i) (fun ω => expIdentity_2 (E.w.linearIndependentMemSubmodule 1) (K.G.M i) (K.G.factorialBound i ω))) ≤ E.Z := by
    intro i hi
    have hu := K.G.factorialBoundGt hi.le
    have ht := K.powDvdIdeal (K.G.n - i) (Nat.sub_le _ _)
    have ha := (K.adm i hi).2
    refine ⟨IsPolarToInvariants.eNNRealLeBall (E.ℛ.topInProof_2 _ ht ha hu), NEqToNNRealPosTheory.aLeB_7 (valueNonneg _) hZ0 ?_⟩
    exact hAddBound_21 m _ _ _ ⟨hm1, hmn, realInProof_34, hdiscInProof_2 _ (Nat.sub_le _ _), ha⟩ hu
  set X := spanRange_14 E.ℛ K.G K.C.coneAckMembershipNe with hAlgebraMapEqEval
  set KerIsOfFinAddOrderRangeKerData := spanRange_19 E.ℛ K.G K.C.coneAckMembershipNe with hBdefImpl
  set y0Impl := E.rangeInclusion (E.idealInclusion (F r)) (K.G.M 0) (fun ω => expIdentity_2 (E.w.linearIndependentMemSubmodule 1) (K.G.M 0) (K.G.factorialBound 0 ω)) with hy0
  have hClosedBallMembership : X.firstMoment = 0 := ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData.spanEqZero_5 E.w _ _ fun i hi => (hXm i (Finset.mem_range.mp hi)).1
  have hB0 : KerIsOfFinAddOrderRangeKerData.firstMoment = 0 := ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData.spanEqZero_5 E.w _ _ fun i hi => (hMatrixBound_2 i (Finset.mem_range.mp hi)).1
  have hValuePos_32 : radius X ≤ E.Z ^ 4 := by
    refine (NEqToNNRealPosTheory.spanLeMul_2 (E := E) _ _ fun i hi => (hXm i hi).2).trans ?_
    calc (K.G.n : ℝ) * E.Z ≤ E.Z ^ 3 * E.Z := mul_le_mul_of_nonneg_right hnr hZ0
      _ = E.Z ^ 4 := by ring
  have hNatDegreeLeN_3 : radius KerIsOfFinAddOrderRangeKerData ≤ E.Z ^ 4 := by
    refine (NEqToNNRealPosTheory.spanLeMul_2 (E := E) _ _ fun i hi => (hMatrixBound_2 i hi).2).trans ?_
    calc (K.G.n : ℝ) * E.Z ≤ E.Z ^ 3 * E.Z := mul_le_mul_of_nonneg_right hnr hZ0
      _ = E.Z ^ 4 := by ring
  have hPadicAlgClIdentity_2 : radius y0Impl ≤ E.Z := by
    have hr0 : 0 < K.G.n := by rw [K.n_eq]; omega
    have hu := K.G.factorialBoundGt (Nat.zero_le K.G.n)
    have ha := (K.adm 0 hr0).2
    rw [hy0, LocalResolutionData.rangeInclusion, ArtinLSeries.LamDenseIsDenseLamData.SqrtDivSelfStripTheory.tendstoGtRes]
    refine NEqToNNRealPosTheory.aLeB_7 (valueNonneg _) hZ0 ?_
    exact hAddBound_21 m _ _ _ ⟨hm1, hmn, realInProof_34, ArtinLSeries.NeCommMeasurableSetBiUnionTheory.subringIdealInclusion_2 E ⟨F, hch, rfl⟩, ha⟩ hu
  have hfb := NEqToNNRealPosTheory.lab_12 (le_trans (le_max_left _ _) hcF) K.completionIdentityGt
  have hfsImpl := NEqToNNRealPosTheory.lab_12 (le_trans (le_max_right _ _) hcF) K.completionIdentityGt
  have hbig := hb E.w E.cp E.p E.S E.sc E.g K.lab K.G m K.C E.matrixInProof_11 E.B E.ℛ hm1 hmn (hc₀ E.w E.cp E.p E.S) hfb
    K.powDvdIdeal K.adm
  have hsh := hs E.w E.cp E.p E.S E.sc E.g K.lab K.G m K.C E.matrixInProof_11 E.B E.ℛ hm1 hmn (hc₀ E.w E.cp E.p E.S) hfsImpl
    K.powDvdIdeal K.adm (K.G.unpairPair j.1) (Or.inr ⟨j.1, by rw [K.powIdentity_26]; exact j.2, rfl⟩) (K.g j) (K.mv j)
  have ht0Impl : 0 < E.g.β.toNNReal := Real.toNNReal_pos.2 filterInProof_54
  have hc0 : ((E.g.β.toNNReal : ℝ≥0) : ℝ) = E.g.β := Real.coe_toNNReal _ filterInProof_54.le
  have he0 : 0 ≤ E.sc.e := E.sc.valuePos.le
  have he1 : E.sc.e ≤ 1 / E.sc.T := E.sc.addLeLog
  have hw2Impl : 0 ≤ 2 * (K.G.n : ℝ) * E.g.β / E.sc.T + 20 * K.G.n * E.sc.e * E.g.β := by positivity
  set δ : ℝ := (E.Z ^ (k + 5))⁻¹ with hδ
  have hValueNonneg : 0 ≤ δ := by positivity
  have hd1Impl : dist (E.S.polynomialIdentity X) (E.S.polynomialIdentity KerIsOfFinAddOrderRangeKerData) ≤ δ := by
    have h := NEqToNNRealPosTheory.distLeAdd_65 E.S hClosedBallMembership hB0 ht0Impl (w := K.G.n * E.g.β / E.sc.T) (by rw [dist_comm]; exact hbig)
    rw [hc0] at h
    refine NEqToNNRealPosTheory.aLeB_7 dist_nonneg hValueNonneg (h.trans ?_)
    refine NEqToNNRealPosTheory.addLePow_182 k hZImpl hZT hn0Impl hnr he0 he1 logInProof_149 (valueNonneg _) hValuePos_32 (valueNonneg _) hNatDegreeLeN_3 (by positivity) ?_
    have : 0 ≤ 20 * (K.G.n : ℝ) * E.sc.e * E.g.β := by positivity
    have : (K.G.n : ℝ) * E.g.β / E.sc.T ≤ 2 * K.G.n * E.g.β / E.sc.T := by
      apply div_le_div_of_nonneg_right _ (by linarith); nlinarith
    linarith
  have hd2Impl : dist (E.S.polynomialIdentity (K.g j • X)) (E.S.polynomialIdentity X) ≤ δ := by
    have hm' : (K.g j • X).firstMoment = 0 := (E.w.W.subgroupEquivMatrixEq (K.g j) X).trans hClosedBallMembership
    have h := NEqToNNRealPosTheory.distLeAdd_65 E.S hm' hClosedBallMembership ht0Impl hsh
    rw [hc0, ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.ValuationSubringAlgebraicNumbersNe_2.PiSplitAtPowLeftInjTheory.matrixIdentityPowLeftInjEq] at h
    refine NEqToNNRealPosTheory.aLeB_7 dist_nonneg hValueNonneg (h.trans ?_)
    exact NEqToNNRealPosTheory.addLePow_182 k hZImpl hZT hn0Impl hnr he0 he1 logInProof_149 (valueNonneg _) hValuePos_32 (valueNonneg _) hValuePos_32 hw2Impl le_rfl
  have hΦ : dist (E.S.polynomialIdentity KerIsOfFinAddOrderRangeKerData) ((K.g j)⁻¹ • E.S.polynomialIdentity X) ≤ 2 * δ := by
    have e1 : dist (E.S.polynomialIdentity X) ((K.g j)⁻¹ • E.S.polynomialIdentity X) = dist (E.S.polynomialIdentity (K.g j • X)) (E.S.polynomialIdentity X) := by
      rw [← dist_smul (K.g j) (E.S.polynomialIdentity X) ((K.g j)⁻¹ • E.S.polynomialIdentity X), smul_inv_smul,
        ArtinLSeries.LamDenseIsDenseLamData.polynomialIdentityEqRes (S := E.S)]
    calc dist (E.S.polynomialIdentity KerIsOfFinAddOrderRangeKerData) ((K.g j)⁻¹ • E.S.polynomialIdentity X)
        ≤ dist (E.S.polynomialIdentity KerIsOfFinAddOrderRangeKerData) (E.S.polynomialIdentity X) + dist (E.S.polynomialIdentity X) ((K.g j)⁻¹ • E.S.polynomialIdentity X) := dist_triangle _ _ _
      _ ≤ δ + δ := by rw [e1, dist_comm]; exact add_le_add hd1Impl hd2Impl
      _ = 2 * δ := by ring
  have hip := addLeMatrix_6 (Φ := (K.g j)⁻¹ • E.S.polynomialIdentity X) (Φ' := E.S.polynomialIdentity KerIsOfFinAddOrderRangeKerData) (y := y0Impl) (y' := y0Impl) (δ₂ := 0)
    (G := conePairing (E.S.polynomialIdentity KerIsOfFinAddOrderRangeKerData) y0Impl) (ε := 0) hΦ (by simp) (by simp)
  have heq : conePairing ((K.g j)⁻¹ • E.S.polynomialIdentity X) y0Impl = conePairing (E.S.polynomialIdentity X) (K.g j • y0Impl) :=
    NEqToNNRealPosTheory.matrixIdentity_996 (K.g j) _ _ (NEqToNNRealPosTheory.polynomialIdentityIdentity_70 E _ _) (NEqToNNRealPosTheory.polynomialIdentityIdentity_70 E _ _)
  have hErrBound := NEqToNNRealPosTheory.addLePow_208 k (a := radius y0Impl) (b := radius (E.S.polynomialIdentity KerIsOfFinAddOrderRangeKerData)) hZImpl hδ (valueNonneg y0Impl) hPadicAlgClIdentity_2 (valueNonneg _)
    (by rw [ArtinLSeries.LamDenseIsDenseLamData.SqrtDivSelfStripTheory.tendstoGtRes]; exact hNatDegreeLeN_3)
  rw [heq] at hip
  linarith [hip, hErrBound]

end ArtinLSeries.NEqAdmTheory.AevalIffSymPosSingleDotProductData

end
