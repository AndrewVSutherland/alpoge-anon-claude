module

public import P.GaloisResidueFamilies.DepthFamilyDistances.ZModLePow
public import P.GaloisResidueFamilies.DepthFamilyDistances.PowBound
public import P.GaloisResidueFamilies.DepthFamilyDistances.PowBound2
public import P.GaloisResidueFamilies.DepthFamilyDistances.DistGt2
public import P.GaloisResidueFamilies.DepthFamilyDistances.DistGt
public import P.GaloisResidueFamilies.DepthFamilyDistances.DistGt3
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.ResDistSmul
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.DistGt2
public import P.GaloisResidueFamilies.DepthFamilyDistances.AddLtOne

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.IsGaloisDistTriangleTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData

theorem powLtOne_22 {T G e Λ d c : ℝ} (hT : 100 ≤ T) (hIndepGt : T ≤ G) (he : 0 < e) (he1 : e ≤ 1 / T)
    (hΛ : (G / e) ^ 20 ≤ Λ) (hc0 : 0 ≤ c) (hc : c ≤ T) (hd0Impl : 0 ≤ d) (hd : d ≤ T) :
    1 / 5 + d * (G + G + c * (G + 2) * (2 * (G + 2) / e)) / (e ^ 2 / (8 * (G + 2)) * Λ) < 1 := by
  have hT0Impl : 0 < T := by linarith
  have hG : 100 ≤ G := by linarith
  have hG0Impl : 0 < G := by linarith
  have hE1Bound : e ≤ 1 := le_trans he1 (by rw [div_le_one hT0Impl]; linarith)
  have hS : G + 2 ≤ 2 * G := by linarith
  have hDLeCard : d ≤ G := hd.trans hIndepGt
  have rangeConst : c ≤ G := hc.trans hIndepGt
  have hquotInProof_2 : d * (G + G + c * (G + 2) * (2 * (G + 2) / e)) ≤ 10 * G ^ 4 / e := by
    have hA : 0 ≤ 2 * (G + 2) / e := div_nonneg (by linarith) he.le
    have hB : 2 * (G + 2) / e ≤ 4 * G / e := div_le_div_of_nonneg_right (by linarith) he.le
    have hC : c * (G + 2) ≤ G * (2 * G) := mul_le_mul rangeConst hS (by linarith) hG0Impl.le
    have hD : c * (G + 2) * (2 * (G + 2) / e) ≤ G * (2 * G) * (4 * G / e) :=
      mul_le_mul hC hB hA (mul_nonneg hG0Impl.le (by linarith))
    have hE : 0 ≤ G + G + c * (G + 2) * (2 * (G + 2) / e) :=
      add_nonneg (by linarith) (mul_nonneg (mul_nonneg hc0 (by linarith)) hA)
    have h2 : 2 * G ^ 2 ≤ 2 * G ^ 4 / e := by
      rw [le_div_iff₀ he]
      have h1 : G ^ 2 * e ≤ G ^ 2 * 1 := mul_le_mul_of_nonneg_left hE1Bound (sq_nonneg G)
      have h3 : G ^ 2 ≤ G ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
      linarith
    calc d * (G + G + c * (G + 2) * (2 * (G + 2) / e)) ≤ G * (G + G + G * (2 * G) * (4 * G / e)) :=
          mul_le_mul hDLeCard (by linarith) hE hG0Impl.le
      _ = 2 * G ^ 2 + 8 * (G ^ 4 / e) := by ring
      _ ≤ 2 * G ^ 4 / e + 8 * (G ^ 4 / e) := by linarith
      _ = 10 * G ^ 4 / e := by ring
  have hpowImpl : e ^ 2 / (16 * G) * (G / e) ^ 20 = G ^ 19 / (16 * e ^ 18) := by
    have he0 : e ≠ 0 := he.ne'
    have hSuccIdentity_5 : G ≠ 0 := hG0Impl.ne'
    field_simp
  have hK1 : e ^ 2 / (16 * G) ≤ e ^ 2 / (8 * (G + 2)) :=
    div_le_div_of_nonneg_left (sq_nonneg e) (by linarith) (by linarith)
  have existsMemOfMeasureNeZeroOfAe : G ^ 19 / (16 * e ^ 18) ≤ e ^ 2 / (8 * (G + 2)) * Λ := by
    calc G ^ 19 / (16 * e ^ 18) = e ^ 2 / (16 * G) * (G / e) ^ 20 := hpowImpl.symm
      _ ≤ e ^ 2 / (8 * (G + 2)) * (G / e) ^ 20 := mul_le_mul_of_nonneg_right hK1 (by positivity)
      _ ≤ e ^ 2 / (8 * (G + 2)) * Λ := mul_le_mul_of_nonneg_left hΛ (div_nonneg (sq_nonneg e) (by linarith))
  have key : 2 * (10 * G ^ 4 / e) ≤ G ^ 19 / (16 * e ^ 18) := by
    have hq : 2 * (10 * G ^ 4 / e) = 20 * G ^ 4 / e := by ring
    rw [hq, div_le_div_iff₀ he (mul_pos (by norm_num) (pow_pos he 18))]
    have h1 : e ^ 17 ≤ 1 := pow_le_one₀ he.le hE1Bound
    have h2 : (320 : ℝ) ≤ G ^ 15 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hG 15)
    have h3 : 320 * e ^ 17 ≤ G ^ 15 := by nlinarith [pow_nonneg he.le 17]
    calc 20 * G ^ 4 * (16 * e ^ 18) = (320 * e ^ 17) * (G ^ 4 * e) := by ring
      _ ≤ G ^ 15 * (G ^ 4 * e) := mul_le_mul_of_nonneg_right h3 (mul_nonneg (pow_nonneg hG0Impl.le 4) he.le)
      _ = G ^ 19 * e := by ring
  have hNNRealIdentity : 0 < e ^ 2 / (8 * (G + 2)) * Λ :=
    lt_of_lt_of_le (div_pos (pow_pos hG0Impl 19) (mul_pos (by norm_num) (pow_pos he 18))) existsMemOfMeasureNeZeroOfAe
  have hValuationIdentity : d * (G + G + c * (G + 2) * (2 * (G + 2) / e)) / (e ^ 2 / (8 * (G + 2)) * Λ) ≤ 1 / 2 := by
    rw [div_le_iff₀ hNNRealIdentity]
    linarith
  linarith

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {c : ℕ} {B : ℝ}
  (R : QuantitativeNeZeroSubmoduleDepthData w sc c B)

theorem powLeMatrix_5 {m m' q q' : ℕ} [NeZero q] [NeZero q'] {a a' : MeasurableBddAboveCarrier L} (hc : 1 ≤ c) (ha : lamInProof w sc c B m a)
    (ha' : lamInProof w sc c B m' a') (hq : IntegralIdentityLogCondition w sc m q) (hq' : IntegralIdentityLogCondition w sc m' q') {X : MixedSampleSpace → expIdentity w.D q}
    {X' : MixedSampleSpace → expIdentity w.D q'} (hX : IsUniformLocal X) (hX' : IsUniformLocal X') :
    -(sc.e * sc.T ^ 2) ≤ conePairing (R.fractionRingAlgebraMap a q X) (R.fractionRingAlgebraMap a' q' X') := by
  have hT := sc.tEqLeSelfPowLe
  have hIndepGt := sc.maxBound
  have he := sc.valuePos
  have he1 := sc.addLeLog
  have hT0Impl : 0 < sc.T := by linarith
  have hLeTransIdentity_11 : sc.e ≤ 1 / 100 := le_trans he1 (by rw [div_le_div_iff₀ hT0Impl (by norm_num)]; linarith)
  obtain ⟨hcTImpl, hIn, -⟩ := ToListSingletonFoldrNilTheory.algebraMapMapRingHom ha
  have hd : (Fintype.card w.D : ℝ) ≤ sc.T := le_trans w.cardLeAlgebraMap hcTImpl
  have hxa := R.approx X ha hq hX
  have hApproxIdentity := R.approx X' ha' hq' hX'
  have hM := IsGaloisLeSqrtOfSqLeTheory.distGt_5 R hc ha ha' hq hq' hX hX'
  have hSmoothHypersurfacesEqIdx := powLtOne_22 hT hIndepGt he he1 sc.hPowBound (by linarith [w.cardPos.le, w.cardLeAlgebraMap]) hcTImpl
    (by positivity) hd
  have hS1 : sc.G + 2 * sc.e ≤ sc.G + 2 := by linarith
  have hK0 : 0 < sc.e ^ 2 / (8 * (sc.G + 2)) := div_pos (pow_pos he 2) (by linarith)
  have key := w.powLeMatrix_2 hxa hApproxIdentity he hS1 hS1 hK0 sc.ω hIn hM hSmoothHypersurfacesEqIdx
  have h8Impl : √(8 * (sc.G + 2) * (sc.e ^ 2 / (8 * (sc.G + 2)))) = sc.e := by
    have frameInProof_11 : 8 * (sc.G + 2) ≠ 0 := by linarith
    rw [show 8 * (sc.G + 2) * (sc.e ^ 2 / (8 * (sc.G + 2))) = sc.e ^ 2 by
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ frameInProof_11]]
    exact Real.sqrt_sq he.le
  rw [h8Impl] at key
  have hx0 : 0 ≤ radius (R.fractionRingAlgebraMap a q X) := valueNonneg _
  have hValueNonneg_37 : 0 ≤ radius (R.fractionRingAlgebraMap a' q' X') := valueNonneg _
  have hxTImpl : radius (R.fractionRingAlgebraMap a q X) ≤ sc.T := LamMatrixCondition.powBoundInProof_168 R hc ha hq hX
  have hHaIdentity_2 : radius (R.fractionRingAlgebraMap a' q' X') ≤ sc.T := LamMatrixCondition.powBoundInProof_168 R hc ha' hq' hX'
  have hu0 : 0 ≤ sc.e / sc.T ^ 2 := div_nonneg he.le (sq_nonneg _)
  have hu : sc.e / sc.T ^ 2 ≤ sc.e := div_le_self he.le (by nlinarith)
  set r := √((radius (R.fractionRingAlgebraMap a q X) + sc.e) ^ 2 + (radius (R.fractionRingAlgebraMap a' q' X') + sc.e) ^ 2) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2Impl : r ^ 2 = (radius (R.fractionRingAlgebraMap a q X) + sc.e) ^ 2 + (radius (R.fractionRingAlgebraMap a' q' X') + sc.e) ^ 2 :=
    Real.sq_sqrt (by positivity)
  have realInProof_70 : r ≤ 2 * sc.T := by
    rw [hr, show 2 * sc.T = √((2 * sc.T) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    apply Real.sqrt_le_sqrt
    have h1 : (radius (R.fractionRingAlgebraMap a q X) + sc.e) ^ 2 ≤ (sc.T + 1) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h2 : (radius (R.fractionRingAlgebraMap a' q' X') + sc.e) ^ 2 ≤ (sc.T + 1) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    nlinarith
  have hD : (2 * sc.e + r + 2 * (sc.e / sc.T ^ 2 + sc.e / sc.T ^ 2 + 4 * sc.e) + sc.e) ^ 2 ≤
      (r + 15 * sc.e) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hexpImpl : (r + 15 * sc.e) ^ 2 = r ^ 2 + 30 * (r * sc.e) + 225 * (sc.e * sc.e) := by ring
  have hDimEqSizeDim : r ^ 2 = radius (R.fractionRingAlgebraMap a q X) ^ 2 + 2 * (radius (R.fractionRingAlgebraMap a q X) * sc.e) + radius (R.fractionRingAlgebraMap a' q' X') ^ 2 +
      2 * (radius (R.fractionRingAlgebraMap a' q' X') * sc.e) + 2 * (sc.e * sc.e) := by rw [hr2Impl]; ring
  have h1 : radius (R.fractionRingAlgebraMap a q X) * sc.e ≤ sc.T * sc.e := mul_le_mul_of_nonneg_right hxTImpl he.le
  have h1Impl : radius (R.fractionRingAlgebraMap a' q' X') * sc.e ≤ sc.T * sc.e := mul_le_mul_of_nonneg_right hHaIdentity_2 he.le
  have h2 : r * sc.e ≤ 2 * sc.T * sc.e := mul_le_mul_of_nonneg_right realInProof_70 he.le
  have h3 : sc.e * sc.e ≤ 1 / 100 * sc.e := mul_le_mul_of_nonneg_right hLeTransIdentity_11 he.le
  have h4 : 100 * (sc.T * sc.e) ≤ sc.e * sc.T ^ 2 := by
    have := mul_le_mul_of_nonneg_left (show 100 * sc.T ≤ sc.T ^ 2 by nlinarith) he.le
    linarith
  have h5 : sc.e ≤ sc.T * sc.e := by
    have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ sc.T by linarith) he.le
    linarith
  linarith only [key, hD, hexpImpl, hDimEqSizeDim, h1, h1Impl, h2, h3, h4, h5, he]

theorem mulLeMatrix {m q : ℕ} [NeZero q] {a : MeasurableBddAboveCarrier L} (hc : 1 ≤ c) (ha : lamInProof w sc c B m a) (hq : IntegralIdentityLogCondition w sc m q)
    {X : MixedSampleSpace → expIdentity w.D q} (hX : IsUniformLocal X) {Δ : Type} [Fintype Δ] {Z : MixedSampleSpace → Δ} (hZImpl : Loc Z)
    (hH : H Z ≤ sc.T ^ 2) :
    -(sc.e * sc.T ^ 2) ≤ conePairing (R.fractionRingAlgebraMap a q X) (entropyFiltration w.W Z) := by
  have hT := sc.tEqLeSelfPowLe
  have hIndepGt := sc.maxBound
  have he := sc.valuePos
  have he1 := sc.addLeLog
  have hT0Impl : 0 < sc.T := by linarith
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hLeTransIdentity_11 : sc.e ≤ 1 / 100 := le_trans he1 (by rw [div_le_div_iff₀ hT0Impl (by norm_num)]; linarith)
  have hE1Bound : sc.e ≤ 1 := by linarith
  obtain ⟨hcTImpl, hIn, -⟩ := ToListSingletonFoldrNilTheory.algebraMapMapRingHom ha
  have hd : (Fintype.card w.D : ℝ) ≤ sc.T := le_trans w.cardLeAlgebraMap hcTImpl
  have hxa := R.approx X ha hq hX
  have hFa := ZeroFreeHalfPlane.Field.QuantitativeImpl.algebraMapInProof_9 w hZImpl coefficientNormInProof he hE1Bound hH
  have hM := LeSqrtOfSqLeResTheory.distGt_2 R hc ha hq hX hZImpl
  have hMapInjectiveDistinct : 0 ≤ 10 * sc.T ^ 2 / sc.e := by positivity
  have hSmoothHypersurfacesEqIdx := ZeroFreeHalfPlane.Field.QuantitativeImpl.HcsSetIntegralNonnegTheory.addLtOne (S := sc.G + 10 * sc.T ^ 2 / sc.e + 2)
    (K := sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2))) hT hIndepGt he he1 sc.hPowBound hMapInjectiveDistinct le_rfl
    hT0Impl.le le_rfl (by linarith [w.cardPos.le, w.cardLeAlgebraMap]) hcTImpl (by positivity) hd rfl rfl
  have hS1 : sc.G + 2 * sc.e ≤ sc.G + 10 * sc.T ^ 2 / sc.e + 2 := by linarith
  have hS2 : 10 * sc.T ^ 2 / sc.e + 2 * sc.e ≤ sc.G + 10 * sc.T ^ 2 / sc.e + 2 := by linarith
  have hK0 : 0 < sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2)) := div_pos (pow_pos he 2) (by linarith)
  have key := w.powLeMatrix_2 hxa hFa he hS1 hS2 hK0 sc.ω hIn hM hSmoothHypersurfacesEqIdx
  have h8Impl : √(8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2) * (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2)))) =
      sc.e := by
    have frameInProof_11 : 8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2) ≠ 0 := by linarith
    rw [show 8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2) * (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2))) =
      sc.e ^ 2 by rw [← mul_div_assoc, mul_div_cancel_left₀ _ frameInProof_11]]
    exact Real.sqrt_sq he.le
  have hMap_2 : radius (entropyFiltration w.W Z) ^ 2 = H Z := radius_sq_entropyFiltration_eq_entropy hZImpl
  rw [h8Impl, hMap_2] at key
  have hH0 : 0 ≤ H Z := by rw [← hMap_2]; positivity
  have hx0 : 0 ≤ radius (R.fractionRingAlgebraMap a q X) := valueNonneg _
  have hxTImpl : radius (R.fractionRingAlgebraMap a q X) ≤ sc.T := LamMatrixCondition.powBoundInProof_168 R hc ha hq hX
  have hu0 : 0 ≤ sc.e / sc.T ^ 2 := div_nonneg he.le (sq_nonneg _)
  have hu : sc.e / sc.T ^ 2 ≤ sc.e := div_le_self he.le (by nlinarith)
  set r := √((radius (R.fractionRingAlgebraMap a q X) + sc.e) ^ 2 + H Z) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2Impl : r ^ 2 = (radius (R.fractionRingAlgebraMap a q X) + sc.e) ^ 2 + H Z := Real.sq_sqrt (by positivity)
  have realInProof_70 : r ≤ 2 * sc.T := by
    rw [hr, show 2 * sc.T = √((2 * sc.T) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    apply Real.sqrt_le_sqrt
    have h1 : (radius (R.fractionRingAlgebraMap a q X) + sc.e) ^ 2 ≤ (sc.T + 1) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    nlinarith
  have hD : (sc.e + r + 2 * (sc.e / sc.T ^ 2 + sc.e + 4 * sc.e) + sc.e) ^ 2 ≤ (r + 14 * sc.e) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hexpImpl : (r + 14 * sc.e) ^ 2 = r ^ 2 + 28 * (r * sc.e) + 196 * (sc.e * sc.e) := by ring
  have hDimEqSizeDim : r ^ 2 = radius (R.fractionRingAlgebraMap a q X) ^ 2 + 2 * (radius (R.fractionRingAlgebraMap a q X) * sc.e) + sc.e * sc.e + H Z := by
    rw [hr2Impl]; ring
  have h1 : radius (R.fractionRingAlgebraMap a q X) * sc.e ≤ sc.T * sc.e := mul_le_mul_of_nonneg_right hxTImpl he.le
  have h2 : r * sc.e ≤ 2 * sc.T * sc.e := mul_le_mul_of_nonneg_right realInProof_70 he.le
  have h3 : sc.e * sc.e ≤ 1 / 100 * sc.e := mul_le_mul_of_nonneg_right hLeTransIdentity_11 he.le
  have h4 : 100 * (sc.T * sc.e) ≤ sc.e * sc.T ^ 2 := by
    have := mul_le_mul_of_nonneg_left (show 100 * sc.T ≤ sc.T ^ 2 by nlinarith) he.le
    linarith
  have h5 : sc.e ≤ sc.T * sc.e := by
    have := mul_le_mul_of_nonneg_right coefficientNormInProof he.le
    linarith
  linarith only [key, hD, hexpImpl, hDimEqSizeDim, h1, h2, h3, h4, h5, he]

theorem powLeMatrix_3 {m q : ℕ} [NeZero q] {a : MeasurableBddAboveCarrier L} (hc : 1 ≤ c) (ha : lamInProof w sc c B m a) (hq : IntegralIdentityLogCondition w sc m q)
    {X : MixedSampleSpace → expIdentity w.D q} (hX : IsUniformLocal X) (evalFinrankIdentity : FamElimInrDepNilData) (hB : radius (evalFinrankIdentity.top w.W) ^ 2 ≤ sc.T ^ 2) :
    -rangeIoi_6 m a - sc.e * sc.T ^ 2 ≤ conePairing (R.fractionRingAlgebraMap a q X) (evalFinrankIdentity.existsCharZeroIsAlgClosed w.W) := by
  have hT := sc.tEqLeSelfPowLe
  have hIndepGt := sc.maxBound
  have he := sc.valuePos
  have he1 := sc.addLeLog
  have hT0Impl : 0 < sc.T := by linarith
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hLeTransIdentity_11 : sc.e ≤ 1 / 100 := le_trans he1 (by rw [div_le_div_iff₀ hT0Impl (by norm_num)]; linarith)
  have hE1Bound : sc.e ≤ 1 := by linarith
  obtain ⟨hcTImpl, hIn, -⟩ := ToListSingletonFoldrNilTheory.algebraMapMapRingHom ha
  have hd : (Fintype.card w.D : ℝ) ≤ sc.T := le_trans w.cardLeAlgebraMap hcTImpl
  have hnn : radius (evalFinrankIdentity.existsCharZeroIsAlgClosed w.W) = radius (evalFinrankIdentity.top w.W) := (matrixIdentity_21 (FamElimInrDepNilData.topInProof (W := w.W) evalFinrankIdentity)).1
  have inlInr : 0 ≤ radius (evalFinrankIdentity.existsCharZeroIsAlgClosed w.W) := valueNonneg _
  have hN : radius (evalFinrankIdentity.existsCharZeroIsAlgClosed w.W) ≤ sc.T := by
    rw [hnn]
    have h0 := valueNonneg (evalFinrankIdentity.top w.W)
    nlinarith
  have hxa := R.approx X ha hq hX
  have hFa := ZeroFreeHalfPlane.Field.QuantitativeImpl.algebraMapInProof_14 w evalFinrankIdentity coefficientNormInProof he hE1Bound hN
  have hM := DepthLeSqrtOfSqLeTheory.distGt_3 R hc ha hq hX evalFinrankIdentity
  have hMapInjectiveDistinct : 0 ≤ 10 * sc.T ^ 2 / sc.e := by positivity
  have hSmoothHypersurfacesEqIdx := ZeroFreeHalfPlane.Field.QuantitativeImpl.HcsSetIntegralNonnegTheory.addLtOne (S := sc.G + 10 * sc.T ^ 2 / sc.e + 2)
    (K := sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2))) hT hIndepGt he he1 sc.hPowBound hMapInjectiveDistinct le_rfl
    hT0Impl.le le_rfl (by linarith [w.cardPos.le, w.cardLeAlgebraMap]) hcTImpl (by positivity) hd rfl rfl
  have hS1 : sc.G + 2 * sc.e ≤ sc.G + 10 * sc.T ^ 2 / sc.e + 2 := by linarith
  have hS2 : 10 * sc.T ^ 2 / sc.e + 2 * sc.e ≤ sc.G + 10 * sc.T ^ 2 / sc.e + 2 := by linarith
  have hK0 : 0 < sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2)) := div_pos (pow_pos he 2) (by linarith)
  have key := w.powLeMatrix_2 hxa hFa he hS1 hS2 hK0 sc.ω hIn hM hSmoothHypersurfacesEqIdx
  have h8Impl : √(8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2) * (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2)))) =
      sc.e := by
    have frameInProof_11 : 8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2) ≠ 0 := by linarith
    rw [show 8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2) * (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2))) =
      sc.e ^ 2 by rw [← mul_div_assoc, mul_div_cancel_left₀ _ frameInProof_11]]
    exact Real.sqrt_sq he.le
  rw [h8Impl] at key
  have hM0Impl : 0 ≤ rangeIoi_6 m a := by
    unfold rangeIoi_6 rangeIoi_2
    refine Finset.sum_nonneg fun τ _ => Finset.sum_nonneg fun k _ =>
      MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun μ hμ => ?_
    exact div_nonneg (NNReal.coe_nonneg _) (le_of_lt hμ)
  have hSneImpl : sc.ω.S.Nonempty := by
    obtain ⟨P, hP, -⟩ := TotalDegreeRegularCondition.EvalGtNcardCondition.exists sc.ω hM (by norm_num)
    exact ⟨P, hP⟩
  have hMle : rangeIoi_6 m a ≤ sc.T ^ 2 / 4 := SubalgebraCondition_4.powBoundInProof_528 ha hSneImpl
  have hx0 : 0 ≤ radius (R.fractionRingAlgebraMap a q X) := valueNonneg _
  have hxTImpl : radius (R.fractionRingAlgebraMap a q X) ≤ sc.T := LamMatrixCondition.powBoundInProof_168 R hc ha hq hX
  have hu0 : 0 ≤ sc.e / sc.T ^ 2 := div_nonneg he.le (sq_nonneg _)
  have hu : sc.e / sc.T ^ 2 ≤ sc.e := div_le_self he.le (by nlinarith)
  set s := √((radius (R.fractionRingAlgebraMap a q X) + sc.e) ^ 2 + radius (evalFinrankIdentity.existsCharZeroIsAlgClosed w.W) ^ 2 + 2 * rangeIoi_6 m a) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2Impl : s ^ 2 = (radius (R.fractionRingAlgebraMap a q X) + sc.e) ^ 2 + radius (evalFinrankIdentity.existsCharZeroIsAlgClosed w.W) ^ 2 + 2 * rangeIoi_6 m a :=
    Real.sq_sqrt (by positivity)
  have hsTImpl : s ≤ 2 * sc.T := by
    rw [hs, show 2 * sc.T = √((2 * sc.T) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    apply Real.sqrt_le_sqrt
    have h1 : (radius (R.fractionRingAlgebraMap a q X) + sc.e) ^ 2 ≤ (sc.T + 1) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h2 : radius (evalFinrankIdentity.existsCharZeroIsAlgClosed w.W) ^ 2 ≤ sc.T ^ 2 := pow_le_pow_left₀ inlInr hN 2
    nlinarith
  have hD : (sc.e + s + 2 * (sc.e / sc.T ^ 2 + sc.e + 4 * sc.e) + sc.e) ^ 2 ≤ (s + 14 * sc.e) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hexpImpl : (s + 14 * sc.e) ^ 2 = s ^ 2 + 28 * (s * sc.e) + 196 * (sc.e * sc.e) := by ring
  have hs2' : s ^ 2 = radius (R.fractionRingAlgebraMap a q X) ^ 2 + 2 * (radius (R.fractionRingAlgebraMap a q X) * sc.e) + sc.e * sc.e +
      radius (evalFinrankIdentity.existsCharZeroIsAlgClosed w.W) ^ 2 + 2 * rangeIoi_6 m a := by rw [hs2Impl]; ring
  have h1 : radius (R.fractionRingAlgebraMap a q X) * sc.e ≤ sc.T * sc.e := mul_le_mul_of_nonneg_right hxTImpl he.le
  have h2 : s * sc.e ≤ 2 * sc.T * sc.e := mul_le_mul_of_nonneg_right hsTImpl he.le
  have h3 : sc.e * sc.e ≤ 1 / 100 * sc.e := mul_le_mul_of_nonneg_right hLeTransIdentity_11 he.le
  have h4 : 100 * (sc.T * sc.e) ≤ sc.e * sc.T ^ 2 := by
    have := mul_le_mul_of_nonneg_left (show 100 * sc.T ≤ sc.T ^ 2 by nlinarith) he.le
    linarith
  have h5 : sc.e ≤ sc.T * sc.e := by
    have := mul_le_mul_of_nonneg_right coefficientNormInProof he.le
    linarith
  linarith only [key, hD, hexpImpl, hs2', h1, h2, h3, h4, h5, he]

end ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.IsGaloisDistTriangleTheory
