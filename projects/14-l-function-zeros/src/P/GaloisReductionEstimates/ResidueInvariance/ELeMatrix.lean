module
public import P.GaloisReductionEstimates.FrobeniusFiberBounds.ELeMatrix

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ArtinLSeries.ResidueInvariance
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms ZeroFreeHalfPlane.Field.OrderLinearOrderCondition

variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

set_option maxHeartbeats 800000 in
theorem eLeMatrix_3 (V : Finset (OnePoint K)) (hV : (OnePoint.infty : OnePoint K) ∉ V) (hq : 1 ≤ V.card)
    (IntermediateFieldFiniteDimensional_2 HI δ a₀ : ℝ≥0) (coeEvalRingHom : 0 < IntermediateFieldFiniteDimensional_2) (hHIPos : 0 < HI) (realInProof_125 : (HI : ℝ) ≤ V.card * IntermediateFieldFiniteDimensional_2 / 2) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (ha₀ : 0 < a₀) (hLe_143 : a₀ ≤ IntermediateFieldFiniteDimensional_2)
    {o o₁ : ℝ} (ho : 0 ≤ o) (ho₁ : 0 ≤ o₁) {T T' modularFormAdjoin : M.F} (hT : L2Filtration.IsOpposite T T') (Fs Φ u : OnePoint K → M.F)
    (hFs : ∀ v ∈ V, modularFormAdjoin ⊞₂ Fs v = T) (gMemIdeal divisorsImageInr mX' mY' N U e : ℝ)
    (hΦ : ∀ v ∈ V, radius (Φ v) ^ 2 = N) (hu : ∀ v ∈ V, radius (u v) ^ 2 = U) (he : ∀ v ∈ V, e ≤ conePairing (Φ v) (u v))
    {ξ η : MonotoneCharZeroCondition p M} (hξ : ξ.MatrixSubmonoidEndCondition) (hη : η.MatrixSubmonoidEndCondition) (hPowEqOne_5 : radius ξ ^ 2 ≤ N + o₁) (isNilpotentCoeff_2 : radius η ^ 2 ≤ U + o₁)
    (hMulLeSubmonoidEnd_3 : HI * divisorsImageInr - o ≤ submonoidEnd.isIntegralToSubring OnePoint.infty (HI • modularFormAdjoin) ξ - ξ.ringHomEqSupport)
    (hMYLeSubmonoidEnd : HI * mY' - o ≤ submonoidEnd.isIntegralToSubring OnePoint.infty (HI • modularFormAdjoin) η - η.ringHomEqSupport)
    (hMulLeSubmonoidEnd_2 : ∀ v ∈ V, IntermediateFieldFiniteDimensional_2 * gMemIdeal - o ≤ submonoidEnd.isIntegralToSubring v (IntermediateFieldFiniteDimensional_2 • Fs v) ξ)
    (hMXLeSubmonoidEnd : ∀ v ∈ V, IntermediateFieldFiniteDimensional_2 * mX' - o ≤ submonoidEnd.isIntegralToSubring v (IntermediateFieldFiniteDimensional_2 • Fs v) η)
    (hMulGeZero : ∀ v ∈ V, (δ * a₀ : ℝ≥0) * N - o ≤ submonoidEnd.isIntegralToSubring v ((δ * a₀) • Φ v) ξ)
    (hMulLeSubmonoidEnd : ∀ v ∈ V, a₀ * U - o ≤ submonoidEnd.isIntegralToSubring v (a₀ • u v) η)
    (mXInProof : -HI * (gMemIdeal + divisorsImageInr) - o ≤ HI * conePairing ξ (submonoidEnd.coeffEqSupport _ T'))
    (mXMY : -HI * (mX' + mY') - o ≤ HI * conePairing η (submonoidEnd.coeffEqSupport _ T')) :
    e ≤ conePairing ξ η + δ * (N + U) / 2 + 12 * o / (δ ^ 2 * a₀) + 2 * o₁ / δ := by
  classical
  have hL : (0 : ℝ) < IntermediateFieldFiniteDimensional_2 := by exact_mod_cast coeEvalRingHom
  have hH : (0 : ℝ) < HI := by exact_mod_cast hHIPos
  have hd : (0 : ℝ) < δ := by exact_mod_cast hδ
  have hd1Impl : (δ : ℝ) ≤ 1 := by exact_mod_cast hδ1
  have hA0Impl : (0 : ℝ) < a₀ := by exact_mod_cast ha₀
  obtain ⟨χ, linearMapCharpoly⟩ : ∃ χ : MonotoneCharZeroCondition p M, χ = ξ ⊞₂ δ • η := ⟨_, rfl⟩
  have hχ : χ.MatrixSubmonoidEndCondition := linearMapCharpoly ▸ hξ.box (hη.smul δ)
  obtain ⟨g, hg⟩ : ∃ g : OnePoint K → M.F → ℝ,
      ∀ v z, g v z = submonoidEnd.isIntegralToSubring v z ξ + δ * submonoidEnd.isIntegralToSubring v z η - submonoidEnd.isIntegralToSubring v z χ := ⟨_, fun _ _ => rfl⟩
  obtain ⟨zzImpl, hzzImpl⟩ : ∃ zzImpl : OnePoint K → M.F, ∀ v,
      g v (IntermediateFieldFiniteDimensional_2 • Fs v) ≤ g v (zzImpl v) ∧ g v ((δ * a₀) • Φ v) ≤ g v (zzImpl v) :=
    ⟨fun v => if g v (IntermediateFieldFiniteDimensional_2 • Fs v) ≤ g v ((δ * a₀) • Φ v) then (δ * a₀) • Φ v else IntermediateFieldFiniteDimensional_2 • Fs v, fun v => by
      dsimp only
      split_ifs with h
      exacts [⟨h, le_rfl⟩, ⟨le_rfl, (not_le.mp h).le⟩]⟩
  have hNeInProof : V.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨w, hw, hminImpl⟩ := V.exists_min_image (fun v => g v (zzImpl v)) hNeInProof
  have hqc : (V.card : ℝ) * g w (zzImpl w) ≤ ∑ v ∈ V, g v (zzImpl v) := by
    have := Finset.card_nsmul_le_sum V (fun v => g v (zzImpl v)) (g w (zzImpl w)) hminImpl
    rwa [nsmul_eq_mul] at this
  have hsum : ∑ v ∈ V, g v (zzImpl v) = ∑ v ∈ V, submonoidEnd.isIntegralToSubring v (zzImpl v) ξ + δ * ∑ v ∈ V, submonoidEnd.isIntegralToSubring v (zzImpl v) η -
      ∑ v ∈ V, submonoidEnd.isIntegralToSubring v (zzImpl v) χ := by
    simp only [hg, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
  have hb := submonoidEnd.addBound_18 (insert OnePoint.infty V) (Function.update zzImpl OnePoint.infty (HI • modularFormAdjoin)) hξ (hη.smul δ)
  rw [← linearMapCharpoly, submonoidEnd.mulIdentity_38] at hb
  simp only [submonoidEndIdentity_15 hV] at hb
  unfold submonoidEnd.TotalDegreeTopCondition at hb
  have h1 := submonoidEndLeMatrix_2 p OnePoint.infty w (HI • modularFormAdjoin) hχ
  rw [matrixIdentity_2] at h1
  have hMulLeMulOfNonnegLeftIdentity_32 := mul_le_mul_of_nonneg_left hMYLeSubmonoidEnd hd.le
  have hG : ∑ v ∈ V, g v (zzImpl v) ≤ HI * conePairing (χ.ringHomBound w) modularFormAdjoin - HI * divisorsImageInr - δ * (HI * mY') + o + δ * o := by
    rw [hsum]
    linarith
  have hA := RadialMetricAction.matrixBound (χ.ringHomBound w) modularFormAdjoin (Fs w)
  rw [hFs w hw] at hA
  have hC := hT.matrixNonpos (χ.ringHomBound w)
  have hD := submonoidEnd.matrixBound_5 χ (submonoidEnd.coeffEqSupport _ T') w
  rw [submonoidEnd.zIdentity_3] at hD
  have hE := RadialMetricAction.matrixBound (submonoidEnd.coeffEqSupport _ T') ξ (δ • η)
  rw [← linearMapCharpoly, matrixIdentity_2, matrixIdentity (submonoidEnd.coeffEqSupport _ T') ξ, matrixIdentity (submonoidEnd.coeffEqSupport _ T') η, matrixIdentity (submonoidEnd.coeffEqSupport _ T') χ] at hE
  have hB := submonoidEnd.matrixBound_3 χ w (IntermediateFieldFiniteDimensional_2 • Fs w)
  rw [matrixIdentity_4, matrixIdentity (Fs w)] at hB
  have hEvalEqZero := (hzzImpl w).1
  rw [hg] at hEvalEqZero
  have j2Impl := mul_le_mul_of_nonneg_left (hMXLeSubmonoidEnd w hw) hd.le
  have hLogBound_49 : IntermediateFieldFiniteDimensional_2 * gMemIdeal - o + δ * (IntermediateFieldFiniteDimensional_2 * mX' - o) - g w (zzImpl w) ≤ IntermediateFieldFiniteDimensional_2 * conePairing (χ.ringHomBound w) (Fs w) := by
    linarith [hMulLeSubmonoidEnd_2 w hw]
  have hMem_22 : conePairing (χ.ringHomBound w) modularFormAdjoin ≤ -conePairing ξ (submonoidEnd.coeffEqSupport _ T') - δ * conePairing η (submonoidEnd.coeffEqSupport _ T') - conePairing (χ.ringHomBound w) (Fs w) := by
    linarith
  have q1Impl := mul_le_mul_of_nonneg_left hG hL.le
  have q2Impl := mul_le_mul_of_nonneg_left hMem_22 (mul_pos hL hH).le
  have q3Impl := mul_le_mul_of_nonneg_left mXInProof hL.le
  have q4Impl := mul_le_mul_of_nonneg_left mXMY (mul_pos hL hd).le
  have q5 := mul_le_mul_of_nonneg_left hLogBound_49 hH.le
  have hkeyImpl : (IntermediateFieldFiniteDimensional_2 : ℝ) * ∑ v ∈ V, g v (zzImpl v) ≤
      2 * (1 + δ) * o * IntermediateFieldFiniteDimensional_2 + HI * ((1 + δ) * o + g w (zzImpl w)) := by
    linarith
  have algebraMapInProof_149 : g w (zzImpl w) ≤ 10 * o :=
    cLeMul_2 hL (by exact_mod_cast hq) realInProof_125 hd.le hd1Impl ho hqc hkeyImpl
  have hgt := (hzzImpl w).2
  rw [hg] at hgt
  have ha := hMulGeZero w hw
  push_cast at ha
  have hlip := submonoidEnd.subLeDist η w (a₀ • u w) ((δ * a₀) • Φ w)
  have hd2Impl : dist (a₀ • u w) ((δ * a₀) • Φ w) ^ 2 ≤ (a₀ : ℝ) ^ 2 * U + ((δ : ℝ) * a₀) ^ 2 * N -
      2 * a₀ * (δ * a₀) * e := by
    rw [integrableOnEqIoi, valuationIdentity_3, valuationIdentity_3, matrixIdentity_9, mul_pow, mul_pow, hu w hw, hΦ w hw, matrixIdentity (u w)]
    push_cast
    have := he w hw
    have h0 : (0 : ℝ) ≤ a₀ * (δ * a₀) := by positivity
    linarith [mul_le_mul_of_nonneg_left (he w hw) h0]
  have hSqNonnegIdentity_2 := sq_nonneg (dist (a₀ • u w) ((δ * a₀) • Φ w) - a₀ * radius η)
  have r1 := mul_le_mul_of_nonneg_left hlip hA0Impl.le
  have r2 := mul_le_mul_of_nonneg_left (hMulLeSubmonoidEnd w hw) hA0Impl.le
  have addBound := mul_le_mul_of_nonneg_left isNilpotentCoeff_2 (sq_nonneg (a₀ : ℝ))
  have hCardEqBy_46 : a₀ * (δ * a₀) * e - (δ * a₀) ^ 2 * N / 2 - a₀ * o - a₀ ^ 2 * o₁ / 2 ≤
      (a₀ : ℝ) * submonoidEnd.isIntegralToSubring w ((δ * a₀) • Φ w) η := by
    linarith
  have hcf := submonoidEnd.matrixBound_3 χ w ((δ * a₀) • Φ w)
  rw [matrixIdentity_4] at hcf
  have hcs := (le_abs_self _).trans (matrixLeMul (Φ w) (χ.ringHomBound w))
  rw [submonoidEnd.matrixIdentityMatrixEq] at hcs
  have hQ : radius χ ^ 2 = radius ξ ^ 2 + (δ : ℝ) ^ 2 * radius η ^ 2 + 2 * δ * conePairing ξ η := by
    rw [linearMapCharpoly, RadialMetricAction.powEqMatrix, valuationIdentity_3, matrixIdentity_2]
    ring
  have ht0Impl : (0 : ℝ) ≤ δ * a₀ := by positivity
  have hmul := mul_le_mul_of_nonneg_left hcs ht0Impl
  have ham := mul_le_mul_of_nonneg_left (two_mul_le_add_sq (radius (Φ w)) (radius χ)) ht0Impl
  have hSubmonoidEndBound : submonoidEnd.isIntegralToSubring w ((δ * a₀) • Φ w) χ ≤
      δ * a₀ * (N + (radius ξ ^ 2 + δ ^ 2 * radius η ^ 2 + 2 * δ * conePairing ξ η)) / 2 := by
    push_cast at hcf
    rw [hQ, hΦ w hw] at ham
    linarith
  exact eLePow_2 hA0Impl hd hd1Impl ho ho₁ ha hCardEqBy_46 hSubmonoidEndBound (by linarith) hPowEqOne_5 isNilpotentCoeff_2

end ArtinLSeries.ResidueInvariance
