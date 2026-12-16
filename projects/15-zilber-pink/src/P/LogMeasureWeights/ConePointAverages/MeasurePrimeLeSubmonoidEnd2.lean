module
public import P.PrimeDigitModels.WeightApproximation.SubmonoidEnd

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.HLIndicatorOfNotMemTheory
open ZeroFreeHalfPlane.Cone ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms ZeroFreeHalfPlane.Cone.AntitoneNatOfSuccLeHantiTheory

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)}


theorem measurePrimeLeSubmonoidEnd_3 (hW : IooCondition) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ windowRange p) {lo hi : ℝ}
    (hlo : 0 < lo) (hUSubsetIcc : U ⊆ Set.Icc lo hi) {m : ℕ} (hm : m < n) (hk : 3 ≤ N.card) (hE : IsUniformLocal (pairVariables E₁ E₂))
    {v : OnePoint (ZMod p)} (hvImpl : v ∉ N) {L L' : MixedSampleSpace → ZMod (p ^ n)} (hF : MatrixCondition_2 E₁ E₂ v L L') {t : ℝ≥0}
    (ht : (t : ℝ) ≤ hi) :
    t * weightMass p (gam U) * (m + 1 - 3 * (N.card : ℝ)⁻¹ - (2 * m + 1) * (1 - lo / hi)) ≤
      submonoidEnd.isIntegralToSubring (onePointEmbedding (K := PrimeFieldClosure p) p v) (t • spanRange S n (coneInProof_2 n (U.indicator 1)) L) (cardGam S n N U m E₁ E₂) := by
  classical
  rcases eq_or_ne t 0 with rfl | ht0Impl
  · simp [submonoidEnd.valueEqZero_29]
  have htposImpl : (0 : ℝ) < t := by exact_mod_cast pos_iff_ne_zero.mpr ht0Impl
  have hhi : 0 < hi := htposImpl.trans_le ht
  set ξ := cardGam S n N U m E₁ E₂ with intermediateFieldMemAdjoinSimple_2
  set ε : ℝ := (N.card : ℝ)⁻¹ with univErase_21
  set ℓ := weightMass p (gam U) with contDiffAtInProof_19
  set κ := weightInner p (gam U) (gam U) with hLogIdentity_6
  have inlInr : (0 : ℝ) < N.card := by exact_mod_cast (show 0 < N.card by omega)
  have hε0 : 0 < ε := inv_pos.mpr inlInr
  have hSubMemPow : (N.card : ℝ≥0)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ N.card by omega))
  have hgm : Measurable (gam U) := (measurable_real_toNNReal).indicator hU
  have hgleImpl : ∀ μ, (gam U μ : ℝ) ≤ hi := fun μ => by
    by_cases hμ : μ ∈ U
    · simp only [gam, Set.indicator_of_mem hμ, Real.coe_toNNReal']
      exact max_le (hUSubsetIcc hμ).2 hhi.le
    · simp [gam, Set.indicator_of_notMem hμ, hhi.le]
  have hgb : ∃ B : ℝ≥0, ∀ μ, gam U μ ≤ B := ⟨hi.toNNReal, fun μ => by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hhi.le]; exact hgleImpl μ⟩
  have hgPImpl : IsBoundedWeight p (gam U) := by
    have h := (filterInProof_7 (p := p) hgm hgb).1
    rwa [gamIdentity_9 hUI] at h
  have hAddIdentity_66 : ∀ μ, lo * (gam U μ : ℝ) ≤ (gam U μ : ℝ) * gam U μ := fun μ => by
    by_cases hμ : μ ∈ U
    · have h1 : (gam U μ : ℝ) = μ := by
        simp only [gam, Set.indicator_of_mem hμ, Real.coe_toNNReal']
        exact max_eq_left (hlo.le.trans (hUSubsetIcc hμ).1)
      rw [h1]
      exact mul_le_mul_of_nonneg_right (hUSubsetIcc hμ).1 (hlo.le.trans (hUSubsetIcc hμ).1)
    · simp [gam, Set.indicator_of_notMem hμ]
  have hMulEqBy_5 : κ ≤ hi * ℓ := by
    rw [hLogIdentity_6, contDiffAtInProof_19]
    unfold weightInner weightMass
    rw [← integral_const_mul]
    exact integral_mono (integrableGtMeasure hgPImpl hgPImpl) ((integrableGtMeasure_3 hgPImpl).const_mul hi) fun μ =>
      mul_le_mul_of_nonneg_right (hgleImpl μ) (NNReal.coe_nonneg _)
  have hMulEqFieldSimp_2 : lo * ℓ ≤ κ := by
    rw [hLogIdentity_6, contDiffAtInProof_19]
    unfold weightInner weightMass
    rw [← integral_const_mul]
    exact integral_mono ((integrableGtMeasure_3 hgPImpl).const_mul lo) (integrableGtMeasure hgPImpl hgPImpl) hAddIdentity_66
  have hValueNonneg_25 : 0 ≤ ℓ := by
    rw [contDiffAtInProof_19]
    unfold weightMass
    exact integral_nonneg fun μ => NNReal.coe_nonneg _
  set θ : ℝ≥0 := t / hi.toNNReal with eNNRealOfReal_14
  have hToNNRealEqCoeToNNReal_3 : (hi.toNNReal : ℝ) = hi := Real.coe_toNNReal _ hhi.le
  have hToNNRealEqNNReal : (θ : ℝ) = t / hi := by rw [eNNRealOfReal_14, NNReal.coe_div, hToNNRealEqCoeToNNReal_3]
  have hValueNeZero_35 : (θ : ℝ) * hi = t := by rw [hToNNRealEqNNReal]; field_simp
  have hOneLeExp : θ ≤ 1 := by
    have h : (θ : ℝ) ≤ 1 := by rw [hToNNRealEqNNReal, div_le_one hhi]; exact ht
    exact_mod_cast h
  have hValuePos_26 : (0 : ℝ) ≤ θ := θ.2
  have hFinrankEqBy := measurableCondition_8 hW hU hUI hm hSubMemPow (n := n)
  obtain ⟨I, hI⟩ := hE.1
  have hlength := MatrixCondition_2.finTwoArrowEquivLinearIndependent hE hF
  have hL' : IsUniformLocal L' := IsUniformLocal.snd hlength
  have hfunImpl := injEqSumUnivTwo hF
  have hENNRealGt : ZeroFreeHalfPlane.Cone.eNNRealLeMetric p n (gam_4 U m (N.card : ℝ≥0)⁻¹) = (m + ε) * ℓ := by
    unfold ZeroFreeHalfPlane.Cone.eNNRealLeMetric
    rw [ZeroFreeHalfPlane.MeasurableRealToNNRealToNNRealLeToTheory.rangeEqAdd_2 hm _ ℓ (ε * ℓ)]
    · ring
    · intro i
      simp only [gam_4]
      split_ifs with h1 h2
      · rw [gamIdentity_9 hUI]
      · rw [gamIdentity_2 hUI, measurePrimeIdentity_19, univErase_21, contDiffAtInProof_19]
        push_cast
        ring
      · rw [valueEqZero_118]
        unfold weightMass
        simp
  set y' := θ • spanRange S n (gam_4 U m (N.card : ℝ≥0)⁻¹) L' with depInProof_148
  set z := t • spanRange S n (coneInProof_2 n (U.indicator 1)) L with ratFunc_83
  have hLogNonneg_2 : (hi.toNNReal : ℝ) * conePairing (entropyFiltration W L') y' = t * ((m + ε) * ℓ) := by
    rw [depInProof_148, matrixIdentity_2, matrixIdentity_119 S hFinrankEqBy hL', hENNRealGt, hToNNRealEqCoeToNNReal_3, ← hValueNeZero_35]
    ring
  have sqrtLog_7 := powEqCard_2 S hW hU hUI hm hk hE
  have key : ∀ M : ℕ, 1 ≤ M → θ * radius ξ ^ 2 - t * ((m + ε) * ℓ) - radius y' * radius ξ / √(M : ℝ) ≤
      submonoidEnd.isIntegralToSubring (onePointEmbedding (K := PrimeFieldClosure p) p v) z ξ := by
    intro M hM
    obtain ⟨Z, J, hIJ, hZu, dependsOnInProof_16⟩ := finsuppIdentity (Fin M → ZMod (p ^ n)) I
    have hDependsOnCoord := ExportDependsOnTheory.dependsOnInProof_2 dependsOnInProof_16
    have hind : Indep (pairVariables E₁ E₂) Z := indepInProof hI hDependsOnCoord hIJ
    have hT : IsUniformLocal (pairVariables (pairVariables E₁ E₂) Z) := indepIff.2 ⟨hE, hZu, hind⟩
    set primesSubmodule_3 := cardGam_3 S n N U m E₁ E₂ hi.toNNReal Z with cardGamToNNReal
    have heq := cardGamEqSubmonoidEnd S hW hU hUI hm hk hE hi.toNNReal hZu dependsOnInProof_16 hI hIJ (N := N)
    have s0 : θ * radius ξ ^ 2 ≤ submonoidEnd.isIntegralToSubring (onePointEmbedding (K := PrimeFieldClosure p) p v)
        (θ • labSpanRange S n (gam_5 U m (N.card : ℝ≥0)⁻¹) (gam_4 U m (N.card : ℝ≥0)⁻¹) E₁ E₂ v) primesSubmodule_3 := by
      set u := labSpanRange S n (gam_5 U m (N.card : ℝ≥0)⁻¹) (gam_4 U m (N.card : ℝ≥0)⁻¹) E₁ E₂ v with hudef
      set Φ' : OnePoint (PrimeFieldClosure p) → W.M.F := fun w => labSpanRange S n (coneInProof_2 (m + 1) (gam U)) (coneInProof_2 m (gam U)) E₁ E₂
        (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) w) with latticeInProof_18
      have hAevalIffEval : ξ = (N.card : ℝ≥0)⁻¹ • submoduleInProof_34 p (N.map (onePointEmbedding (K := PrimeFieldClosure p) p)) Φ' := rfl
      have hk0Impl : (N.card : ℝ≥0) ≠ 0 := by exact_mod_cast (show N.card ≠ 0 by omega)
      have h2 : 2 ≤ (N.map (onePointEmbedding (K := PrimeFieldClosure p) p)).card := by rw [Finset.card_map]; omega
      have hs : onePointEmbedding (K := PrimeFieldClosure p) p v ∉ N.map (onePointEmbedding (K := PrimeFieldClosure p) p) := by
        rw [Finset.mem_map' ]; exact hvImpl
      have hNNRealDistinct : θ ≠ 0 := by
        intro h0
        have : (θ : ℝ) * hi = 0 := by rw [h0]; simp
        rw [hValueNeZero_35] at this
        exact ht0Impl (by exact_mod_cast this)
      have hle : (N.card : ℝ) ≤ ((N.card / θ : ℝ≥0) : ℝ) := by
        rw [NNReal.coe_div]
        exact le_div_self (by positivity) (by positivity) (by exact_mod_cast hOneLeExp)
      have hSubfieldEqBy_3 : ((N.map (onePointEmbedding (K := PrimeFieldClosure p) p)).card : ℝ) - 2 ≤ ((N.card / θ : ℝ≥0) : ℝ) := by
        rw [Finset.card_map]; linarith
      have h0 : (N.card : ℝ≥0) / θ ≠ 0 := div_ne_zero hk0Impl hNNRealDistinct
      have hct := matrixBound_19 p (N.map (onePointEmbedding (K := PrimeFieldClosure p) p)) Φ' h2 hs ((N.card : ℝ≥0) / θ) hSubfieldEqBy_3 h0 primesSubmodule_3
      have hSLeUniv : frobeniusLimit p (N.map (onePointEmbedding (K := PrimeFieldClosure p) p)) Φ' (onePointEmbedding (K := PrimeFieldClosure p) p v) =
          (N.card : ℝ≥0) • u := gamEqCard S hW hU hUI hm hk hE v
      have e1 : ((N.card : ℝ≥0) / θ)⁻¹ • ((N.card : ℝ≥0) • u) = θ • u := by
        rw [smul_smul, inv_div, div_mul_cancel₀ _ hk0Impl]
      rw [hSLeUniv, e1] at hct
      refine le_trans ?_ hct
      have hb' := measurableConditionGam (n := n) hW hU hUI (j := m + 1) (by omega)
      have heImpl := measurableConditionGam (n := n) hW hU hUI (j := m) (by omega)
      have hpos : 0 ≤ conePairing (cardGam S n N U m E₁ E₂) (submonoidEnd.coeffEqSupport _ (hi.toNNReal • entropyFiltration W Z)) := by
        rw [matrixIdentity]
        have hg := cardLeMatrix S hW hU hUI hm hk hE (hi.toNNReal • entropyFiltration W Z)
        refine le_trans ?_ hg
        exact mul_nonneg (inv_pos.mpr inlInr).le
          (Finset.sum_nonneg fun w _ => matrixNonneg_10 S hZu.1 _ hb' heImpl hE w)
      have prodMulDistribHprod := matrixBound (cardGam S n N U m E₁ E₂) (cardGam S n N U m E₁ E₂)
        (submonoidEnd.coeffEqSupport _ (hi.toNNReal • entropyFiltration W Z))
      rw [matrixEqPow, ← heq] at prodMulDistribHprod
      have hlowImpl : radius ξ ^ 2 ≤ conePairing ξ primesSubmodule_3 := by
        have h := prodMulDistribHprod
        linarith
      have hip : conePairing (submoduleInProof_34 p (N.map (onePointEmbedding (K := PrimeFieldClosure p) p)) Φ') primesSubmodule_3 = N.card * conePairing ξ primesSubmodule_3 := by
        rw [hAevalIffEval, matrixIdentity_4]
        push_cast
        field_simp
      rw [hip]
      have hPosIffNeZeroIdentity_2 : (0 : ℝ) < θ := by exact_mod_cast pos_iff_ne_zero.mpr hNNRealDistinct
      have hd : (((N.card : ℝ≥0) / θ : ℝ≥0) : ℝ) = (N.card : ℝ) / (θ : ℝ) := by
        rw [NNReal.coe_div]
        norm_cast
      rw [hd, show (N.card : ℝ) * conePairing ξ primesSubmodule_3 / ((N.card : ℝ) / (θ : ℝ)) = θ * conePairing ξ primesSubmodule_3 by
        field_simp]
      exact mul_le_mul_of_nonneg_left hlowImpl hPosIffNeZeroIdentity_2.le
    have s1 := submonoidEnd_7 S hW hU hUI hUSubsetIcc hm hk hE hF hValueNeZero_35 hT.1
      (fun ω ω' h => hfunImpl.1 ω ω' (congrArg Prod.fst h)) (fun ω ω' h => hfunImpl.2 ω ω' (congrArg Prod.fst h)) primesSubmodule_3
      (submoduleMatrixCardGam S hW hU hUI hm hE hi.toNNReal hT)
    have s2 := submonoidEnd_10 S hW hU hUI hlo hUSubsetIcc hm hk hE hF t θ hM hZu dependsOnInProof_16 hI hIJ
    have s3Impl := submonoidEnd_9 S hW hU hUI hm hk hE hvImpl hF hi.toNNReal t hZu dependsOnInProof_16 hI hIJ
    have hdist : dist primesSubmodule_3 (submonoidEnd.coeffEqSupport _ (hi.toNNReal • entropyFiltration W Z)) ≤ radius ξ := by
      rw [cardGamToNNReal, heq]
      have h := RadialMetricAction.distBound ξ (submonoidEnd.coeffEqSupport _ (hi.toNNReal • entropyFiltration W Z)) 0 (submonoidEnd.coeffEqSupport _ (hi.toNNReal • entropyFiltration W Z))
      rw [xIdentity, dist_self, add_zero] at h
      exact h.trans (le_of_eq rfl)
    have hsq : (0 : ℝ) < √(M : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hM)
    have hd : radius y' * dist primesSubmodule_3 (submonoidEnd.coeffEqSupport _ (hi.toNNReal • entropyFiltration W Z)) / √(M : ℝ) ≤ radius y' * radius ξ / √(M : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdist (valueNonneg _)) hsq.le
    rw [← hLogNonneg_2]
    linarith
  have hA : θ * radius ξ ^ 2 - t * ((m + ε) * ℓ) ≤ submonoidEnd.isIntegralToSubring (onePointEmbedding (K := PrimeFieldClosure p) p v) z ξ := by
    have hC0Impl : 0 ≤ radius y' * radius ξ := mul_nonneg (valueNonneg _) (valueNonneg _)
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    obtain ⟨M, hM⟩ := exists_nat_gt ((radius y' * radius ξ / δ) ^ 2)
    have h := key (M + 1) (by omega)
    have hsq : radius y' * radius ξ / δ < √(((M + 1 : ℕ)) : ℝ) := by
      rw [Real.lt_sqrt (div_nonneg hC0Impl hδ.le)]
      push_cast
      linarith
    have hs0 : 0 < √(((M + 1 : ℕ)) : ℝ) := lt_of_le_of_lt (div_nonneg hC0Impl hδ.le) hsq
    have finsuppSingle_53 : radius y' * radius ξ / √(((M + 1 : ℕ)) : ℝ) ≤ δ := by
      rw [div_le_iff₀ hs0]
      rw [div_lt_iff₀ hδ] at hsq
      linarith
    linarith
  refine le_trans ?_ hA
  have hn2 : radius ξ ^ 2 = (2 * m + 1 - 2 * ε + 2 * ε ^ 2) * κ := sqrtLog_7
  rw [hn2]
  have hMulEqBy_27 : (t : ℝ) * (lo / hi) * ℓ ≤ θ * κ := by
    have h := mul_le_mul_of_nonneg_left hMulEqFieldSimp_2 hValuePos_26
    have e : (θ : ℝ) * (lo * ℓ) = t * (lo / hi) * ℓ := by
      rw [hToNNRealEqNNReal]; field_simp
    linarith
  have hMulEqBy_115 : (θ : ℝ) * κ ≤ t * ℓ := by
    have h := mul_le_mul_of_nonneg_left hMulEqBy_5 hValuePos_26
    have e : (θ : ℝ) * (hi * ℓ) = t * ℓ := by
      rw [← hValueNeZero_35]; ring
    linarith
  have hValueNonneg_22 : 0 ≤ κ := (mul_nonneg hlo.le hValueNonneg_25).trans hMulEqFieldSimp_2
  have f1 : 0 ≤ (2 * (m : ℝ) + 1) * (θ * κ - t * (lo / hi) * ℓ) :=
    mul_nonneg (by positivity) (by linarith)
  have f2 : 0 ≤ ε * (t * ℓ - θ * κ) := mul_nonneg hε0.le (by linarith)
  have f3Impl : 0 ≤ ε ^ 2 * (θ * κ) := mul_nonneg (sq_nonneg _) (mul_nonneg hValuePos_26 hValueNonneg_22)
  nlinarith [f1, f2, f3Impl]

end ZeroFreeHalfPlane.HLIndicatorOfNotMemTheory
