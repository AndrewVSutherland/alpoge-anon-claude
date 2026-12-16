module
public import P.LogMeasureWeights.ConePointAverages.MatrixLeSubmonoidEnd
public import P.LogMeasureWeights.ConePointAverages.SubmonoidEndBound2
public import P.LogMeasureWeights.ConePointAverages.MatrixCondition
public import P.LogMeasureWeights.ConePointAverages.MatrixEqRange
public import P.GaloisReductionEstimates.LiftingModels.Surjective
public import P.GaloisReductionEstimates.LiftingModels.EqvPiFinTwoEquiv
public import P.PrimeDigitModels.WeightApproximation.MeasurePrimeIdentity

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Cone.AntitoneNatOfSuccLeHantiTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)} {a c : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}

omit [W.IsDense] in
theorem MatrixCondition_2.finTwoArrowEquivLinearIndependent {v : OnePoint (ZMod p)} {L L' : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal (pairVariables E₁ E₂))
    (hF : MatrixCondition_2 E₁ E₂ v L L') : IsUniformLocal (pairVariables L L') := by
  obtain ⟨g, hg, rfl, rfl, -⟩ := hF
  refine IsUniformLocal.surjectiveHasRightInverse hE fun ω ω' => ?_
  constructor
  · intro h
    simp only [pairVariables, Prod.mk.injEq] at h ⊢
    simp [natDegreeNeEval, Fin.sum_univ_two, h.1, h.2]
  · intro h
    simp only [pairVariables, natDegreeNeEval, Fin.sum_univ_two, Prod.mk.injEq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons] at h ⊢
    have hx : g.mulVec ![E₁ ω, E₂ ω] = g.mulVec ![E₁ ω', E₂ ω'] := by
      ext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h.1, h.2]
    have h2 := congrArg (fun x => g⁻¹.mulVec x) hx
    simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul g hg, Matrix.one_mulVec] at h2
    exact ⟨by simpa using congrFun h2 0, by simpa using congrFun h2 1⟩

theorem cardGamLeSubmonoidEnd (hW : IooCondition) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ windowRange p) {m : ℕ} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : IsUniformLocal (pairVariables E₁ E₂)) {v : OnePoint (ZMod p)} (hvImpl : v ∉ N) (θ : ℝ≥0) (hθ : θ ≤ 1) :
    θ * radius (cardGam S n N U m E₁ E₂) ^ 2 ≤
      submonoidEnd.isIntegralToSubring (onePointEmbedding (K := PrimeFieldClosure p) p v)
        (θ • labSpanRange S n (gam_5 U m (N.card : ℝ≥0)⁻¹) (gam_4 U m (N.card : ℝ≥0)⁻¹) E₁ E₂ v)
        (cardGam S n N U m E₁ E₂) := by
  classical
  rcases eq_or_ne θ 0 with rfl | hValuePos_26
  · simp [submonoidEnd.valueEqZero_29]
  set u := labSpanRange S n (gam_5 U m (N.card : ℝ≥0)⁻¹) (gam_4 U m (N.card : ℝ≥0)⁻¹) E₁ E₂ v with hudef
  set Φ' : OnePoint (PrimeFieldClosure p) → W.M.F := fun w => labSpanRange S n (coneInProof_2 (m + 1) (gam U)) (coneInProof_2 m (gam U)) E₁ E₂
    (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) w) with latticeInProof_18
  set H := submoduleInProof_34 p (N.map (onePointEmbedding (K := PrimeFieldClosure p) p)) Φ' with hPInProof_3
  have hξ : cardGam S n N U m E₁ E₂ = (N.card : ℝ≥0)⁻¹ • H := rfl
  have hk0Impl : (N.card : ℝ≥0) ≠ 0 := by exact_mod_cast (show N.card ≠ 0 by omega)
  have h2 : 2 ≤ (N.map (onePointEmbedding (K := PrimeFieldClosure p) p)).card := by rw [Finset.card_map]; omega
  have hs : onePointEmbedding (K := PrimeFieldClosure p) p v ∉ N.map (onePointEmbedding (K := PrimeFieldClosure p) p) := by
    rw [Finset.mem_map' ]; exact hvImpl
  have hle : (N.card : ℝ) ≤ ((N.card / θ : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_div]
    exact le_div_self (by positivity) (by positivity) (by exact_mod_cast hθ)
  have hAevalIffEval : ((N.map (onePointEmbedding (K := PrimeFieldClosure p) p)).card : ℝ) - 2 ≤ ((N.card / θ : ℝ≥0) : ℝ) := by
    rw [Finset.card_map]; linarith
  have h0 : (N.card : ℝ≥0) / θ ≠ 0 := div_ne_zero hk0Impl hValuePos_26
  have hct := matrixBound_19 p (N.map (onePointEmbedding (K := PrimeFieldClosure p) p)) Φ' h2 hs ((N.card : ℝ≥0) / θ) hAevalIffEval h0
    (cardGam S n N U m E₁ E₂)
  have hSLeUniv : frobeniusLimit p (N.map (onePointEmbedding (K := PrimeFieldClosure p) p)) Φ' (onePointEmbedding (K := PrimeFieldClosure p) p v) =
      (N.card : ℝ≥0) • u := gamEqCard S hW hU hUI hm hk hE v
  have e1 : ((N.card : ℝ≥0) / θ)⁻¹ • ((N.card : ℝ≥0) • u) = θ • u := by
    rw [smul_smul, inv_div, div_mul_cancel₀ _ hk0Impl]
  rw [hSLeUniv, e1] at hct
  refine le_trans (le_of_eq ?_) hct
  rw [hξ, matrixIdentity_2, matrixEqPow, valuationIdentity_3]
  have hMulNonneg : (0 : ℝ) < N.card := by exact_mod_cast (show 0 < N.card by omega)
  have hToNNRealEqNNReal : (0 : ℝ) < θ := by exact_mod_cast pos_iff_ne_zero.mpr hValuePos_26
  push_cast
  field_simp
  ring

theorem distLeCard_12 (hW : IooCondition) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ windowRange p) {m : ℕ} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : IsUniformLocal (pairVariables E₁ E₂)) (v : OnePoint (ZMod p)) :
    dist (labSpanRange S n (gam_5 U m (N.card : ℝ≥0)⁻¹) (gam_4 U m (N.card : ℝ≥0)⁻¹) E₁ E₂ v)
        (labSpanRange S n (coneInProof_2 (m + 1) (gam U)) (coneInProof_2 m (gam U)) E₁ E₂ v) ≤
      2 * (N.card : ℝ)⁻¹ * √(weightInner p (gam U) (gam U)) := by
  have hε : (N.card : ℝ≥0)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ N.card by omega))
  have hb := measurableConditionGam (n := n) hW hU hUI (j := m + 1) (by omega)
  have he := measurableConditionGam (n := n) hW hU hUI (j := m) (by omega)
  have hpB := measurableCondition_20 hW hU hUI hm (N.card : ℝ≥0)⁻¹
  have hFinrankEqBy := measurableCondition_8 hW hU hUI hm hε
  have hl := (zModInfty (p := p) hE v).1
  have h1 : IsUniformLocal (onePointZMod E₁ E₂ v) := IsUniformLocal.computableGt hl
  have h2 : IsUniformLocal (onePointZMod_2 E₁ E₂ v) := IsUniformLocal.snd hl
  have hValueNonneg_22 : 0 ≤ weightInner p (gam U) (gam U) := integral_nonneg fun μ => by positivity
  have hε0 : (0 : ℝ) ≤ ((N.card : ℝ≥0)⁻¹ : ℝ≥0) := NNReal.coe_nonneg _
  have key : ∀ {x y : W.M.F}, dist x y ^ 2 = (((N.card : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) ^ 2 * weightInner p (gam U) (gam U) →
      dist x y ≤ (N.card : ℝ)⁻¹ * √(weightInner p (gam U) (gam U)) := by
    intro x y h
    rw [← Real.sqrt_sq dist_nonneg, h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hε0]
    push_cast
    exact le_rfl
  unfold labSpanRange lab
  refine (RadialMetricAction.distBound _ _ _ _).trans ?_
  have d1 := key (by rw [distEqFinrankZMod S hpB hb h1, finrankZModEqMeasurePrime hUI hm hε])
  have d2 := key (by rw [distEqFinrankZMod S hFinrankEqBy he h2, finrankZModEqMeasurePrime_2 hUI hm])
  linarith


theorem measurableConditionEqMin (hW : IooCondition) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ windowRange p) {m : ℕ} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : IsUniformLocal (pairVariables E₁ E₂)) {v : OnePoint (ZMod p)} {L L' : MixedSampleSpace → ZMod (p ^ n)} (hF : MatrixCondition_2 E₁ E₂ v L L')
    (ha : MeasurableCondition n a) (hc : MeasurableCondition n c) (hac : ∀ i, ∀ μ ∈ windowRange p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ)
    (hθ : θ ≤ 1) (hToNNRealLeSub : ∀ μ ∈ U, θ * μ.toNNReal ≤ a m μ - c m μ) :
    spanRange S n a L ⊞₂ spanRange S n c L' =
      θ • labSpanRange S n (coneInProof_2 (m + 1) (gam U)) (coneInProof_2 m (gam U)) E₁ E₂ v ⊞₂
        (spanRange S n (fun i μ => a i μ - θ * coneInProof_2 (m + 1) (gam U) i μ) L ⊞₂
          spanRange S n (fun i μ => c i μ - θ * coneInProof_2 m (gam U) i μ) L') := by
  classical
  have hlength := MatrixCondition_2.finTwoArrowEquivLinearIndependent hE hF
  have hL : IsUniformLocal L := IsUniformLocal.computableGt hlength
  have hL' : IsUniformLocal L' := IsUniformLocal.snd hlength
  have hi : Indep L L' := IsUniformLocal.pEqZero hlength
  have hb := measurableConditionGam (n := n) hW hU hUI (j := m + 1) (by omega)
  have he := measurableConditionGam (n := n) hW hU hUI (j := m) (by omega)
  have hint : ∀ i, ∀ μ ∈ windowRange p, coneInProof_2 m (gam U) i μ ≤ coneInProof_2 (m + 1) (gam U) i μ ∧
      coneInProof_2 (m + 1) (gam U) (i + 1) μ ≤ coneInProof_2 m (gam U) i μ := by
    intro i μ _
    simp only [coneInProof_2]
    constructor <;> split_ifs <;> first | exact le_rfl | exact zero_le | omega
  have ha' := measurableConditionGtGam_3 hW hU hUI hm ha hac hToNNRealLeSub
  have hc' := measurableConditionGtGam_2 hW hU hUI hm hc hac hToNNRealLeSub
  have hsmImpl : ∀ {j : ℕ}, MeasurableCondition n (coneInProof_2 j (gam U)) → MeasurableCondition n (θ • coneInProof_2 j (gam U)) := by
    intro j h
    obtain ⟨B, hB⟩ := h.2.1
    refine ⟨fun i => (h.1 i).const_smul θ, ⟨θ * B, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hB i μ) zero_le
    · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (h.2.2.1 i μ) zero_le
    · rw [Pi.smul_apply, h.2.2.2 i hi, _root_.smul_zero]
  have hAlgDistinct := hsmImpl hb
  have hFxInProof_2 := hsmImpl he
  have hanti : ∀ μ, Antitone fun k => a k μ := fun μ => antitone_nat_of_succ_le fun k => ha.2.2.1 k μ
  have hA : spanRange S n a L = spanRange S n (θ • coneInProof_2 (m + 1) (gam U)) L ⊞₂
      spanRange S n (fun i μ => a i μ - θ * coneInProof_2 (m + 1) (gam U) i μ) L := by
    rw [← addEqCastAdd S hAlgDistinct ha' hL]
    refine congrFun (spanRangeIdentity_7 S fun i μ hμ => ?_) L
    show a i μ = θ * coneInProof_2 (m + 1) (gam U) i μ + (a i μ - θ * coneInProof_2 (m + 1) (gam U) i μ)
    rw [add_tsub_cancel_of_le]
    simp only [coneInProof_2]
    split_ifs with h
    · by_cases hμU : μ ∈ U
      · rw [show gam U μ = μ.toNNReal from Set.indicator_of_mem hμU _]
        exact (hToNNRealLeSub μ hμU).trans (tsub_le_self.trans (hanti μ (by omega : i ≤ m)))
      · rw [show gam U μ = 0 from Set.indicator_of_notMem hμU _, mul_zero]; exact zero_le
    · rw [Pi.zero_apply, mul_zero]; exact zero_le
  have hC : spanRange S n c L' = spanRange S n (θ • coneInProof_2 m (gam U)) L' ⊞₂
      spanRange S n (fun i μ => c i μ - θ * coneInProof_2 m (gam U) i μ) L' := by
    rw [← addEqCastAdd S hFxInProof_2 hc' hL']
    refine congrFun (spanRangeIdentity_7 S fun i μ hμ => ?_) L'
    show c i μ = θ * coneInProof_2 m (gam U) i μ + (c i μ - θ * coneInProof_2 m (gam U) i μ)
    rw [add_tsub_cancel_of_le]
    simp only [coneInProof_2]
    split_ifs with h
    · by_cases hμU : μ ∈ U
      · rw [show gam U μ = μ.toNNReal from Set.indicator_of_mem hμU _]
        exact (hToNNRealLeSub μ hμU).trans (tsub_le_self.trans ((hanti μ (by omega : i + 1 ≤ m)).trans (hac i μ hμ).2))
      · rw [show gam U μ = 0 from Set.indicator_of_notMem hμU _, mul_zero]; exact zero_le
    · rw [Pi.zero_apply, mul_zero]; exact zero_le
  have fx := (S.coneMatrixCondition hL).2 _ (coneSpanRange S hAlgDistinct (E := L))
  have fx' := (S.coneMatrixCondition hL).2 _ (coneSpanRange S ha' (E := L))
  have hFxInProof := (S.coneMatrixCondition hL).2 _ (coneSpanRange S ha (E := L))
  have xEqZero := (S.coneMatrixCondition hL').2 _ (coneSpanRange S hFxInProof_2 (E := L'))
  have closeInProof := (S.coneMatrixCondition hL').2 _ (coneSpanRange S hc' (E := L'))
  rw [spanRangeIdentity_6 S hb he hint hE hF, boxIdentity, ← matrixMatrixMembershipMem S hb θ hL, ← matrixMatrixMembershipMem S he θ hL', hA, hC]
  rw [hA] at hFxInProof
  exact (distIdentity_2 hi fx.1 fx'.1 hFxInProof.1 fx.2 fx'.2 xEqZero.2 closeInProof.2).2.2.symm

theorem gamLeMatrix (hW : IooCondition) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ windowRange p) {m : ℕ} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : IsUniformLocal (pairVariables E₁ E₂)) {v : OnePoint (ZMod p)} {L L' : MixedSampleSpace → ZMod (p ^ n)} (hF : MatrixCondition_2 E₁ E₂ v L L')
    (ha : MeasurableCondition n a) (hc : MeasurableCondition n c) (hac : ∀ i, ∀ μ ∈ windowRange p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ)
    (hθ : θ ≤ 1) (hToNNRealLeSub : ∀ μ ∈ U, θ * μ.toNNReal ≤ a m μ - c m μ) {w : OnePoint (ZMod p)} (hw : w ≠ v) :
    cardEqT p n a (coneInProof_2 m (gam U)) + cardEqT p n c (coneInProof_2 (m + 1) (gam U)) - 2 * θ * m * weightInner p (gam U) (gam U) ≤
      conePairing (spanRange S n (fun i μ => a i μ - θ * coneInProof_2 (m + 1) (gam U) i μ) L ⊞₂
               spanRange S n (fun i μ => c i μ - θ * coneInProof_2 m (gam U) i μ) L')
        (labSpanRange S n (coneInProof_2 (m + 1) (gam U)) (coneInProof_2 m (gam U)) E₁ E₂ w) := by
  classical
  have hb := measurableConditionGam (n := n) hW hU hUI (j := m + 1) (by omega)
  have he := measurableConditionGam (n := n) hW hU hUI (j := m) (by omega)
  have hint : ∀ i, ∀ μ ∈ windowRange p, coneInProof_2 m (gam U) i μ ≤ coneInProof_2 (m + 1) (gam U) i μ ∧
      coneInProof_2 (m + 1) (gam U) (i + 1) μ ≤ coneInProof_2 m (gam U) i μ := by
    intro i μ _
    simp only [coneInProof_2]
    constructor <;> split_ifs <;> first | exact le_rfl | exact zero_le | omega
  have ha' := measurableConditionGtGam_3 hW hU hUI hm ha hac hToNNRealLeSub
  have hc' := measurableConditionGtGam_2 hW hU hUI hm hc hac hToNNRealLeSub
  refine le_trans (le_of_eq ?_) (rangeLeMatrix_2 S ha' hc' hb he hint hE hF w)
  have hcongInProof_3 := Finset.sum_congr rfl fun i (_ : i ∈ Finset.range n) => measurePrimeIdentity_20 hW hU hUI hm ha hc hac hToNNRealLeSub i
  have hs : ∑ i ∈ Finset.range n, (if i < m then 2 * (θ : ℝ) * weightInner p (gam U) (gam U) else 0) =
      2 * θ * m * weightInner p (gam U) (gam U) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have : (Finset.range n).filter (fun i => i < m) = Finset.range m := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [this, Finset.card_range]; ring
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, hs] at hcongInProof_3
  unfold cardEqT
  exact hcongInProof_3.symm

end ZeroFreeHalfPlane.Cone.AntitoneNatOfSuccLeHantiTheory
