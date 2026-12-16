module
public import P.GaloisPrimeEstimates.TowerConstants.MinIccLog
public import P.GaloisPrimeEstimates.TowerConstants.TowerConstantsEqLog

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane

open ZeroFreeHalfPlane.DepTauCardDepData HpqLeMinTheory TopEqMGeTheory
open scoped NNReal

section
variable {κ : ℕ} {ω : TotalDegreeRegularCondition} {g : TendstoFinsetSumCondition} {L m h k Y : ℕ} {ℓ S G wd : ℝ} {r : ℕ → ℝ} {iA tA : ℕ → ℕ}

theorem logExpEqTowerConstants (hR : MGeLogTopLeData κ ω g L m h k Y ℓ S G wd)
    (hT : MGeValuePosKPosMGeData g L m (2 ^ h) k wd r iA tA) (hE : ExpCondition_4 g L m h ℓ wd iA tA)
    (α a : Fin (2 ^ h)) (d : ℕ) {μ : ℝ} (hμ0 : 0 < μ) (hμ : μ ≤ g.expInProof_8 L) :
    minIccLog m (2 ^ h) k wd (r α) (logExp g L m ℓ wd) (towerConstants_2 hT α a α.isLt) α a d μ =
      (towerConstants_2 hT α a α.isLt).rangeCardBound (iA α) d μ := by
  have hm := hT.m_ge
  have hk := hT.k_pos
  have hWLeD := hT.valuePos_10
  have hr := hT.submoduleIffSub α α.isLt
  have hr0 : 0 < r α := by linarith [hr.1]
  have hβ := g.hValuePos
  have hti := hT.tiles α α.isLt
  have hA : 0 < 2 ^ h := by positivity
  have mvPowerSeriesPderiv := logPos_18 hm
  have hj : g.expInProof_8 L = g.β * Real.exp (L * g.η) := rfl
  have hk1Impl : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hZModDistinct_2 : (12 : ℝ) ≤ m := by exact_mod_cast hm
  have hkj := hR.hMulLeExp
  have hExpEqBy_58 : r α * wd / (2 * k) ≤ g.expInProof_8 L / 3 := by
    rw [div_le_iff₀ (by positivity)]
    have e1 : r α * wd ≤ 2 * wd := mul_le_mul_of_nonneg_right hr.2 hWLeD.le
    nlinarith
  by_cases hμβ : μ ≤ g.β
  · rw [logExpEqZero hR hT hE α a d (Or.inl hμβ),
      valueEqZero_234 _ (fun i _ => expLeMulOfOneLeRightNotMem hμβ)]
  push Not at hμβ
  obtain ⟨i₀, hi₀, hmem⟩ := existsExpFind hμβ (by rw [← hj]; exact hμ)
  have hlowImpl : (towerConstants_2 hT α a α.isLt).rangeCardBound L d μ =
      if d < (towerConstants_2 hT α a α.isLt).cardBound_2 i₀ then 1 else 0 := cardBoundIdentity_5 _ hmem hi₀
  rw [cardBoundIdentity_5 _ hmem (lt_of_lt_of_le hi₀ hti.1)]
  unfold minIccLog
  rw [hlowImpl, unfoldEqInProof_6]
  by_cases hμs : μ ≤ r α * wd / (2 * k)
  · have hW := iccLogEqZero (m := m) hWLeD hr0 hk hμs d
    have hφ : logExp g L m ℓ wd μ = 0 := hE.2.2.2.2 μ (hμs.trans hExpEqBy_58)
    rw [hW, hφ, zero_div, valueEqZero_246, valueEqZero_246, Real.toNNReal_zero, zero_add, ite_self, zero_add]
    split_ifs <;> simp
  push Not at hμs
  have hy : 1 / (2 * (k : ℝ)) ≤ μ / (r α * wd) := by
    rw [div_lt_iff₀ (by positivity)] at hμs
    rw [div_le_div_iff₀ (by positivity) (mul_pos hr0 hWLeD)]
    linarith
  have htop : tA α ≤ i₀ + L := by
    by_contra hc
    push Not at hc
    have h1 : (((i₀ + 1 + L : ℕ) : ℝ)) * g.η ≤ (tA α) * g.η :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (show i₀ + 1 + L ≤ tA α by omega)) g.hValuePos_2.le
    have h2 := Real.exp_le_exp.mpr h1
    rw [show (((i₀ + 1 + L : ℕ) : ℝ)) * g.η = ((i₀ : ℝ) + 1) * g.η + L * g.η by push_cast; ring,
      Real.exp_add] at h2
    have h3 := hT.top_eq α α.isLt
    have h4 := hmem.2
    have h5 := hR.hPowLeExp
    unfold TendstoFinsetSumCondition.expInProof_11 at h5
    rw [div_lt_iff₀ (by positivity)] at hμs
    have hNeDistinct_3 : 0 < μ := by linarith
    have hA1 := mul_le_mul_of_nonneg_left h2 hβ.le
    have hA2 := mul_le_mul_of_nonneg_right h4 (Real.exp_pos (L * g.η)).le
    have hA3 := mul_le_mul_of_nonneg_left h5 hNeDistinct_3.le
    have frameInProof_4 := mul_lt_mul_of_pos_right hμs (by positivity : (0 : ℝ) < 4 * (m : ℝ) ^ 2)
    have hpos : 0 < r α * ((m : ℝ) ^ 2 * wd) := by positivity
    nlinarith
  rw [towerConstantsEqPow hT α.isLt hi₀ htop]
  by_cases hd : d < mGeLog m (2 ^ h) k a
  · rw [if_pos hd]
    exact min_eq_left le_add_self
  · rw [if_neg hd, add_zero]
    have hn1 : 1 ≤ mGeLog m (2 ^ h) k a := by unfold mGeLog existsLogCard; omega
    have hd0Impl : d ≠ 0 := by omega
    have hM : iccLog_2 (mGe m) (μ / (r α * wd)) d ≤ logInProof_32 (mGe m) (2 ^ h) a := by
      by_contra hc
      push Not at hc
      have h1 := dStrictBound (unfoldLe_2 hm) (logNonneg_21 hm _ _)
        (div_pos hμ0 (mul_pos hr0 hWLeD)) hc
      have h2 : existsLogCard (mGe m) (logInProof_32 (mGe m) (2 ^ h) a) (μ / (r α * wd)) ≤
          existsLogCard (mGe m) (logInProof_32 (mGe m) (2 ^ h) a) (1 / (2 * (k : ℝ))) :=
        antitoneGt_2 _ _ hy
      unfold mGeLog at hd
      omega
    rw [if_neg hd0Impl, add_zero,
      logEqZero_5 hA mvPowerSeriesPderiv ((iccLogLeMul m k hWLeD hr0 μ d).trans hM),
      Real.toNNReal_zero]
    exact min_eq_right zero_le

theorem logExpBound (hR : MGeLogTopLeData κ ω g L m h k Y ℓ S G wd)
    (hT : MGeValuePosKPosMGeData g L m (2 ^ h) k wd r iA tA) (hE : ExpCondition_4 g L m h ℓ wd iA tA)
    (α a : Fin (2 ^ h)) {μ : ℝ} (hμ : g.expInProof_8 L < μ) :
    ((minIccLog m (2 ^ h) k wd (r α) (logExp g L m ℓ wd) (towerConstants_2 hT α a α.isLt) α a 0 μ : ℝ) -
        ((towerConstants_2 hT α a α.isLt).rangeCardBound (iA α) 0 μ : ℝ)) ^ 2 ≤
      (matrixEqCard (2 ^ h) (2 ^ h - 1 - α) (logExp g L m ℓ wd μ) -
        if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) ^ 2 := by
  have hm := hT.m_ge
  have hk := hT.k_pos
  have hWLeD := hT.valuePos_10
  have hr := hT.submoduleIffSub α α.isLt
  have hr0 : 0 < r α := by linarith [hr.1]
  have hβ := g.hValuePos
  have hti := hT.tiles α α.isLt
  have hj : g.expInProof_8 L = g.β * Real.exp (L * g.η) := rfl
  have hMulDivCancelIdentity : g.β < g.expInProof_8 L := by
    have hL : (0 : ℝ) < L := by have := hT.valuePos_8; exact_mod_cast (by omega : 0 < L)
    have hx : 0 < (L : ℝ) * g.η := mul_pos hL g.hValuePos_2
    have := Real.add_one_lt_exp hx.ne'
    rw [hj]
    nlinarith
  have hIsLtIdentity_3 : (towerConstants_2 hT α a α.isLt).rangeCardBound L 0 μ = 0 :=
    valueEqZero_234 _ (fun i hi => succLeOfLtExpNotMem hi (by rw [← hj]; exact hμ))
  have hlo := valueNonneg_119 (2 ^ h) (2 ^ h - 1 - α) (logExp g L m ℓ wd μ)
  have hNode := valueNonneg_119 (2 ^ h) a (iccLog m k wd (r α) μ 0 / logInProof_9 (mGe m))
  have hs : (minIccLog m (2 ^ h) k wd (r α) (logExp g L m ℓ wd) (towerConstants_2 hT α a α.isLt) α a 0 μ : ℝ) =
      min 1 (matrixEqCard (2 ^ h) a (iccLog m k wd (r α) μ 0 / logInProof_9 (mGe m)) +
        matrixEqCard (2 ^ h) (2 ^ h - 1 - α) (logExp g L m ℓ wd μ)) := by
    unfold minIccLog
    rw [unfoldEqInProof_6, if_pos rfl, hIsLtIdentity_3, add_zero, NNReal.coe_min, NNReal.coe_add, NNReal.coe_one,
      Real.coe_toNNReal _ hlo.1, Real.coe_toNNReal _ hNode.1]
  rw [hs]
  by_cases hUnivNeMeasure : μ ≤ g.β * Real.exp (iA α * g.η)
  · obtain ⟨i₀, hi₀, hmem⟩ := existsExpFind (hMulDivCancelIdentity.trans hμ) hUnivNeMeasure
    have isIntegralInProof_182 : L ≤ i₀ := by
      by_contra hc
      push Not at hc
      exact succLeOfLtExpNotMem hc (by rw [← hj]; exact hμ) hmem
    have htop := addBound_147 hR hT α.isLt isIntegralInProof_182
    have hLtOfLtOfLeIdentity_24 : i₀ < tA α := lt_of_lt_of_le hi₀ hti.2.1
    have hpos : 0 < existsLogCard (mGe m) (logInProof_32 (mGe m) (2 ^ h) ((a : ℕ) + 1))
        (g.β * Real.exp (i₀ * g.η) / (r α * wd)) := by
      unfold existsLogCard
      omega
    rw [cardBoundIdentity_5 _ hmem hi₀, towerConstantsEqLog hT α.isLt isIntegralInProof_182 hLtOfLtOfLeIdentity_24 htop, if_pos hpos,
      if_pos hUnivNeMeasure, NNReal.coe_one]
    have e1 : matrixEqCard (2 ^ h) (2 ^ h - 1 - α) (logExp g L m ℓ wd μ) ≤
        min 1 (matrixEqCard (2 ^ h) a (iccLog m k wd (r α) μ 0 / logInProof_9 (mGe m)) +
          matrixEqCard (2 ^ h) (2 ^ h - 1 - α) (logExp g L m ℓ wd μ)) :=
      le_min hlo.2 (by linarith [hNode.1])
    have e2 := min_le_left (1 : ℝ) (matrixEqCard (2 ^ h) a (iccLog m k wd (r α) μ 0 / logInProof_9 (mGe m)) +
          matrixEqCard (2 ^ h) (2 ^ h - 1 - α) (logExp g L m ℓ wd μ))
    nlinarith
  · push Not at hUnivNeMeasure
    rw [valueEqZero_234 _ (fun i hi => succLeOfLtExpNotMem hi hUnivNeMeasure), if_neg (not_le.mpr hUnivNeMeasure),
      iccLogEqZero_4 hT α.isLt hUnivNeMeasure 0, zero_div, valueEqZero_246, zero_add, min_eq_right hlo.2]
    simp

theorem logExpLeExp (hR : MGeLogTopLeData κ ω g L m h k Y ℓ S G wd)
    (hT : MGeValuePosKPosMGeData g L m (2 ^ h) k wd r iA tA) (hE : ExpCondition_4 g L m h ℓ wd iA tA)
    (α a : Fin (2 ^ h)) {d : ℕ} (hd : 1 ≤ d) {μ : ℝ} (hμ : g.expInProof_8 L < μ) :
    ((minIccLog m (2 ^ h) k wd (r α) (logExp g L m ℓ wd) (towerConstants_2 hT α a α.isLt) α a d μ : ℝ) -
        ((towerConstants_2 hT α a α.isLt).rangeCardBound (iA α) d μ : ℝ)) ^ 2 ≤
      (if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) *
          ((if d < rangeFilter_7 (mGe m) (logInProof_32 (mGe m) (2 ^ h) a) (μ / (r α * wd)) then 1 else 0) -
            (if d < rangeFilter_7 (mGe m) (logInProof_32 (mGe m) (2 ^ h) (a + 1)) (μ / (r α * wd))
              then 1 else 0)) +
        ∑ i ∈ Finset.Ico L (iA α), (g.tendstoGtElimDistinct i).indicator 1 μ *
          ((if d < rangeFilter_7 (mGe m) (logInProof_32 (mGe m) (2 ^ h) (a + 1))
              (g.β * Real.exp (i * g.η) / (r α * wd)) then 1 else 0) -
            (if d < rangeFilter_7 (mGe m) (logInProof_32 (mGe m) (2 ^ h) (a + 1))
              (g.β * Real.exp ((i + 1) * g.η) / (r α * wd)) then 1 else 0)) := by
  have hm := hT.m_ge
  have hk := hT.k_pos
  have hWLeD := hT.valuePos_10
  have hr := hT.submoduleIffSub α α.isLt
  have hr0 : 0 < r α := by linarith [hr.1]
  have hβ := g.hValuePos
  have hti := hT.tiles α α.isLt
  have hj : g.expInProof_8 L = g.β * Real.exp (L * g.η) := rfl
  have hMulDivCancelIdentity : g.β < g.expInProof_8 L := by
    have hL : (0 : ℝ) < L := by have := hT.valuePos_8; exact_mod_cast (by omega : 0 < L)
    have hx : 0 < (L : ℝ) * g.η := mul_pos hL g.hValuePos_2
    have := Real.add_one_lt_exp hx.ne'
    rw [hj]
    nlinarith
  have hA : 0 < 2 ^ h := by positivity
  have mvPowerSeriesPderiv := logPos_18 hm
  have hB := unfoldLe_2 hm
  have hd0Impl : d ≠ 0 := by omega
  have hj0 : 0 < g.expInProof_8 L := hβ.trans hMulDivCancelIdentity
  have hμ0 : 0 < μ := hj0.trans hμ
  have hrw := mul_pos hr0 hWLeD
  have hy : 0 < μ / (r α * wd) := div_pos hμ0 hrw
  have hIsLtIdentity_3 : (towerConstants_2 hT α a α.isLt).rangeCardBound L d μ = 0 :=
    valueEqZero_234 _ (fun i hi => succLeOfLtExpNotMem hi (by rw [← hj]; exact hμ))
  have hW := iccLogEqMul (m := m) (k := k) hWLeD hr0 hr.2 hR.hMulLeExp hμ.le d
  have hNode := valueNonneg_119 (2 ^ h) a (iccLog_2 (mGe m) (μ / (r α * wd)) d / logInProof_9 (mGe m))
  have hs : (minIccLog m (2 ^ h) k wd (r α) (logExp g L m ℓ wd) (towerConstants_2 hT α a α.isLt) α a d μ : ℝ) =
      matrixEqCard (2 ^ h) a (iccLog_2 (mGe m) (μ / (r α * wd)) d / logInProof_9 (mGe m)) := by
    unfold minIccLog
    rw [unfoldEqInProof_6, if_neg hd0Impl, hIsLtIdentity_3, add_zero, add_zero, hW,
      min_eq_right (Real.toNNReal_le_one.mpr hNode.2), Real.coe_toNNReal _ hNode.1]
  rw [hs]
  by_cases hUnivNeMeasure : μ ≤ g.β * Real.exp (iA α * g.η)
  · obtain ⟨i₀, hi₀, hmem⟩ := existsExpFind (hMulDivCancelIdentity.trans hμ) hUnivNeMeasure
    have isIntegralInProof_182 : L ≤ i₀ := by
      by_contra hc
      push Not at hc
      exact succLeOfLtExpNotMem hc (by rw [← hj]; exact hμ) hmem
    have htop := addBound_147 hR hT α.isLt isIntegralInProof_182
    have hLtOfLtOfLeIdentity_24 : i₀ < tA α := lt_of_lt_of_le hi₀ hti.2.1
    rw [cardBoundIdentity_5 _ hmem hi₀, towerConstantsEqLog hT α.isLt isIntegralInProof_182 hLtOfLtOfLeIdentity_24 htop, if_pos hUnivNeMeasure, one_mul,
      Finset.sum_eq_single_of_mem i₀ (Finset.mem_Ico.mpr ⟨isIntegralInProof_182, hi₀⟩)]
    swap
    · intro j _ hj'
      rw [Set.indicator_of_notMem (fun h' => hj' (iEqJ_2 h' hmem)), zero_mul]
    rw [Set.indicator_of_mem hmem, Pi.one_apply, one_mul]
    have hyi : 0 < g.β * Real.exp (i₀ * g.η) / (r α * wd) := by positivity
    have hExpIdentity_55 : 0 < g.β * Real.exp ((i₀ + 1) * g.η) / (r α * wd) := by positivity
    have hc0 := logNonneg_21 hm (2 ^ h) a
    have hc1 := logNonneg_21 hm (2 ^ h) ((a : ℕ) + 1)
    have hcc := logBound_185 hm (2 ^ h) a
    have ePImpl := rangeFilterIffIccLog hB hc0 hy hd
    have eQImpl := rangeFilterIffIccLog hB hc1 hy hd
    have eRImpl := rangeFilterIffIccLog hB hc1 hyi hd
    have hDistEqBy_16 := rangeFilterIffIccLog hB hc1 hExpIdentity_55 hd
    have eL := rangeFilterIff (B := mGe m) (c := logInProof_32 (mGe m) (2 ^ h) ((a : ℕ) + 1))
      (y := g.β * Real.exp (i₀ * g.η) / (r α * wd)) hd
    have hM0Impl : iccLog_2 (mGe m) (μ / (r α * wd)) d ≤
        iccLog_2 (mGe m) (g.β * Real.exp (i₀ * g.η) / (r α * wd)) d :=
      antitoneGtIccLog _ d (div_le_div_of_nonneg_right hmem.1.le hrw.le)
    have hM1 : iccLog_2 (mGe m) (g.β * Real.exp ((i₀ + 1) * g.η) / (r α * wd)) d ≤
        iccLog_2 (mGe m) (μ / (r α * wd)) d :=
      antitoneGtIccLog _ d (div_le_div_of_nonneg_right hmem.2 hrw.le)
    by_cases hQ : logInProof_32 (mGe m) (2 ^ h) ((a : ℕ) + 1) < iccLog_2 (mGe m) (μ / (r α * wd)) d
    · have hP := lt_of_le_of_lt hcc hQ
      have sqrtCard_3 := lt_of_lt_of_le hQ hM0Impl
      rw [if_pos (eL.mpr (eRImpl.mpr sqrtCard_3)), if_pos (eRImpl.mpr sqrtCard_3), if_pos (ePImpl.mpr hP), if_pos (eQImpl.mpr hQ),
        logEqOne hA mvPowerSeriesPderiv hQ.le]
      split_ifs <;> norm_num
    · have hLogStrictBound : ¬ logInProof_32 (mGe m) (2 ^ h) ((a : ℕ) + 1) <
          iccLog_2 (mGe m) (g.β * Real.exp ((i₀ + 1) * g.η) / (r α * wd)) d := by
        intro h'
        exact hQ (lt_of_lt_of_le h' hM1)
      rw [if_neg (mt eQImpl.mp hQ), if_neg (mt hDistEqBy_16.mp hLogStrictBound)]
      by_cases sqrtCard_3 : logInProof_32 (mGe m) (2 ^ h) ((a : ℕ) + 1) <
          iccLog_2 (mGe m) (g.β * Real.exp (i₀ * g.η) / (r α * wd)) d
      · rw [if_pos (eL.mpr (eRImpl.mpr sqrtCard_3)), if_pos (eRImpl.mpr sqrtCard_3)]
        by_cases hP : logInProof_32 (mGe m) (2 ^ h) a < iccLog_2 (mGe m) (μ / (r α * wd)) d
        · rw [if_pos (ePImpl.mpr hP)]
          simp only [NNReal.coe_one]
          nlinarith [hNode.1, hNode.2]
        · rw [if_neg (mt ePImpl.mp hP), logEqZero_5 hA mvPowerSeriesPderiv (not_lt.mp hP)]
          simp only [NNReal.coe_one]
          norm_num
      · rw [if_neg (fun h' => sqrtCard_3 (eRImpl.mp (eL.mp h'))), if_neg (mt eRImpl.mp sqrtCard_3)]
        by_cases hP : logInProof_32 (mGe m) (2 ^ h) a < iccLog_2 (mGe m) (μ / (r α * wd)) d
        · rw [if_pos (ePImpl.mpr hP)]
          simp only [NNReal.coe_zero]
          nlinarith [hNode.1, hNode.2]
        · rw [if_neg (mt ePImpl.mp hP), logEqZero_5 hA mvPowerSeriesPderiv (not_lt.mp hP)]
          simp
  · push Not at hUnivNeMeasure
    rw [valueEqZero_234 _ (fun i hi => succLeOfLtExpNotMem hi hUnivNeMeasure), if_neg (not_le.mpr hUnivNeMeasure),
      zero_mul, zero_add, Finset.sum_eq_zero]
    · rw [← hW, iccLogEqZero_4 hT α.isLt hUnivNeMeasure d, zero_div, valueEqZero_246]
      simp
    · intro i hi
      rw [Set.indicator_of_notMem (succLeOfLtExpNotMem (Finset.mem_Ico.mp hi).2 hUnivNeMeasure), zero_mul]

end

end ZeroFreeHalfPlane
